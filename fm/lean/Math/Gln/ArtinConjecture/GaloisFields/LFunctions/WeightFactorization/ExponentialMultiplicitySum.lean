import Gln.ArtinConjecture.GaloisFields.LFunctions.WeightFactorization.Defs
set_option autoImplicit false
open Complex Filter Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.WeightFactorizationAssembly

variable {E : Type}

def gm (l : E → ℂ) (μ : E →₀ ℕ) : ℂ := μ.prod fun e k => l e ^ k
def gf (μ : E →₀ ℕ) : ℕ := μ.prod fun _ k => k.factorial

theorem gm_add (a : E → ℂ) (μ μ' : E →₀ ℕ) : gm a (μ + μ') = gm a μ * gm a μ' :=
  Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ => pow_add _)

theorem gm_mul (a b : E → ℂ) (μ : E →₀ ℕ) : gm (fun e => a e * b e) μ = gm a μ * gm b μ := by
  simp only [gm, mul_pow, Finsupp.prod_mul]

def exponentialMultiplicityTerm (l : E → ℂ) (μ : E →₀ ℕ) : ℂ := gm l μ / (gf μ : ℂ)

theorem norm_exponentialMultiplicityTerm (l : E → ℂ) (μ : E →₀ ℕ) : ‖exponentialMultiplicityTerm l μ‖ = ‖gm l μ‖ / (gf μ : ℝ) := by
  simp [exponentialMultiplicityTerm]

theorem norm_exponentialMultiplicityTerm_eq (l : E → ℂ) (μ : E →₀ ℕ) :
    ((‖exponentialMultiplicityTerm l μ‖ : ℝ) : ℂ) = exponentialMultiplicityTerm (fun p => (‖l p‖ : ℂ)) μ := by
  rw [norm_exponentialMultiplicityTerm]
  simp [exponentialMultiplicityTerm, gm, Finsupp.prod]

theorem exponentialMultiplicityTerm_cons (l : E → ℂ) (p : E) (k : ℕ) (ν : E →₀ ℕ) (hp : p ∉ ν.support) :
    exponentialMultiplicityTerm l (Finsupp.single p k + ν) = l p ^ k / (k.factorial : ℂ) * exponentialMultiplicityTerm l ν := by
  have hd : Disjoint (Finsupp.single p k).support ν.support :=
    Finset.disjoint_left.2 fun q hq => by
      rw [Finset.mem_singleton.1 (Finsupp.support_single_subset hq)]; exact hp
  have hf : gf (Finsupp.single p k + ν) = k.factorial * gf ν := by
    simp only [gf]
    rw [Finsupp.prod_add_index_of_disjoint hd, Finsupp.prod_single_index]; simp
  have hm : gm l (Finsupp.single p k + ν) = l p ^ k * gm l ν := by
    rw [gm_add]; simp [gm, Finsupp.prod_single_index]
  simp only [exponentialMultiplicityTerm, hf, hm, Nat.cast_mul]
  exact (div_mul_div_comm _ _ _ _).symm

def multiplicityTermOn (l : E → ℂ) (s : Finset E) (μ : E →₀ ℕ) : ℂ :=
  if μ.support ⊆ s then exponentialMultiplicityTerm l μ else 0

theorem multiplicityTermOn_pos {l : E → ℂ} {s : Finset E} {μ : E →₀ ℕ} (h : μ.support ⊆ s) :
    multiplicityTermOn l s μ = exponentialMultiplicityTerm l μ := if_pos h

theorem multiplicityTermOn_neg {l : E → ℂ} {s : Finset E} {μ : E →₀ ℕ} (h : ¬ μ.support ⊆ s) :
    multiplicityTermOn l s μ = 0 := if_neg h

theorem hasSum_mul_prod_and_summable_norm {α β : Type} {u : α → ℂ} {v : β → ℂ} {U V : ℂ} (hu : HasSum u U) (hv : HasSum v V)
    (hu' : Summable fun k => ‖u k‖) (hv' : Summable fun k => ‖v k‖) :
    HasSum (fun x : α × β => u x.1 * v x.2) (U * V) ∧
      Summable fun x : α × β => ‖u x.1 * v x.2‖ := by
  have h1 : Summable fun x : α × β => u x.1 * v x.2 :=
    summable_mul_of_summable_norm (f := u) (g := v) hu' hv'
  exact ⟨HasSum.mul hu hv h1, Summable.mul_norm (f := u) (g := v) hu' hv'⟩

theorem hasSum_multiplicityTermOn (l : E → ℂ) (s : Finset E) :
    HasSum (multiplicityTermOn l s) (exp (∑ p ∈ s, l p)) ∧ Summable fun μ => ‖multiplicityTermOn l s μ‖ := by
  induction s using Finset.induction_on with
  | empty =>
    have e : multiplicityTermOn l ∅ = fun μ => if μ = 0 then 1 else 0 := by
      funext μ
      simp only [multiplicityTermOn, Finset.subset_empty, Finsupp.support_eq_empty]
      split_ifs with hμ <;> simp_all [exponentialMultiplicityTerm, gm, gf]
    refine ⟨by rw [e]; simpa using hasSum_ite_eq (0 : E →₀ ℕ) (1 : ℂ), ?_⟩
    rw [e]
    exact summable_of_ne_finset_zero (s := {0}) fun μ hμ => by simp_all
  | insert p s hps ih =>
    have he : HasSum (fun k : ℕ => l p ^ k / (k.factorial : ℂ)) (exp (l p)) := by
      rw [Complex.exp_eq_exp_ℂ]; exact NormedSpace.expSeries_div_hasSum_exp (l p)
    have hen : Summable fun k : ℕ => ‖l p ^ k / (k.factorial : ℂ)‖ := by
      simpa using Real.summable_pow_div_factorial ‖l p‖
    let S := {ν : E →₀ ℕ // ν.support ⊆ s}
    let j : ℕ × S → (E →₀ ℕ) := fun x => Finsupp.single p x.1 + x.2.1
    have hz : ∀ ν : S, ν.1 p = 0 := fun ν => Finsupp.notMem_support_iff.1 fun h => hps (ν.2 h)
    have hj : Function.Injective j := by
      rintro ⟨k, ν⟩ ⟨k', ν'⟩ hx
      have h1 : k = k' := by simpa [j, hz ν, hz ν'] using congrArg (fun f : E →₀ ℕ => f p) hx
      subst h1
      exact Prod.ext rfl (Subtype.ext (add_left_cancel hx))
    have hr : ∀ μ, μ ∉ Set.range j → multiplicityTermOn l (insert p s) μ = 0 := by
      intro μ hμ
      refine multiplicityTermOn_neg fun hsub => hμ ⟨(μ p, ⟨μ.erase p, ?_⟩), Finsupp.single_add_erase p μ⟩
      intro q hq
      rw [Finsupp.support_erase, Finset.mem_erase] at hq
      exact (Finset.mem_insert.1 (hsub hq.2)).resolve_left hq.1
    have hcomp : multiplicityTermOn l (insert p s) ∘ j =
        fun x => l p ^ x.1 / (x.1.factorial : ℂ) * exponentialMultiplicityTerm l x.2.1 := by
      funext ⟨k, ν⟩
      have hsub : (Finsupp.single p k + ν.1).support ⊆ insert p s := by
        intro q hq
        rcases Finset.mem_union.1 (Finsupp.support_add hq) with h | h
        · exact Finset.mem_insert.2 (Or.inl (Finset.mem_singleton.1 (Finsupp.support_single_subset h)))
        · exact Finset.mem_insert_of_mem (ν.2 h)
      simp only [Function.comp_apply, j, multiplicityTermOn_pos hsub]
      exact exponentialMultiplicityTerm_cons l p k ν.1 fun h => hps (ν.2 h)
    have hin : Function.Injective (Subtype.val : S → E →₀ ℕ) := Subtype.val_injective
    have hv : multiplicityTermOn l s ∘ (Subtype.val : S → E →₀ ℕ) = fun ν : S => exponentialMultiplicityTerm l ν.1 :=
      funext fun ν => multiplicityTermOn_pos ν.2
    have hS : HasSum (fun ν : S => exponentialMultiplicityTerm l ν.1) (exp (∑ q ∈ s, l q)) := by
      rw [← hv]
      have hz0 : ∀ μ, μ ∉ Set.range (Subtype.val : S → E →₀ ℕ) → multiplicityTermOn l s μ = 0 :=
        fun μ hμ => multiplicityTermOn_neg fun h => hμ ⟨⟨μ, h⟩, rfl⟩
      exact (hin.hasSum_iff hz0).2 ih.1
    have hSn : Summable fun ν : S => ‖exponentialMultiplicityTerm l ν.1‖ :=
      (ih.2.comp_injective hin).congr fun ν => congrArg norm (congrFun hv ν)
    have hm := hasSum_mul_prod_and_summable_norm (u := fun k : ℕ => l p ^ k / (k.factorial : ℂ)) (v := fun ν : S => exponentialMultiplicityTerm l ν.1)
      he hS hen hSn
    refine ⟨(hj.hasSum_iff hr).1 ?_, ?_⟩
    · rw [hcomp, Finset.sum_insert hps, Complex.exp_add]
      exact hm.1
    · refine (hj.summable_iff (f := fun μ => ‖multiplicityTermOn l (insert p s) μ‖)
        fun μ hμ => by simp [hr μ hμ]).1 ?_
      show Summable fun x => ‖(multiplicityTermOn l (insert p s) ∘ j) x‖
      rw [hcomp]
      exact hm.2

theorem hasSum_exponentialMultiplicityTerm (l : E → ℂ) (hl : Summable fun p => ‖l p‖) :
    HasSum (exponentialMultiplicityTerm l) (exp (∑' p, l p)) ∧
      HasSum (fun μ => ‖exponentialMultiplicityTerm l μ‖) (Real.exp (∑' p, ‖l p‖)) := by
  have hb : ∀ t : Finset (E →₀ ℕ), ∑ μ ∈ t, ‖exponentialMultiplicityTerm l μ‖ ≤ Real.exp (∑' p, ‖l p‖) := by
    intro t
    obtain ⟨h1, h2⟩ := hasSum_multiplicityTermOn (fun p => (‖l p‖ : ℂ)) (t.biUnion Finsupp.support)
    set s := t.biUnion Finsupp.support with hs
    let g : (E →₀ ℕ) → ℝ := fun μ => if μ.support ⊆ s then ‖exponentialMultiplicityTerm l μ‖ else 0
    have hg : HasSum g (Real.exp (∑ p ∈ s, ‖l p‖)) := by
      rw [← Complex.hasSum_ofReal]
      have e : (fun μ => (g μ : ℂ)) = multiplicityTermOn (fun p => (‖l p‖ : ℂ)) s := by
        funext μ
        by_cases hμ : μ.support ⊆ s
        · simp only [g, multiplicityTermOn, if_pos hμ, norm_exponentialMultiplicityTerm_eq]
        · simp [g, multiplicityTermOn, if_neg hμ]
      rw [e, Complex.ofReal_exp, Complex.ofReal_sum]
      exact h1
    calc ∑ μ ∈ t, ‖exponentialMultiplicityTerm l μ‖ = ∑ μ ∈ t, g μ :=
          Finset.sum_congr rfl fun μ hμ => (if_pos (Finset.subset_biUnion_of_mem _ hμ)).symm
      _ ≤ Real.exp (∑ p ∈ s, ‖l p‖) :=
          sum_le_hasSum t (fun μ _ => by simp only [g]; split_ifs <;> simp) hg
      _ ≤ _ := Real.exp_le_exp.2 (hl.sum_le_tsum _ fun _ _ => norm_nonneg _)
  have hsum : Summable fun μ => ‖exponentialMultiplicityTerm l μ‖ := summable_of_sum_le (fun _ => norm_nonneg _) hb
  have key : ∀ l' : E → ℂ, Summable l' → Summable (fun μ => ‖exponentialMultiplicityTerm l' μ‖) →
      HasSum (exponentialMultiplicityTerm l') (exp (∑' p, l' p)) := by
    intro l' h1 h2
    refine h2.of_norm.hasSum_iff.2 (tendsto_nhds_unique (l := (atTop : Filter (Finset E)))
      (f := fun s => ∑' μ, multiplicityTermOn l' s μ) ?_ ?_)
    · refine tendsto_tsum_of_dominated_convergence h2 (fun μ => ?_) (Eventually.of_forall fun s μ => ?_)
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_ge_atTop μ.support] with s hs
        exact (multiplicityTermOn_pos hs).symm
      · simp only [multiplicityTermOn]; split_ifs <;> simp
    · simp only [fun s => (hasSum_multiplicityTermOn l' s).1.tsum_eq]
      exact (Complex.continuous_exp.tendsto _).comp h1.hasSum
  refine ⟨key l hl.of_norm hsum, ?_⟩
  rw [← Complex.hasSum_ofReal]
  simp only [norm_exponentialMultiplicityTerm_eq, Complex.ofReal_exp, Complex.ofReal_tsum]
  refine key _ (Complex.summable_ofReal.2 hl) ?_
  simp only [← norm_exponentialMultiplicityTerm_eq, Complex.norm_real, norm_norm]
  exact hsum


end ArtinGaloisProofs.WeightFactorizationAssembly
