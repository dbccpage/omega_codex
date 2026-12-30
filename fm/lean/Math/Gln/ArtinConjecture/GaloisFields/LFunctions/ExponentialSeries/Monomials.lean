import Gln.ArtinConjecture.GaloisFields.Statements.MeanValueTheory.BasicEstimates
set_option autoImplicit false
open Complex Filter Topology
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.A6Mono
open ArtinGalois.AW ArtinGalois.AW.Places

variable {B : Places}

theorem bar_facts (h : B.HasBoundedNormMultiplicity) (p : B.P) :
    bar (bar p) = p ∧ nm (bar p) = nm p ∧ pl (bar p) = pl p ∧ 2 ≤ nm p := by
  have h2 : 2 ≤ nm p :=
    le_trans (h.1 (pl p)) (Nat.le_self_pow (PNat.ne_zero _) _)
  obtain ⟨⟨v, b, m⟩, hp⟩ := p
  by_cases hs : B.split v
  · have e : ∀ (c : Bool) (hc : c = true → B.split v),
        bar (⟨(v, c, m), hc⟩ : B.P) = ⟨(v, !c, m), fun _ => hs⟩ := fun c hc => dif_pos hs
    rw [e, e]
    exact ⟨Subtype.ext (by simp), rfl, rfl, h2⟩
  · have e : bar (⟨(v, b, m), hp⟩ : B.P) = ⟨(v, b, m), hp⟩ := dif_neg hs
    rw [e, e]
    exact ⟨rfl, rfl, rfl, h2⟩

theorem len_add (μ μ' : B.P →₀ ℕ) : len (μ + μ') = len μ * len μ' :=
  Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ => pow_add _)

theorem mono_add (a : B.P → ℂ) (μ μ' : B.P →₀ ℕ) : mono a (μ + μ') = mono a μ * mono a μ' :=
  Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ => pow_add _)

theorem one_le_len (h : B.HasBoundedNormMultiplicity) (μ : B.P →₀ ℕ) : 1 ≤ len μ :=
  Finset.one_le_prod' fun p _ => Nat.one_le_pow _ _ (by have := (bar_facts h p).2.2.2; omega)

theorem pow_le_len (h : B.HasBoundedNormMultiplicity) {μ : B.P →₀ ℕ} {p : B.P} (hp : p ∈ μ.support) :
    nm p ^ μ p ≤ len μ := by
  exact Finset.single_le_prod' (f := fun q => nm q ^ μ q)
    (fun q _ => Nat.one_le_pow _ _ (by have := (bar_facts h q).2.2.2; omega)) hp

theorem finite_le (h : B.HasBoundedNormMultiplicity) (Y : ℝ) :
    {p : B.P | (nm p : ℝ) ≤ Y}.Finite ∧ {μ : B.P →₀ ℕ | (len μ : ℝ) ≤ Y}.Finite := by
  obtain ⟨M, hM⟩ := h.2
  have hP : {p : B.P | (nm p : ℝ) ≤ Y}.Finite := by
    refine ((Finset.range (⌊Y⌋₊ + 1)).finite_toSet.biUnion fun m _ => (hM m).1).subset fun p hp => ?_
    simp only [Set.mem_iUnion, Finset.coe_range, Set.mem_Iio]
    exact ⟨nm p, Nat.lt_succ_of_le (Nat.le_floor hp), rfl⟩
  refine ⟨hP, ((hP.toFinset.finsupp fun _ => Finset.range (⌊Y⌋₊ + 1)).finite_toSet).subset ?_⟩
  intro μ hμ
  have hle : ∀ p ∈ μ.support, nm p ^ μ p ≤ ⌊Y⌋₊ := fun p hp =>
    (pow_le_len h hp).trans (Nat.le_floor hμ)
  have hsub : μ.support ⊆ hP.toFinset := by
    intro p hp
    rw [Set.Finite.mem_toFinset]
    have h1 : nm p ≤ len μ :=
      (Nat.le_self_pow (Finsupp.mem_support_iff.1 hp) _).trans (pow_le_len h hp)
    exact le_trans (Nat.cast_le.2 h1 : (nm p : ℝ) ≤ len μ) hμ
  rw [Finset.mem_coe, Finset.mem_finsupp_iff]
  refine ⟨hsub, fun p _ => Finset.mem_range.2 ?_⟩
  by_cases hp : p ∈ μ.support
  · have h2 := (bar_facts h p).2.2.2
    have := (Nat.lt_pow_self (show 1 < nm p by omega) (n := μ p)).trans_le (hle p hp)
    omega
  · simp [Finsupp.notMem_support_iff.1 hp]

theorem summable_placeNorm_rpow_neg (h : B.HasBoundedNormMultiplicity) (x : ℝ) (hx : 1 < x) :
    Summable fun p : B.P => (nm p : ℝ) ^ (-x) := by
  obtain ⟨M, hM⟩ := h.2
  have hz : Summable fun m : ℕ => (m : ℝ) ^ (-x) := Real.summable_nat_rpow.2 (by linarith)
  refine summable_of_sum_le (c := M * ∑' m : ℕ, (m : ℝ) ^ (-x)) (fun p => by positivity) fun t => ?_
  rw [← Finset.sum_fiberwise_of_maps_to (t := t.image nm) (fun p hp => Finset.mem_image_of_mem nm hp)]
  calc _ ≤ ∑ m ∈ t.image nm, (M : ℝ) * (m : ℝ) ^ (-x) := Finset.sum_le_sum fun m _ => by
        rw [Finset.sum_congr rfl (fun p hp => by rw [(Finset.mem_filter.1 hp).2] :
          ∀ p ∈ t.filter (fun p => nm p = m), (nm p : ℝ) ^ (-x) = (m : ℝ) ^ (-x)),
          Finset.sum_const, nsmul_eq_mul]
        refine mul_le_mul_of_nonneg_right (Nat.cast_le.2 ?_) (by positivity)
        rw [← Set.ncard_coe_finset]
        exact (Set.ncard_le_ncard (fun p hp => (Finset.mem_filter.1 hp).2) (hM m).1).trans (hM m).2
    _ = (M : ℝ) * ∑ m ∈ t.image nm, (m : ℝ) ^ (-x) := (Finset.mul_sum _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left
        (hz.sum_le_tsum _ fun m _ => by positivity) (Nat.cast_nonneg M)

def powHom (u : ℂ) : ℕ →* ℂ where
  toFun n := (n : ℂ) ^ (-u)
  map_one' := by simp
  map_mul' a b := by rw [Nat.cast_mul, Complex.natCast_mul_natCast_cpow]

theorem mono_sh (μ : B.P →₀ ℕ) (a : B.P → ℂ) (u : ℂ) :
    mono (sh a u) μ = mono a μ * (len μ : ℂ) ^ (-u) := by
  show _ = _ * powHom u (len μ)
  simp only [mono, len, sh, Finsupp.prod, map_prod, map_pow, mul_pow, Finset.prod_mul_distrib]
  rfl

def barEquiv₄ (h : B.HasBoundedNormMultiplicity) : B.P ≃ B.P :=
  ⟨bar, bar, fun p => (bar_facts h p).1, fun p => (bar_facts h p).1⟩

theorem pairing_comm₂ (h : B.HasBoundedNormMultiplicity) (a a' : B.P → ℂ) : pr a a' = pr a' a := by
  unfold pr
  rw [← (barEquiv₄ h).tsum_eq fun p => a' p * a (bar p)]
  exact tsum_congr fun p => by simp [barEquiv₄, (bar_facts h p).1, mul_comm]

theorem norm_pairing_sq_le_normSq_mul (h : B.HasBoundedNormMultiplicity) (a a' : B.P → ℂ) (ha : Summable fun p => ‖a p‖ ^ 2)
    (ha' : Summable fun p => ‖a' p‖ ^ 2) :
    Summable (fun p => ‖a p * a' (bar p)‖) ∧ ‖pr a a'‖ ^ 2 ≤ nsq a * nsq a' := by
  have hb : Summable fun p => ‖a' (bar p)‖ ^ 2 := (barEquiv₄ h).summable_iff.2 ha'
  have hs : Summable fun p => ‖a p * a' (bar p)‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun p => by
      rw [norm_mul]
      nlinarith [two_mul_le_add_sq ‖a p‖ ‖a' (bar p)‖, norm_nonneg (a p), norm_nonneg (a' (bar p))])
      (ha.add hb)
  refine ⟨hs, ?_⟩
  have hn : nsq a' = ∑' p, ‖a' (bar p)‖ ^ 2 := ((barEquiv₄ h).tsum_eq fun p => ‖a' p‖ ^ 2).symm
  have h0 : 0 ≤ nsq a * nsq a' :=
    mul_nonneg (tsum_nonneg fun _ => sq_nonneg _) (tsum_nonneg fun _ => sq_nonneg _)
  refine (Real.le_sqrt (norm_nonneg _) h0).1 ((norm_tsum_le_tsum_norm hs).trans ?_)
  refine hs.tsum_le_of_sum_le fun t => Real.le_sqrt_of_sq_le ?_
  simp only [norm_mul]
  refine (Finset.sum_mul_sq_le_sq_mul_sq t _ _).trans ?_
  rw [hn]
  exact mul_le_mul (ha.sum_le_tsum _ fun _ _ => sq_nonneg _) (hb.sum_le_tsum _ fun _ _ => sq_nonneg _)
    (Finset.sum_nonneg fun _ _ => sq_nonneg _) (tsum_nonneg fun _ => sq_nonneg _)

def term (l : B.P → ℂ) (μ : B.P →₀ ℕ) : ℂ := mono l μ / (fact μ : ℂ)

theorem norm_term (l : B.P → ℂ) (μ : B.P →₀ ℕ) : ‖term l μ‖ = ‖mono l μ‖ / (fact μ : ℝ) := by
  simp [term]

theorem norm_term_eq (l : B.P → ℂ) (μ : B.P →₀ ℕ) :
    ((‖term l μ‖ : ℝ) : ℂ) = term (fun p => (‖l p‖ : ℂ)) μ := by
  rw [norm_term]
  simp [term, mono, Finsupp.prod]

theorem term_cons (l : B.P → ℂ) (p : B.P) (k : ℕ) (ν : B.P →₀ ℕ) (hp : p ∉ ν.support) :
    term l (Finsupp.single p k + ν) = l p ^ k / (k.factorial : ℂ) * term l ν := by
  have hd : Disjoint (Finsupp.single p k).support ν.support :=
    Finset.disjoint_left.2 fun q hq => by
      rw [Finset.mem_singleton.1 (Finsupp.support_single_subset hq)]; exact hp
  have hf : fact (Finsupp.single p k + ν) = k.factorial * fact ν := by
    simp only [fact]
    rw [Finsupp.prod_add_index_of_disjoint hd, Finsupp.prod_single_index]; simp
  have hm : mono l (Finsupp.single p k + ν) = l p ^ k * mono l ν := by
    rw [mono_add]; simp [mono, Finsupp.prod_single_index]
  simp only [term, hf, hm, Nat.cast_mul]
  exact (div_mul_div_comm _ _ _ _).symm

def restr (l : B.P → ℂ) (s : Finset B.P) (μ : B.P →₀ ℕ) : ℂ :=
  if μ.support ⊆ s then term l μ else 0

theorem restr_pos {l : B.P → ℂ} {s : Finset B.P} {μ : B.P →₀ ℕ} (h : μ.support ⊆ s) :
    restr l s μ = term l μ := if_pos h

theorem restr_neg {l : B.P → ℂ} {s : Finset B.P} {μ : B.P →₀ ℕ} (h : ¬ μ.support ⊆ s) :
    restr l s μ = 0 := if_neg h

theorem mul_abs {α β : Type} {u : α → ℂ} {v : β → ℂ} {U V : ℂ} (hu : HasSum u U) (hv : HasSum v V)
    (hu' : Summable fun k => ‖u k‖) (hv' : Summable fun k => ‖v k‖) :
    HasSum (fun x : α × β => u x.1 * v x.2) (U * V) ∧
      Summable fun x : α × β => ‖u x.1 * v x.2‖ := by
  have h1 : Summable fun x : α × β => u x.1 * v x.2 :=
    summable_mul_of_summable_norm (f := u) (g := v) hu' hv'
  exact ⟨HasSum.mul hu hv h1, Summable.mul_norm (f := u) (g := v) hu' hv'⟩

theorem hasSum_restr (l : B.P → ℂ) (s : Finset B.P) :
    HasSum (restr l s) (exp (∑ p ∈ s, l p)) ∧ Summable fun μ => ‖restr l s μ‖ := by
  induction s using Finset.induction_on with
  | empty =>
    have e : restr l ∅ = fun μ => if μ = 0 then 1 else 0 := by
      funext μ
      simp only [restr, Finset.subset_empty, Finsupp.support_eq_empty]
      split_ifs with hμ <;> simp_all [term, mono, fact]
    refine ⟨by rw [e]; simpa using hasSum_ite_eq (0 : B.P →₀ ℕ) (1 : ℂ), ?_⟩
    rw [e]
    exact summable_of_ne_finset_zero (s := {0}) fun μ hμ => by simp_all
  | insert p s hps ih =>
    have he : HasSum (fun k : ℕ => l p ^ k / (k.factorial : ℂ)) (exp (l p)) := by
      rw [Complex.exp_eq_exp_ℂ]; exact NormedSpace.expSeries_div_hasSum_exp (l p)
    have hen : Summable fun k : ℕ => ‖l p ^ k / (k.factorial : ℂ)‖ := by
      simpa using Real.summable_pow_div_factorial ‖l p‖
    let S := {ν : B.P →₀ ℕ // ν.support ⊆ s}
    let j : ℕ × S → (B.P →₀ ℕ) := fun x => Finsupp.single p x.1 + x.2.1
    have hz : ∀ ν : S, ν.1 p = 0 := fun ν => Finsupp.notMem_support_iff.1 fun h => hps (ν.2 h)
    have hj : Function.Injective j := by
      rintro ⟨k, ν⟩ ⟨k', ν'⟩ hx
      have h1 : k = k' := by simpa [j, hz ν, hz ν'] using congrArg (fun f : B.P →₀ ℕ => f p) hx
      subst h1
      exact Prod.ext rfl (Subtype.ext (add_left_cancel hx))
    have hr : ∀ μ, μ ∉ Set.range j → restr l (insert p s) μ = 0 := by
      intro μ hμ
      refine restr_neg fun hsub => hμ ⟨(μ p, ⟨μ.erase p, ?_⟩), Finsupp.single_add_erase p μ⟩
      intro q hq
      rw [Finsupp.support_erase, Finset.mem_erase] at hq
      exact (Finset.mem_insert.1 (hsub hq.2)).resolve_left hq.1
    have hcomp : restr l (insert p s) ∘ j =
        fun x => l p ^ x.1 / (x.1.factorial : ℂ) * term l x.2.1 := by
      funext ⟨k, ν⟩
      have hsub : (Finsupp.single p k + ν.1).support ⊆ insert p s := by
        intro q hq
        rcases Finset.mem_union.1 (Finsupp.support_add hq) with h | h
        · exact Finset.mem_insert.2 (Or.inl (Finset.mem_singleton.1 (Finsupp.support_single_subset h)))
        · exact Finset.mem_insert_of_mem (ν.2 h)
      simp only [Function.comp_apply, j, restr_pos hsub]
      exact term_cons l p k ν.1 fun h => hps (ν.2 h)
    have hin : Function.Injective (Subtype.val : S → B.P →₀ ℕ) := Subtype.val_injective
    have hv : restr l s ∘ (Subtype.val : S → B.P →₀ ℕ) = fun ν : S => term l ν.1 :=
      funext fun ν => restr_pos ν.2
    have hS : HasSum (fun ν : S => term l ν.1) (exp (∑ q ∈ s, l q)) := by
      rw [← hv]
      have hz0 : ∀ μ, μ ∉ Set.range (Subtype.val : S → B.P →₀ ℕ) → restr l s μ = 0 :=
        fun μ hμ => restr_neg fun h => hμ ⟨⟨μ, h⟩, rfl⟩
      exact (hin.hasSum_iff hz0).2 ih.1
    have hSn : Summable fun ν : S => ‖term l ν.1‖ :=
      (ih.2.comp_injective hin).congr fun ν => congrArg norm (congrFun hv ν)
    have hm := mul_abs (u := fun k : ℕ => l p ^ k / (k.factorial : ℂ)) (v := fun ν : S => term l ν.1)
      he hS hen hSn
    refine ⟨(hj.hasSum_iff hr).1 ?_, ?_⟩
    · rw [hcomp, Finset.sum_insert hps, Complex.exp_add]
      exact hm.1
    · refine (hj.summable_iff (f := fun μ => ‖restr l (insert p s) μ‖)
        fun μ hμ => by simp [hr μ hμ]).1 ?_
      show Summable fun x => ‖(restr l (insert p s) ∘ j) x‖
      rw [hcomp]
      exact hm.2

theorem hasSum_term (l : B.P → ℂ) (hl : Summable fun p => ‖l p‖) :
    HasSum (term l) (exp (∑' p, l p)) ∧
      HasSum (fun μ => ‖term l μ‖) (Real.exp (∑' p, ‖l p‖)) := by
  have hb : ∀ t : Finset (B.P →₀ ℕ), ∑ μ ∈ t, ‖term l μ‖ ≤ Real.exp (∑' p, ‖l p‖) := by
    intro t
    obtain ⟨h1, h2⟩ := hasSum_restr (fun p => (‖l p‖ : ℂ)) (t.biUnion Finsupp.support)
    set s := t.biUnion Finsupp.support with hs
    let g : (B.P →₀ ℕ) → ℝ := fun μ => if μ.support ⊆ s then ‖term l μ‖ else 0
    have hg : HasSum g (Real.exp (∑ p ∈ s, ‖l p‖)) := by
      rw [← Complex.hasSum_ofReal]
      have e : (fun μ => (g μ : ℂ)) = restr (fun p => (‖l p‖ : ℂ)) s := by
        funext μ
        by_cases hμ : μ.support ⊆ s
        · simp only [g, restr, if_pos hμ, norm_term_eq]
        · simp [g, restr, if_neg hμ]
      rw [e, Complex.ofReal_exp, Complex.ofReal_sum]
      exact h1
    calc ∑ μ ∈ t, ‖term l μ‖ = ∑ μ ∈ t, g μ :=
          Finset.sum_congr rfl fun μ hμ => (if_pos (Finset.subset_biUnion_of_mem _ hμ)).symm
      _ ≤ Real.exp (∑ p ∈ s, ‖l p‖) :=
          sum_le_hasSum t (fun μ _ => by simp only [g]; split_ifs <;> simp) hg
      _ ≤ _ := Real.exp_le_exp.2 (hl.sum_le_tsum _ fun _ _ => norm_nonneg _)
  have hsum : Summable fun μ => ‖term l μ‖ := summable_of_sum_le (fun _ => norm_nonneg _) hb
  have key : ∀ l' : B.P → ℂ, Summable l' → Summable (fun μ => ‖term l' μ‖) →
      HasSum (term l') (exp (∑' p, l' p)) := by
    intro l' h1 h2
    refine h2.of_norm.hasSum_iff.2 (tendsto_nhds_unique (l := (atTop : Filter (Finset B.P)))
      (f := fun s => ∑' μ, restr l' s μ) ?_ ?_)
    · refine tendsto_tsum_of_dominated_convergence h2 (fun μ => ?_) (Eventually.of_forall fun s μ => ?_)
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_ge_atTop μ.support] with s hs
        exact (restr_pos hs).symm
      · simp only [restr]; split_ifs <;> simp
    · simp only [fun s => (hasSum_restr l' s).1.tsum_eq]
      exact (Complex.continuous_exp.tendsto _).comp h1.hasSum
  refine ⟨key l hl.of_norm hsum, ?_⟩
  rw [← Complex.hasSum_ofReal]
  simp only [norm_term_eq, Complex.ofReal_exp, Complex.ofReal_tsum]
  refine key _ (Complex.summable_ofReal.2 hl) ?_
  simp only [← norm_term_eq, Complex.norm_real, norm_norm]
  exact hsum

end ArtinGaloisProofs.A6Mono

namespace ArtinGalois.MeanValueTheory
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGaloisProofs.A6Mono

theorem mono_holds : ArtinGalois.MeanValueTheory.Mono := by
  intro B h
  refine ⟨bar_facts h, finite_le h, summable_placeNorm_rpow_neg h,
    fun μ μ' => ⟨len_add μ μ', one_le_len h μ, fun a => mono_add a μ μ'⟩,
    mono_sh, pairing_comm₂ h, norm_pairing_sq_le_normSq_mul h, fun l hl => ⟨(hasSum_term l hl).1, ?_⟩⟩
  simpa only [norm_term] using (hasSum_term l hl).2

end ArtinGalois.MeanValueTheory
