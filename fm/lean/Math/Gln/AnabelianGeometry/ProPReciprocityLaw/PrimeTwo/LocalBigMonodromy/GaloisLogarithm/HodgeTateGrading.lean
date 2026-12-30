import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.LocalBigMonodromy.GaloisLogarithm.FiniteDimensionalFunctionSpaces

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Two.Logarithm
open Filter Topology Submodule Descent
open Finsupp (linearCombination)
open AnabelianReciprocityLaw.DeRham (LocalGroup act AxSenTate)

variable {p : ℕ} [Fact p.Prime] {G X : Type} [Group G] [TopologicalSpace G] (ι : G →* LocalGroup p)

def HasWeight (τ : G → X → X) (n : ℤ) (f : X → ℂ_[p]) : Prop :=
  ∀ᶠ σ in 𝓝 1, ∀ x, f (τ σ x) = cyclotomicValue (ι σ) ^ n * act (ι σ) (f x)

def twist (σ : LocalGroup p) (n : ℤ) : ℂ_[p] →ₛₗ[act σ] ℂ_[p] where
  toFun x := cyclotomicValue σ ^ n * act σ x
  map_add' _ _ := by rw [map_add, mul_add]
  map_smul' _ _ := by simp only [smul_eq_mul, map_mul, mul_left_comm]

theorem continuous_twist (σ : LocalGroup p) (n : ℤ) : Continuous (twist σ n) := (AnabelianReciprocityLaw.DeRham.continuous_act σ).const_mul _

theorem cyclotomicValue_ne_zero (σ : LocalGroup p) : cyclotomicValue σ ≠ 0 := by simp [cyclotomicValue]

theorem eq_twist_sub {σ : LocalGroup p} {m n : ℤ} {x y : ℂ_[p]} (h : cyclotomicValue σ ^ m * x = twist σ n y) :
    x = twist σ (n - m) y := by
  refine mul_left_cancel₀ (zpow_ne_zero m (cyclotomicValue_ne_zero σ)) (h.trans (.trans ?_ (mul_assoc ..)))
  rw [← zpow_add₀ (cyclotomicValue_ne_zero σ), add_sub_cancel]
  rfl

variable {ι}

theorem exists_dual {τ : G → X → X} {S : Set (X → ℂ_[p])} [FiniteDimensional ℂ_[p] (span ℂ_[p] S)] {Q : ℤ → Prop}
    (h : ∀ f ∈ S, ∃ n, Q n ∧ HasWeight ι τ n f) :
    ∃ (m : ℕ) (b : Fin m → X → ℂ_[p]) (μ : Fin m → X →₀ ℂ_[p]) (w : Fin m → ℤ),
      (∀ i, b i ∈ span ℂ_[p] S ∧ Q (w i) ∧ HasWeight ι τ (w i) (b i)) ∧
      (∀ f ∈ span ℂ_[p] S, ∑ i, linearCombination ℂ_[p] f (μ i) • b i = f) ∧
      ∀ i, ∀ᶠ σ in 𝓝 1, ∀ f ∈ span ℂ_[p] S, linearCombination ℂ_[p] f (transport (act (ι σ)) (τ σ) (μ i)) =
        cyclotomicValue (ι σ) ^ w i * linearCombination ℂ_[p] f (μ i) := by
  obtain ⟨b, mem, eq, independent⟩ := exists_fun_fin_finrank_span_eq ℂ_[p] S
  choose w hw using fun i => h _ (mem i)
  choose μ hμ using fun i => Finsupp.mem_span_range_iff_exists_finsupp.1 <|
    (span_flip_eq_top_iff_linearIndependent.2 independent).ge (mem_top (x := Pi.single i 1))
  have dual (i j) : linearCombination ℂ_[p] (b j) (μ i) = if j = i then 1 else 0 := by
    simpa [Finsupp.linearCombination_apply, Finsupp.sum, flip, Pi.single_apply] using congrFun (hμ i) j
  have linear (c : _ → ℂ_[p]) (ν) :
      linearCombination ℂ_[p] (∑ j, c j • b j) ν = ∑ j, c j * linearCombination ℂ_[p] (b j) ν := by
    simp only [← Finsupp.bilinearCombination_apply ℂ_[p] (S := ℂ_[p]), map_sum, map_smul, LinearMap.sum_apply,
      LinearMap.smul_apply, smul_eq_mul]
  refine ⟨_, b, μ, w, fun i => ⟨subset_span (mem i), hw i⟩, fun f hf => ?_,
    fun i => (eventually_all.2 fun j => (hw j).2).mono fun σ hσ f hf => ?_⟩
  all_goals obtain ⟨c, rfl⟩ := (mem_span_range_iff_exists_fun _).1 (eq.ge hf)
  · simp [linear, dual]
  · simp only [linear, fun j => linearCombination_transport (twist (ι σ) (w j)) (hσ j), dual]
    simp [twist, mul_comm]

variable [TopologicalSpace X] [MulAction G X] {H Z : Submodule ℂ_[p] (X → ℂ_[p])} {β : X → ℂ_[p]}

theorem lie_mem_of_semiInvariant (tate : AxSenTate p) (hι : Filter.map ι (𝓝 1) = 𝓝 1) (hH : IsFiniteSpace p G H)
    (graded : H ≤ span ℂ_[p] {f ∈ H | ∃ n, (n = 0 ∨ n = 1) ∧ HasWeight ι (· • ·) n f})
    (hZ : ∀ f ∈ H, HasWeight ι (· • ·) 0 f → f ∈ Z) (hβ : β ∈ span ℂ_[p] {f ∈ H | HasWeight ι (· • ·) 0 f})
    (h : ∀ ξ : G →₀ ℂ_[p], (∀ f ∈ H, HasWeight ι (· • ·) 1 f → lieSum p ξ f = 0) →
      (∀ᶠ σ in 𝓝 1, ∃ u : ℂ_[p], ∀ f ∈ H, ∀ y, lieSum p (transport (act (ι σ)) (σ * · * σ⁻¹) ξ) f y = u * lieSum p ξ f y) →
      lieSum p ξ β ∈ Z) (γ : G) : lie p γ β ∈ Z := by
  replace graded := graded.antisymm (span_le.2 fun _ h => h.1)
  have := hH.finite
  have := finiteDimensional_of_le graded.ge
  obtain ⟨m, b, μ, w, hb, expand, hμ⟩ :=
    exists_dual (S := {f ∈ H | ∃ n, (n = 0 ∨ n = 1) ∧ HasWeight ι (· • ·) n f}) fun _ h => h.2
  rw [← graded] at hb expand hμ
  have pure {f n} (hf : f ∈ H) (hn : HasWeight ι (· • ·) n f) {U : Submodule ℂ_[p] _} (hU : ∀ i, n = w i → b i ∈ U) :
      f ∈ U := by
    rw [← expand f hf]
    refine sum_mem fun i _ => (eq_or_ne n (w i)).elim (fun e => U.smul_mem _ (hU i e)) fun ne => ?_
    obtain ⟨V, hV⟩ := AnabelianReciprocityLaw.DeRham.eventually_nhds_one_iff (Q := fun σ => _ = twist σ _ _).1 <| hι.ge <|
      ((hμ i).and hn).mono fun σ h =>
        eq_twist_sub ((h.1 f hf).symm.trans (linearCombination_transport (twist (ι σ) n) h.2 _))
    rw [tate.twisted V _ (linearCombination _ f (μ i)) (sub_ne_zero.2 ne) fun σ hσ => by
      rw [Algebra.smul_def, map_zpow₀]; exact (hV σ hσ).symm, zero_smul]
    exact zero_mem _
  let F (k : Fin m × Fin m) (γ : G) := linearCombination ℂ_[p] (lie p γ (b k.1)) (μ k.2)
  have := FiniteDimensional.span_of_finite ℂ_[p] (Set.finite_range F)
  obtain ⟨_, B, ξ, n, -, expand', hξ⟩ := exists_dual (ι := ι) (τ := fun σ γ => σ * γ * σ⁻¹) (S := .range F)
      (Q := fun _ => True) <| Set.forall_mem_range.2 fun (i, j) => ⟨w i - w j, trivial, by
    filter_upwards [hμ j, (hb i).2.2] with σ hμ hσ γ
    exact eq_twist_sub <| (hμ _ (hH.lie_mem (hb i).1 _)).symm.trans <| linearCombination_transport _
      ((hH.isDifferentiable (hb i).1).lie_conj (twist (ι σ) (w i)).toAddMonoidHom (continuous_twist _ _) hσ γ) _⟩
  have coefficient {f} (hf : f ∈ H) (y) : (fun γ => lie p γ f y) ∈ span ℂ_[p] (.range F) := by
    refine (mem_span_range_iff_exists_fun _).2 ⟨fun k => linearCombination _ f (μ k.1) * b k.2 y, funext fun γ => ?_⟩
    conv_rhs => rw [← expand f hf, lie_sum fun i => hH.isDifferentiable (hb i).1]
    conv_rhs => enter [2, i]; rw [← expand _ (hH.lie_mem (hb i).1 γ)]
    simp [F, Fintype.sum_prod_type, Finset.mul_sum, mul_assoc, mul_comm (b _ y)]
  have shift (k) {f d} (hf : f ∈ H) (hd : HasWeight ι (· • ·) d f) : HasWeight ι (· • ·) (d - n k) (lieSum p (ξ k) f) := by
    filter_upwards [hξ k, hd] with σ hξ hd y
    exact eq_twist_sub <| (hξ _ (coefficient hf _)).symm.trans <|
      (hH.isDifferentiable hf).lieSum_conj (twist (ι σ) d) (continuous_twist _ _) hd _ y
  rw [show lie p γ β = ∑ k, B k γ • lieSum p (ξ k) β from funext fun y => by
    simpa [lieSum, mul_comm] using (congrFun (expand' _ (coefficient (span_le.2 (fun _ h => h.1) hβ) y)) γ).symm]
  refine sum_mem fun k _ => Z.smul_mem _ ?_
  by_cases hk : n k = -1
  · exact h _ (fun f hf one => pure (U := ⊥) (hH.lieSum_mem hf _) (shift k hf one) fun i e => by have := (hb i).2.1; omega)
      ((hξ k).mono fun σ hσ => ⟨_, fun f hf y => hσ _ (coefficient hf y)⟩)
  obtain ⟨_, c, f, rfl⟩ := mem_span_set'.1 hβ
  simp only [lieSum_eq, lie_sum fun i => hH.isDifferentiable (f i).2.1, Finset.smul_sum, smul_comm (ξ k _) (c _)]
  rw [Finset.sum_comm]
  refine sum_mem fun j _ => ?_
  rw [← Finset.smul_sum, ← lieSum_eq]
  refine Z.smul_mem _ (pure (hH.lieSum_mem (f j).2.1 _) (shift k (f j).2.1 (f j).2.2) fun i e => ?_)
  obtain ⟨mem, cases, weight⟩ := hb i
  exact hZ _ mem ((by omega : w i = 0) ▸ weight)

end MainClauses.AnabelianReciprocity.ProP.Two.Logarithm
