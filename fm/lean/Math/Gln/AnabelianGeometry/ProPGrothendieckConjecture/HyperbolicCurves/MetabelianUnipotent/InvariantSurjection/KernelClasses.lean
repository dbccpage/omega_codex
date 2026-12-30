import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.InvariantSurjection.KernelClassAgreement

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter PowerSeries ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open scoped Matrix Pointwise
theorem h1c_of (o1 : ProPGrothendieck.HyperbolicCurves.O1) (y7 : ProPGrothendieck.HyperbolicCurves.Y7) (j4 : ProPGrothendieck.HyperbolicCurves.J4) : ProPGrothendieck.HyperbolicCurves.H1c := by
  rintro p _ Y S _ h x hs ch X A tg nc rfl Y₀ S₀ A₀ u t0 n0 nh h6 uq ub nb bd ψ A₁ θ ⟨-, -, cJ, cπ⟩ im uz
  let τ : X.Au := θ.restrictScalars ℚ_[p]
  have cτ : τ ∈ X.PointwiseFixingSubgroup X.ConstantField₃ := mem_Fx_iff_forall_apply_eq.2 fun _ ⟨a, e⟩ => e ▸ θ.commutes a
  have hτ : ∀ s ∈ A₀.J, τ⁻¹ * s * τ ∈ A.J ∧ A.π (τ⁻¹ * s * τ) = ψ (A₀.π s) := fun s m => by
    obtain ⟨s', a, b, d⟩ := im s (cJ ▸ m)
    rw [show τ⁻¹ * s * τ = s' from AlgEquiv.ext fun z => τ.symm_apply_eq.2 (b z), d, cπ]
    exact ⟨a, rfl⟩
  have cψ := continuous_of_proj_eq_comp_pullback t0 cπ
  have M := isWeightPreservingLinear_comp cτ cψ hτ tg t0
  have U := isWeightPreservingLinear_of_isInjectiveLinearOnHoms tg uq
  have uw : ∀ l, A.HasWeight₂ ⊤ 1 l → l ∘ ψ = u l := fun l w => (sub_eq_zero.1 (eq_zero_of_weightOne_of_form_eq_zero t0 (weight_sub_of_weight (U.2 1 l w) (M.2 1 l w)) (uz l w.1))).symm
  have K := h1c_core o1 y7 j4 p Y S ⊤ h x hs ch X A tg nc rfl Y₀ S₀ A₀ u t0 n0 nh h6 uq ub nb bd _ (liftsToCocyclesOverFiniteSet_comp cτ cψ hτ t0) uw uz
  obtain ⟨l, w, l0, -, k⟩ := K _ univ_mem
  obtain ⟨l', w', -, ⟨z, s, o⟩, k'⟩ := K {z | ¬ A₀.bz 1 (u l) z = 0} (not_frequently.1 fun q => l0 ((uq.1 l w.1).2.1 (eq_zero_of_weightOne_of_form_eq_zero t0 (U.2 1 l w) (formValue_eq_zero_of_frequently A₀ (uq.1 l w.1).1 q))))
  have sl : ∀ v (t : ℂ_[p]) (a b : Y.Q → ℂ_[p]), sy v ((t • a + b) ∘ x) = t * sy v (a ∘ x) + sy v (b ∘ x) := fun v t a b => by
    rw [show (t • a + b) ∘ x = t • a ∘ x + b ∘ x from rfl, symplecticForm_add_right₂, symplecticForm_smul_right₂]
  have fi : ∀ c, NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 c → A.bz 1 c = 0 → u c = c ∘ ψ := fun c zc bc => by_contra fun ne => by
    have T : ∀ l : Y.Q → ℂ_[p], (∀ c, NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 c → A.bz 1 c = 0 → sy (l ∘ x) (c ∘ x) = 0 → u c = c ∘ ψ) → ∀ e, NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 e → A.bz 1 e = 0 →
        (sy (l ∘ x) (e ∘ x) / sy (l ∘ x) (c ∘ x)) • (u c - c ∘ ψ) = u e - e ∘ ψ := fun l k e ze be => by
      have := k _ (d1_lin (-(sy (l ∘ x) (e ∘ x) / sy (l ∘ x) (c ∘ x))) zc ze) (funext fun V => by rw [formValue_smul_add A _ zc ze, bc, be]; simp) (by
        rw [sl, neg_mul, div_mul_cancel₀ _ (mt (k c zc bc) ne), neg_add_cancel])
      rw [U.1 _ zc _ _ ze] at this
      exact funext fun a => by
        have := congrFun this a
        simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Function.comp_apply, smul_eq_mul] at this ⊢
        linear_combination -this
    have zm := d1_lin (-(sy (l ∘ x) (c ∘ x) / sy (l' ∘ x) (c ∘ x))) w'.1 w.1
    have bm := (orthogonal_formKernel_iff S hs tg nc zm).1 fun e ze be => by
      have := smul_left_injective ℂ_[p] (sub_ne_zero.2 ne) ((T l k e ze be).trans (T l' k' e ze be).symm)
      have n := mt (k c zc bc) ne
      rw [sy_antisymm, sl, sy_antisymm (e ∘ x), sy_antisymm (e ∘ x), (div_eq_iff n).1 this]
      ring
    obtain ⟨n, L, g, li, sp, hl, -, dc⟩ := exists_coeffs_formValue_weightPreserving A tg
    obtain ⟨b, q⟩ := dc _ zm
    have b0 := coefficient_eq_zero_of_values_sum_eq_zero Y.odd A li (fun i => (hl i).2.1.2.1) b fun V => by
      simpa [(hl _).2.2, bm] using (q Y A id tg ⟨fun _ _ _ _ _ => rfl, fun _ _ => id⟩ V).symm.trans (congrFun bm V)
    have := q Y₀ A₀ u t0 U z
    rw [U.1 _ w'.1 _ _ w.1, formValue_smul_add A₀ _ (uq.1 _ w'.1).1 (uq.1 _ w.1).1, o] at this
    exact s (by simpa [b0] using this)
  intro c zc
  obtain ⟨m, n, e, L, G, -, -, he, hl, un⟩ := exists_weight_basis_of_homs A tg
  obtain ⟨⟨a, b⟩, ab, -⟩ := un c zc
  have z : ∀ i, NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 (Sum.elim e L i) := fun i => i.rec (fun i => (he i).1.1) fun i => (hl i).1.1
  rw [show c = ∑ k, Sum.elim a b k • Sum.elim e L k from funext fun y => by simpa using ab y trivial, map_sum_smul_of_isWeightPreservingLinear U _ z]
  exact (Finset.sum_congr rfl fun i _ => congrArg _ (i.rec (fun i => fi _ (he i).1.1 (he i).2) fun i => (uw _ (hl i).1).symm)).trans (map_sum_smul_of_isWeightPreservingLinear M _ z _).symm
end ProPGrothendieck.HyperbolicCurves
