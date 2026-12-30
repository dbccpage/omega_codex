import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceQuotient.OneRelator.Corestriction
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FiniteLevelDuality.PoincareDuality.InducedCrossedHomomorphism
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FiniteLevelDuality.PoincareDuality.FiniteLevel

namespace AbsoluteGrothendieck.SurfaceGroupFreeCover
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.DualityKoszulLatticeNorm
noncomputable section
variable (p : ℕ) [Fact p.Prime] {Φ : Type} [Group Φ]

theorem on_aug_sum (V : Subgroup Φ) [V.Normal] [Fintype (Φ ⧸ V)] (x : QuotientGroupAlgebra p V) :
    aug p V x = ∑ t, x.coeff t := by
  classical
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a a' ha ha' =>
    simp only [map_add, ha, ha', MonoidAlgebra.coeff_add, Finsupp.add_apply, Finset.sum_add_distrib]
  | single t r =>
    rw [pi_aug_single', MonoidAlgebra.coeff_single]
    simp [Finsupp.single_apply]

theorem on_level_mono [TopologicalSpace Φ] (R V O : Subgroup Φ) [V.Normal]
    [O.Normal] (hVO : V ≤ O) (β₀ : Φ → ZMod p) : HasPoincareDualityClassAtLevel p R β₀ V → HasPoincareDualityClassAtLevel p R β₀ O := by
  rintro ⟨β, h1, h2, h3, h4⟩
  let f : Φ ⧸ V →* Φ ⧸ O := QuotientGroup.map V O (MonoidHom.id Φ) (fun _ h => hVO h)
  let π : QuotientGroupAlgebra p V →ₐ[ZMod p] QuotientGroupAlgebra p O := MonoidAlgebra.mapDomainAlgHom (ZMod p) (ZMod p) f
  have hs : ∀ (t : Φ ⧸ V) (a : ZMod p), π (MonoidAlgebra.single t a) = MonoidAlgebra.single (f t) a :=
    fun t a => MonoidAlgebra.mapDomain_single
  have hbar : ∀ g, π (bar p V g) = bar p O g := fun g => hs _ _
  have haug : ∀ x, aug p O (π x) = aug p V x := by
    intro x
    induction x using MonoidAlgebra.induction_linear with
    | zero => simp
    | add a a' ha ha' => simp only [map_add, ha, ha']
    | single t r => rw [hs, pi_aug_single', pi_aug_single']
  refine ⟨fun r => π (β r), ?_, ?_, ?_, ?_⟩
  · intro r hr r' hr'
    simp only [h1 r hr r' hr', map_add]
  · intro g r hr
    simp only [h2 g r hr, map_mul, hbar]
  · intro r hr
    rw [haug, h3 r hr]
  · intro g
    obtain ⟨c, ⟨hc1, hc2⟩, hc3⟩ := h4 g
    exact ⟨fun z => π (c z), ⟨hc1.comp π, fun a b => by simp only [hc2, map_add, map_mul, hbar]⟩,
      fun r hr => by simp only [hc3 r hr, map_mul, map_sub, map_one, hbar]⟩

theorem on_crossed [TopologicalSpace Φ] [IsTopologicalGroup Φ] (V : Subgroup Φ) [hV : V.Normal]
    [Finite (Φ ⧸ V)] (hVo : IsOpen (V : Set Φ)) {η : Φ → ZMod p} (hc : ContinuousOn η V)
    (ha : ∀ a ∈ V, ∀ b ∈ V, η (a * b) = η a + η b) : Crossed p V (inducedCrossedHom₂ p V η) := by
  refine ⟨?_, inducedCrossedHom_mul p V le_rfl ha⟩
  rw [IsLocallyConstant.iff_exists_open]
  intro g
  have hW : IsOpen ((V : Set Φ) ∩ η ⁻¹' {0}) := hc.isOpen_inter_preimage hVo (isOpen_discrete _)
  refine ⟨⋂ q : Φ ⧸ V, (fun z => (Quotient.out q)⁻¹ * (g⁻¹ * z) * Quotient.out q) ⁻¹'
    ((V : Set Φ) ∩ η ⁻¹' {0}), isOpen_iInter_of_finite fun q => hW.preimage
      ((continuous_const.mul (continuous_const.mul continuous_id)).mul continuous_const), ?_, ?_⟩
  · refine Set.mem_iInter.2 fun q => ?_
    have h1 := ha 1 V.one_mem 1 V.one_mem
    rw [one_mul] at h1
    have e : (Quotient.out q)⁻¹ * (g⁻¹ * g) * Quotient.out q = (1 : Φ) := by group
    show (Quotient.out q)⁻¹ * (g⁻¹ * g) * Quotient.out q ∈ (V : Set Φ) ∩ η ⁻¹' {0}
    rw [e]
    exact ⟨V.one_mem, left_eq_add.1 h1⟩
  · intro x hx
    have hx' := Set.mem_iInter.1 hx
    have hxV : g⁻¹ * x ∈ V := by
      have h := hV.conj_mem _ (hx' 1).1 (Quotient.out (1 : Φ ⧸ V))
      convert h using 1
      simp only []
      group
    have hz : inducedCrossedHom₂ p V η (g⁻¹ * x) = 0 := by
      rw [← MonoidAlgebra.coeff_inj]
      ext t
      rw [c_coeff, transversalCocycle_of_mem V hxV, MonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply]
      exact (hx' t).2
    have e : x = g * (g⁻¹ * x) := (mul_inv_cancel_left g x).symm
    rw [e, inducedCrossedHom_mul p V le_rfl ha, hz, mul_zero, add_zero]

end
end AbsoluteGrothendieck.SurfaceGroupFreeCover
