import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedLineExtensions.LineGroupQuotient.InertiaLift
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClassGroupTorsion.UnramifiedProPExtension.ValuationRings

namespace AbsoluteGrothendieck.LocalLinesDensityOne.LineGroupQuotient
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.L0 AbsoluteGrothendieck.LocalLinesDensityOne
open scoped IntermediateField
noncomputable section
variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] {E : Type} [Group E] [TopologicalSpace E]
  [IsTopologicalGroup E] {pr : E →* AbsGaloisGroup₂ k} {ι : Kb k →+* Qb p} {N : Subgroup E} {KK : Type} [Field KK]
  [Algebra (Qb p) KK] {ac : Gam pr p ι →* RingAut KK} {t : KK} {m : ℕ} {x : Fin (m + 3) → E}
  {y : Fin (m + 2) → ℚ_[p]}
variable {Ω : Type} [Field Ω] [Algebra KK Ω] [IsAlgClosure KK Ω] [Algebra ℚ_[p] Ω] [Algebra (Qb p) Ω]
  [IsScalarTower ℚ_[p] (Qb p) Ω] [IsScalarTower (Qb p) KK Ω] [Algebra (RatFunc ℚ_[p]) Ω]
  [IsScalarTower ℚ_[p] (RatFunc ℚ_[p]) Ω]
variable [Algebra (RatFunc ℚ_[p]) KK] [IsScalarTower (RatFunc ℚ_[p]) KK Ω] [CompactSpace E] [N.Normal]
  (hT : IsGaloisFieldOverLine pr x p ι N ac t y) (hc : Continuous pr) (hs : Function.Surjective (prG pr p ι))
  (hX : algebraMap (RatFunc ℚ_[p]) Ω RatFunc.X = algebraMap KK Ω t)
  (hXK : algebraMap (RatFunc ℚ_[p]) KK RatFunc.X = t)
  (hCK : ∀ c : ℚ_[p], algebraMap (RatFunc ℚ_[p]) KK (RatFunc.C c) =
    algebraMap (Qb p) KK (algebraMap ℚ_[p] (Qb p) c))

include hXK hCK in
theorem onto_of_isKernelPlaceStabiliser (hN : N ≤ pr.ker) {z : E} (hz : z ∈ pr.ker) {O : ValuationSubring Ω} {f : E}
    (hS : IsKernelPlaceStabiliser pr p ι N ac (O.comap (algebraMap KK Ω)) f z) : Onto pr ℚ_[p] N (lineGroupToQuotient hT hc hs hX) O f z := by
  refine ⟨hS.1, fun e ↦ ⟨?_, fun he ↦ ?_⟩⟩
  · rintro ⟨γ, hγ, he⟩
    set g := lineAutGroupElement hT hc hs hX γ
    have h2 := lineAutGroupElement_snd_eq_one hT hc hs hX hγ.1
    have he' : (((g : Gam pr p ι) : E × padicAbsGaloisGroup p).1 : E ⧸ N) = ((f * e * f⁻¹ : E) : E ⧸ N) := he
    rw [eq_comm, QuotientGroup.eq] at he'
    have h3 := (hS.2 g (f⁻¹ * (g : E × padicAbsGaloisGroup p).1 * f) h2 (by group)).1 (lineAutGroupElement_stabilises_comap hT hc hs hX hγ.2)
    have h4 : f⁻¹ * ((f * e * f⁻¹)⁻¹ * (g : E × padicAbsGaloisGroup p).1) * f⁻¹⁻¹ ∈ N := ‹N.Normal›.conj_mem _ he' _
    have h5 : e = (f⁻¹ * (g : E × padicAbsGaloisGroup p).1 * f) * (f⁻¹ * ((f * e * f⁻¹)⁻¹ * (g : E × padicAbsGaloisGroup p).1) * f⁻¹⁻¹)⁻¹ := by
      group
    rw [h5]
    exact Subgroup.mul_mem _ h3 (Subgroup.inv_mem _ (Subgroup.mem_sup_right h4))
  · have hker : IsClosed (pr.ker : Set E) := by
      rw [MonoidHom.coe_ker]; exact isClosed_singleton.preimage hc
    have hle : ClosedCyclicSubgroup₂ z ⊔ N ≤ pr.ker :=
      sup_le (Subgroup.topologicalClosure_minimal _ (Subgroup.zpowers_le.2 hz) hker) hN
    have hfe : pr (f * e * f⁻¹) = 1 := by
      rw [map_mul, map_mul, map_inv, hS.1, hle he, one_mul, inv_one, mul_one]
    let g : Gam pr p ι := ⟨(f * e * f⁻¹, 1), fun w ↦ by rw [hfe]; rfl⟩
    have hst := (hS.2 g e rfl rfl).2 he
    obtain ⟨γ, hγ, hγg⟩ := exists_inertia_lift_action hT hXK hCK (g := g) rfl hst
    exact ⟨γ, hγ, (lineAutGroupElement_snd_eq_and_quotient_eq hT hc hs hX γ g hγg).2⟩

end
end AbsoluteGrothendieck.LocalLinesDensityOne.LineGroupQuotient
