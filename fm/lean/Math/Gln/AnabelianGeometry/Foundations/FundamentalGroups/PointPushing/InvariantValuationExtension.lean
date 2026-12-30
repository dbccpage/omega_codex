import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.PointPushing.Defs
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerPlaces.ValuationExtension
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.PointPushing.AutomorphismExtension
import Gln.AnabelianGeometry.Foundations.Curves.Valuations.GaloisExtensions.Transitivity

noncomputable section

namespace PadicSections
namespace G

theorem valuationSubring_pow_mem_iff₃ {A : Type} [Field A] (O : ValuationSubring A) (x : A) {m : ℕ}
    (hm : m ≠ 0) : x ^ m ∈ O ↔ x ∈ O := by
  rw [← O.valuation_le_one_iff, ← O.valuation_le_one_iff, map_pow]
  exact pow_le_one_iff hm

theorem valuationSubring_mem_iff_of_isPurelyInseparable {E A : Type} [Field E] [Field A] [Algebra E A]
    [IsPurelyInseparable E A] (O O' : ValuationSubring A)
    (h : ∀ y : E, algebraMap E A y ∈ O ↔ algebraMap E A y ∈ O') (x : A) : x ∈ O ↔ x ∈ O' := by
  obtain ⟨q, hq⟩ := ExpChar.exists E
  obtain ⟨n, y, hy⟩ := IsPurelyInseparable.pow_mem E q x
  have hq0 : q ^ n ≠ 0 := pow_ne_zero _ (expChar_pos E q).ne'
  rw [← valuationSubring_pow_mem_iff₃ O x hq0, ← valuationSubring_pow_mem_iff₃ O' x hq0, ← hy]
  exact h y

theorem stable_valuationSubring_extension_holds : InvariantValuationExtension := by
  intro K A _ _ _ hA hAlg V ψ hψ
  have hcl : IsAlgClosure K A := ⟨hA, hAlg⟩
  have hN : Normal K A := IsAlgClosure.normal K A
  obtain ⟨O0, hO0⟩ := ptAvgVal_ext (E := A) V
  obtain ⟨si0, hsi0⟩ := ringAut_extends_to_algClosed_holds K A hA hAlg ψ
  let O1 : ValuationSubring A := O0.comap si0.toRingHom
  have hO1 : ∀ b, b ∈ O1 ↔ si0 b ∈ O0 := fun b => Iff.rfl
  have hK0 : ∀ a : K, algebraMap K A a ∈ O0 ↔ a ∈ V := fun a => by rw [← hO0]; rfl
  let Ks := separableClosure K A
  have hG : IsGalois K Ks := inferInstance
  have htr : ∀ a : K, algebraMap K Ks a ∈ O0.comap (algebraMap Ks A) ↔
      algebraMap K Ks a ∈ O1.comap (algebraMap Ks A) := by
    intro a
    show algebraMap K A a ∈ O0 ↔ si0 (algebraMap K A a) ∈ O0
    rw [hsi0, hK0, hK0, hψ]
  obtain ⟨σ, hσ⟩ := PadicSections.K.S3ValT.main K Ks hG _ _ htr
  let g : A ≃ₐ[K] A := σ.liftNormal A
  have hg : ∀ x, g x ∈ O1 ↔ x ∈ O0 := by
    intro x
    refine valuationSubring_mem_iff_of_isPurelyInseparable (E := Ks) (O1.comap g.toRingEquiv.toRingHom) O0 (fun y => ?_) x
    have := hσ y
    change algebraMap Ks A (σ y) ∈ O1 ↔ algebraMap Ks A y ∈ O0 at this
    change (σ.liftNormal A) (algebraMap Ks A y) ∈ O1 ↔ algebraMap Ks A y ∈ O0
    rw [AlgEquiv.liftNormal_commutes]
    exact this
  refine ⟨O0, hO0, g.toRingEquiv.trans si0, fun y => ?_, fun b => ?_⟩
  · show si0 (g (algebraMap K A y)) = _
    rw [g.commutes, hsi0]
  · show si0 (g b) ∈ O0 ↔ b ∈ O0
    rw [← hO1]; exact hg b

end G
end PadicSections
