import Gln.ArtinConjecture.GaloisFields.Families.HidaExistence.ComponentFamily
import Gln.ArtinConjecture.GaloisFields.Families.HidaExistence.RankBound
import Gln.ArtinConjecture.GaloisFields.Families.AuxiliaryFamilies.OccurrenceByKernel
set_option autoImplicit false
open NumberField Filter Matrix Topology
open scoped Classical TensorProduct
noncomputable section
namespace ArtinGaloisProofs.HidaGeneralisedEigenvectors
open ArtinGalois.Fam
open DworkFamily.St (Ql)
set_option genInjectivity false
set_option genSizeOf false
variable {B : Base} {D : Datum B} {c : Coef B} {H : Type}

theorem finrank_le_rk (C : Cx D c H) {b : FiniteOrderDiamondBase D c} {n : ℕ} (Zn : Over b (AbstractLevelHeckeAlgebra D c n)) [IsDomain (WeightIwasawaAlgebra D b.c')]
    [CharZero (FractionRing Zn.Z)]
    (hocc : C.OccursInDegree D.β ((algebraMap Zn.Z (FractionRing Zn.Z)).comp (Zn.ρ.comp (prT D c n))))
    (w : LevelWeightDiamondAlgebra D c n → WeightIwasawaAlgebra D b.c') (hw : ∀ s, Zn.ρ (algebraMap (LevelWeightDiamondAlgebra D c n) (AbstractLevelHeckeAlgebra D c n) s) = algebraMap _ Zn.Z (w s)) :
    Module.finrank (WeightIwasawaAlgebra D b.c') Zn.Z ≤ C.rk n D.β := by
  have : CharZero Zn.Z := RingHom.charZero (algebraMap Zn.Z (FractionRing Zn.Z))
  have := Zn.fin
  apply finrank_le_card Zn.inj
  intro ι _ Ω _ e he hj hei
  obtain ⟨j0, hj0⟩ := hj
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i0⟩⟩
  · simp
  have hσ : ∀ j, ((e j).comp Zn.ρ).comp (algebraMap (LevelWeightDiamondAlgebra D c n) (AbstractLevelHeckeAlgebra D c n)) =
      (e i0).comp (Zn.ρ.comp (algebraMap (LevelWeightDiamondAlgebra D c n) (AbstractLevelHeckeAlgebra D c n))) := by
    intro j
    ext s
    simp only [RingHom.coe_comp, Function.comp_apply, hw]
    rw [← RingHom.comp_apply (e j), hj0 j, ← RingHom.comp_apply (e i0), hj0 i0]
  refine card_le_rk C n D.β (fun i => (e i).comp Zn.ρ) ?_ _ hσ ?_
  · intro i j hij
    apply he
    exact ringHom_eq_of_adjoin Zn.ρ Zn.gen (e i) (e j) ((hj0 i).trans (hj0 j).symm) hij
  · intro i
    let φ : FractionRing Zn.Z →+* Ω := IsFractionRing.lift (hei i)
    have hφ : ((e i).comp Zn.ρ).comp (prT D c n) =
        φ.comp ((algebraMap Zn.Z (FractionRing Zn.Z)).comp (Zn.ρ.comp (prT D c n))) := by
      ext t
      simp [φ, IsFractionRing.lift_algebraMap]
    rw [hφ, ArtinGaloisProofs.F8F_rec.occurs_comp_iff C φ]
    exact hocc

end ArtinGaloisProofs.HidaGeneralisedEigenvectors
