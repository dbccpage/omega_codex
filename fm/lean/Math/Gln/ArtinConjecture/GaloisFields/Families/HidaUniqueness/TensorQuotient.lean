import Gln.ArtinConjecture.GaloisFields.Families.HidaUniqueness.UniquenessOfIsomorphism
import Gln.ArtinConjecture.GaloisFields.Families.AuxiliaryFamilies.UniquenessThroughGoodPoint
import Gln.ArtinConjecture.GaloisFields.Families.EtaleNeighbourhood.OccurringPoints
import Gln.ArtinConjecture.GaloisFields.Families.FamilyBaseChange.LevelIndependence
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Polynomial Topology Matrix
open scoped Classical Pointwise TensorProduct
noncomputable section
namespace ArtinGaloisProofs.PointUniqueness
open ArtinGalois.Fam ArtinGalois.Fam.HidaExistenceSeparation ArtinGalois.Fam.PointUniqueness
open DworkFamily.St (Ql)

section lev
variable {B : Base} {D : Datum B} {c : Coef B} {b : FiniteOrderDiamondBase D c}

def sN {n : ℕ} (Z : Over b (AbstractLevelHeckeAlgebra D c n)) (f : WeightDiamondIwasawaAlgebra D c →+* WeightIwasawaAlgebra D b.c')
    (hZ : ∀ s : LevelWeightDiamondAlgebra D c n, Z.ρ (algebraMap _ _ s) = algebraMap _ Z.Z (f (liftLevelToIwasawa D c s))) : LevelWeightDiamondAlgebra D c n →+* WeightIwasawaAlgebra D b.c' where
  toFun s := f (liftLevelToIwasawa D c s)
  map_one' := Z.inj (by rw [← hZ]; simp)
  map_mul' x y := Z.inj (by rw [map_mul (algebraMap _ Z.Z), ← hZ, ← hZ, ← hZ, map_mul, map_mul])
  map_zero' := Z.inj (by rw [← hZ]; simp)
  map_add' x y := Z.inj (by rw [map_add (algebraMap _ Z.Z), ← hZ, ← hZ, ← hZ, map_add, map_add])

theorem indexedMap_apply {n : ℕ} (Z : Over b (AbstractLevelHeckeAlgebra D c n)) (f : WeightDiamondIwasawaAlgebra D c →+* WeightIwasawaAlgebra D b.c')
    (hZ : ∀ s : LevelWeightDiamondAlgebra D c n, Z.ρ (algebraMap _ _ s) = algebraMap _ Z.Z (f (liftLevelToIwasawa D c s))) (s : LevelWeightDiamondAlgebra D c n) :
    sN Z f hZ s = f (liftLevelToIwasawa D c s) := rfl

def bN {n : ℕ} (σ : LevelWeightDiamondAlgebra D c n →+* WeightIwasawaAlgebra D b.c') (f : WeightDiamondIwasawaAlgebra D c →+* WeightIwasawaAlgebra D b.c') (hf : b.IsTo f) (hn : 1 ≤ n)
    (hδ : ∀ e : Fin D.r → ℤ_[B.p], b.δ (Multiplicative.ofAdd ((B.p : ℤ_[B.p]) ^ n • e)) = 1)
    (hσ : ∀ s, σ s = f (liftLevelToIwasawa D c s)) : Bse D c where
  A := WeightIwasawaAlgebra D b.c'
  s := σ.comp (Pi.evalRingHom (fun n => LevelWeightDiamondAlgebra D c n) n)
  kind := Or.inr ⟨b, RingEquiv.refl _, f, hf, Or.inr ⟨n, hn, hδ, fun _ => hσ _⟩⟩

theorem bN_s_eq_sigma {n : ℕ} (σ : LevelWeightDiamondAlgebra D c n →+* WeightIwasawaAlgebra D b.c') (f : WeightDiamondIwasawaAlgebra D c →+* WeightIwasawaAlgebra D b.c') (hf : b.IsTo f) (hn : 1 ≤ n)
    (hδ : ∀ e : Fin D.r → ℤ_[B.p], b.δ (Multiplicative.ofAdd ((B.p : ℤ_[B.p]) ^ n • e)) = 1)
    (hσ : ∀ s, σ s = f (liftLevelToIwasawa D c s)) (x : bS D c) :
    (bN σ f hf hn hδ hσ).s x = σ ((show ∀ n, LevelWeightDiamondAlgebra D c n from x) n) := rfl

theorem exists_Phi {n : ℕ} (σ : LevelWeightDiamondAlgebra D c n →+* WeightIwasawaAlgebra D b.c') (f : WeightDiamondIwasawaAlgebra D c →+* WeightIwasawaAlgebra D b.c') (hf : b.IsTo f) (hn : 1 ≤ n)
    (hδ : ∀ e : Fin D.r → ℤ_[B.p], b.δ (Multiplicative.ofAdd ((B.p : ℤ_[B.p]) ^ n • e)) = 1)
    (hσ : ∀ s, σ s = f (liftLevelToIwasawa D c s)) (Z : Over b (AbstractLevelHeckeAlgebra D c n))
    (hZ : ∀ s : LevelWeightDiamondAlgebra D c n, Z.ρ (algebraMap _ _ s) = algebraMap _ Z.Z (σ s)) :
    ∃ Φ : (bN σ f hf hn hδ hσ).T →+* Z.Z,
      (∀ a, Φ (algebraMap (bN σ f hf hn hδ hσ).A _ a) = algebraMap (WeightIwasawaAlgebra D b.c') Z.Z a) ∧
      (∀ t, Φ ((bN σ f hf hn hδ hσ).incl t) = Z.ρ (prT D c n t)) ∧ Function.Surjective Φ := by
  obtain ⟨Φ, ha, hi⟩ := ArtinGaloisProofs.F8F_rec.lift_base (bN σ f hf hn hδ hσ) (algebraMap (WeightIwasawaAlgebra D b.c') Z.Z)
    (Z.ρ.comp (prT D c n)) (fun s => hZ ((show ∀ n, LevelWeightDiamondAlgebra D c n from s) n))
  refine ⟨Φ, ha, hi, fun z => ?_⟩
  have hz : z ∈ Algebra.adjoin (WeightIwasawaAlgebra D b.c') (Set.range Z.ρ) := by rw [Z.gen]; trivial
  induction hz using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨t, rfl⟩ := hx
    let tt : ∀ j, AbstractLevelHeckeAlgebra D c j := fun j => if h : j = n then h ▸ t else 0
    refine ⟨(bN σ f hf hn hδ hσ).incl tt, (hi tt).trans ?_⟩
    show Z.ρ (tt n) = Z.ρ t
    simp [tt]
  | algebraMap r => exact ⟨_, ha r⟩
  | add x y _ _ hx hy =>
    obtain ⟨u, rfl⟩ := hx
    obtain ⟨v, rfl⟩ := hy
    exact ⟨u + v, map_add _ _ _⟩
  | mul x y _ _ hx hy =>
    obtain ⟨u, rfl⟩ := hx
    obtain ⟨v, rfl⟩ := hy
    exact ⟨u * v, map_mul _ _ _⟩
end lev

end ArtinGaloisProofs.PointUniqueness
