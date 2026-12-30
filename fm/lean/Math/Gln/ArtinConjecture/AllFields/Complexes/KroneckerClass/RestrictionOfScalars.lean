import Gln.ArtinConjecture.AllFields.Complexes.KroneckerClass.RestrictionOfScalars.Pullback
import Gln.ArtinConjecture.AllFields.Complexes.KroneckerClass.RestrictionOfScalars.PlacesAbovePrime
noncomputable section
namespace ArtinAllFields.Kron
open Matrix NumberField
open ArtinSoluble.Z.K (Af Pl idem cob box CMTypeData Witt)
variable {E K J A B : Type} [Field E] [NumberField E] [Field K] [NumberField K] [Algebra E K] [Fintype J] [DecidableEq J] [CommRing A] [CommRing B]
  {p d : ℕ} [Fact p.Prime] (b : Module.Basis (Fin d) E K)

theorem exists_map {P : Set (Pl K)} {χ : Kˣ →* A} (κ : Kron p d P χ) (f : A →+* B) :
    ∃ κ' : Kron p d P (f.toMonoidHom.comp χ), ∀ (J : Type) [Fintype J] [DecidableEq J] s U, κ'.c J s U = f (κ.c J s U) :=
  ⟨RestrictionOfScalars.mapKron κ f, fun _ _ _ _ _ => rfl⟩

theorem denseRange_pt (P : Set (Pl K)) : DenseRange (pt (J := J) P) := RestrictionOfScalars.dense_pt P

variable (J) in
theorem exists_homeo (P : Set (Pl E)) : ∃ h : (J → Af K) ≃ₜ+ (J × Fin d → Af E), (∀ t, h (pt (above K P) t) = pt P (resRat b t)) ∧
    (∀ (T : Set (Pl E)) y, h (idem (above K T) • y) = idem T • h y) ∧ (∀ γ y, h (act (above K P) γ y) = act P (restrictScalarsGL₂ b γ) (h y)) ∧
    ∀ U, IsTest .univ U → resSet b P U = h '' U :=
  ⟨RestrictionOfScalars.hom b P, RestrictionOfScalars.hom_pt b P, fun T y => by rw [← RestrictionOfScalars.up_idem, RestrictionOfScalars.hom_smul], RestrictionOfScalars.hom_act b P, fun _ => RestrictionOfScalars.resSet_eq b P⟩

theorem exists_res {P : Set (Pl E)} {χ : Eˣ →* A} (κ : Kron p 1 P χ) :
    ∃ κ' : Kron p d (above K P) (χ.comp (Units.map (Algebra.norm E (S := K)))), IsRes b κ κ' :=
  ⟨RestrictionOfScalars.resKron b P χ κ, fun _ _ _ _ _ => rfl⟩

variable {X : CMTypeData E p} {χ : Eˣ →* Witt p}

theorem IsQuad.isSide (q : IsQuad X χ) : IsSide p (Module.finrank E K) (above K X.conn) := RestrictionOfScalars.isSide q

theorem IsQuad.eps_one (q : IsQuad X χ) {ζ : K} (h : IsPrimitiveRoot ζ p) (a : Kˣ) : (p : Witt p) ∣ χ (Units.map (Algebra.norm E) a) - 1 :=
  (ArtinSoluble.Z.WittSubring.dvd_iff (p := p) (x := (χ (Units.map (Algebra.norm E) a) - 1 : Witt p))).2 (RestrictionOfScalars.eps_lt q h a)

end ArtinAllFields.Kron
