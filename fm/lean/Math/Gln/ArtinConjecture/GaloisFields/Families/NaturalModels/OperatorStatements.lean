import Gln.ArtinConjecture.GaloisFields.Families.NaturalModels.CoefficientAlgebra
set_option autoImplicit false
open CategoryTheory Matrix NumberField
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.WeightModuleCoefficientChange
open ArtinGalois.Fam
open DworkFamily.St (Ql)

set_option maxHeartbeats 800000 in
def TwistedWeightOperatorsExist : Prop := OpsIn2 → GalStabIn → IwasawaCompleteForOpenIdeals → OpenFin →
  ∀ (B : Base) (D : Datum B) (c : Coef B) (W0 : BasicWeightData D) (C : Cx D c (RamifiedHeckeFunction D c W0)), D.SatisfiesStandingConditions → C.Spec2 W0 →
  ∀ (χ : Arith D) (f0 : LevelWeightDiamondAlgebra D c 0 →+* Ql B.p), χ.δ = 1 →
    (D.r = 0 ∧ ∀ (σ : D.K →+* Ql B.p) x, σ x ∈ c.Ep) → EvS χ 0 f0 →
    (∀ a : f0.range, ‖(a : Ql B.p)‖ ≤ 1) → (∀ a : f0.range, ‖(a : Ql B.p)‖ = 1 → IsUnit a) →
    ∀ I : ℕ → Ideal f0.range, (∀ (m : ℕ) (a : f0.range), a ∈ I m ↔ ‖(a : Ql B.p)‖ ≤ ‖((B.p : ℕ) : Ql B.p)‖ ^ m) →
    (∀ m, Finite (f0.range ⧸ I m)) →
    (∀ s : ℕ → f0.range, (∀ m, s (m + 1) - s m ∈ I m) → ∃ a, ∀ m, a - s m ∈ I m) →
    ∀ (W : LowestWeightDataChoice D (lamOf χ)) (ε : FiniteAdelicGL₁₁ D → (Ql B.p)ˣ) (εA : FiniteAdelicGL₁₁ D → f0.rangeˣ) (cc : ℕ) (U : Subgroup (FiniteAdelicGL₁₁ D))
      (Uw : ∀ w : RamanujanSelberg.Pl D.K, Subgroup (GL (Fin D.N) (w.adicCompletion D.K))), IsNebentypusData f0 χ W ε εA cc U Uw →
      ∀ πU : ∀ w : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w}, w.1.adicCompletion D.K, (∀ w, IsUnif (D := D) (πU w)) →
      ∀ (R : Type) [CommRing R] [Algebra c.O R] (φR : f0.range →+* R),
        (∀ o : c.O, φR (f0.rangeRestrict (algebraMap c.O (LevelWeightDiamondAlgebra D c 0) o)) = algebraMap c.O R o) →
        ∃ ψT ψU, IsHeckeOpsTwistedLattice W εA R φR cc πU ψT ψU

set_option maxHeartbeats 800000 in
def TwistedWeightOperatorsCommute : Prop := OpsIn2 → GalStabIn → IwasawaCompleteForOpenIdeals → OpenFin →
  ∀ (B : Base) (D : Datum B) (c : Coef B) (W0 : BasicWeightData D) (C : Cx D c (RamifiedHeckeFunction D c W0)), D.SatisfiesStandingConditions → C.Spec2 W0 →
  ∀ (χ : Arith D) (f0 : LevelWeightDiamondAlgebra D c 0 →+* Ql B.p), χ.δ = 1 →
    (D.r = 0 ∧ ∀ (σ : D.K →+* Ql B.p) x, σ x ∈ c.Ep) → EvS χ 0 f0 →
    (∀ a : f0.range, ‖(a : Ql B.p)‖ ≤ 1) → (∀ a : f0.range, ‖(a : Ql B.p)‖ = 1 → IsUnit a) →
    ∀ I : ℕ → Ideal f0.range, (∀ (m : ℕ) (a : f0.range), a ∈ I m ↔ ‖(a : Ql B.p)‖ ≤ ‖((B.p : ℕ) : Ql B.p)‖ ^ m) →
    (∀ m, Finite (f0.range ⧸ I m)) →
    (∀ s : ℕ → f0.range, (∀ m, s (m + 1) - s m ∈ I m) → ∃ a, ∀ m, a - s m ∈ I m) →
    ∀ (W : LowestWeightDataChoice D (lamOf χ)) (ε : FiniteAdelicGL₁₁ D → (Ql B.p)ˣ) (εA : FiniteAdelicGL₁₁ D → f0.rangeˣ) (cc : ℕ) (U : Subgroup (FiniteAdelicGL₁₁ D))
      (Uw : ∀ w : RamanujanSelberg.Pl D.K, Subgroup (GL (Fin D.N) (w.adicCompletion D.K))), IsNebentypusData f0 χ W ε εA cc U Uw →
      ∀ πU : ∀ w : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w}, w.1.adicCompletion D.K, (∀ w, IsUnif (D := D) (πU w)) →
      ∀ (R : Type) [CommRing R] [Algebra c.O R] (φR : f0.range →+* R),
        (∀ o : c.O, φR (f0.rangeRestrict (algebraMap c.O (LevelWeightDiamondAlgebra D c 0) o)) = algebraMap c.O R o) →
        ∀ ψT ψU, IsHeckeOpsTwistedLattice W εA R φR cc πU ψT ψU →
          (∀ (t t' : PlaceOutsideLevel D 0 × Fin D.N), ψT t.1 t.2 ≫ ψT t'.1 t'.2 = ψT t'.1 t'.2 ≫ ψT t.1 t.2) ∧
          (∀ (t : PlaceOutsideLevel D 0 × Fin D.N) (w : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w}), ψT t.1 t.2 ≫ ψU w = ψU w ≫ ψT t.1 t.2) ∧
          ∀ (w w' : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w}), ψU w ≫ ψU w' = ψU w' ≫ ψU w

set_option maxHeartbeats 800000 in
def TwistedWeightOperatorsBaseChange : Prop := OpsIn2 → GalStabIn → IwasawaCompleteForOpenIdeals → OpenFin →
  ∀ (B : Base) (D : Datum B) (c : Coef B) (W0 : BasicWeightData D) (C : Cx D c (RamifiedHeckeFunction D c W0)), D.SatisfiesStandingConditions → C.Spec2 W0 →
  ∀ (χ : Arith D) (f0 : LevelWeightDiamondAlgebra D c 0 →+* Ql B.p), χ.δ = 1 →
    (D.r = 0 ∧ ∀ (σ : D.K →+* Ql B.p) x, σ x ∈ c.Ep) → EvS χ 0 f0 →
    (∀ a : f0.range, ‖(a : Ql B.p)‖ ≤ 1) → (∀ a : f0.range, ‖(a : Ql B.p)‖ = 1 → IsUnit a) →
    ∀ I : ℕ → Ideal f0.range, (∀ (m : ℕ) (a : f0.range), a ∈ I m ↔ ‖(a : Ql B.p)‖ ≤ ‖((B.p : ℕ) : Ql B.p)‖ ^ m) →
    (∀ m, Finite (f0.range ⧸ I m)) →
    (∀ s : ℕ → f0.range, (∀ m, s (m + 1) - s m ∈ I m) → ∃ a, ∀ m, a - s m ∈ I m) →
    ∀ (W : LowestWeightDataChoice D (lamOf χ)) (ε : FiniteAdelicGL₁₁ D → (Ql B.p)ˣ) (εA : FiniteAdelicGL₁₁ D → f0.rangeˣ) (cc : ℕ) (U : Subgroup (FiniteAdelicGL₁₁ D))
      (Uw : ∀ w : RamanujanSelberg.Pl D.K, Subgroup (GL (Fin D.N) (w.adicCompletion D.K))), IsNebentypusData f0 χ W ε εA cc U Uw →
      ∀ πU : ∀ w : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w}, w.1.adicCompletion D.K, (∀ w, IsUnif (D := D) (πU w)) →
      letI := rangeCoefficientAlgebra f0
      ∀ ψTA ψUA, IsHeckeOpsTwistedLattice W εA f0.range (RingHom.id f0.range) cc πU ψTA ψUA →
      ∀ (R : Type) [CommRing R] [Algebra c.O R] (φR : f0.range →+* R)
        (hφ : ∀ o : c.O, φR (f0.rangeRestrict (algebraMap c.O (LevelWeightDiamondAlgebra D c 0) o)) = algebraMap c.O R o),
        ∀ ψT ψU, IsHeckeOpsTwistedLattice W εA R φR cc πU ψT ψU →
          (∀ (t : PlaceOutsideLevel D 0 × Fin D.N) y' y, IsFunctionCoefficientChange W f0 εA cc φR hφ y' y →
            IsFunctionCoefficientChange W f0 εA cc φR hφ (ArtinGalois.Fam.Rep.fn D (ψT t.1 t.2) y') (ArtinGalois.Fam.Rep.fn D (ψTA t.1 t.2) y)) ∧
          ∀ (w : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w}) y' y, IsFunctionCoefficientChange W f0 εA cc φR hφ y' y →
            IsFunctionCoefficientChange W f0 εA cc φR hφ (ArtinGalois.Fam.Rep.fn D (ψU w) y') (ArtinGalois.Fam.Rep.fn D (ψUA w) y)

set_option maxHeartbeats 1600000 in
theorem twistedWeightHeckeOperators_of_exist_commute_baseChange (hE : TwistedWeightOperatorsExist) (hC : TwistedWeightOperatorsCommute) (hB : TwistedWeightOperatorsBaseChange) : TwistedWeightHeckeOperators := by
  unfold TwistedWeightHeckeOperators
  intro hO hG hF hOF B D c W0 C hOK hS χ f0 hδ hr hEv hle hun I hI hfin hcomp W ε εA cc U Uw hD πU hπ
  letI := rangeCoefficientAlgebra f0
  obtain ⟨ψTA, ψUA, hA⟩ := hE hO hG hF hOF B D c W0 C hOK hS χ f0 hδ hr hEv hle hun I hI hfin hcomp W ε εA cc U Uw
    hD πU hπ f0.range (RingHom.id f0.range) (fun _ => rfl)
  obtain ⟨cTT, cTU, cUU⟩ := hC hO hG hF hOF B D c W0 C hOK hS χ f0 hδ hr hEv hle hun I hI hfin hcomp W ε εA cc U Uw
    hD πU hπ f0.range (RingHom.id f0.range) (fun _ => rfl) ψTA ψUA hA
  refine ⟨fun x : (PlaceOutsideLevel D 0 × Fin D.N) ⊕ {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w} =>
    Sum.elim (fun t : PlaceOutsideLevel D 0 × Fin D.N => ψTA t.1 t.2) ψUA x, ?_, fun R _ _ φR hφ ψT ψU hok =>
    hB hO hG hF hOF B D c W0 C hOK hS χ f0 hδ hr hEv hle hun I hI hfin hcomp W ε εA cc U Uw hD πU hπ
      ψTA ψUA hA R φR hφ ψT ψU hok⟩
  rintro (t | w) (t' | w')
  · exact cTT t t'
  · exact cTU t w'
  · exact (cTU t' w).symm
  · exact cUU w w'

end ArtinGaloisProofs.WeightModuleCoefficientChange
