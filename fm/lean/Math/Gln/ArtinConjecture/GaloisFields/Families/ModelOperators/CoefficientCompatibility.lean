import Gln.ArtinConjecture.GaloisFields.Families.ModelOperators.Homotopies
set_option autoImplicit false
open CategoryTheory Matrix NumberField ArtinGalois.Fam
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.ModelChainMapMatrices
open DworkFamily.St (Ql)
section rel
variable {B : Base} {D : Datum B} {c : Coef B} {n : ℕ} {W0 : BasicWeightData D} {f : AbstractLevelHeckeAlgebra D c n →+* Ql B.p} {cc : ℕ}
  {R : Type} [CommRing R] [Algebra c.O R] {φR : (chS f).range →+* R}
  {hφ : ∀ o : c.O, φR ((chS f).rangeRestrict (algebraMap c.O (LevelWeightDiamondAlgebra D c n) o)) = algebraMap c.O R o} {ε : FiniteAdelicGL₁₁ D → Rˣ}

set_option maxHeartbeats 1600000 in
theorem rel_psi
    (opA : (letI := imageRingAlgebra f; FiniteModelOperatorIndex₂ D n → (TwistedWeightCochains (R := (chS f).range) c W0 n cc (epsA f) ⟶
      TwistedWeightCochains (R := (chS f).range) c W0 n cc (epsA f))))
    (hunit : ∀ w : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w}, IsUnit ((Ideal.absNorm w.1.asIdeal : ℕ) : (chS f).range))
    (ψT : PlaceOutsideLevel D n → Fin D.N → (TwistedWeightCochains c W0 n cc ε ⟶ TwistedWeightCochains c W0 n cc ε))
    (ψU : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w} → (TwistedWeightCochains c W0 n cc ε ⟶ TwistedWeightCochains c W0 n cc ε))
    (ψP ψM : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w} → ℕ → (TwistedWeightCochains c W0 n cc ε ⟶ TwistedWeightCochains c W0 n cc ε))
    (bcR : ∀ (x : FiniteModelOperatorIndex₂ D n) y' y, IsCoefficientChange W0 f cc φR hφ ε y' y →
      IsCoefficientChange W0 f cc φR hφ ε (ArtinGalois.Fam.Rep.fn D (opOf ψT ψU ψP ψM x) y') (ArtinGalois.Fam.Rep.fn D (opA x) y))
    (x : (InvertibleOperatorIndex D n ⊕ NilpotentOperatorIndex D n) ⊕ (PlaceOutsideLevel D n × Fin D.N)) (q : ℕ) (y' y) (hy : IsCochainCoefficientChange W0 f cc φR hφ ε q y' y) :
    IsCochainCoefficientChange W0 f cc φR hφ ε q (((PsiOf ψT ψU ψP ψM x).f q).hom y')
      (((letI := imageRingAlgebra f; PsiOf (fun w j => opA (Sum.inl (w, j))) (fun w => opA (Sum.inr (Sum.inl w)))
        (pOf D opA) (mOfOp D opA) x).f q).hom y) := by
  letI := imageRingAlgebra f
  have hb1 : B.b + 1 < B.b + 2 := Nat.lt_succ_self _
  have hP : ∀ w (i : ℕ) (hi : i < B.b + 2) y' y, IsCoefficientChange W0 f cc φR hφ ε y' y →
      IsCoefficientChange W0 f cc φR hφ ε (ArtinGalois.Fam.Rep.fn D (ψP w i) y') (ArtinGalois.Fam.Rep.fn D (pOf D opA w i) y) := by
    intro w i hi y' y h
    rw [pOf, dif_pos hi]
    exact bcR (Sum.inr (Sum.inr (Sum.inl (w, ⟨i, hi⟩)))) y' y h
  rcases x with ((w | w) | (⟨w, i⟩ | ⟨w, i⟩)) | t
  · exact rel_cochainMap (ψU w) (opA (Sum.inr (Sum.inl w))) (fun y' y h => bcR (Sum.inr (Sum.inl w)) y' y h) q y' y hy
  · exact rel_cochainMap (ψP w (B.b + 1)) (pOf D opA w (B.b + 1)) (hP w _ hb1) q y' y hy
  · refine rel_lin (cochainMapOfHom D (ψP w i.val)) (𝟙 _) (cochainMapOfHom D (pOf D opA w i.val)) (𝟙 _)
      ((-1 : (chS f).range) ^ i.val * ringZPow ((Ideal.absNorm w.1.asIdeal : ℕ) : (chS f).range)
        (((i.val * (i.val - 1) / 2 : ℕ) : ℤ) - ((i.val * B.b : ℕ) : ℤ)))
      ((-1 : (chS f).range) ^ i.val * (Nat.choose (B.b + 1) i.val : (chS f).range)) _ _ ?_ ?_
      (rel_cochainMap _ _ (hP w i.val i.isLt)) (fun q y' y h => h) q y' y hy
    · rw [map_mul, map_pow, map_neg, map_one, map_qz_of_isUnit₃ φR _ (hunit w), map_natCast]
    · simp
  · refine rel_lin (cochainMapOfHom D (ψM w i.val)) (cochainMapOfHom D (ψP w (B.b + 1))) (cochainMapOfHom D (mOfOp D opA w i.val))
      (cochainMapOfHom D (pOf D opA w (B.b + 1)))
      ((-1 : (chS f).range) ^ i.val * ringZPow ((Ideal.absNorm w.1.asIdeal : ℕ) : (chS f).range)
        ((i.val * (i.val + 1) / 2 : ℕ) : ℤ))
      (Nat.choose B.b i.val : (chS f).range) _ _ ?_ ?_
      (rel_cochainMap _ _ (fun y' y h => by
        rw [mOfOp, dif_pos i.isLt]
        exact bcR (Sum.inr (Sum.inr (Sum.inr (w, i)))) y' y h))
      (rel_cochainMap _ _ (hP w _ hb1)) q y' y hy
    · rw [map_mul, map_pow, map_neg, map_one, map_qz_of_isUnit₃ φR _ (hunit w), map_natCast]
    · simp
  · exact rel_cochainMap (ψT t.1 t.2) (opA (Sum.inl t)) (fun y' y h => bcR (Sum.inl t) y' y h) q y' y hy
end rel
end ArtinGaloisProofs.ModelChainMapMatrices
