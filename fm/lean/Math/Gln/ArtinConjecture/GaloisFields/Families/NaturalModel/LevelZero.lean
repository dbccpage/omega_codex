import Gln.ArtinConjecture.GaloisFields.Statements.FamilyHypotheses.NaturalFiniteModelCases
set_option autoImplicit false
open CategoryTheory Matrix
open scoped Classical
noncomputable section
open ArtinGalois.Fam
open DworkFamily.St (Ql)

namespace ArtinGaloisProofs.NaturalModelLevelZero

variable {B : Base} {D : Datum B} {c : Coef B}

theorem map_quotComapOpenIdealEquiv_eq_map_rangeRestrict (f0 : LevelWeightDiamondAlgebra D c 0 →+* Ql B.p) (I : ℕ → Ideal f0.range) (m : ℕ) {a b : ℕ} (M : Matrix (Fin a) (Fin b) (LevelWeightDiamondAlgebra D c 0)) :
    (M.map (Ideal.Quotient.mk (comapOpenIdeal f0 I m))).map ((quotComapOpenIdealEquiv f0 I m : LevelWeightDiamondAlgebra D c 0 ⧸ comapOpenIdeal f0 I m →+* f0.range ⧸ I m)) =
      (M.map f0.rangeRestrict).map (Ideal.Quotient.mk (I m)) := by
  ext i j
  simp only [Matrix.map_apply, quotComapOpenIdealEquiv]
  rfl

theorem map_quotComapOpenIdealEquiv_eq_map_mk (f0 : LevelWeightDiamondAlgebra D c 0 →+* Ql B.p) (I : ℕ → Ideal f0.range) (m : ℕ) {a b : ℕ} (M : Matrix (Fin a) (Fin b) f0.range) :
    (M.map (rangeToQuotComapOpenIdeal f0 I m)).map ((quotComapOpenIdealEquiv f0 I m : LevelWeightDiamondAlgebra D c 0 ⧸ comapOpenIdeal f0 I m →+* f0.range ⧸ I m)) =
      M.map (Ideal.Quotient.mk (I m)) := by
  ext i j
  simp [rangeToQuotComapOpenIdeal]

end ArtinGaloisProofs.NaturalModelLevelZero
open ArtinGaloisProofs.NaturalModelLevelZero (map_quotComapOpenIdealEquiv_eq_map_rangeRestrict map_quotComapOpenIdealEquiv_eq_map_mk)

set_option maxHeartbeats 800000 in
theorem ArtinGalois.Fam.naturalModelFinOrderOfMatching_holds : ArtinGalois.Fam.NaturalModelFinOrderOfMatching := by
  unfold ArtinGalois.Fam.NaturalModelFinOrderOfMatching
  intro hC0 hMod
  unfold ArtinGalois.Fam.NaturalFiniteModelFinOrder
  intro hOps hGal hF51 hOF B D c W0 C hOK hSp χ f0 hδ hμ hev hA1 hA2 I hI hfin hcomp
  obtain ⟨πU, hπ, c0, hc0⟩ := hC0 hOps hGal hF51 hOF B D c W0 C hOK hSp χ f0 hδ hμ hev hA1 hA2 I hI hfin hcomp
  obtain ⟨c1, hc1⟩ := hMod hOps hGal hF51 hOF B D c W0 C hOK hSp χ f0 hδ hμ hev hA1 hA2 I hI hfin hcomp πU hπ
  refine ⟨πU, hπ, ArtinGaloisProofs.RationalComparisonGluing.finite_iota D 0, ArtinGaloisProofs.RationalComparisonGluing.finite_kap D 0, max c0 c1, fun cc hcc o => ?_⟩
  obtain ⟨rkZ, dZ, hdd, uZ, nZ, tZ, huZ, hnZ, htZ, hbd, hhtp, hred, e, he⟩ := hc1 cc (le_of_max_le_right hcc) o
  refine ⟨rkZ, dZ, uZ, nZ, tZ, huZ, hnZ, htZ, hdd, hbd, hhtp, fun m => ?_, e, he⟩
  obtain ⟨ψT, ψU, ψP, ψM, hψ, fM, hfM1, hfM2⟩ := hc0 cc (le_of_max_le_left hcc) m
  obtain ⟨G, hG1, hGU, hGN, hGT⟩ := hred m ψT ψU ψP ψM hψ
  exact ArtinGaloisProofs.FiniteModelGluing.glueP (quotComapOpenIdealEquiv f0 I m) fM G hG1
    (fun (j : InvertibleOperatorIndex D 0) (i : ℕ) => (uZ j i).map (rangeToQuotComapOpenIdeal f0 I m))
    (fun (k : NilpotentOperatorIndex D 0) (i : ℕ) => (nZ k i).map (rangeToQuotComapOpenIdeal f0 I m))
    (fun (j : InvertibleOperatorIndex D 0) => IsCM.map (huZ j) (rangeToQuotComapOpenIdeal f0 I m)) (fun (k : NilpotentOperatorIndex D 0) => IsCM.map (hnZ k) (rangeToQuotComapOpenIdeal f0 I m))
    (fun (ω : PlaceOutsideLevel D 0 × Fin D.N) (i : ℕ) => (C.opT 0 (T D c 0 ω.1 (ω.2.val + 1)) i).map (Ideal.Quotient.mk (comapOpenIdeal f0 I m)))
    (fun (ω : PlaceOutsideLevel D 0 × Fin D.N) => IsCM.map (C.opT_isChain 0 (T D c 0 ω.1 (ω.2.val + 1))) (Ideal.Quotient.mk (comapOpenIdeal f0 I m)))
    (fun (t : PlaceOutsideLevel D 0 × Fin D.N) (i : ℕ) => (tZ t i).map (rangeToQuotComapOpenIdeal f0 I m))
    (fun (t : PlaceOutsideLevel D 0 × Fin D.N) => IsCM.map (htZ t) (rangeToQuotComapOpenIdeal f0 I m))
    (InvertibleOperatorFamily ψU ψP) (NilpotentOperatorFamily ψP ψM) (fun (ω : PlaceOutsideLevel D 0 × Fin D.N) => cochainMapOfHom D (ψT ω.1 ω.2)) hfM1 hfM2 hGU hGN hGT
    (fun i => ((C.d 0 i).map f0.rangeRestrict).map (Ideal.Quotient.mk (I m)))
    (fun i => (dZ i).map (Ideal.Quotient.mk (I m)))
    (fun j i => (uZ j i).map (Ideal.Quotient.mk (I m))) (fun k i => (nZ k i).map (Ideal.Quotient.mk (I m)))
    (fun t i => ((C.opT 0 (T D c 0 t.1 (t.2.val + 1)) i).map f0.rangeRestrict).map (Ideal.Quotient.mk (I m)))
    (fun t i => (tZ t i).map (Ideal.Quotient.mk (I m)))
    (fun j => IsCM.map (huZ j) (Ideal.Quotient.mk (I m))) (fun k => IsCM.map (hnZ k) (Ideal.Quotient.mk (I m)))
    (fun i => map_quotComapOpenIdealEquiv_eq_map_rangeRestrict f0 I m (C.d 0 i)) (fun i => map_quotComapOpenIdealEquiv_eq_map_mk f0 I m (dZ i))
    (fun j i => map_quotComapOpenIdealEquiv_eq_map_mk f0 I m (uZ j i)) (fun k i => map_quotComapOpenIdealEquiv_eq_map_mk f0 I m (nZ k i))
    (fun t i => map_quotComapOpenIdealEquiv_eq_map_rangeRestrict f0 I m (C.opT 0 (T D c 0 t.1 (t.2.val + 1)) i))
    (fun t i => map_quotComapOpenIdealEquiv_eq_map_mk f0 I m (tZ t i))
