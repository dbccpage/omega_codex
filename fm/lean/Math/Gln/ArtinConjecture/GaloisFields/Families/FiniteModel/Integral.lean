import Gln.ArtinConjecture.GaloisFields.Statements.FiniteModel.UniformLevel
import Gln.ArtinConjecture.GaloisFields.HomologicalAlgebra.MatrixComplexes.GluingPart02
set_option autoImplicit false
open CategoryTheory Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.FiniteModelGluing
open ArtinGalois.Fam
open DworkFamily.St (Ql)

theorem map_qeq_eq_map_rangeRestrict_map_mk {B : Base} {D : Datum B} {c : Coef B} {n : ℕ} (f : AbstractLevelHeckeAlgebra D c n →+* Ql B.p) (I : ℕ → Ideal (chS f).range)
    (m : ℕ) {a b : ℕ} (M : Matrix (Fin a) (Fin b) (LevelWeightDiamondAlgebra D c n)) :
    (M.map (Ideal.Quotient.mk (aI f I m))).map ((levelQuotientEquiv f I m : LevelWeightDiamondAlgebra D c n ⧸ aI f I m →+* (chS f).range ⧸ I m)) =
      (M.map (chS f).rangeRestrict).map (Ideal.Quotient.mk (I m)) := by
  ext i j
  simp only [Matrix.map_apply, levelQuotientEquiv, RingEquiv.ofBijective_apply]
  rfl

theorem map_phm_map_qeq {B : Base} {D : Datum B} {c : Coef B} {n : ℕ} (f : AbstractLevelHeckeAlgebra D c n →+* Ql B.p) (I : ℕ → Ideal (chS f).range)
    (m : ℕ) {a b : ℕ} (M : Matrix (Fin a) (Fin b) (chS f).range) :
    (M.map (toLevelQuotient f I m)).map ((levelQuotientEquiv f I m : LevelWeightDiamondAlgebra D c n ⧸ aI f I m →+* (chS f).range ⧸ I m)) =
      M.map (Ideal.Quotient.mk (I m)) := by
  ext i j
  simp [toLevelQuotient]
end ArtinGaloisProofs.FiniteModelGluing

open ArtinGalois.Fam
set_option maxHeartbeats 800000 in
theorem ArtinGalois.Fam.finiteModelOfUniformLevel_holds : ArtinGalois.Fam.FiniteModelOfUniformLevel := by
  unfold ArtinGalois.Fam.FiniteModelOfUniformLevel
  intro hC0 hMod
  unfold ArtinGalois.Fam.FinModelO
  intro hOps hGal hF51 hOF B D c W0 C hN hNS hSp n χ f φ hμ hm0 hL hcusp hsph hev hA1 hA2 I hI hfin hcomp hop
  obtain ⟨πU, hπ, c0, hc0⟩ := hC0 hOps hGal hF51 hOF B D c W0 C hN hNS hSp n χ f φ hμ hm0 hL hcusp hsph hev hA1 hA2
    I hI hfin hcomp hop
  obtain ⟨c1, hc1⟩ := hMod hOps hGal hF51 hOF B D c W0 C hN hNS hSp n χ f φ hμ hm0 hL hcusp hsph hev hA1 hA2
    I hI hfin hcomp hop πU hπ
  refine ⟨πU, hπ, max c0 c1, fun cc hcc o => ?_⟩
  obtain ⟨rkZ, dZ, hdd, uZ, nZ, tZ, huZ, hnZ, htZ, hbd, hhtp, hred, e, he⟩ := hc1 cc (le_of_max_le_right hcc) o
  refine ⟨rkZ, dZ, uZ, nZ, tZ, huZ, hnZ, htZ, hdd, hbd, hhtp, fun m => ?_, e, he⟩
  obtain ⟨ψT, ψU, ψP, ψM, hψ, fM, hfM1, hfM2⟩ := hc0 cc (le_of_max_le_left hcc) m
  obtain ⟨G, hG1, hGU, hGN, hGT⟩ := hred m ψT ψU ψP ψM hψ
  have H := ArtinGaloisProofs.FiniteModelGluing.glueP (levelQuotientEquiv f I m) fM G hG1
    (fun (j : InvertibleOperatorIndex D n) (i : ℕ) => (uZ j i).map (toLevelQuotient f I m))
    (fun (k : NilpotentOperatorIndex D n) (i : ℕ) => (nZ k i).map (toLevelQuotient f I m))
    (fun (j : InvertibleOperatorIndex D n) => IsCM.map (huZ j) (toLevelQuotient f I m)) (fun (k : NilpotentOperatorIndex D n) => IsCM.map (hnZ k) (toLevelQuotient f I m))
    (fun (ω : PlaceOutsideLevel D n × Fin D.N) (i : ℕ) => (C.opT n (T D c n ω.1 (ω.2.val + 1)) i).map (Ideal.Quotient.mk (aI f I m)))
    (fun (ω : PlaceOutsideLevel D n × Fin D.N) => IsCM.map (C.opT_isChain n (T D c n ω.1 (ω.2.val + 1))) (Ideal.Quotient.mk (aI f I m)))
    (fun (t : PlaceOutsideLevel D n × Fin D.N) (i : ℕ) => (tZ t i).map (toLevelQuotient f I m))
    (fun (t : PlaceOutsideLevel D n × Fin D.N) => IsCM.map (htZ t) (toLevelQuotient f I m))
    (InvertibleOperatorFamily ψU ψP) (NilpotentOperatorFamily ψP ψM) (fun (ω : PlaceOutsideLevel D n × Fin D.N) => cochainMapOfHom D (ψT ω.1 ω.2)) hfM1 hfM2 hGU hGN hGT
    (fun i => ((C.d n i).map (chS f).rangeRestrict).map (Ideal.Quotient.mk (I m)))
    (fun i => (dZ i).map (Ideal.Quotient.mk (I m)))
    (fun j i => (uZ j i).map (Ideal.Quotient.mk (I m))) (fun k i => (nZ k i).map (Ideal.Quotient.mk (I m)))
    (fun t i => ((C.opT n (T D c n t.1 (t.2.val + 1)) i).map (chS f).rangeRestrict).map (Ideal.Quotient.mk (I m)))
    (fun t i => (tZ t i).map (Ideal.Quotient.mk (I m)))
    (fun j => IsCM.map (huZ j) (Ideal.Quotient.mk (I m))) (fun k => IsCM.map (hnZ k) (Ideal.Quotient.mk (I m)))
    (fun i => ArtinGaloisProofs.FiniteModelGluing.map_qeq_eq_map_rangeRestrict_map_mk f I m (C.d n i)) (fun i => ArtinGaloisProofs.FiniteModelGluing.map_phm_map_qeq f I m (dZ i))
    (fun j i => ArtinGaloisProofs.FiniteModelGluing.map_phm_map_qeq f I m (uZ j i)) (fun k i => ArtinGaloisProofs.FiniteModelGluing.map_phm_map_qeq f I m (nZ k i))
    (fun t i => ArtinGaloisProofs.FiniteModelGluing.map_qeq_eq_map_rangeRestrict_map_mk f I m (C.opT n (T D c n t.1 (t.2.val + 1)) i))
    (fun t i => ArtinGaloisProofs.FiniteModelGluing.map_phm_map_qeq f I m (tZ t i))
  exact H
