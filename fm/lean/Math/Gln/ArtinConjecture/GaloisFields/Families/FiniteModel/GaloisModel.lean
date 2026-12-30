import Gln.ArtinConjecture.GaloisFields.Statements.CohomologyComparison.NaturalModelGalois
import Gln.ArtinConjecture.GaloisFields.Families.FiniteModel.GaloisUniformLevel
import Gln.ArtinConjecture.GaloisFields.Families.FiniteModel.SymmetrisedOperators
import Gln.ArtinConjecture.GaloisFields.HomologicalAlgebra.MatrixComplexes.GluingPart02
import Gln.ArtinConjecture.GaloisFields.Families.FiniteModel.Integral
import Gln.ArtinConjecture.GaloisFields.Families.LimitComparison.Gluing
set_option autoImplicit false
open CategoryTheory Matrix
open scoped Classical
noncomputable section
open ArtinGalois.Fam
open DworkFamily.St (Ql)

set_option maxHeartbeats 800000 in
theorem ArtinGalois.Fam.finiteModelOfLevelMatch_holds : ArtinGalois.Fam.FiniteModelOfLevelMatch := by
  unfold ArtinGalois.Fam.FiniteModelOfLevelMatch
  intro hLM hMod
  unfold ArtinGalois.Fam.FinModelHG
  intro hOps hGal hF51 hOF hAd hPe B D c W0 C hN hNS hSp n χ f hμ hm0 hL hev hA1 hA2 I hI hfin hcomp
  have hop : ∀ m, IsOpenLevelIdeal n (aI f I m) :=
    ArtinGaloisProofs.ChainEndomorphismSymmetrisation.openIS_holds B D c n χ f hμ hm0 hL hev hA1 I hI hfin
  obtain ⟨πU, hπ, c0, hc0⟩ := ArtinGaloisProofs.ChainEndomorphismSymmetrisation.levels hLM hOps hGal hAd hPe W0 C hSp n χ f hμ hm0 hL hev hA1 I hI hop
  obtain ⟨c1, hc1⟩ := hMod hOps hGal hF51 hOF hAd hPe B D c W0 hN hNS n χ f hμ hm0 hL hev hA1 hA2 I hI hfin hcomp hop πU hπ
  refine ⟨πU, hπ, max c0 c1, fun cc hcc o => ?_⟩
  obtain ⟨rkZ, dZ, hdd, uZ, nZ, tZ, huZ, hnZ, htZ, hfi, hfk, hbd, hhtp, ⟨s, ex, hex, hperm⟩, hred, e, he⟩ :=
    hc1 cc (le_of_max_le_right hcc) o
  haveI := Fintype.ofFinite (InvertibleOperatorIndex D n)
  haveI := Fintype.ofFinite (NilpotentOperatorIndex D n)
  obtain ⟨U, N, hU, hN', hcomm, hFit, hPart⟩ := ArtinGaloisProofs.ChainEndomorphismSymmetrisation.sym_ops dZ uZ nZ huZ hnZ
    (fun x y => hhtp x (Sum.inl y)) s ex hex tZ htZ (by
      rintro (t | γ)
      · refine ⟨1, 1, fun j => ?_, fun k => ?_⟩
        · have h := (ArtinGaloisProofs.ChainEndomorphismSymmetrisation.cls_mul_iff dZ (huZ j) (htZ (Sum.inl t)) (htZ (Sum.inl t)) (huZ j)).2
            (hhtp (Sum.inl j) (Sum.inr t))
          simp only [Equiv.Perm.one_apply]
          exact ((show Commute (ArtinGaloisProofs.ChainEndomorphismSymmetrisation.cls dZ (htZ (Sum.inl t))) (ArtinGaloisProofs.ChainEndomorphismSymmetrisation.sc dZ (s j)) from
            (ArtinGaloisProofs.ChainEndomorphismSymmetrisation.sc_comm dZ _ _).symm).mul_right ((show Commute _ _ from h.symm).pow_right (ex j))).eq
        · simp only [Equiv.Perm.one_apply]
          exact ((ArtinGaloisProofs.ChainEndomorphismSymmetrisation.cls_mul_iff dZ (hnZ k) (htZ (Sum.inl t)) (htZ (Sum.inl t)) (hnZ k)).2
            (hhtp (Sum.inr k) (Sum.inr t))).symm
      · obtain ⟨σ, τ, h1, h2⟩ := hperm γ
        refine ⟨σ, τ, fun j => ?_, fun k => (ArtinGaloisProofs.ChainEndomorphismSymmetrisation.cls_mul_iff dZ _ _ _ _).2 (h2 k)⟩
        obtain ⟨ha, ea⟩ := ArtinGaloisProofs.ChainEndomorphismSymmetrisation.homotopyClass_smul_pow dZ (huZ j) (s j : (chS f).range) (ex j)
        obtain ⟨hb, eb⟩ := ArtinGaloisProofs.ChainEndomorphismSymmetrisation.homotopyClass_smul_pow dZ (huZ (σ j)) (s (σ j) : (chS f).range) (ex (σ j))
        rw [← ea, ← eb]
        exact (ArtinGaloisProofs.ChainEndomorphismSymmetrisation.cls_mul_iff dZ _ _ _ _).2 (h1 j))
  refine ⟨rkZ, dZ, Unit, Fin (Fintype.card (NilpotentOperatorIndex D n)), U, N, tZ, hU, hN', htZ, inferInstance, inferInstance, hdd, hbd,
    hcomm, fun m => ?_, e, fun i => ?_⟩
  · obtain ⟨ψT, ψH, ψU, ψP, ψM, ψG, hψ, fM, hfM1, hfM2⟩ := hc0 cc (le_of_max_le_left hcc) m
    obtain ⟨G, hG1, hGU, hGN, hGT⟩ := hred m ψT ψH ψU ψP ψM ψG hψ
    obtain ⟨F, hF, hF1, hF2⟩ := ArtinGaloisProofs.FiniteModelGluing.glueP (levelQuotientEquiv f I m) fM G hG1
      (fun (j : InvertibleOperatorIndex D n) (i : ℕ) => (uZ j i).map (toLevelQuotient f I m))
      (fun (k : NilpotentOperatorIndex D n) (i : ℕ) => (nZ k i).map (toLevelQuotient f I m))
      (fun (j : InvertibleOperatorIndex D n) => IsCM.map (huZ j) (toLevelQuotient f I m)) (fun (k : NilpotentOperatorIndex D n) => IsCM.map (hnZ k) (toLevelQuotient f I m))
      (fun (t : Tix D c W0 n) (i : ℕ) => (opY C n t i).map (Ideal.Quotient.mk (aI f I m)))
      (fun (t : Tix D c W0 n) => IsCM.map (FiniteModelHeckeGalois.operator_isChainMap C n t) (Ideal.Quotient.mk (aI f I m)))
      (fun (t : Tix D c W0 n) (i : ℕ) => (tZ t i).map (toLevelQuotient f I m))
      (fun (t : Tix D c W0 n) => IsCM.map (htZ t) (toLevelQuotient f I m))
      (InvertibleOperatorFamily ψU ψP) (NilpotentOperatorFamily ψP ψM) (FiniteModelHeckeGalois.opX ψT ψH ψG) hfM1 hfM2 hGU hGN hGT
      (fun i => ((C.d n i).map (chS f).rangeRestrict).map (Ideal.Quotient.mk (I m)))
      (fun i => (dZ i).map (Ideal.Quotient.mk (I m)))
      (fun j i => (uZ j i).map (Ideal.Quotient.mk (I m))) (fun k i => (nZ k i).map (Ideal.Quotient.mk (I m)))
      (fun t i => ((opY C n t i).map (chS f).rangeRestrict).map (Ideal.Quotient.mk (I m)))
      (fun t i => (tZ t i).map (Ideal.Quotient.mk (I m)))
      (fun j => IsCM.map (huZ j) (Ideal.Quotient.mk (I m))) (fun k => IsCM.map (hnZ k) (Ideal.Quotient.mk (I m)))
      (fun i => ArtinGaloisProofs.FiniteModelGluing.map_qeq_eq_map_rangeRestrict_map_mk f I m (C.d n i)) (fun i => ArtinGaloisProofs.FiniteModelGluing.map_phm_map_qeq f I m (dZ i))
      (fun j i => ArtinGaloisProofs.FiniteModelGluing.map_phm_map_qeq f I m (uZ j i)) (fun k i => ArtinGaloisProofs.FiniteModelGluing.map_phm_map_qeq f I m (nZ k i))
      (fun t i => ArtinGaloisProofs.FiniteModelGluing.map_qeq_eq_map_rangeRestrict_map_mk f I m (opY C n t i))
      (fun t i => ArtinGaloisProofs.FiniteModelGluing.map_phm_map_qeq f I m (tZ t i))
    refine ⟨F, hF, fun i => ⟨(hF1 i).1, ?_⟩, hF2⟩
    haveI : Finite ((chS f).range ⧸ I m) := hfin m
    exact (hF1 i).2.trans (hFit _ (Ideal.Quotient.mk (I m)) i)
  · obtain ⟨h1, h2, h3, h4, h5⟩ := he i
    refine ⟨?_, h3, h4, h5⟩
    rw [← hPart B (chS f).range.subtype hA1 (fun j => ?_) i]
    · exact ArtinGaloisProofs.RationalComparisonGluing.p3_of_conj o i (e i) _ _ h1 h2
    · have h : ‖((s j : (chS f).range) : Ql B.p)‖ * ‖(((s j)⁻¹ : (chS f).rangeˣ) : (chS f).range).1‖ = 1 := by
        rw [← norm_mul, ← Subring.coe_mul, Units.mul_inv, Subring.coe_one, norm_one]
      exact le_antisymm (hA1 _) (h ▸ mul_le_of_le_one_right (norm_nonneg _) (hA1 _))

end
