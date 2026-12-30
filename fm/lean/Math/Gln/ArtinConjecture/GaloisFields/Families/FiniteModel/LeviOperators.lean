import Gln.ArtinConjecture.GaloisFields.Families.FiniteModel.LeviOperatorMatching
import Gln.ArtinConjecture.GaloisFields.Families.FiniteModel.Integral
import Gln.ArtinConjecture.GaloisFields.Families.LimitComparison.Gluing
import Gln.ArtinConjecture.GaloisFields.Families.CohomologyComparison.AdelicExtension
import Gln.ArtinConjecture.GaloisFields.Families.FactorPermutation.Main
set_option autoImplicit false
open CategoryTheory Matrix
open scoped Classical
noncomputable section
open ArtinGalois.Fam ArtinGaloisProofs.FiniteModelLeviOperatorIndices
open DworkFamily.St (Ql)

set_option maxHeartbeats 800000 in
theorem ArtinGalois.Fam.leviFiniteModelOfMatching_holds : ArtinGalois.Fam.LeviFiniteModelOfMatching := by
  unfold ArtinGalois.Fam.LeviFiniteModelOfMatching
  intro hLM hMod
  unfold ArtinGalois.Fam.FinModelL
  intro hOps hGal hF51 hOF B D c W0 C hN hNS hSp n χ f hμ hm0 hL hev hA1 hA2 I hI hfin hcomp
  have hop : ∀ m, IsOpenLevelIdeal n (aI f I m) :=
    ArtinGaloisProofs.ChainEndomorphismSymmetrisation.openIS_holds B D c n χ f hμ hm0 hL hev hA1 I hI hfin
  obtain ⟨πU, hπ, c0, hc0⟩ := levelsL hLM hOps hGal ArtinGalois.Fam.adUniqEx_holds ArtinGalois.Fam.permUniqEx_holds W0 C hSp n χ f
    hμ hm0 hL hev hA1 I hI hop
  obtain ⟨c1, hc1⟩ := hMod hOps hGal hF51 hOF B D c W0 hN hNS n χ f hμ hm0 hL hev hA1 hA2 I hI hfin hcomp hop πU hπ
  refine ⟨πU, hπ, max c0 c1, fun cc hcc o => ?_⟩
  obtain ⟨rkZ, dZ, hdd, uZ, nZ, tZ, huZ, hnZ, htZ, hbd, hhtp, hred, e, he⟩ := hc1 cc (le_of_max_le_right hcc) o
  have := ArtinGaloisProofs.RationalComparisonGluing.finite_iota D n
  have := ArtinGaloisProofs.RationalComparisonGluing.finite_kap D n
  refine ⟨rkZ, dZ, InvertibleOperatorIndex D n, NilpotentOperatorIndex D n, uZ, nZ, tZ, huZ, hnZ, htZ, inferInstance, inferInstance, hdd, hbd,
    hhtp, fun m => ?_, e, fun i => ?_⟩
  · obtain ⟨ψT, ψU, ψP, ψM, hψ, fM, hfM1, hfM2⟩ := hc0 cc (le_of_max_le_left hcc) m
    obtain ⟨G, hG1, hGU, hGN, hGT⟩ := hred m ψT ψU ψP ψM hψ
    exact ArtinGaloisProofs.FiniteModelGluing.glueP (levelQuotientEquiv f I m) fM G hG1
      (fun (j : InvertibleOperatorIndex D n) (i : ℕ) => (uZ j i).map (toLevelQuotient f I m))
      (fun (k : NilpotentOperatorIndex D n) (i : ℕ) => (nZ k i).map (toLevelQuotient f I m))
      (fun (j : InvertibleOperatorIndex D n) => IsCM.map (huZ j) (toLevelQuotient f I m)) (fun (k : NilpotentOperatorIndex D n) => IsCM.map (hnZ k) (toLevelQuotient f I m))
      (fun (t : FiniteModelOperatorIndex D n) (i : ℕ) => (indexedOperator C n t i).map (Ideal.Quotient.mk (aI f I m)))
      (fun (t : FiniteModelOperatorIndex D n) => IsCM.map (opYLc C n t) (Ideal.Quotient.mk (aI f I m)))
      (fun (t : FiniteModelOperatorIndex D n) (i : ℕ) => (tZ t i).map (toLevelQuotient f I m))
      (fun (t : FiniteModelOperatorIndex D n) => IsCM.map (htZ t) (toLevelQuotient f I m))
      (InvertibleOperatorFamily ψU ψP) (NilpotentOperatorFamily ψP ψM) (indexedChainOperator ψT ψP ψM) hfM1 hfM2 hGU hGN hGT
      (fun i => ((C.d n i).map (chS f).rangeRestrict).map (Ideal.Quotient.mk (I m)))
      (fun i => (dZ i).map (Ideal.Quotient.mk (I m)))
      (fun j i => (uZ j i).map (Ideal.Quotient.mk (I m))) (fun k i => (nZ k i).map (Ideal.Quotient.mk (I m)))
      (fun t i => ((indexedOperator C n t i).map (chS f).rangeRestrict).map (Ideal.Quotient.mk (I m)))
      (fun t i => (tZ t i).map (Ideal.Quotient.mk (I m)))
      (fun j => IsCM.map (huZ j) (Ideal.Quotient.mk (I m))) (fun k => IsCM.map (hnZ k) (Ideal.Quotient.mk (I m)))
      (fun i => ArtinGaloisProofs.FiniteModelGluing.map_qeq_eq_map_rangeRestrict_map_mk f I m (C.d n i)) (fun i => ArtinGaloisProofs.FiniteModelGluing.map_phm_map_qeq f I m (dZ i))
      (fun j i => ArtinGaloisProofs.FiniteModelGluing.map_phm_map_qeq f I m (uZ j i)) (fun k i => ArtinGaloisProofs.FiniteModelGluing.map_phm_map_qeq f I m (nZ k i))
      (fun t i => ArtinGaloisProofs.FiniteModelGluing.map_qeq_eq_map_rangeRestrict_map_mk f I m (indexedOperator C n t i))
      (fun t i => ArtinGaloisProofs.FiniteModelGluing.map_phm_map_qeq f I m (tZ t i))
  · obtain ⟨h1, h2, h3, h4, h5⟩ := he i
    exact ⟨ArtinGaloisProofs.RationalComparisonGluing.p3_of_conj o i (e i) _ _ h1 h2, h3, h4, h5⟩

end
