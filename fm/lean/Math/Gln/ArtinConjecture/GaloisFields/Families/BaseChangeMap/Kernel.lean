import Gln.ArtinConjecture.GaloisFields.Families.BaseChangeMap.UniqueMinimalPrime
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.CyclicExtension.DiagonalPrime
import Gln.ArtinConjecture.GaloisFields.Families.AuxiliaryFamilies.LocalEvaluation
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Polynomial Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.CyclicDescentHeckeAlgebra
open ArtinGalois.Fam ArtinGalois.Fam.FixedComponentDescentParts ArtinGalois.Fam.CyclicDescentUnramified
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal DecompositionGroupAt Ine IsFrob Rep cyc)
open LocalCorrespondence (lf)

set_option maxHeartbeats 800000 in
theorem baseChange_kernel_holds : ArtinGalois.Fam.CyclicDescentHeckeAlgebra.BaseChangeMapKernel := by
  unfold ArtinGalois.Fam.CyclicDescentHeckeAlgebra.BaseChangeMapKernel
  intro _ hH B D D' c A A' f Y 𝔊 φ0 𝓕0 a 𝔊' φ0' 𝓕' t0 hs hs' hΩ hbc hY hk g Q hg hQ hQa hgQ S h hq hS hμ χ' x' φ' hanc happ
    hQx hx' hint φ hφ hbc' hunr nn hnn hok hχ hnnS 𝔊1 hcan 𝓕 t ht hb hker
  obtain ⟨hUp, hIns, hO, hSS, hDen, hAF, hTow, hFd, h7b, hlev, h91, h92, h101, h120, h121a, hdesc, heul⟩ := hH
  obtain ⟨-, -, hspl⟩ := h120 B D D' c A A' f Y 𝔊 φ0 𝓕0 a 𝔊' φ0' 𝓕' t0 hs hs' hΩ hbc
  obtain ⟨⟨hNZ, m, e', e, -, hediag⟩, hcomap⟩ := hspl hY
  have hsurj : Function.Surjective (Y.L.sm c) := by
    intro z
    obtain ⟨y, hy⟩ := ArtinGaloisProofs.r14_t.diag_surj c.O m f (e z)
    refine ⟨e'.symm y, e.injective ?_⟩
    rw [hediag, AlgEquiv.apply_symm_apply, hy]
  obtain ⟨hSd, hSn, hSi, -⟩ := ArtinGaloisProofs.AnchorFamilyExistence.srRing (D := D) (c := c) hO hSS
  let e0 : (WeightDiamondIwasawaAlgebra D' c ⧸ Y.diag c) ≃+* WeightDiamondIwasawaAlgebra D c := RingHom.quotientKerEquivOfSurjective hsurj
  have : IsDomain (WeightDiamondIwasawaAlgebra D' c ⧸ Y.diag c) := MulEquiv.isDomain (WeightDiamondIwasawaAlgebra D c) e0.toMulEquiv
  have : IsNoetherianRing (WeightDiamondIwasawaAlgebra D' c ⧸ Y.diag c) := isNoetherianRing_of_ringEquiv _ e0.symm
  have : IsIntegrallyClosed (WeightDiamondIwasawaAlgebra D' c ⧸ Y.diag c) := IsIntegrallyClosed.of_equiv e0.symm
  obtain ⟨H, C, rfl, h0, -⟩ := hUp.spec B D' c 𝔊' 𝓕'.ok.1 𝓕'.can
  obtain ⟨-, hyp404⟩ := hAF B D' c H C 𝓕'.can h0
  obtain ⟨hP21, hFk, -, -, -, hfin, -⟩ := hyp404 φ0' 𝓕'
  obtain ⟨-, -, -, -, x0, -, ⟨J, -, -, hgoodJ, hetJ⟩, -⟩ := hP21
  have hxg : C.Good ((x'.comp (algebraMap 𝓕'.A 𝓕'.TT)).comp 𝓕'.π) := happ.1.1
  obtain ⟨a0, ha0J, ha0⟩ := (hgoodJ (Ql B.p) (x'.comp (algebraMap 𝓕'.A 𝓕'.TT))).mp hxg
  have hbij := hFk.2 J hgoodJ a0 ha0J
  have := hetJ a0 ha0J
  set a1 : 𝓕'.TT := algebraMap 𝓕'.A 𝓕'.TT a0 with hyp361
  let φL : Localization.Away a0 →+* Localization.Away a1 := Localization.awayMap (algebraMap 𝓕'.A 𝓕'.TT) a0
  have hφL : Function.Bijective φL := hbij
  let eL : Localization.Away a0 ≃ₐ[WeightDiamondIwasawaAlgebra D' c] Localization.Away a1 :=
    { RingEquiv.ofBijective φL hφL with
      commutes' := fun s => by
        show φL (algebraMap (WeightDiamondIwasawaAlgebra D' c) (Localization.Away a0) s) = _
        rw [IsScalarTower.algebraMap_apply (WeightDiamondIwasawaAlgebra D' c) 𝓕'.A (Localization.Away a0),
          IsScalarTower.algebraMap_apply (WeightDiamondIwasawaAlgebra D' c) 𝓕'.TT (Localization.Away a1)]
        exact IsLocalization.map_eq _ _ }
  haveI : Algebra.Etale (WeightDiamondIwasawaAlgebra D' c) (Localization.Away a1) := Algebra.Etale.of_equiv eL
  have ha1 : a1 ∉ RingHom.ker x' := by simpa [RingHom.mem_ker, hyp361] using ha0
  have hTinj : Function.Injective (algebraMap (WeightDiamondIwasawaAlgebra (D.lev S h hq nn hnn) c) 𝓕.TT) := fun _ _ h => 𝓕.inj
    ((FaithfulSMul.algebraMap_injective 𝓕.A (integralClosure 𝓕.A (FractionRing 𝓕.A))) h)
  have hkc : (RingHom.ker t).comap (algebraMap (WeightDiamondIwasawaAlgebra D' c) 𝓕'.TT) = Y.diag c := by
    ext s
    rw [Ideal.mem_comap, RingHom.mem_ker, ht.1 s, Cyc.diag, RingHom.mem_ker]
    exact map_eq_zero_iff _ hTinj
  have hdl : (Y.diag c).map (algebraMap (WeightDiamondIwasawaAlgebra D' c) 𝓕'.TT) ≤ RingHom.ker t := by
    rw [Ideal.map_le_iff_le_comap, hkc]
  haveI : (RingHom.ker t).IsPrime := RingHom.ker_isPrime t
  obtain ⟨Q2, hQ2m, hyp259⟩ := Ideal.exists_minimalPrimes_le hdl
  haveI : (RingHom.ker x').IsPrime := RingHom.ker_isPrime x'
  have hQQ2 : Q = Q2 := uniq_min (Y.diag c) a1 (RingHom.ker x') ha1 Q Q2 hQ hQ2m hQx (hyp259.trans hker)
  have hQt : Q ≤ RingHom.ker t := hQQ2 ▸ hyp259
  by_contra hne
  have hlt : Q < RingHom.ker t := lt_of_le_of_ne hQt (Ne.symm hne)
  haveI : Algebra.IsIntegral (WeightDiamondIwasawaAlgebra D' c) 𝓕'.TT := Algebra.IsIntegral.of_finite _ _
  haveI : Q.IsPrime := hQ.1.1
  have hcl := CompatibilityTheory.Ideal.IsIntegral.comap_lt_comap (R := WeightDiamondIwasawaAlgebra D' c) hlt
  rw [hcomap Q hQ, hkc] at hcl
  exact lt_irrefl _ hcl

end ArtinGaloisProofs.CyclicDescentHeckeAlgebra
