import Gln.ArtinConjecture.GaloisFields.Families.CoefficientExtension.Statements
import Gln.ArtinConjecture.GaloisFields.Families.HidaLimit.ClassicalDensity
import Gln.ArtinConjecture.GaloisFields.Families.HidaLimit.LimitFormula
import Gln.ArtinConjecture.GaloisFields.Families.AuxiliaryFamilies.PointReduction
import Gln.ArtinConjecture.GaloisFields.Families.CoefficientExtension.TensorAlgebra
import Gln.ArtinConjecture.GaloisFields.Families.CoefficientExtension.ReducedExtensionPoint
import Gln.ArtinConjecture.GaloisFields.Families.CoefficientExtension.LociProperties
import Gln.ArtinConjecture.GaloisFields.Families.CoefficientExtension.ClassicalPoint
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option linter.style.haveILetI false
open Filter ArtinSoluble
open scoped TensorProduct nonZeroDivisors
open DworkFamily.St (Ql)
noncomputable section

open ArtinGalois.Fam ArtinGaloisProofs.ClassicalPointsDense ArtinGaloisProofs.WeightAlgebraDensity in
theorem ArtinGalois.Fam.UnramifiedIwasawaPoints.pDenseW_holds : ArtinGalois.Fam.UnramifiedIwasawaPoints.PDenseW := by
  unfold ArtinGalois.Fam.UnramifiedIwasawaPoints.PDenseW
  intro _ hH
  obtain ⟨hUp, hO, hS, hD, hF, _hR, hN⟩ := hH
  unfold ArtinGalois.Fam.AllF
  intro B D c 𝔊 φ0 𝓕 b Z hZ h hh
  refine Exists.elim (facts hUp hF 𝓕) fun J hJh => ?_
  have hJ := hJh.1
  have happ := hJh.2
  refine Exists.elim (hO B b.c').1 fun (iD' : IsDomain b.c'.O) hO1 => Exists.elim hO1
    fun (iV' : IsDiscreteValuationRing b.c'.O) hO2 => Exists.elim hO2.2.2.2.2 fun (iDW' : IsDomain b.c'.WW) hO3 =>
    Exists.elim hO3 fun (iVW' : IsDiscreteValuationRing b.c'.WW) hO4 => ?_
  refine Exists.elim (hO B c).1 fun (iD : IsDomain c.O) hO5 => Exists.elim hO5
    fun (iV : IsDiscreteValuationRing c.O) hO6 => Exists.elim hO6.2.2.2.2 fun (iDW : IsDomain c.WW) hO7 =>
    Exists.elim hO7 fun (iVW : IsDiscreteValuationRing c.WW) hO8 => ?_
  have hmW : (IsLocalRing.maximalIdeal c.O).map (oW c) = IsLocalRing.maximalIdeal c.WW := hO8.2.1
  have hmW' : (IsLocalRing.maximalIdeal b.c'.O).map (oW b.c') = IsLocalRing.maximalIdeal b.c'.WW := hO4.2.1
  have : IsAdicComplete (IsLocalRing.maximalIdeal c.WW) c.WW := hO8.1
  have : PComplete B.p c.WW := by
    refine PComplete.of_mem (IsLocalRing.maximalIdeal c.WW) ?_
    rw [← hmW, show (B.p : c.WW) = oW c (B.p : c.O) from (map_natCast _ _).symm]
    exact Ideal.mem_map_of_mem _ ((IsLocalRing.mem_maximalIdeal _).2 fun hu =>
      (ArtinGaloisProofs.F8_zero.norm_p_lt c).ne ((hO6.2.2.1 _).1 hu))
  have : PComplete B.p c.O := ArtinGaloisProofs.F9_germ.coefficientRing_padicComplete hO c
  have : PComplete B.p b.c'.O := ArtinGaloisProofs.F9_germ.coefficientRing_padicComplete hO b.c'
  have : IsAdicComplete (IsLocalRing.maximalIdeal b.c'.O) b.c'.O := hO2.1
  have : IsAdicComplete (IsLocalRing.maximalIdeal b.c'.WW) b.c'.WW := hO4.1
  have : Finite (IsLocalRing.ResidueField b.c'.O) := hO2.2.1
  have : CharZero b.c'.O := ⟨fun a b h => by simpa using congrArg Subtype.val h⟩
  have : PComplete B.p b.c'.WW := by
    refine PComplete.of_mem (IsLocalRing.maximalIdeal b.c'.WW) ?_
    rw [← hmW', show (B.p : b.c'.WW) = oW b.c' (B.p : b.c'.O) from (map_natCast _ _).symm]
    exact Ideal.mem_map_of_mem _ ((IsLocalRing.mem_maximalIdeal _).2 fun hu =>
      (ArtinGaloisProofs.F8_zero.norm_p_lt b.c').ne ((hO2.2.2.1 _).1 hu))
  refine Exists.elim (hS B D c).1 fun m hm => Nonempty.elim hm fun eW => ?_
  refine Nonempty.elim (ArtinGaloisProofs.F8_zero.exists_torusEquiv (r := D.r) eW) fun eP => ?_
  have : IsFiniteZpModule B.p (WeightGroup D) := ArtinGaloisProofs.F8_zero.zpFinite eW
  have : IsFiniteZpModule B.p (WeightGroup D × Dg D) := ArtinGaloisProofs.F8_zero.zpFinite eP
  have hsw := ArtinGaloisProofs.F11_one.SW_isDomain_isIntegrallyClosed_isNoetherianRing (D := D) b.c'
  have : IsDomain (WeightIwasawaAlgebra D b.c') := hsw.1
  have : IsIntegrallyClosed (WeightIwasawaAlgebra D b.c') := hsw.2.1
  have : IsNoetherianRing (WeightIwasawaAlgebra D b.c') := hsw.2.2
  have : IsDomain (Iwasawa b.c'.WW (WeightGroup D)) := (Iwasawa.coords b.c'.WW eW).toRingEquiv.toMulEquiv.isDomain _
  have : CharZero (WeightIwasawaAlgebra D b.c') := RingHom.charZero (Iwasawa.aug b.c'.O (WeightGroup D)).toRingHom
  have : Module.Finite (WeightIwasawaAlgebra D b.c') Z.Z := Z.fin
  have hcp := ArtinGaloisProofs.AnchorFamilyExistence.closure_props (WeightIwasawaAlgebra D b.c') Z.Z Z.inj
  have : IsIntegrallyClosed Z.bar := hcp.2
  have hbB : algebraMap (WeightIwasawaAlgebra D b.c') Z.bar = Z.bB := RingHom.ext fun r => Subtype.ext
    (IsScalarTower.algebraMap_apply (WeightIwasawaAlgebra D b.c') Z.Z (FractionRing Z.Z) r)
  have hfin : Z.bB.Finite := hbB ▸ RingHom.finite_algebraMap.2 hcp.1
  have hbinj : Function.Injective (algebraMap Z.Z Z.bar) :=
    FaithfulSMul.algebraMap_injective Z.Z (integralClosure Z.Z (FractionRing Z.Z))
  have htp := tensor_props hN (oW b.c') hmW' m (Iwasawa.coords b.c'.O eW).toRingEquiv
    (Iwasawa.coords b.c'.WW eW).toRingEquiv (Iwasawa.mapCoeff (WeightGroup D) (oW b.c'))
    (fun s => Iwasawa.coords_mapCoeff eW (oW b.c') s) Z.bB (hbinj.comp Z.inj) hfin
  have : IsReduced (Z.ext (oW b.c')) := htp.1
  refine Exists.elim ((hJ (FractionRing Z.Z) ((algebraMap Z.Z _).comp Z.ρ)).1 hZ.2) fun a haa => ?_
  have haJ := haa.1
  have ha' : Z.bT a ≠ 0 := fun h0' => haa.2 (by
    show algebraMap Z.Z _ (Z.ρ a) = 0
    rw [hbinj (h0'.trans (map_zero _).symm), map_zero])
  have hint : Z.bB.IsIntegral :=
    RingHom.IsIntegral.trans _ _ (RingHom.Finite.to_isIntegral (RingHom.finite_algebraMap.2 Z.fin))
      (Algebra.IsIntegral.isIntegral (R := Z.Z) (A := Z.bar))
  have hL0 := htp.2.2.1 (Z.bT a) ha'
  have hh' : h * Z.eL (oW b.c') (Z.bT a) ≠ 0 := fun h0' => hh ((mem_nonZeroDivisors_iff.1 hL0).2 h h0')
  have hQ : ∀ s : Iwasawa b.c'.WW (WeightGroup D), s ≠ 0 → ∃ E : Iwasawa b.c'.WW (WeightGroup D) →+* PadicComplexUltrapower B.p,
      ((∀ o : b.c'.WW, E (algebraMap b.c'.WW _ o) = o.1) ∧ ∀ g, IsOfFinOrder (E (Iwasawa.of b.c'.WW g))) ∧
      E s ≠ 0 := fun s hs => by
    let P := Iwasawa.pushEquiv (A := b.c'.WW) eW
    obtain ⟨ev, hevA, hevG, hevs⟩ := (hD B b.c' m).2 (P s) ((map_ne_zero_iff _ P.injective).2 hs)
    refine ⟨ev.comp P.toRingEquiv.toRingHom, ⟨fun o => (congrArg ev (P.commutes o)).trans (hevA o), fun g => ?_⟩, hevs⟩
    have : P (Iwasawa.of b.c'.WW g) = Iwasawa.of b.c'.WW (eW g) := Iwasawa.push_of _ g
    show IsOfFinOrder (ev (P _))
    rw [this]; exact hevG _
  refine Exists.elim (exists_point_of_reduced (Z.eR (oW b.c')) htp.2.2.2 htp.2.1 _ hQ _ hh') fun Y hY => ?_
  have hYA : ∀ o : b.c'.WW, Y (Z.eR (oW b.c') (algebraMap b.c'.WW _ o)) = o.1 := hY.1.1
  have hYG : ∀ g, IsOfFinOrder (Y (Z.eR (oW b.c') (Iwasawa.of b.c'.WW g))) := hY.1.2
  have hYh : Y h * Y (Z.eL (oW b.c') (Z.bT a)) ≠ 0 := by rw [← map_mul]; exact hY.2
  have hYh1 : Y h ≠ 0 := left_ne_zero_of_mul hYh
  have hYa : Y (Z.eL (oW b.c') (Z.bT a)) ≠ 0 := right_ne_zero_of_mul hYh
  refine Exists.elim (exists_y Z hS eW hint (Z.eL (oW b.c')) (Z.eR (oW b.c'))
    (fun r => includeLeft_eq_includeRight_on_base Z.bB (Iwasawa.mapCoeff (WeightGroup D) (oW b.c')) r) Y hYA hYG) fun y hyy => ?_
  refine Exists.elim hyy fun μ hμμ => ?_
  have hne : y (Z.bT a) ≠ 0 := fun h0' => hYa ((DFunLike.congr_fun hμμ.2.1 (Z.bT a)).trans (by
    show cstQ B.p (y (Z.bT a)) = 0
    rw [h0', map_zero]))
  refine Exists.elim (finish hZ hS eP J hJ happ a haJ y μ hμμ.1 hμμ.2.2.1 hμμ.2.2.2 hne) fun χ hχ =>
    Exists.elim hχ fun Fs hFs => ?_
  exact ⟨χ, y, Fs, Y, hFs, hμμ.2.1, hYA, hYh1⟩
