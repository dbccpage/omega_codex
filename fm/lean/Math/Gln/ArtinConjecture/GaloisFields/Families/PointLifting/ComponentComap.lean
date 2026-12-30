import Gln.ArtinConjecture.GaloisFields.Families.PointLifting.BaseChangeCommutes
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.RootRatios.CoefficientDescent
import Gln.ArtinConjecture.GaloisFields.Families.CyclicDescent.MinimalPrime
set_option autoImplicit false
open ArtinSoluble ArtinSoluble.R IsLocalRing Polynomial Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.AnchorLifting
open ArtinGalois.ReciprocityTheoremAssembly
variable [ArtinGalois.Fam.CanP]
variable {B : ArtinGalois.Fam.Base} {Δ : FamilySystemData B} {D₀ : ArtinGalois.Fam.Datum B} {𝓦 : FamilySystem B.p} (hW : IsPadicFamilySystem Δ D₀ 𝓦)

theorem comap_axisPrime_le (i : 𝓦.I) (k : 𝓦.Kf) :
    (hW.a i k).PP.comap (hW.l₀ i k).eT.toRingHom ≤ (𝓦.ax i k).P := by
  intro u hu
  obtain ⟨hd, eI, -, hax, -⟩ := hW.ax i k
  rw [Ideal.mem_comap] at hu
  change (hW.a i k).α ((hW.l₀ i k).eT u) ∈ (Ideal.span {(B.p : ArtinGalois.Fam.F0.AxisIwasawaAlgebra (hW.A i) (hW.c k))}).radical at hu
  rw [← hax] at hu
  obtain ⟨n, hn⟩ := hu
  obtain ⟨y, hy⟩ := Ideal.mem_span_singleton'.1 hn
  have e : ((𝓦.ax i k).ax u) ^ n = eI.symm y * (B.p : WeightAlgebra (𝓦.cf k) (𝓦.D i).d) := by
    apply eI.injective
    rw [map_pow, map_mul, RingEquiv.apply_symm_apply, map_natCast, hy]
  rw [AxOn.P, RingHom.mem_ker, AxOn.red, RingHom.comp_apply]
  have hp : MvPowerSeries.map (residue (𝓦.cf k).O) (B.p : WeightAlgebra (𝓦.cf k) (𝓦.D i).d) = 0 := by
    rw [map_natCast, ← map_natCast (MvPowerSeries.C (σ := Fin (𝓦.D i).d) (R := ResidueField (𝓦.cf k).O)),
      ← map_natCast (residue (𝓦.cf k).O), (residue_eq_zero_iff _).2 (ArtinGaloisProofs.r14_0.natCast_mem_max B.p _), map_zero]
  have := congrArg (MvPowerSeries.map (residue (𝓦.cf k).O)) e
  rw [map_pow, map_mul, hp, mul_zero] at this
  exact pow_eq_zero_iff'.1 this |>.1

theorem axisPrime_comap_enlargement (henl : FamilySystemLaws.enl 𝓦) (i : 𝓦.I) {k₀ k : 𝓦.Kf} (hk : (𝓦.cf k₀).O ≤ (𝓦.cf k).O) :
    (𝓦.ax i k).P.comap (𝓦.enl i hk) = (𝓦.ax i k₀).P := by
  have := ArtinGaloisProofs.r15_1.incl_local (p := B.p) (ArtinGaloisProofs.r15_1.incl_inj 𝓦 hk)
  ext u
  simp only [Ideal.mem_comap, AxOn.P, RingHom.mem_ker, AxOn.red, RingHom.comp_apply, (henl i k₀ k hk).2.2.2.2 u]
  refine ⟨fun h => MvPowerSeries.ext fun n => ?_, fun h => ?_⟩
  · have := congrArg (MvPowerSeries.coeff n) h
    simp only [MvPowerSeries.coeff_map, map_zero] at this ⊢
    have e : residue (𝓦.cf k).O (Subring.inclusion hk (MvPowerSeries.coeff n ((𝓦.ax i k₀).ax u))) =
        ResidueField.map (Subring.inclusion hk) (residue (𝓦.cf k₀).O (MvPowerSeries.coeff n ((𝓦.ax i k₀).ax u))) := by
      rw [ResidueField.map_residue]
    rw [e] at this
    exact (map_eq_zero _).1 this
  · refine MvPowerSeries.ext fun n => ?_
    have := congrArg (MvPowerSeries.coeff n) h
    simp only [MvPowerSeries.coeff_map, map_zero] at this ⊢
    rw [← ResidueField.map_residue, this, map_zero]

theorem mem_PP_of_eT_mem_PP (henl : FamilySystemLaws.enl 𝓦) (i : 𝓦.I) {k₀ k : 𝓦.Kf} (hk : (𝓦.cf k₀).O ≤ (𝓦.cf k).O)
    (v : (hW.𝓕 i k₀).TT) (hv : eT hW i hk v ∈ (hW.a i k).PP) : v ∈ (hW.a i k₀).PP := by
  have h1 : 𝓦.enl i hk ((hW.l₀ i k₀).eT.symm v) ∈ (𝓦.ax i k).P := comap_axisPrime_le hW i k hv
  have h2 : (hW.l₀ i k₀).eT.symm v ∈ (𝓦.ax i k₀).P := by
    rw [← axisPrime_comap_enlargement henl i hk]; exact h1
  have h3 := ArtinGaloisProofs.rk_l5.ple B Δ D₀ 𝓦 hW i k₀ h2
  rw [Ideal.mem_comap] at h3
  simpa using h3

theorem inc_inj {c c' : ArtinGalois.Fam.Coef B} (h : c.Ep ≤ c'.Ep) : Function.Injective (ArtinGalois.Fam.Coef.inc h) :=
  fun a b e => Subtype.ext (congrArg (fun z : c'.O => (z : DworkFamily.St.Ql B.p)) e)

theorem fin_TT (fi : FIn) {D : ArtinGalois.Fam.Datum B} {c : ArtinGalois.Fam.Coef B} {𝔊 : ArtinGalois.Fam.Loci D c} {φ : RamanujanSelberg.G D.K D.N → ℂ}
    (𝓕 : ArtinGalois.Fam.FamilyThroughAnchor 𝔊 φ) : Module.Finite (ArtinGalois.Fam.WeightDiamondIwasawaAlgebra D c) 𝓕.TT := by
  obtain ⟨H, C, rfl, h0, -⟩ := fi.up.spec B D c 𝔊 𝓕.ok.1 𝓕.can
  exact ((fi.familyThroughAnchorTheorems₂ B D c H C 𝓕.can h0).2 φ 𝓕).2.2.2.2.2.1

theorem comap_algebraMap_eq_diag_of_isBaseChangedComponent (fi : FIn) {i' i : 𝓦.I} (h : 𝓦.le i' i) (n : ℕ) (Y : ArtinGalois.Fam.Cyc (hW.A i) (hW.A i') (B.p ^ n))
    (hYL : Y.L = hW.L h) (hY : Y.Spl) (k : 𝓦.Kf) (Q : Ideal (hW.𝓕 i' k).TT) (hQ : Y.IsBaseChangedComponent (hW.𝓕 i' k) Q) :
    Q.comap (algebraMap (ArtinGalois.Fam.WeightDiamondIwasawaAlgebra (hW.D i') (hW.c k)) _) = Y.diag (hW.c k) := by
  have hs := hW.seed i (hW.c k) (hW.big k)
  have hs' := hW.seed i' (hW.c k) (hW.big k)
  have hb : ArtinGalois.Fam.IsFamilyBaseChangeMap (hW.𝓕 i' k) (hW.𝓕 i k) Y.L (ArtinGaloisProofs.LargeCoefficientRing.bcT hW h k) := by rw [hYL]; exact hW.bc h k
  exact ((fi.fixedComponentBasic B (hW.D i) (hW.D i') (hW.c k) (hW.A i) (hW.A i') (B.p ^ n) Y (hW.𝔊 i k) (hW.φ i) (hW.𝓕 i k)
    (hW.a i k) (hW.𝔊 i' k) (hW.φ i') (hW.𝓕 i' k) _ hs hs' ⟨_, (hW.gr i').2.2⟩ hb).2.2 hY).2 Q hQ

set_option maxHeartbeats 800000 in
theorem isComponentThrough_comap (fi : FIn) (henl : FamilySystemLaws.enl 𝓦) {i' i : 𝓦.I} (h : 𝓦.le i' i) (n : ℕ)
    (Y : ArtinGalois.Fam.Cyc (hW.A i) (hW.A i') (B.p ^ n)) (hYL : Y.L = hW.L h) (hY : Y.Spl) {k₀ k : 𝓦.Kf}
    (hk : (𝓦.cf k₀).O ≤ (𝓦.cf k).O) (Q : Ideal (hW.𝓕 i' k).TT) (hQ : ArtinGaloisProofs.LargeCoefficientRing.IsComponentThrough hW h n Y k Q) :
    ArtinGaloisProofs.LargeCoefficientRing.IsComponentThrough hW h n Y k₀ (Q.comap (eT hW i' hk)) := by
  obtain ⟨hQp, hQc, hQP⟩ := hQ
  have hP : (Q.comap (eT hW i' hk)).IsPrime := Ideal.comap_isPrime _ _
  refine ⟨hP, ?_, ?_⟩
  · have := fin_TT fi (hW.𝓕 i' k₀)
    apply ArtinGaloisProofs.rk5_d.minimal_of_comap
    ext s
    rw [Ideal.mem_comap, Ideal.mem_comap, eT_alg hW fi i' hk, ← Ideal.mem_comap, comap_algebraMap_eq_diag_of_isBaseChangedComponent hW fi h n Y hYL hY k Q hQc]
    simp only [ArtinGalois.Fam.Cyc.diag, RingHom.mem_ker, sm_mapCoeff]
    exact ⟨fun e => Iwasawa.mapCoeff_injective (inc_inj (hc hW hk)) (by rw [e, map_zero]),
      fun e => by rw [e, map_zero]⟩
  · intro q hq
    rw [Ideal.mem_comap] at hq ⊢
    have h1 := hQP hq
    rw [Ideal.mem_comap] at h1
    have e := RingHom.congr_fun (baseChange_comp_enlarge_comm hW fi h hk) q
    change ArtinGaloisProofs.LargeCoefficientRing.bcT hW h k (eT hW i' hk q) = eT hW i hk (ArtinGaloisProofs.LargeCoefficientRing.bcT hW h k₀ q) at e
    rw [e] at h1
    exact mem_PP_of_eT_mem_PP hW henl i hk _ h1

end ArtinGaloisProofs.AnchorLifting
