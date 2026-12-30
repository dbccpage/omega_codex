import Gln.ArtinConjecture.GaloisFields.Statements.HidaSlices.HidaFactors
import Gln.ArtinConjecture.GaloisFields.Families.Approximants.Existence
import Gln.ArtinConjecture.GaloisFields.Families.HidaPoints.BaseChangeSinglePoint
import Gln.ArtinConjecture.GaloisFields.Families.HidaPoints.UnderlyingPoint
import Gln.ArtinConjecture.GaloisFields.Families.HidaSlices.FiniteOrderDense
import Gln.ArtinConjecture.GaloisFields.Families.BaseChangeFamily.CuspidalApproximants
noncomputable section
namespace ArtinSoluble.X.ZV.Hida
open NumberField Filter ArtinGalois.Fam
open DworkFamily.St (Ql)
open ArtinGalois.ZW (Reached)
open scoped TensorProduct
variable {J : ArtinGalois.Fam.Base} {D : ArtinGalois.Fam.Datum J} {c : ArtinGalois.Fam.Coef J} {b : ArtinGalois.Fam.FiniteOrderDiamondBase D c}

theorem ne_of_comap {A B : Type} [CommRing A] [CommRing B] {s : A →+* B} {P : Ideal B} {Q : Ideal A} (h : P.comap s = Q) {x : A}
    (hx : x ∉ Q) : s x ≠ 0 := fun e => hx (by rw [← h, Ideal.mem_comap, e]; exact zero_mem _)

set_option maxHeartbeats 1000000 in
theorem seed_pt [CanP] (up : Up) (ins : AutomorphicInputs) (f103 : AxisOpenLocus) (fs : SliceBasicProperties) {A : F0 D} {𝔊 : Loci D c} {φ0 : RamanujanSelberg.G D.K D.N → ℂ}
    {𝓕 : FamilyThroughAnchor 𝔊 φ0} {a : Axis A 𝓕} (Sl : ArtinGalois.Fam.Slice a b) (hs : ArtinGalois.Fam.Seed A c φ0) (hΩ : ∃ Ω, A.IsDisjointTotallyRealField Ω) (R : Reached D A)
    (hc : DworkFamily.St.cyc J.p ≤ D.K) {Bz : ArtinSoluble.Z.Base J.p} (fit : ArtinGalois.ZW.Fits Bz) :
    ∃ (x : Sl.Λ →+* PadicComplexUltrapower J.p) (χ : Arith D) (y : 𝓕.TT →+* Ql J.p) (Fs : ℕ → RamanujanSelberg.G D.K D.N → ℂ),
      Sl.IsFiniteOrderSlicePoint x ∧ 𝓕.Ext y (x.comp Sl.s) ∧ 𝓕.Appr χ y Fs ∧
      ∀ᶠ m in ArtinSoluble.NatHyperfilter, letI := R.inst m; ∃ φ' : RamanujanSelberg.G (R.F R.m m) D.N → ℂ, ArtinGalois.Fam.IsCuspidalBaseChange₃ (Fs m) φ' := by
  have ex := ArtinGalois.ZApU.apprExU_holds up ins J D c A 𝔊 φ0 𝓕 a b Sl Bz hs hc hΩ rfl fit
  obtain ⟨Ω, hΩ⟩ := hΩ
  let _ : ∀ n, NumberField (R.F R.m n) := R.inst
  obtain ⟨h₁, h₂, -, hP, hb⟩ := f103 J D c A 𝔊 φ0 𝓕 a hs Ω hΩ R.m R.F R.e R.lim R.chain
  have hd := ne_of_comap Sl.ov (ArtinGaloisProofs.CuspidalBaseChangeOpenLocus.toConstantCoefficients_not_mem a hP)
  by_contra no
  refine hd (ArtinGaloisProofs.FiniteOrderPointDensity.foDenseC fs J D c A 𝔊 φ0 𝓕 a b Sl Bz hs rfl fit _ ?_)
  rintro x fo ⟨χ, yx, cl, ext⟩
  obtain ⟨Fs, ap⟩ := ex χ yx cl
  have : yx h₂ = 0 := by_contra fun h => no ⟨x, χ, yx, Fs, fo, ext, ap, hb χ yx Fs ap (.inr h)⟩
  exact (ext.1 h₂).trans ((congrArg (cstQ J.p) this).trans (cstQ J.p).map_zero)

set_option maxHeartbeats 600000 in
theorem seed [CanP] (up : Up) (ins : AutomorphicInputs) (f103 : AxisOpenLocus) (fs : SliceBasicProperties) {A : F0 D} {𝔊 : Loci D c} {φ0 : RamanujanSelberg.G D.K D.N → ℂ}
    {𝓕 : FamilyThroughAnchor 𝔊 φ0} {a : Axis A 𝓕} (Sl : ArtinGalois.Fam.Slice a b) (hs : ArtinGalois.Fam.Seed A c φ0) (hΩ : ∃ Ω, A.IsDisjointTotallyRealField Ω) (R : Reached D A)
    (hc : DworkFamily.St.cyc J.p ≤ D.K) {Bz : ArtinSoluble.Z.Base J.p} (fit : ArtinGalois.ZW.Fits Bz)
    (Z : ArtinGalois.Fam.Over b 𝓕.A) (hZ : 𝓕.IsGoodComponent Z) (z : Z.ext (oW b.c') →+* Sl.Λ)
    (h1 : ∀ t : 𝓕.A, z (Z.eL _ (Z.bT t)) = Sl.s (𝓕.toW (algebraMap _ _ t)))
    (h2 : ∀ u, z (Z.eR _ u) = algebraMap _ Sl.Λ (ArtinGalois.Fam.iwasawaAlgebraMap (RingHom.id _) a.j a.hj.1 u)) :
    ∃ χ y Fs, 𝓕.ZAppr Z χ y Fs ∧
      ∀ᶠ m in ArtinSoluble.NatHyperfilter, letI := R.inst m; ∃ φ' : RamanujanSelberg.G (R.F R.m m) D.N → ℂ, ArtinGalois.Fam.IsCuspidalBaseChange₃ (Fs m) φ' := by
  obtain ⟨x, χ, yx, Fs, fo, ext, ap, bc⟩ := seed_pt up ins f103 fs Sl hs hΩ R hc fit
  obtain ⟨y, -, yT, -, yO⟩ := ArtinGaloisProofs.IwasawaFiniteOrderFactorization.y_ex (Sl := Sl) (Z := Z) (z := z) (x := x) h2 fo ext h1
  exact ⟨χ, y, Fs, ArtinGaloisProofs.IwasawaFiniteOrderFactorization.classicalPoint_of ap y yT yO, bc⟩

end ArtinSoluble.X.ZV.Hida
