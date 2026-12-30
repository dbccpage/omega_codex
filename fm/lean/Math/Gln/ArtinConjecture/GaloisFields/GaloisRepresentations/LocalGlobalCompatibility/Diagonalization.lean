import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.LocalGlobalCompatibility.AbovePStatement
import Gln.ArtinConjecture.GaloisFields.Families.AxisInduction.DiagonalCharacterSum
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CyclicInduction.CompatibilityTransfer
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.DihedralInduction.SeparatingElement
import Gln.ArtinConjecture.GaloisFields.Families.AxisValues.ValuesModInertia
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.InducedCharacter.Continuity
import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.ArtinReciprocityRankOne.FiniteOrderPeriods
import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.CharacterWeights.HodgeTateWeights
import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.Breaks.CharacterSlope
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.InducedCharacter.DegreeOneExtensions

set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain
open scoped Pointwise
noncomputable section
namespace ArtinGaloisProofs.CompatibilityAboveP
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal Rep)
open LocalCorrespondence (lf)

section lin
variable {x : LocalCorrespondence.LF} {n : ℕ}

def embeddingColumnMatrix (jj : Fin n → Matrix (Fin n) (Fin 1) ℂ) : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun k a => jj a k 0

theorem embeddingColumnMatrix_mulVec (jj : Fin n → Matrix (Fin n) (Fin 1) ℂ) (a : Fin n) (c : Fin 1 → ℂ) :
    (jj a).mulVec c = (embeddingColumnMatrix jj).mulVec (Pi.single a (c 0)) := by
  funext k
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_one, embeddingColumnMatrix, Matrix.of_apply]
  rw [Finset.sum_eq_single a]
  · simp
  · intro b _ hb; simp [hb]
  · simp

theorem isUnit_embeddingColumnMatrix (jj : Fin n → Matrix (Fin n) (Fin 1) ℂ)
    (h : ⨆ a, LinearMap.range (jj a).mulVecLin = ⊤) : IsUnit (embeddingColumnMatrix jj) := by
  rw [← Matrix.mulVec_surjective_iff_isUnit]
  intro y
  have hy : y ∈ (⨆ a, LinearMap.range (jj a).mulVecLin) := by rw [h]; trivial
  have hle : (⨆ a, LinearMap.range (jj a).mulVecLin) ≤ LinearMap.range (embeddingColumnMatrix jj).mulVecLin := by
    refine iSup_le fun a => ?_
    rintro _ ⟨c, rfl⟩
    exact ⟨Pi.single a (c 0), by simp [embeddingColumnMatrix_mulVec]⟩
  obtain ⟨z, hz⟩ := hle hy
  exact ⟨z, hz⟩

theorem character_sum_conj_diagonal (U : Fin n → LocalCorrespondence.WD x 1) (V : LocalCorrespondence.WD x n) (h : LocalCorrespondence.WD.IsSum U 0 V) :
    V.N = 0 ∧ ∃ X : GL (Fin n) ℂ, ∀ w, V.ρ w * X.val = X.val * Matrix.diagonal fun a => (U a).ρ w 0 0 := by
  obtain ⟨-, jj, hspan, hj⟩ := h
  have hu := isUnit_embeddingColumnMatrix jj hspan
  have hρ : ∀ w, V.ρ w * embeddingColumnMatrix jj = embeddingColumnMatrix jj * Matrix.diagonal fun a => (U a).ρ w 0 0 := by
    intro w
    ext k a
    rw [Matrix.mul_diagonal]
    have e := congrFun (congrFun ((hj a).2 w) k) 0
    simp only [LocalCorrespondence.LF.nrm, Pi.zero_apply, mul_zero, Complex.cpow_zero, one_smul] at e
    simp only [Matrix.mul_apply, Fin.sum_univ_one] at e
    simp only [Matrix.mul_apply, embeddingColumnMatrix, Matrix.of_apply]
    rw [e]
  have hN : V.N * embeddingColumnMatrix jj = 0 := by
    ext k a
    have e := congrFun (congrFun (hj a).1 k) 0
    rw [ArtinGaloisProofs.RankOneHeckeRestriction.N1 (U a), Matrix.mul_zero] at e
    simp only [Matrix.mul_apply, embeddingColumnMatrix, Matrix.of_apply, Matrix.zero_apply] at e ⊢
    exact e
  refine ⟨?_, hu.unit, fun w => hρ w⟩
  have e : embeddingColumnMatrix jj * (hu.unit⁻¹ : GL (Fin n) ℂ).val = 1 := hu.unit.mul_inv
  calc V.N = V.N * (embeddingColumnMatrix jj * (hu.unit⁻¹ : GL (Fin n) ℂ).val) := by rw [e, Matrix.mul_one]
    _ = 0 := by rw [← Matrix.mul_assoc, hN, Matrix.zero_mul]

end lin

section aut
open ArtinGaloisProofs.WeilDeligneDiagonalSum

theorem pull_val {x y : LocalCorrespondence.LF} (e : LocalCorrespondence.Ext x y) (hd : e.deg = 1)
    (hπ : ∀ w' : x.W, ∃! w : y.W, (ArtinGaloisProofs.DescentAtP.extInv e hd).Im w' w) (hq : 2 ≤ y.q)
    (hcop : ∀ m, Nat.Coprime y.q m → Nat.Coprime x.q m) (P : LocalCorrespondence.WD y 1) {u : x.W} {w' : y.W} (hw : e.Im w' u) :
    (ArtinGaloisProofs.RankOneHeckeRestriction.restrictRankOneWD (ArtinGaloisProofs.DescentAtP.extInv e hd) hπ hq hcop P).ρ u = P.ρ w' := by
  show P.ρ (ArtinGaloisProofs.RankOneHeckeRestriction.pi (ArtinGaloisProofs.DescentAtP.extInv e hd) hπ u) = _
  rw [ArtinGaloisProofs.RankOneHeckeRestriction.pi_eq _ hπ (ArtinGaloisProofs.DescentAtP.extInv_im e hd hw)]

theorem isInd_diagonal_sum {x : LocalCorrespondence.LF} {n : ℕ} {y : Fin n → LocalCorrespondence.LF} (e : ∀ a, LocalCorrespondence.Ext x (y a)) (hd : ∀ a, (e a).deg = 1)
    (P : ∀ a, LocalCorrespondence.WD (y a) 1) (U : Fin n → LocalCorrespondence.WD x 1)
    (hU : ∀ a (u : x.W) (w' : (y a).W), (e a).Im w' u → (U a).ρ u = (P a).ρ w') : LocalCorrespondence.WD.IsInd e P (diagonalCharacterSum U) := by
  refine ⟨by simp [hd], col, ?_, fun a => ⟨?_, fun w' u hw => ?_⟩⟩
  · rw [eq_top_iff, ← col_span]
    refine iSup_mono fun i => le_iSup_of_le 1 ?_
    rw [map_one, Matrix.one_mul]
  · show (0 : LocalCorrespondence.Mat n) * col a = col a * (P a).N
    rw [ArtinGaloisProofs.RankOneHeckeRestriction.N1 (P a)]
    simp
  · rw [dsum_mul_col]
    exact congrArg (col a * ·) (hU a u w' hw)

theorem autSum (hIns : ArtinGalois.Fam.AutomorphicInputs) {K L : Fld} [NumberField K] [NumberField L] (h : K ≤ L) {n : ℕ} (hn : 0 < n)
    (χ : RamanujanSelberg.G L 1 → ℂ) (hχ : RamanujanSelberg.IsCuspForm χ) (φ : RamanujanSelberg.G K n → ℂ) (hφ : RamanujanSelberg.IsCuspForm φ) :
    letI : Algebra K L := (IntermediateField.inclusion h).toRingHom.toAlgebra
    FiniteDimensional K L → ArtinGalois.Aut.WeakInd (ArtinGalois.Fam.mkF one_pos χ hχ) ⟨1, fun _ => ArtinGalois.Fam.mkF hn φ hφ, fun _ => 0⟩ →
    ∀ (v : RamanujanSelberg.Pl K) (z : Fin n ≃ {w : RamanujanSelberg.Pl L // w.under (𝓞 K) = v}) (e : ∀ a, LocalCorrespondence.Ext (lf v) (lf (z a).1)),
    (∀ a, (e a).Over) → ∀ (_ : ∀ a, (e a).deg = 1), (∀ a, (lf (z a).1).q = (lf v).q) →
    ∀ ar ε r, LocalCorrespondence.IsLocalLanglandsData ar ε r → ∀ (P : ∀ a, LocalCorrespondence.WD (lf (z a).1) 1), (∀ a, ArtinGalois.Aut.HasFiniteLocalParameter r (z a).1 χ (P a)) →
    ∀ (σ : LocalCorrespondence.Irr (lf v) n), ArtinGalois.Aut.Loc v φ σ →
    ∃ U : Fin n → LocalCorrespondence.WD (lf v) 1, LocalCorrespondence.WD.IsSum U 0 (r _ _ σ) ∧
      ∀ a (u : (lf v).W) (w' : (lf (z a).1).W), (e a).Im w' u → (U a).ρ u = (P a).ρ w' := by
  intro hfd hWI v z e he hd hq ar ε r hr P hP σ hσ
  have hL := hIns.llc
  have hπ : ∀ a, ∀ w' : (lf v).W, ∃! w : (lf (z a).1).W, (ArtinGaloisProofs.DescentAtP.extInv (e a) (hd a)).Im w' w :=
    fun a => hL.2.1.2.1 _ _ _
  have hcop : ∀ a m, Nat.Coprime (lf (z a).1).q m → Nat.Coprime (lf v).q m := fun a m hm => by rwa [← hq a]
  let U : Fin n → LocalCorrespondence.WD (lf v) 1 := fun a =>
    ArtinGaloisProofs.RankOneHeckeRestriction.restrictRankOneWD (ArtinGaloisProofs.DescentAtP.extInv (e a) (hd a)) (hπ a) (ArtinGaloisProofs.RankOneHeckeRestriction.q_two (z a).1) (hcop a) (P a)
  have hU : ∀ a (u : (lf v).W) (w' : (lf (z a).1).W), (e a).Im w' u → (U a).ρ u = (P a).ρ w' :=
    fun a u w' hw => pull_val (e a) (hd a) (hπ a) _ (hcop a) (P a) hw
  clear_value U
  have hind : LocalCorrespondence.WD.IsInd e P (diagonalCharacterSum U) := isInd_diagonal_sum e hd P U hU
  have hl3 := hIns.l3b K L h n hn χ hχ φ hφ hfd hWI v (Fin n) z e he ar ε r hr P hP (diagonalCharacterSum U) hind U (isSum_dsum U)
  exact ⟨U, hl3.2 _ ⟨σ, hσ, ArtinGaloisProofs.RankOneHeckeRestriction.weilDeligne_iso_refl _⟩, hU⟩

end aut

section gal
open ArtinGalois.Fam
variable {B : Base} {D : Datum B} (A : F0 D)

theorem field_le_overfield_localGlobal : A.M ≤ A.Mt := by
  rw [← InfiniteGalois.fixedField_fixingSubgroup A.M, ← InfiniteGalois.fixedField_fixingSubgroup A.Mt]
  apply IntermediateField.fixedField_le
  intro g hg
  have := (A.hMt g).1 hg
  exact (A.hM g).2 ⟨this.1, this.2.1⟩

omit A in
theorem kF_le_K : D.kF ≤ D.K := sup_le D.hEK D.hFK

omit A in
theorem gal_K_le_gal_F : Gal D.K ≤ Gal D.F :=
  IntermediateField.fixingSubgroup_antitone ((le_sup_right : D.F ≤ D.kF).trans (kF_le_K (D := D)))

theorem gal_sup_Mt_le_gal_sup_M : Gal (D.K ⊔ A.Mt) ≤ Gal (D.K ⊔ A.M) :=
  IntermediateField.fixingSubgroup_antitone (sup_le_sup le_rfl (field_le_overfield_localGlobal A))

theorem gal_K_sup_M_le_gal_kF_sup_M : Gal (D.K ⊔ A.M) ≤ Gal (D.kF ⊔ A.M) :=
  IntermediateField.fixingSubgroup_antitone (sup_le_sup (kF_le_K (D := D)) le_rfl)

omit A in
theorem over_smul {P : Ideal Zb} (hP : ArtinGalois.Data.Over B.p P) (s : AbsGaloisRat) : ArtinGalois.Data.Over B.p (s • P) := by
  refine ⟨?_, ?_⟩
  · haveI := hP.1
    rw [Ideal.pointwise_smul_eq_comap]
    exact Ideal.comap_isMaximal_of_surjective _ (RingEquiv.surjective _)
  · rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem]
    have e : s⁻¹ • (B.p : Zb) = B.p := map_natCast (MulSemiringAction.toRingHom AbsGaloisRat Zb s⁻¹) B.p
    rw [e]
    exact hP.2

theorem conj_mem {P : Ideal Zb} (hP : ArtinGalois.Data.Over B.p P) {g : AbsGaloisRat} (hg : g ∈ DworkFamily.St.DecompositionGroupAt P) (hgK : g ∈ Gal D.K)
    {s : AbsGaloisRat} (hs : s ∈ Gal D.K) : s⁻¹ * g * s ∈ Gal (D.K ⊔ A.Mt) := by
  apply A.spl (s⁻¹ • P) (over_smul hP s⁻¹)
  refine ⟨?_, gal_K_le_gal_F (mul_mem (mul_mem (inv_mem hs) hgK) hs)⟩
  have hg' : g • P = P := hg
  show (s⁻¹ * g * s) • (s⁻¹ • P) = s⁻¹ • P
  rw [← mul_smul, show s⁻¹ * g * s * s⁻¹ = s⁻¹ * g by group, mul_smul, hg']

theorem diag (η : A.Wax →* (Ql B.p)ˣ) {P : Ideal Zb} (hP : ArtinGalois.Data.Over B.p P) {j : Qb →+* Ql B.p}
    {γ : DworkFamily.St.Γ B.p} (hγ : γ ∈ DworkFamily.St.localGaloisSubgroup j D.K P) :
    (DworkFamily.St.pullbackToLocalGalois j (ArtinGalois.Fam.DescentLocalParameters.inducedCharacterRep A η) γ).val =
      Matrix.diagonal fun a => (A.psiEta η ((A.t a)⁻¹ * DworkFamily.St.res j γ * A.t a)).val 0 0 := by
  have h1 := conj_mem A hP hγ.1 hγ.2 (one_mem _)
  simp only [inv_one, one_mul, mul_one] at h1
  exact ArtinGaloisProofs.F8E_8a.ind_val A η (kF_le_K (D := D)) h1

theorem char_eq (η : A.Wax →* (Ql B.p)ˣ) {P : Ideal Zb} (hP : ArtinGalois.Data.Over B.p P) {g : AbsGaloisRat} (hg : g ∈ DworkFamily.St.DecompositionGroupAt P)
    (hgK : g ∈ Gal D.K) (a : Fin B.p) {s : AbsGaloisRat} (hts : (A.t a)⁻¹ * s ∈ Gal (D.K ⊔ A.M)) :
    (A.psiEta η (s⁻¹ * g * s)).val 0 0 = (A.psiEta η ((A.t a)⁻¹ * g * A.t a)).val 0 0 := by
  have hH : (A.t a)⁻¹ * s ∈ Gal (D.kF ⊔ A.M) := gal_K_sup_M_le_gal_kF_sup_M A hts
  have hx : (A.t a)⁻¹ * g * A.t a ∈ Gal (D.kF ⊔ A.M) :=
    gal_K_sup_M_le_gal_kF_sup_M A (gal_sup_Mt_le_gal_sup_M A (conj_mem A hP hg hgK (A.cos.1 a)))
  have e : s⁻¹ * g * s = ((A.t a)⁻¹ * s)⁻¹ * (((A.t a)⁻¹ * g * A.t a) * ((A.t a)⁻¹ * s)) := by group
  rw [e, ArtinGaloisProofs.HeckeCoefficientField.psiEta_mul A η _ (inv_mem hH) _ (mul_mem hx hH), ArtinGaloisProofs.HeckeCoefficientField.psiEta_mul A η _ hx _ hH]
  simp only [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_one]
  rw [ArtinGaloisProofs.HeckeCoefficientField.psiEta_inv_00 A η hH]
  have hne : (A.psiEta η ((A.t a)⁻¹ * s)).val 0 0 ≠ 0 := ArtinGaloisProofs.F8E_8a.ev_ne A η _
  field_simp

end gal

end ArtinGaloisProofs.CompatibilityAboveP
