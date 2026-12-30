import Gln.ArtinConjecture.GaloisFields.Adeles.UnipotentDecomposition.ProductMeasure
import Gln.ForMathlib.Compatibility.MemLp
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
open NumberField Matrix MeasureTheory
open scoped Classical Pointwise
noncomputable section
namespace ArtinGaloisProofs.UnipotentMeasureDecomposition
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AutomorphicHeckeAnalysis.Vn ArtinGalois.AutomorphicHeckeAnalysis.OrbitSumPieces ArtinGalois.KA ArtinGalois.AutomorphicHeckeAnalysis.UnipotentMeasureInputs
open ArtinGaloisProofs.DiagonalConjugationMeasure

variable {k : Fld} [NumberField k] [IsCMField k] {N r : ℕ}

abbrev PrincipalAdeles (k : Fld) [NumberField k] : Subring (RamanujanSelberg.Ad k) := (algebraMap k (RamanujanSelberg.Ad k)).range

theorem eq_principalAdeles_toAddSubgroup : kA k = (PrincipalAdeles k).toAddSubgroup := by
  ext x; simp [kA]

instance iCk : Countable (PrincipalAdeles k) := by
  have : Countable k := inferInstance
  exact (Set.countable_range (algebraMap k (RamanujanSelberg.Ad k))).to_subtype

instance iNA : Nontrivial (RamanujanSelberg.Ad k) := (ArtinGalois.UGrp.infiniteAdeleProj (Kp := k)).domain_nontrivial

theorem mem_rationalPoints_iff_entries_principal {n : ℕ} (u : RamanujanSelberg.G k n) : u ∈ RationalGeneralLinear k n ↔ ∀ i j, u.val i j ∈ PrincipalAdeles k := by
  constructor
  · rintro ⟨M, rfl⟩ i j
    exact ⟨M.val i j, by simp⟩
  · intro h
    choose M hM using h
    have hd : (Matrix.of M).det ≠ 0 := by
      intro h0
      have e : (u.val).det = algebraMap k (RamanujanSelberg.Ad k) (Matrix.of M).det := by
        rw [RingHom.map_det]; congr 1; ext i j; exact (hM i j).symm
      rw [h0, map_zero] at e
      exact not_isUnit_zero (e ▸ (Matrix.isUnit_iff_isUnit_det _).1 u.isUnit)
    refine ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero _ hd, Units.ext ?_⟩
    ext i j
    simp [hM]

theorem blockDiagonalMatrix_apply_mem_principalAdeles {x₁ x₃ : RamanujanSelberg.G k r} (h₁ : x₁ ∈ RationalGeneralLinear k r) (h₃ : x₃ ∈ RationalGeneralLinear k r) (i j : Fin N) : dgM N r x₁ x₃ i j ∈ PrincipalAdeles k := by
  simp only [dgM, of_apply]
  split_ifs
  · exact (mem_rationalPoints_iff_entries_principal x₁).1 h₁ _ _
  · exact (mem_rationalPoints_iff_entries_principal x₃).1 h₃ _ _
  · exact (PrincipalAdeles k).one_mem
  · exact (PrincipalAdeles k).zero_mem

theorem yP_apply_mem_Rk {c : UnipotentPosition N r → RamanujanSelberg.Ad k} (hc : ∀ q, c q ∈ PrincipalAdeles k) (i j : Fin N) : yP N r c i j ∈ PrincipalAdeles k := by
  simp only [yP, of_apply]
  split_ifs
  · exact (PrincipalAdeles k).one_mem
  · exact hc _
  · exact (PrincipalAdeles k).zero_mem

theorem semidirectMap_mem_rationalPoints (hr : 2 * r < N) {a : AdelicUpperUnipotent k r × AdelicUpperUnipotent k r} (h₁ : (a.1 : RamanujanSelberg.G k r) ∈ RationalGeneralLinear k r) (h₃ : (a.2 : RamanujanSelberg.G k r) ∈ RationalGeneralLinear k r)
    {w : UnipotentPosition N r → RamanujanSelberg.Ad k} (hw : ∀ q, w q ∈ PrincipalAdeles k) : ((Psi hr (a, w) : AdelicUpperUnipotent k N) : RamanujanSelberg.G k N) ∈ RationalGeneralLinear k N := by
  rw [mem_rationalPoints_iff_entries_principal]
  intro i j
  rw [Psi_val, Matrix.mul_apply]
  exact (PrincipalAdeles k).sum_mem fun l _ => (PrincipalAdeles k).mul_mem (yP_apply_mem_Rk hw _ _) (blockDiagonalMatrix_apply_mem_principalAdeles h₁ h₃ _ _)

theorem Psi_one (hr : 2 * r < N) : Psi (k := k) hr (1, 0) = 1 := by
  apply Subtype.ext; apply Units.ext
  rw [Psi_val, positionMatrix_zero]
  simp only [Prod.fst_one, Prod.snd_one, OneMemClass.coe_one]
  rw [blockDiagonalMatrix_one₂, Matrix.one_mul]
  rfl

theorem adj_one (c : UnipotentPosition N r → RamanujanSelberg.Ad k) : Adj (N := N) (1 : AdelicUpperUnipotent k r × AdelicUpperUnipotent k r) c = c := by
  funext p
  simp only [Adj, Prod.fst_one, Prod.snd_one, OneMemClass.coe_one, inv_one, blockDiagonalMatrix_one₂, Matrix.one_mul, Matrix.mul_one, yP_apply_position]

variable (g : GlobalChoices k)

def CoordinateBox (N r : ℕ) (D : Set (RamanujanSelberg.Ad k)) : Set (UnipotentPosition N r → RamanujanSelberg.Ad k) := {c | ∀ q, c q ∈ D}
def ProductFundamentalDomain₂ (N r : ℕ) (D : Set (RamanujanSelberg.Ad k)) : Set ((AdelicUpperUnipotent k r × AdelicUpperUnipotent k r) × (UnipotentPosition N r → RamanujanSelberg.Ad k)) :=
  ((g.Z r).DU ×ˢ (g.Z r).DU) ×ˢ CoordinateBox N r D

set_option maxSynthPendingDepth 3 in
set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem E_cov (hr : 2 * r < N) {D : Set (RamanujanSelberg.Ad k)} (hD : IsAddFundamentalDomain (kA k) D g.μ) :
    ∀ᵐ u ∂(nu g hr), ∃ γ : (RationalGeneralLinear k N).subgroupOf (AdelicUpperUnipotent k N), γ • u ∈ SemidirectMeasurableEquiv hr '' ProductFundamentalDomain₂ g N r D := by
  haveI := (g.Z r).hU
  haveI := g.hμ.1
  haveI : SigmaFinite (g.Z r).μU := inferInstance
  haveI : SigmaFinite g.μ := inferInstance
  haveI : Countable ((RationalGeneralLinear k r).subgroupOf (AdelicUpperUnipotent k r)) := ArtinGaloisProofs.a12_unimod.countable_rational_unitriangular
  rw [eq_principalAdeles_toAddSubgroup] at hD
  have q1 : Measure.QuasiMeasurePreserving (fun z : (AdelicUpperUnipotent k r × AdelicUpperUnipotent k r) × (UnipotentPosition N r → RamanujanSelberg.Ad k) => z.1.1)
      (lam g N r) (g.Z r).μU := Measure.quasiMeasurePreserving_fst.comp Measure.quasiMeasurePreserving_fst
  have q3 : Measure.QuasiMeasurePreserving (fun z : (AdelicUpperUnipotent k r × AdelicUpperUnipotent k r) × (UnipotentPosition N r → RamanujanSelberg.Ad k) => z.1.2)
      (lam g N r) (g.Z r).μU := Measure.quasiMeasurePreserving_snd.comp Measure.quasiMeasurePreserving_fst
  have q2 : Measure.QuasiMeasurePreserving (fun z : (AdelicUpperUnipotent k r × AdelicUpperUnipotent k r) × (UnipotentPosition N r → RamanujanSelberg.Ad k) => z.2)
      (lam g N r) (Measure.pi fun _ => g.μ) := Measure.quasiMeasurePreserving_snd
  have C1 := q1.ae (g.Z r).fdU.ae_covers
  have C3 := q3.ae (g.Z r).fdU.ae_covers
  have CY : ∀ᵐ z ∂(lam g N r), ∀ a : (RationalGeneralLinear k r).subgroupOf (AdelicUpperUnipotent k r) × (RationalGeneralLinear k r).subgroupOf (AdelicUpperUnipotent k r),
      ∃ w : UnipotentPosition N r → RamanujanSelberg.Ad k, (∀ q, w q ∈ PrincipalAdeles k) ∧ ∀ q, mulC w (Adj ((a.1 : AdelicUpperUnipotent k r), (a.2 : AdelicUpperUnipotent k r)) z.2) q ∈ D := by
    refine q2.ae (p := fun c => ∀ a : (RationalGeneralLinear k r).subgroupOf (AdelicUpperUnipotent k r) × (RationalGeneralLinear k r).subgroupOf (AdelicUpperUnipotent k r),
      ∃ w : UnipotentPosition N r → RamanujanSelberg.Ad k, (∀ q, w q ∈ PrincipalAdeles k) ∧ ∀ q, mulC w (Adj ((a.1 : AdelicUpperUnipotent k r), (a.2 : AdelicUpperUnipotent k r)) c) q ∈ D) ?_
    rw [ae_all_iff]; intro a
    exact (adj_mp hr g.μ _).quasiMeasurePreserving.ae (ae_exists_rational_translate_mem_box g.μ (PrincipalAdeles k) hD)
  have hL : ∀ᵐ z ∂(lam g N r), ∃ γ : (RationalGeneralLinear k N).subgroupOf (AdelicUpperUnipotent k N), γ • SemidirectMeasurableEquiv hr z ∈ SemidirectMeasurableEquiv hr '' ProductFundamentalDomain₂ g N r D := by
    filter_upwards [C1, C3, CY] with z h1 h3 hy
    obtain ⟨γ1, hγ1⟩ := h1
    obtain ⟨γ3, hγ3⟩ := h3
    obtain ⟨w, hw, hwD⟩ := hy (γ1, γ3)
    refine ⟨⟨Psi hr (((γ1 : AdelicUpperUnipotent k r), (γ3 : AdelicUpperUnipotent k r)), w), ?_⟩,
      ⟨(((γ1 : AdelicUpperUnipotent k r), (γ3 : AdelicUpperUnipotent k r)) * z.1, mulC w (Adj ((γ1 : AdelicUpperUnipotent k r), (γ3 : AdelicUpperUnipotent k r)) z.2)), ⟨⟨hγ1, hγ3⟩, hwD⟩, ?_⟩⟩
    · rw [Subgroup.mem_subgroupOf]
      exact semidirectMap_mem_rationalPoints hr (Subgroup.mem_subgroupOf.1 γ1.2) (Subgroup.mem_subgroupOf.1 γ3.2) hw
    · show Psi hr _ = Psi hr (((γ1 : AdelicUpperUnipotent k r), (γ3 : AdelicUpperUnipotent k r)), w) * Psi hr z
      rw [Psi_mul]
  exact ((MeasurePreserving.symm _ (measurePreserving_semidirectMeasurableEquiv g hr)).quasiMeasurePreserving.ae hL).mono fun u hu => by simpa using hu

set_option maxSynthPendingDepth 3 in
set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem E_null (hr : 2 * r < N) {D : Set (RamanujanSelberg.Ad k)} (hD : IsAddFundamentalDomain (kA k) D g.μ)
    (δ : (RationalGeneralLinear k N).subgroupOf (AdelicUpperUnipotent k N)) (hδ : δ ≠ 1) :
    nu g hr (SemidirectMeasurableEquiv hr '' ProductFundamentalDomain₂ g N r D ∩ δ • (SemidirectMeasurableEquiv hr '' ProductFundamentalDomain₂ g N r D)) = 0 := by
  haveI := (g.Z r).hU
  haveI := g.hμ.1
  haveI : SigmaFinite (g.Z r).μU := inferInstance
  haveI : SigmaFinite g.μ := inferInstance
  rw [eq_principalAdeles_toAddSubgroup] at hD
  have q1 : Measure.QuasiMeasurePreserving (fun z : (AdelicUpperUnipotent k r × AdelicUpperUnipotent k r) × (UnipotentPosition N r → RamanujanSelberg.Ad k) => z.1.1)
      (lam g N r) (g.Z r).μU := Measure.quasiMeasurePreserving_fst.comp Measure.quasiMeasurePreserving_fst
  have q3 : Measure.QuasiMeasurePreserving (fun z : (AdelicUpperUnipotent k r × AdelicUpperUnipotent k r) × (UnipotentPosition N r → RamanujanSelberg.Ad k) => z.1.2)
      (lam g N r) (g.Z r).μU := Measure.quasiMeasurePreserving_snd.comp Measure.quasiMeasurePreserving_fst
  have q2 : Measure.QuasiMeasurePreserving (fun z : (AdelicUpperUnipotent k r × AdelicUpperUnipotent k r) × (UnipotentPosition N r → RamanujanSelberg.Ad k) => z.2)
      (lam g N r) (Measure.pi fun _ => g.μ) := Measure.quasiMeasurePreserving_snd
  rw [nu, MeasurableEquiv.map_apply]
  obtain ⟨⟨a, w⟩, hdw⟩ : ∃ z, SemidirectCoordinates₂ hr ((δ⁻¹ : (RationalGeneralLinear k N).subgroupOf (AdelicUpperUnipotent k N)) : AdelicUpperUnipotent k N) = z := ⟨_, rfl⟩
  have hδv : ((δ⁻¹ : (RationalGeneralLinear k N).subgroupOf (AdelicUpperUnipotent k N)) : AdelicUpperUnipotent k N) = Psi hr (a, w) := by rw [← hdw, Psi_Pinv_eq_self]
  have key : SemidirectMeasurableEquiv hr ⁻¹' (SemidirectMeasurableEquiv hr '' ProductFundamentalDomain₂ g N r D ∩ δ • (SemidirectMeasurableEquiv hr '' ProductFundamentalDomain₂ g N r D)) ⊆
      {z | z ∈ ProductFundamentalDomain₂ g N r D ∧ (a * z.1, mulC w (Adj a z.2)) ∈ ProductFundamentalDomain₂ g N r D} := by
    rintro z ⟨h1, h2⟩
    have inj : Function.Injective (SemidirectMeasurableEquiv (k := k) hr) := (SemidirectMeasurableEquiv hr).injective
    refine ⟨inj.mem_set_image.1 h1, ?_⟩
    rw [Set.mem_smul_set_iff_inv_smul_mem] at h2
    have e : δ⁻¹ • SemidirectMeasurableEquiv hr z = SemidirectMeasurableEquiv hr (a * z.1, mulC w (Adj a z.2)) := by
      show ((δ⁻¹ : (RationalGeneralLinear k N).subgroupOf (AdelicUpperUnipotent k N)) : AdelicUpperUnipotent k N) * Psi hr z = Psi hr _
      rw [hδv, Psi_mul]
    rw [e] at h2
    exact inj.mem_set_image.1 h2
  refine measure_mono_null key ?_
  have hrat : ∀ i j, ((((δ⁻¹ : (RationalGeneralLinear k N).subgroupOf (AdelicUpperUnipotent k N)) : AdelicUpperUnipotent k N) : RamanujanSelberg.G k N) :
      Matrix (Fin N) (Fin N) (RamanujanSelberg.Ad k)) i j ∈ PrincipalAdeles k :=
    (mem_rationalPoints_iff_entries_principal _).1 (Subgroup.mem_subgroupOf.1 (δ⁻¹).2)
  by_cases ha1 : a.1 = 1
  · by_cases ha3 : a.2 = 1
    · have ha : a = 1 := Prod.ext ha1 ha3
      subst ha
      have hw : ∀ q, w q ∈ PrincipalAdeles k := fun q => by
        have := hrat q.1.1 q.1.2
        rw [hδv, Psi_val] at this
        simpa [blockDiagonalMatrix_one₂, yP_apply_position] using this
      have hw0 : w ≠ 0 := by
        rintro rfl
        apply hδ
        have : ((δ⁻¹ : (RationalGeneralLinear k N).subgroupOf (AdelicUpperUnipotent k N)) : AdelicUpperUnipotent k N) = 1 := by rw [hδv, Psi_one]
        exact inv_eq_one.1 (Subtype.ext this)
      have hn := measure_box_inter_rational_translate_eq_zero g.μ (PrincipalAdeles k) hD hw hw0
      refine measure_mono_null (fun z hz => ?_) (q2.preimage_null hn)
      simp only [adj_one] at hz
      exact ⟨hz.1.2, hz.2.2⟩
    · have hm : (a.2 : RamanujanSelberg.G k r) ∈ RationalGeneralLinear k r := by
        rw [mem_rationalPoints_iff_entries_principal]; intro i j
        have := hrat (e3 hr i) (e3 hr j); rw [hδv, Psi_e3] at this; exact this
      let β : (RationalGeneralLinear k r).subgroupOf (AdelicUpperUnipotent k r) := ⟨a.2, Subgroup.mem_subgroupOf.2 hm⟩
      have hβ : β⁻¹ ≠ 1 := by
        intro h; apply ha3; exact congrArg Subtype.val (inv_eq_one.1 h)
      have hn : (g.Z r).μU ((β⁻¹ • (g.Z r).DU) ∩ ((1 : (RationalGeneralLinear k r).subgroupOf (AdelicUpperUnipotent k r)) • (g.Z r).DU)) = 0 :=
        (g.Z r).fdU.aedisjoint hβ
      rw [one_smul] at hn
      refine measure_mono_null (fun z hz => ?_) (q3.preimage_null hn)
      refine ⟨?_, hz.1.1.2⟩
      rw [Set.mem_smul_set_iff_inv_smul_mem, inv_inv]; exact hz.2.1.2
  · have hm : (a.1 : RamanujanSelberg.G k r) ∈ RationalGeneralLinear k r := by
      rw [mem_rationalPoints_iff_entries_principal]; intro i j
      have := hrat (e1 hr i) (e1 hr j); rw [hδv, Psi_e1] at this; exact this
    let β : (RationalGeneralLinear k r).subgroupOf (AdelicUpperUnipotent k r) := ⟨a.1, Subgroup.mem_subgroupOf.2 hm⟩
    have hβ : β⁻¹ ≠ 1 := by
      intro h; apply ha1; exact congrArg Subtype.val (inv_eq_one.1 h)
    have hn : (g.Z r).μU ((β⁻¹ • (g.Z r).DU) ∩ ((1 : (RationalGeneralLinear k r).subgroupOf (AdelicUpperUnipotent k r)) • (g.Z r).DU)) = 0 :=
      (g.Z r).fdU.aedisjoint hβ
    rw [one_smul] at hn
    refine measure_mono_null (fun z hz => ?_) (q1.preimage_null hn)
    refine ⟨?_, hz.1.1.1⟩
    rw [Set.mem_smul_set_iff_inv_smul_mem, inv_inv]; exact hz.2.1.1

end ArtinGaloisProofs.UnipotentMeasureDecomposition
