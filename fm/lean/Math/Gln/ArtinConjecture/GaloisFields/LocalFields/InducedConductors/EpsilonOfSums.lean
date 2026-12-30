import Gln.ArtinConjecture.GaloisFields.LocalFields.InducedConductors.TwistsSumsInductions
set_option autoImplicit false
open scoped Classical
open Matrix Complex
noncomputable section
namespace ArtinGaloisProofs.ConductorExponentInduction
open LocalCorrespondence LocalCorrespondence.LF
open LocalCorrespondence.LocalFieldBasicFacts (twistWeilDeligne₂)

variable {x y : LocalCorrespondence.LF} {n m : ℕ}

theorem exists_additive_character_comp_trace (h : LocalCorrespondence.LLC) (e : Ext x y) (he : 0 < e.deg) (D : Ms x) :
    ∃ D' : Ms y, ∀ b, D'.ψ b = D.ψ (e.tr b) := by
  letI := e.f.toAlgebra
  haveI : CharZero x.K := charZero_of_injective_algebraMap (algebraMap x.F x.K).injective
  haveI : FiniteDimensional x.K y.K := Module.finite_of_finrank_pos he
  haveI : ContinuousSMul x.K y.K := continuousSMul_of_algebraMap _ _ e.cont
  let ψ' : AddChar y.K Circle := D.ψ.compAddMonoidHom (Algebra.trace x.K y.K).toAddMonoidHom
  have hc : Continuous ψ' := D.cont.comp (Algebra.trace x.K y.K).continuous_of_finiteDimensional
  have hne : ψ' ≠ 1 := by
    intro h1
    refine D.ne (DFunLike.ext _ _ fun a => ?_)
    obtain ⟨b, rfl⟩ := Algebra.trace_surjective x.K y.K a
    simpa [ψ'] using DFunLike.congr_fun h1 b
  obtain ⟨D', hD⟩ := (h.2.1.1 y).2.1 ψ' hc hne
  exact ⟨D', fun b => by rw [hD]; rfl⟩

theorem unr_tr {V : WD x n} (hV : V.inv = ⊤) {Φ : x.W} (hΦ : deg Φ = -1) :
    ∃ (κ : Type) (_ : Fintype κ) (c : κ → ℂ), Fintype.card κ = n ∧ V.tr = ∑ i, nrm (c i) := by
  set f : Module.End ℂ (Fin n → ℂ) := (V.ρ Φ).mulVecLin with hf
  set E := fun z : ℂ => Module.End.eigenspace f z
  let s : Finset ℂ := f.finite_hasEigenvalue.toFinset
  have hs : ∀ z, z ∉ s → E z = ⊥ := fun z hz => by
    simpa [s, Module.End.hasEigenvalue_iff] using hz
  have hz0 : ∀ z : s, (z : ℂ) ≠ 0 := by
    intro z hz
    have h1 : E z ≠ ⊥ := by
      have := z.2
      simpa [s, Module.End.hasEigenvalue_iff] using this
    refine h1 ((Submodule.eq_bot_iff _).2 fun a ha => ?_)
    rw [Module.End.mem_eigenspace_iff, hz, zero_smul] at ha
    have e : V.ρ Φ⁻¹ *ᵥ (V.ρ Φ *ᵥ a) = a := by
      rw [Matrix.mulVec_mulVec, ← map_mul, inv_mul_cancel, map_one, Matrix.one_mulVec]
    rw [show V.ρ Φ *ᵥ a = 0 from ha, Matrix.mulVec_zero] at e
    exact e.symm
  have htop : (⨆ z : s, E z) = ⊤ := by
    refine eq_top_iff.2 ?_
    rw [← (V.ss Φ).iSup_eigenspace_eq_top]
    refine iSup_le fun z => ?_
    by_cases hz : z ∈ s
    · exact le_iSup (fun z : s => E z) ⟨z, hz⟩
    · exact (hs z hz).trans_le bot_le
  have hI : DirectSum.IsInternal fun z : s => E z :=
    (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).2
      ⟨(Module.End.eigenspaces_iSupIndep f).comp Subtype.coe_injective, htop⟩
  let cz : s → ℂ := fun z => Complex.log (z : ℂ)⁻¹ / (lq x : ℂ)
  have hcz : ∀ (z : s) (w : x.W), nrm (cz z) w = (z : ℂ) ^ (-deg w) := by
    intro z w
    have hl : (lq x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (lq_pos x).ne'
    rw [nrm_exp, show (lq x : ℂ) * (deg w * cz z) = (deg w : ℂ) * Complex.log (z : ℂ)⁻¹ by simp only [cz]; field_simp,
      Complex.exp_int_mul, Complex.exp_log (inv_ne_zero (hz0 z)), _root_.inv_zpow, ← _root_.zpow_neg]
  have hact : ∀ (w : x.W) (z : s), ∀ a ∈ E z, (V.ρ w).mulVecLin a = nrm (cz z) w • a := by
    intro w z a ha
    have := ((ArtinGaloisProofs.UnramifiedTensorGaloisPlaces.eig_eq hV hΦ (Units.mk0 _ (hz0 z))).symm ▸ ha : a ∈ ⨅ w, LinearMap.ker
      (V.ρ w - (ArtinGaloisProofs.UnramifiedTensorGaloisPlaces.unramifiedQuasiCharacter x (Units.mk0 _ (hz0 z)) w : ℂ) • (1 : LocalCorrespondence.Mat n)).mulVecLin)
    have h1 := (Submodule.mem_iInf _).1 this w
    simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.sub_mulVec, Matrix.smul_mulVec,
      Matrix.one_mulVec, sub_eq_zero] at h1
    rw [Matrix.mulVecLin_apply, h1, hcz]
    simp [ArtinGaloisProofs.UnramifiedTensorGaloisPlaces.unramifiedQuasiCharacter]
  have htr : ∀ w, V.tr w = ∑ z : s, (Module.finrank ℂ (E z) : ℂ) * nrm (cz z) w := by
    intro w
    have hm : ∀ z : s, Set.MapsTo (V.ρ w).mulVecLin (E z) (E z) := fun z a ha => by
      rw [hact w z a ha]; exact Submodule.smul_mem _ _ ha
    have h := LinearMap.trace_eq_sum_trace_restrict hI hm
    have et : V.tr w = LinearMap.trace ℂ (Fin n → ℂ) (V.ρ w).mulVecLin :=
      (Matrix.trace_toLin'_eq (V.ρ w)).symm
    refine (et.trans h).trans (Finset.sum_congr rfl fun z _ => ?_)
    have : LinearMap.restrict _ (hm z) = nrm (cz z) w • (LinearMap.id : E z →ₗ[ℂ] E z) :=
      LinearMap.ext fun a => Subtype.ext (hact w z a.1 a.2)
    rw [this, map_smul, LinearMap.trace_id, smul_eq_mul, mul_comm]
  refine ⟨(z : s) × Fin (Module.finrank ℂ (E z)), inferInstance, fun p => cz p.1, ?_, ?_⟩
  · have h1 := htr 1
    simp only [WD.tr, map_one, Matrix.trace_one, Fintype.card_fin, LocalCorrespondence.LocalFieldBasicFacts.nrm_one, mul_one] at h1
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin]
    exact_mod_cast h1.symm
  · funext w
    rw [htr w, Finset.sum_apply, Fintype.sum_sigma]
    simp

theorem tr_mul_nrm_mul_nrm_eq_twWD_tr (V : WD x n) (a b : ℂ) : V.tr * nrm a * nrm b = (twistWeilDeligne₂ V (a + b)).tr := by
  rw [LocalCorrespondence.LocalFieldBasicFacts.tr_tw, nrm_add, mul_assoc]

variable {a : ArtinMapFamily} {ε : EpsilonFactorFunction}

theorem eps_sum (hE : IsEps a ε) (D : Ms x) {ι : Type} [Fintype ι] {d : ι → ℕ} (V : ∀ i, WD x (d i)) (U : WD x n)
    (h : U.tr = ∑ i, (V i).tr) : ε x D.ψ U.tr = ∏ i, ε x D.ψ (V i).tr := by
  suffices H : ∀ (s : Finset ι) (n : ℕ) (U : WD x n), U.tr = ∑ i ∈ s, (V i).tr →
      ε x D.ψ U.tr = ∏ i ∈ s, ε x D.ψ (V i).tr from H Finset.univ n U h
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro n U h
    simp only [Finset.sum_empty] at h
    have h1 := hE.add x D n n n U U U (by rw [h, add_zero])
    rw [Finset.prod_empty]
    exact mul_left_cancel₀ (hE.ne x D n U) (h1.symm.trans (mul_one _).symm)
  | insert i s hi ih =>
    intro n U h
    obtain ⟨W, -, hW⟩ := sum_ex (fun j : s => V j)
    have hW' : W.tr = ∑ j ∈ s, (V j).tr := hW.trans (Finset.sum_coe_sort s fun j => (V j).tr)
    rw [Finset.prod_insert hi, ← ih _ W hW']
    exact hE.add x D _ _ _ (V i) W U (by rw [h, Finset.sum_insert hi, hW'])

end ArtinGaloisProofs.ConductorExponentInduction
