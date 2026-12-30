import Gln.ArtinConjecture.GaloisFields.LocalFields.InducedConductors.Exponents
import Gln.ArtinConjecture.GaloisFields.LFunctions.LocalConstants.InverseLFactorPolynomial
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.LocalGlobalCompatibility.EpsilonFromTrace
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.OperationsPreservation.InducedTraces
import Gln.ArtinConjecture.GaloisFields.LFunctions.FactorComparison.FamilyFactors
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.LocalParameters.WeilDeligneBasics
set_option autoImplicit false
open Matrix
open LocalCorrespondence LocalCorrespondence.LF
open LocalCorrespondence.LocalFieldBasicFacts (twistWeilDeligne₂)
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.e_s4
variable {x : LocalCorrespondence.LF} {n m m' l l' k : ℕ}

theorem rho_norm_twist_apply (V : WD x n) (c : ℂ) (w : x.W) : (twistWeilDeligne₂ V c).ρ w = nrm c w • V.ρ w := rfl

theorem norm_character_zero (w : x.W) : nrm 0 w = 1 := by simp [nrm]

theorem nrm_add' (c s : ℂ) : (nrm c : x.W → ℂ) * nrm s = nrm (c + s) := by
  funext w
  simp [nrm, mul_add, Complex.cpow_add _ _ (LocalFieldBasicFacts.q_ne x)]

theorem nrm_frob {Φ : x.W} (hΦ : deg Φ = -1) (c : ℂ) (w : x.W) : nrm c w = nrm c Φ ^ (-deg w) := by
  simp only [nrm, hΦ]
  rw [← Complex.cpow_int_mul]
  push_cast
  ring_nf

theorem eig_basis {V : WD x n} (hV : V.Unr) {Φ : x.W} (hΦ : deg Φ = -1) :
    ∃ (b : Module.Basis (Fin n) ℂ (Fin n → ℂ)) (c : Fin n → ℂ), ∀ w i, V.ρ w *ᵥ b i = nrm (c i) w • b i := by
  set f : Module.End ℂ (Fin n → ℂ) := (V.ρ Φ).mulVecLin with hf
  have hI : DirectSum.IsInternal fun z : ℂ => Module.End.eigenspace f z :=
    (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).2
      ⟨Module.End.eigenspaces_iSupIndep f, (V.ss Φ).iSup_eigenspace_eq_top⟩
  let bb := hI.collectedBasis fun z => Module.finBasis ℂ (Module.End.eigenspace f z)
  let e := bb.indexEquiv (Pi.basisFun ℂ (Fin n))
  let b := bb.reindex e
  let z : Fin n → ℂ := fun i => (e.symm i).1
  have hb : ∀ i, b i ∈ Module.End.eigenspace f (z i) := fun i => by
    rw [show b i = bb (e.symm i) from bb.reindex_apply e i]
    exact hI.collectedBasis_mem _ _
  have hz : ∀ i, z i ≠ 0 := fun i h0 => b.ne_zero i (by
    have h1 := Module.End.mem_eigenspace_iff.1 (hb i)
    rw [h0, zero_smul] at h1
    have e1 : V.ρ Φ⁻¹ *ᵥ (V.ρ Φ *ᵥ b i) = b i := by
      rw [Matrix.mulVec_mulVec, ← map_mul, inv_mul_cancel, map_one, Matrix.one_mulVec]
    rw [show V.ρ Φ *ᵥ b i = 0 from h1, Matrix.mulVec_zero] at e1
    exact e1.symm)
  refine ⟨b, fun i => Complex.log (z i)⁻¹ / (ArtinGaloisProofs.ConductorExponentInduction.lq x : ℂ), fun w i => ?_⟩
  have := ((ArtinGaloisProofs.UnramifiedTensorGaloisPlaces.eig_eq hV.2 hΦ (Units.mk0 _ (hz i))).symm ▸ hb i : b i ∈ ⨅ w, LinearMap.ker
    (V.ρ w - (ArtinGaloisProofs.UnramifiedTensorGaloisPlaces.unramifiedQuasiCharacter x (Units.mk0 _ (hz i)) w : ℂ) • (1 : LocalCorrespondence.Mat n)).mulVecLin)
  have h1 := (Submodule.mem_iInf _).1 this w
  simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.sub_mulVec, Matrix.smul_mulVec,
    Matrix.one_mulVec, sub_eq_zero] at h1
  have hl : (ArtinGaloisProofs.ConductorExponentInduction.lq x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (ArtinGaloisProofs.ConductorExponentInduction.lq_pos x).ne'
  rw [h1, ArtinGaloisProofs.ConductorExponentInduction.nrm_exp, show (ArtinGaloisProofs.ConductorExponentInduction.lq x : ℂ) * (deg w * (Complex.log (z i)⁻¹ / (ArtinGaloisProofs.ConductorExponentInduction.lq x : ℂ))) =
    (deg w : ℂ) * Complex.log (z i)⁻¹ by field_simp, Complex.exp_int_mul, Complex.exp_log (inv_ne_zero (hz i))]
  simp [ArtinGaloisProofs.UnramifiedTensorGaloisPlaces.unramifiedQuasiCharacter]

theorem split {V : WD x n} (hV : V.Unr) {Φ : x.W} (hΦ : deg Φ = -1) :
    ∃ c : Fin n → ℂ, ∀ (m l : ℕ) (X : WD x m) (U : WD x l), V.IsTensorProductWD X U →
      WD.IsSum (fun i => twistWeilDeligne₂ X (c i)) 0 U := by
  obtain ⟨b, c, hb⟩ := eig_basis hV hΦ
  refine ⟨c, fun m l X U h => ?_⟩
  obtain ⟨hl, t, hsp, ht⟩ := h
  refine ⟨by simp [hl], fun i => LinearMap.toMatrix' (t (b i)), eq_top_iff.2 ?_, fun i => ⟨?_, fun w => ?_⟩⟩
  · rw [← hsp, Submodule.span_le]
    rintro y ⟨u, v, rfl⟩
    rw [← b.sum_repr u, map_sum, LinearMap.sum_apply]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [map_smul, LinearMap.smul_apply]
    exact Submodule.smul_mem _ _ (Submodule.mem_iSup_of_mem i ⟨v, by simp [LinearMap.toMatrix'_mulVec]⟩)
  · refine Matrix.ext_of_mulVec_single fun j => ?_
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, LinearMap.toMatrix'_mulVec, LinearMap.toMatrix'_mulVec,
      (ht _ _).1, hV.1, Matrix.zero_mulVec, map_zero, LinearMap.zero_apply, zero_add]
    rfl
  · refine Matrix.ext_of_mulVec_single fun j => ?_
    rw [← Matrix.mulVec_mulVec, LinearMap.toMatrix'_mulVec, ((ht _ _).2 w), hb w i, map_smul, LinearMap.smul_apply]
    rw [Pi.zero_apply, norm_character_zero, one_smul, rho_norm_twist_apply, ← Matrix.mulVec_mulVec, LinearMap.toMatrix'_mulVec,
      Matrix.smul_mulVec, map_smul]

theorem detOn_sum {d : Fin k → ℕ} {U : ∀ i, WD x (d i)} {V : WD x n}
    (ψ : (∀ i, Fin (d i) → ℂ) ≃ₗ[ℂ] (Fin n → ℂ)) (A : Mat n) (B : ∀ i, Mat (d i))
    (S : Submodule ℂ (Fin n → ℂ)) (T : ∀ i, Submodule ℂ (Fin (d i) → ℂ))
    (hm : ∀ c, ψ c ∈ S ↔ ∀ i, c i ∈ T i) (hA : ∀ c, A *ᵥ ψ c = ψ fun i => B i *ᵥ c i)
    (hT : ∀ i, ∀ a ∈ T i, (B i).mulVecLin a ∈ T i) : detOn A S = ∏ i, detOn (B i) (T i) := by
  have hS : ∀ a ∈ S, A.mulVecLin a ∈ S := by
    intro a ha
    obtain ⟨c, rfl⟩ := ψ.surjective a
    rw [Matrix.mulVecLin_apply, hA]
    exact (hm _).2 fun i => hT i _ ((hm c).1 ha i)
  let E : (∀ i, T i) ≃ₗ[ℂ] S :=
    { toFun := fun c => ⟨ψ fun i => (c i).1, (hm _).2 fun i => (c i).2⟩
      map_add' := fun a b => Subtype.ext (map_add ψ (fun i => (a i).1) fun i => (b i).1)
      map_smul' := fun z a => Subtype.ext (map_smul ψ z fun i => (a i).1)
      invFun := fun a i => ⟨ψ.symm a.1 i, (hm (ψ.symm a.1)).1 (by rw [LinearEquiv.apply_symm_apply]; exact a.2) i⟩
      left_inv := fun c => by
        funext i
        exact Subtype.ext (congrFun (ψ.symm_apply_apply fun i => (c i).1) i)
      right_inv := fun a => Subtype.ext (ψ.apply_symm_apply a.1) }
  simp only [detOn]
  rw [dif_pos hS]
  refine Eq.trans ?_ ((ArtinGaloisProofs.e_loc3.det_pi_comp_proj₂ fun i => (B i).mulVecLin.restrict (hT i)).trans
    (Finset.prod_congr rfl fun i _ => by rw [dif_pos (hT i)]))
  rw [← LinearMap.det_conj (LinearMap.pi _) E]
  congr 1
  refine LinearMap.ext fun a => Subtype.ext ?_
  show A *ᵥ a.1 = ψ fun i => B i *ᵥ ψ.symm a.1 i
  conv_lhs => rw [← ψ.apply_symm_apply a.1]
  exact hA _

theorem eps_isSum {a : ArtinMapFamily} {ε : EpsilonFactorFunction} (hE : IsEps a ε) (D : Ms x) {Φ : x.W} {d : Fin k → ℕ}
    {U : ∀ i, WD x (d i)} {V : WD x n} (h : WD.IsSum U 0 V) (hR : V.tr = ∑ i, (U i).tr) (s : ℂ) :
    V.eps ε Φ D.ψ s = ∏ i, (U i).eps ε Φ D.ψ s := by
  obtain ⟨ψ, hN, hρ⟩ := ArtinGaloisProofs.e_loc3.sum_equiv h
  have hi : ∀ c, ψ c ∈ V.inv ↔ ∀ i, c i ∈ (U i).inv := fun c => by
    simp only [WD.inv, Submodule.mem_iInf, LinearMap.mem_ker, Matrix.mulVecLin_apply,
      Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero, hρ, ψ.injective.eq_iff, funext_iff (g := c)]
    exact ⟨fun h i w hw => h w hw i, fun h w hw i => h i w hw⟩
  have hn : ∀ c, ψ c ∈ V.inertiaInvariantsKerMonodromy ↔ ∀ i, c i ∈ (U i).inertiaInvariantsKerMonodromy := fun c => by
    simp only [WD.inertiaInvariantsKerMonodromy, Submodule.mem_inf, hi, LinearMap.mem_ker, Matrix.mulVecLin_apply, hN,
      map_eq_zero_iff ψ ψ.injective, funext_iff (f := fun i => (U i).N *ᵥ c i), Pi.zero_apply, ← forall_and]
  have hA : ∀ c, (-(x.q : ℂ) ^ (-s) • V.ρ Φ) *ᵥ ψ c = ψ fun i => (-(x.q : ℂ) ^ (-s) • (U i).ρ Φ) *ᵥ c i := fun c => by
    rw [Matrix.smul_mulVec, hρ, ← map_smul]
    congr 1
    funext i
    simp [Matrix.smul_mulVec, Matrix.neg_mulVec]
  have s1 := detOn_sum (U := U) (V := V) ψ _ _ _ _ hi hA fun i a ha => by
    rw [Matrix.mulVecLin_apply, Matrix.smul_mulVec]
    exact Submodule.smul_mem _ _ (ArtinGaloisProofs.ConductorExponentInduction.inv_stable (U i) Φ a ha)
  have s2 := detOn_sum (U := U) (V := V) ψ _ _ _ _ hn hA fun i a ha => by
    rw [Matrix.mulVecLin_apply, Matrix.smul_mulVec]
    exact Submodule.smul_mem _ _ (ArtinGaloisProofs.ConductorExponentInduction.invN_stable (U i) Φ a ha)
  have s3 := ArtinGaloisProofs.ConductorExponentInduction.eps_sum hE D (fun i => twistWeilDeligne₂ (U i) s) (twistWeilDeligne₂ V s) (by
    simp only [LocalFieldBasicFacts.tr_tw, hR, Finset.sum_mul])
  simp only [LocalFieldBasicFacts.tr_tw] at s3
  simp only [WD.eps, s1, s2, s3, Finset.prod_div_distrib, Finset.prod_mul_distrib]

theorem twist_local_factors_shift (ε : EpsilonFactorFunction) (D : Ms x) {Φ : x.W} (hΦ : deg Φ = -1) (X : WD x n) (c s : ℂ) :
    (twistWeilDeligne₂ X c).WeilDeligneLFactorInv Φ s = X.WeilDeligneLFactorInv Φ (s + c) ∧ (twistWeilDeligne₂ X c).eps ε Φ D.ψ s = X.eps ε Φ D.ψ (s + c) := by
  have hi : (twistWeilDeligne₂ X c).inv = X.inv := by
    simp only [WD.inv]
    refine iInf_congr fun w => iInf_congr fun hw => ?_
    rw [rho_norm_twist_apply, ArtinGaloisProofs.e_comp.nrm_zero _ hw, one_smul]
  have hn : (twistWeilDeligne₂ X c).inertiaInvariantsKerMonodromy = X.inertiaInvariantsKerMonodromy := by simp only [WD.inertiaInvariantsKerMonodromy, hi]; rfl
  have hq : (x.q : ℂ) ^ (-s) • (twistWeilDeligne₂ X c).ρ Φ = (x.q : ℂ) ^ (-(s + c)) • X.ρ Φ := by
    rw [rho_norm_twist_apply, smul_smul, neg_add, Complex.cpow_add _ _ (LocalFieldBasicFacts.q_ne x)]
    congr 2
    simp [nrm, hΦ]
  refine ⟨?_, ?_⟩
  · simp only [WD.WeilDeligneLFactorInv, hn, hq]
  · simp only [WD.eps, hi, hn, neg_smul, hq, LocalFieldBasicFacts.tr_tw, mul_assoc, nrm_add', add_comm s c]

theorem tensor_unramified_local_factors_eq {a : ArtinMapFamily} {ε : EpsilonFactorFunction} (hE : IsEps a ε) (D : Ms x) {Φ : x.W} (hΦ : deg Φ = -1) {V : WD x n}
    (hV : V.Unr) {X : WD x m} {Y : WD x m'} {U : WD x l} {U' : WD x l'} (hU : V.IsTensorProductWD X U) (hU' : V.IsTensorProductWD Y U') :
    ((∀ s, X.WeilDeligneLFactorInv Φ s = Y.WeilDeligneLFactorInv Φ s) → ∀ s, U.WeilDeligneLFactorInv Φ s = U'.WeilDeligneLFactorInv Φ s) ∧
    ((∀ s, X.eps ε Φ D.ψ s = Y.eps ε Φ D.ψ s) → ∀ s, U.eps ε Φ D.ψ s = U'.eps ε Φ D.ψ s) := by
  obtain ⟨c, hc⟩ := split hV hΦ
  have h := hc _ _ _ _ hU
  have h' := hc _ _ _ _ hU'
  refine ⟨fun e s => ?_, fun e s => ?_⟩
  · rw [ArtinGaloisProofs.e_loc3.inverse_lFactor_directSum _ _ h, ArtinGaloisProofs.e_loc3.inverse_lFactor_directSum _ _ h']
    simp only [(twist_local_factors_shift ε D hΦ _ _ _).1, e]
  · rw [eps_isSum hE D h ?_ s, eps_isSum hE D h' ?_ s]
    · simp only [(twist_local_factors_shift ε D hΦ _ _ _).2, e]
    · exact (ArtinGaloisProofs.e_ranks.tr_sum h').2.trans (Finset.sum_congr rfl fun i _ => funext fun w => by simp [norm_character_zero])
    · exact (ArtinGaloisProofs.e_ranks.tr_sum h).2.trans (Finset.sum_congr rfl fun i _ => funext fun w => by simp [norm_character_zero])

theorem unr_tr_eq {V : WD x n} {U : WD x m} (hV : V.Unr) (hU : U.Unr) {Φ : x.W} (hΦ : deg Φ = -1)
    (h : (V.ρ Φ).charpoly.roots = (U.ρ Φ).charpoly.roots) : V.tr = U.tr := by
  obtain ⟨κ, _, c, -, hc⟩ := ArtinGaloisProofs.ConductorExponentInduction.unr_tr hV.2 hΦ
  obtain ⟨κ', _, c', -, hc'⟩ := ArtinGaloisProofs.ConductorExponentInduction.unr_tr hU.2 hΦ
  have key : (Finset.univ.val.map fun i => nrm (c i) Φ) = Finset.univ.val.map fun i => nrm (c' i) Φ := by
    refine ArtinGaloisProofs.WeakTransferDataEquality.eq_of_ps ?_ ?_ fun j _ => ?_
    · simp [LocalFieldBasicFacts.nrm_ne]
    · simp [LocalFieldBasicFacts.nrm_ne]
    · have hw : deg (Φ ^ j) = -(j : ℤ) := by rw [ArtinGaloisProofs.SmallnessUnderOperations.deg_pow, hΦ]; ring
      have e := ArtinGaloisProofs.e_comp.unr_tr hV hΦ hw
      rw [h, ← ArtinGaloisProofs.e_comp.unr_tr hU hΦ hw, hc, hc'] at e
      simpa [ArtinGalois.Pair.ps, Finset.sum_apply, nrm_frob hΦ _ (Φ ^ j), hw, Function.comp_def] using e
  funext w
  rw [hc, hc']
  have := congrArg (fun M : Multiset ℂ => (M.map fun z => z ^ (-deg w)).sum) key
  simpa [Finset.sum_apply, Multiset.map_map, Function.comp_def, nrm_frob hΦ _ w] using this

end ArtinGaloisProofs.e_s4
