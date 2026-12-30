import Gln.Functoriality.SmallRank.GaloisRepresentations.SerreConjecture.Polarization
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalGlobalCompatibility.MonodromyDefs
import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingAnyWeight.InducedWeights
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphyLifting.MonodromyCompatibility.SelfDualTraceIdentity
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HarrisFields Fil
open AutomorphyLifting.E (IsAttachedHalfExponent hf)
open AutomorphyLifting.E.HalfExponentFrobenius (half_id half_ne)
variable {l n : ℕ} [Fact l.Prime]
theorem tr_self (gl : BaseChangeAndInduction.Glob) {K : Fld} [NumberField K] {a : Cusp K (Fin n)} (hn : 0 < n) (hd : a.dual = a)
    {ι : Ql l ≃+* ℂ} {R : Rep n (Ol l)} (h : IsAttachedHalfExponent a ι (hf n) R) :
    ∀ g ∈ Gal K, eps l g ^ (n - 1) * (gen R g).val.trace = (gen R g⁻¹).val.trace := by
  obtain ⟨rr, -, f⟩ := AutomorphyLifting.E.HalfExponentFrobenius.isAttachedHalfExponent_iff_hasFr.1 h
  have A5 := AutomorphicRepresentationsGL.GaloisRepresentationBasics.cof_ae inferInstance (BaseChangeAndInduction.ae_dual gl {AutomorphicTensorProduct.cf a hn})
  have key5 : ∀ v : AutomorphicTensorProduct.Pl K, AutomorphicTensorProduct.satI (AutomorphicTensorProduct.dualI {AutomorphicTensorProduct.cf a hn}) v = (AutomorphicTensorProduct.satI {AutomorphicTensorProduct.cf a hn} v).map (·⁻¹) →
      AutomorphicTensorProduct.sat (a.dual.loc v) = (AutomorphicTensorProduct.sat (a.loc v)).map (·⁻¹) := by
    intro v h; simpa [AutomorphicTensorProduct.satI, AutomorphicTensorProduct.dualI] using h
  intro g hg
  refine AutomorphicRepresentationsGL.GaloisRepresentationBasics.dense_frob ka.cheb inferInstance
    (f := fun g => eps l g ^ (n - 1) * (gen R g).val.trace) (f' := fun g => (gen R g⁻¹).val.trace)
    (((GaloisComparison.eps_cont l).continuousOn.pow _).mul (continuous_id.matrix_trace.comp_continuousOn (AutomorphicRepresentationsGL.isRep_genericFibre rr).2))
    (continuous_id.matrix_trace.comp_continuousOn ((AutomorphicRepresentationsGL.isRep_genericFibre rr).2.comp continuous_inv.continuousOn
      fun g hg => inv_mem hg)) ?_ hg
  refine AutomorphicRepresentationsGL.GaloisRepresentationBasics.ae_mono (AutomorphicRepresentationsGL.GaloisRepresentationBasics.ae_and (AutomorphicRepresentationsGL.GaloisRepresentationBasics.ae_and f A5) (AutomorphicRepresentationsGL.GaloisRepresentationBasics.ae_l (l := l))) fun P m H φ hφ => ?_
  obtain ⟨⟨⟨-, f1⟩, a5⟩, nl⟩ := H
  have e5 := key5 _ (a5 m)
  rw [hd] at e5
  have g1 := f1 φ hφ
  have t2 := ka.trace_pow_eq_sum_of_charpoly ι.toRingHom g1 1
  rw [← Matrix.charpoly_map] at g1
  have hi : ((gen R φ⁻¹).val.map ι) * ((gen R φ).val.map ι) = 1 := by
    rw [← Matrix.map_mul, ← Units.val_mul, ← rr.1.gen _ (inv_mem hφ.1) _ hφ.1, inv_mul_cancel,
      (rr.1.gen).one, Units.val_one, Matrix.map_one _ (map_zero _) (map_one _)]
  have t1 := ka.tr_pol (AutomorphicRepresentationsGL.GaloisRepresentationBasics.charpoly_inv₂ g1 hi) 1
  have hw : φ⁻¹ ∈ WeilDeligneTheory.WW K P := inv_mem (WeilDeligneTheory.mem_weilGroup_of_isFrob hφ)
  have ep : eps l φ⁻¹ = ((GaloisComparison.qq K P : Ql l))⁻¹ := by
    rw [WeilDeligneTheory.eps_W nl hw, WeilDeligneTheory.deg_inv (WeilDeligneTheory.mem_weilGroup_of_isFrob hφ), WeilDeligneTheory.deg_frob hφ, zpow_neg_one]
  have q0 : (GaloisComparison.qq K P : ℂ) ≠ 0 := by exact_mod_cast (zero_lt_one.trans (WeilDeligneTheory.one_lt_residueCard₁₃ K P)).ne'
  simp only [AutomorphyLifting.E.HalfExponentFrobenius.tF, m, dite_true, pow_one] at t1 t2
  rw [e5] at t2
  have t3 : ι.toRingHom (gen R φ).val.trace = ((gen R φ).val.map ι).trace := by
    rw [AddMonoidHom.map_trace]
    rfl
  apply ι.injective
  show ι (eps l φ⁻¹ ^ (n - 1) * (gen R φ⁻¹).val.trace) = ι (gen R φ⁻¹⁻¹).val.trace
  rw [inv_inv, map_mul, map_pow, ep, map_inv₀, map_natCast]
  change _ * ι.toRingHom _ = ι.toRingHom _
  rw [t2, t3, t1]
  simp only [Multiset.map_map, Function.comp_def]
  rw [← Multiset.sum_map_mul_left]
  refine congrArg _ (Multiset.map_congr rfl fun x _ => ?_)
  have e := half_id q0 (n - 1) x
  rw [← e, inv_pow, mul_comm ((_ : ℂ)⁻¹) (_ * (_ : ℂ) ^ (n - 1)), mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ q0), mul_one]
end AutomorphyLifting.MonodromyCompatibility.SelfDualTraceIdentity
end
end
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphyLifting.MonodromyCompatibility.SelfDualFormSymmetry
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HarrisFields Fil
open AutomorphyLifting.E (IsAttachedHalfExponent hf)
variable {l : ℕ} [Fact l.Prime]
theorem rel {M Mi X Xi : Matrix (Fin 3) (Fin 3) (Ql l)} {t : Ql l} (h1 : Mi * M = 1) (h2 : X * Xi = 1)
    (h3 : Xi * X = 1) (h : X * (t • Miᵀ) = M * X) : Mᵀ * Xi * M = t • Xi := by
  have a : t • Miᵀ * Xi = Xi * M := by
    calc t • Miᵀ * Xi = Xi * (X * (t • Miᵀ)) * Xi := by
            rw [← Matrix.mul_assoc, h3, Matrix.one_mul]
      _ = Xi * M := by rw [h, ← Matrix.mul_assoc, Matrix.mul_assoc _ X, h2, Matrix.mul_one]
  have b : Mᵀ * Miᵀ = 1 := by rw [← Matrix.transpose_mul, h1, Matrix.transpose_one]
  calc Mᵀ * Xi * M = Mᵀ * (Xi * M) := Matrix.mul_assoc _ _ _
    _ = Mᵀ * (t • Miᵀ * Xi) := by rw [a]
    _ = t • Xi := by rw [Matrix.smul_mul, Matrix.mul_smul, ← Matrix.mul_assoc, b, Matrix.one_mul]
theorem det_skew {A : Matrix (Fin 3) (Fin 3) (Ql l)} (h : Aᵀ = -A) : A.det = 0 := by
  have e := Matrix.det_transpose A
  rw [h, Matrix.det_neg] at e
  simp at e
  have : (2 : Ql l) * A.det = 0 := by linear_combination -e
  exact (mul_eq_zero.1 this).resolve_left two_ne_zero
theorem sdJ (gl : BaseChangeAndInduction.Glob) : OrthogonalMonodromyRank.SdJ := by
  intro l _ ι π r hR hA hB
  have hirr : Irr (Gal π.k) (gen r) := (TensorProductLifting.irr_gen hB.1).mono inf_le_left
  have rr : IsRep (Gal π.k) r := hA.1.1
  have tri := SelfDualTraceIdentity.tr_self gl (K := π.k) (a := π.π) (by norm_num : 0 < 3) hR.2.2 hA.1
  have hR' := AutomorphyLifting.X.FillerWeightsOnCMType.gen_hom rr.1
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = PolarisedDeformation.hu.te l (-((3 - 1 : ℕ) : ℤ)) := ⟨_, rfl⟩
  have hc : ∀ g, eps l g ^ (3 - 1) * ((θ g : Ol l) : Ql l) = 1 := fun g => hθ ▸ PolarisedDeformation.hu.eps_pow_mul_te_neg (3 - 1) g
  have ht : ∀ g, ((θ g : Ol l) : Ql l) ≠ 0 := fun g => right_ne_zero_of_mul_eq_one (hc g)
  have hBh : IsHom (Gal π.k) (gen (TensorProductLifting.tw (LocalLiftingRing.dual r) θ)) := fun a ha b hb => Units.ext (by
    have e : θ (a * b) = θ a * θ b := (hθ ▸ PolarisedDeformation.hf.isCh_te (Gal π.k) _ : TensorProductLifting.IsCh (Gal π.k) θ).1 a ha b hb
    rw [Units.val_mul, AutomorphyLifting.X.FillerWeightsOnCMType.twistedDual_val₂, AutomorphyLifting.X.FillerWeightsOnCMType.twistedDual_val₂, AutomorphyLifting.X.FillerWeightsOnCMType.twistedDual_val₂, hR' a ha b hb, mul_inv_rev,
      Units.val_mul, Matrix.transpose_mul, smul_mul_smul_comm, e]
    simp)
  have iB : Irr (Gal π.k) (gen (TensorProductLifting.tw (LocalLiftingRing.dual r) θ)) :=
    AutomorphyLifting.X.FillerWeightsOnCMType.irreducible_twistedDual hR' ht (fun g _ => AutomorphyLifting.X.FillerWeightsOnCMType.twistedDual_val₂ r θ g) hirr
  have tr : ∀ g ∈ Gal π.k, (gen (TensorProductLifting.tw (LocalLiftingRing.dual r) θ) g).val.trace = (gen r g).val.trace := fun g hg => by
    rw [AutomorphyLifting.X.FillerWeightsOnCMType.twistedDual_val₂, Matrix.trace_smul, Matrix.trace_transpose, ← AutomorphyLifting.X.FillerWeightsOnCMType.hom_inv' hR' hg, ← tri g hg,
      smul_eq_mul, ← mul_assoc, mul_comm ((θ g : Ol l) : Ql l), hc g, one_mul]
  have ss : ∀ {A : Rep 3 (Ql l)} (h : IsHom (Gal π.k) A), AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal π.k) A → AutomorphicRepresentationsGL.GaloisRepresentationBasics.IsSemisimpleMatrixRep (AutomorphicRepresentationsGL.GaloisRepresentationBasics.toH h) :=
    fun h s U hU => (s U fun g hg => hU ⟨g, hg⟩).imp fun _ h => ⟨fun g => h.1 g g.2, h.2⟩
  obtain ⟨X, hX⟩ := AutomorphicRepresentationsGL.GaloisRepresentationBasics.brauer_nesbitt_semisimple₂ (ss hBh (AutomorphicRepresentationsGL.semisimple_of_irreducible₈ iB)) (ss hR' (AutomorphicRepresentationsGL.semisimple_of_irreducible₈ hirr))
    (funext fun g => tr g g.2)
  have hX' : ∀ g ∈ Gal π.k, X.val * (((θ g : Ol l) : Ql l) • ((gen r g)⁻¹).val.transpose) = (gen r g).val * X.val :=
    fun g hg => by
      have := hX ⟨g, hg⟩
      rw [← AutomorphyLifting.X.FillerWeightsOnCMType.twistedDual_val₂]
      simpa [AutomorphicRepresentationsGL.GaloisRepresentationBasics.toH] using this
  set J := (X⁻¹).val with hJd
  have hXJ : X.val * J = 1 := by rw [hJd, ← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hJX : J * X.val = 1 := by rw [hJd, ← Units.val_mul, inv_mul_cancel, Units.val_one]
  have inv : ∀ g ∈ Gal π.k, (gen r g).valᵀ * J * (gen r g).val = ((θ g : Ol l) : Ql l) • J := fun g hg =>
    rel (by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]) hXJ hJX (hX' g hg)
  have symm : Jᵀ = J := by
    by_contra hne
    set A := J - Jᵀ with hAd
    have hA0 : A ≠ 0 := fun h => hne (sub_eq_zero.1 h).symm
    have hAt : Aᵀ = -A := by rw [hAd, Matrix.transpose_sub, Matrix.transpose_transpose, neg_sub]
    obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 (det_skew hAt)
    have invA : ∀ g ∈ Gal π.k, (gen r g).valᵀ * A * (gen r g).val = ((θ g : Ol l) : Ql l) • A := fun g hg => by
      have e1 := inv g hg
      have e2 := congrArg Matrix.transpose e1
      simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_smul] at e2
      rw [hAd, Matrix.mul_sub, Matrix.sub_mul, e1, smul_sub, ← e2, Matrix.mul_assoc]
    have stab : ∀ g ∈ Gal π.k, ∀ w ∈ LinearMap.ker A.mulVecLin, (gen r g).val *ᵥ w ∈ LinearMap.ker A.mulVecLin := by
      intro g hg w hw
      simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hw ⊢
      have hdet : ((gen r g).valᵀ).det ≠ 0 := by
        rw [Matrix.det_transpose]; exact (gen r g).isUnit.map (Matrix.detMonoidHom) |>.ne_zero
      apply Matrix.eq_zero_of_mulVec_eq_zero hdet
      have sm : ∀ (c : Ql l) (B : Matrix (Fin 3) (Fin 3) (Ql l)) (u : Fin 3 → Ql l), (c • B) *ᵥ u = c • (B *ᵥ u) :=
        fun c B u => by ext i; simp [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, invA g hg, sm, hw, smul_zero]
    rcases hirr _ stab with h | h
    · have hv' : v ∈ LinearMap.ker A.mulVecLin := hv
      rw [h] at hv'
      exact hv0 ((Submodule.mem_bot _).1 hv')
    · apply hA0; ext i j
      have : Pi.single j 1 ∈ LinearMap.ker A.mulVecLin := h ▸ Submodule.mem_top
      simpa [Matrix.mulVec_single] using congrFun this i
  refine ⟨J, fun g => ((θ g : Ol l) : Ql l), symm, ?_, inv, fun P hP hlP g hg => ?_⟩
  · intro h0
    have := congrArg Matrix.det hXJ
    rw [Matrix.det_mul, h0, mul_zero, Matrix.det_one] at this
    exact zero_ne_one this
  · have e := hc g
    rw [PolarisedDeformation.quotientKrullDim.cyclotomic_eq_one_on_inertia hP hlP hg, one_pow, one_mul] at e
    exact e
end AutomorphyLifting.MonodromyCompatibility.SelfDualFormSymmetry
end
end
