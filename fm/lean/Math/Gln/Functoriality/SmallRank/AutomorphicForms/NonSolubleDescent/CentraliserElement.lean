import Mathlib.LinearAlgebra.Eigenspace.Zero
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.FieldTheory.Separable
import Gln.Functoriality.SmallRank.AutomorphicForms.NonSolubleDescent.TraceFunctionsOnWeilElements
import Gln.Functoriality.SmallRank.AutomorphicForms.BaseChangeGL1.StrongMultiplicityOne
import Gln.Functoriality.SmallRank.AutomorphicForms.CyclicBaseChange.TwistPoleCount
import Gln.Functoriality.SmallRank.TraceFormula.GeometricComparison.AdelicEmbedding
import Gln.Functoriality.SmallRank.TraceFormula.Globalisation.RationalPointsInSupport
import Gln.Functoriality.SmallRank.LocalFields.Completions.Extensions
import Gln.Functoriality.SmallRank.LFunctions.GammaFactors.ClassScalarProduct
import Gln.Functoriality.SmallRank.AutomorphicForms.WeakLifts.SatakeParameters
import Gln.Functoriality.SmallRank.AutomorphicForms.TensorProduct.LocalFactorsOnClasses
import Gln.Functoriality.SmallRank.AutomorphicForms.WeakLifts.EulerPolynomials
import Gln.Functoriality.SmallRank.NumberFields.PlacesInExtensions.Basic
import Gln.Functoriality.SmallRank.ClassFieldTheory.CyclicExtensions.KernelIndex
import Gln.Functoriality.SmallRank.AutomorphicForms.BaseChangeGL1.NormLift
import Gln.Functoriality.SmallRank.GaloisRepresentations.Automorphy.QuadraticDescent
section
open Polynomial Matrix
noncomputable section
namespace NonSolubleDescent.SimpleEigenvalueCentraliser
variable {E : Type} [Field E] {n : ℕ}
abbrev SquareMatrix₃ (E : Type) (n : ℕ) := Matrix (Fin n) (Fin n) E
theorem intertwine_aeval (D A A' : SquareMatrix₃ E n) (h : D * A = A' * D) (f : E[X]) : D * aeval A f = aeval A' f * D := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, mul_add, add_mul, hp, hq]
  | monomial k a =>
    have hk : D * A ^ k = A' ^ k * D := by
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ, ← mul_assoc, ih, mul_assoc, h, ← mul_assoc, ← pow_succ]
    simp only [aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, mul_smul_comm, hk]
theorem map_aeval (s : E →+* E) (A : SquareMatrix₃ E n) (f : E[X]) : (aeval A f).map s = aeval (A.map s) (f.map s) := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, Polynomial.map_add, Matrix.map_add s (map_add s), hp, hq]
  | monomial k a =>
    have hk : (A ^ k).map s = A.map s ^ k := (RingHom.map_pow s.mapMatrix A k)
    simp only [aeval_monomial, Polynomial.map_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
    ext i j
    simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul]
    rw [← hk]; rfl
theorem aeval_vec (A : SquareMatrix₃ E n) (r : E) (v : Fin n → E) (h : A *ᵥ v = r • v) (f : E[X]) :
    aeval A f *ᵥ v = f.eval r • v := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, add_mulVec, hp, hq, eval_add, add_smul]
  | monomial k a =>
    have hk : (A ^ k) *ᵥ v = r ^ k • v := by
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ, ← mulVec_mulVec, h, mulVec_smul, ih, pow_succ, smul_smul, mul_comm]
    simp only [aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, smul_mulVec, hk,
      eval_monomial, smul_smul]
theorem line (A : SquareMatrix₃ E n) (r : E) (v : Fin n → E) (hv : v ≠ 0) (h : A *ᵥ v = r • v)
    (hm : A.charpoly.rootMultiplicity r ≤ 1) (u : Fin n → E) (hu : A *ᵥ u = r • u) : ∃ c : E, c • v = u := by
  let φ : Module.End E (Fin n → E) := Matrix.toLin' A
  have hc : φ.charpoly = A.charpoly := by simp [φ]
  have hf : Module.finrank E (φ.eigenspace r) ≤ 1 := by
    refine (LinearMap.finrank_eigenspace_le φ r).trans ?_
    rwa [hc]
  have mv : v ∈ φ.eigenspace r := Module.End.mem_eigenspace_iff.2 (by simpa [φ] using h)
  have mu : u ∈ φ.eigenspace r := Module.End.mem_eigenspace_iff.2 (by simpa [φ] using hu)
  have nz : (⟨v, mv⟩ : φ.eigenspace r) ≠ 0 := fun e => hv (congrArg Subtype.val e)
  have h1 : Module.finrank E (φ.eigenspace r) = 1 :=
    le_antisymm hf (Nat.succ_le_of_lt (Module.finrank_pos_iff_exists_ne_zero.2 ⟨_, nz⟩))
  obtain ⟨c, e⟩ := (finrank_eq_one_iff_of_nonzero' _ nz).1 h1 ⟨u, mu⟩
  exact ⟨c, congrArg Subtype.val e⟩
theorem main (A D : SquareMatrix₃ E n) (s : E →+* E) (r ϖ : E) (hsep : A.charpoly.Separable) (hr : A.charpoly.IsRoot r)
    (hϖ : ϖ ≠ 0) (hsr : s r = r) (hsϖ : s ϖ = ϖ) (hc : A.charpoly.map s = A.charpoly)
    (hDA : D * A = A.map s * D) :
    ∃ T : GL (Fin n) E, T.val.det = ϖ ∧ D * T.val = T.val.map s * D ∧
      ∀ B : SquareMatrix₃ E n, B * A = A * B → B * T.val = T.val * B := by
  set P := A.charpoly with hP
  set Q := P /ₘ (X - C r) with hQ
  have hPQ : (X - C r) * Q = P := mul_divByMonic_eq_iff_isRoot.2 hr
  have hQr : Q.eval r ≠ 0 := by
    have := hsep.aeval_derivative_ne_zero (x := r) (S := E) (by simpa [IsRoot] using hr)
    rw [← hPQ] at this
    simpa [derivative_mul] using this
  have hmult : P.rootMultiplicity r ≤ 1 := by
    have hP0 : P ≠ 0 := hsep.ne_zero
    have : P.rootMultiplicity r = 1 + Q.rootMultiplicity r := by
      rw [← hPQ, rootMultiplicity_mul (by rw [hPQ]; exact hP0), rootMultiplicity_X_sub_C_self]
    rw [this, rootMultiplicity_eq_zero hQr]
  set M := aeval A Q with hM
  have hAM : A * M = r • M := by
    have h0 : aeval A P = 0 := Matrix.aeval_self_charpoly A
    rw [← hPQ, map_mul] at h0
    simpa [sub_mul, sub_eq_zero, Algebra.algebraMap_eq_smul_one] using h0
  obtain ⟨v, hv0, hv⟩ : ∃ v : Fin n → E, v ≠ 0 ∧ (Matrix.scalar (Fin n) r - A) *ᵥ v = 0 :=
    Matrix.exists_mulVec_eq_zero_iff.2 (by rw [← Matrix.eval_charpoly]; exact hr)
  have hAv : A *ᵥ v = r • v := by
    rw [sub_mulVec, sub_eq_zero] at hv
    rw [← hv]; simp [Matrix.scalar_apply]
  have hMv := aeval_vec A r v hAv Q
  choose c hc' using fun j => line A r v hv0 hAv hmult (fun i => M i j) (by
    funext i
    exact congrFun (congrFun hAM i) j)
  have hMc : ∀ i j, M i j = c j * v i := fun i j => by
    have := congrFun (hc' j) i
    simpa using this.symm
  have hQs : Q.map s = Q := by
    rw [hQ, map_divByMonic s (monic_X_sub_C r), hc]; simp [hsr]
  have hsQ : s (Q.eval r) = Q.eval r := by
    conv_rhs => rw [← hQs, ← hsr, eval_map, eval₂_at_apply]
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.1 hv0
  have hcv : c ⬝ᵥ v = Q.eval r := by
    have := congrFun hMv i₀
    simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, ← hM, hMc] at this
    have e : ∑ x, c x * v i₀ * v x = (∑ x, c x * v x) * v i₀ := by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
    rw [e] at this
    exact mul_right_cancel₀ hi₀ this
  set a := (ϖ - 1) / Q.eval r with ha
  have hsa : s a = a := by simp [ha, hsQ, hsϖ]
  have hT : (1 : SquareMatrix₃ E n) + a • M = 1 + replicateCol Unit (a • v) * replicateRow Unit c := by
    congr 1
    ext i j
    simp [Matrix.mul_apply, hMc]; ring
  have hdet : ((1 : SquareMatrix₃ E n) + a • M).det = ϖ := by
    rw [hT, det_one_add_replicateCol_mul_replicateRow, dotProduct_smul, hcv, smul_eq_mul, ha]
    field_simp
    ring
  refine ⟨GeneralLinearGroup.mkOfDetNeZero _ (hdet ▸ hϖ : ((1 : SquareMatrix₃ E n) + a • M).det ≠ 0), hdet, ?_, ?_⟩
  · show D * (1 + a • M) = ((1 : SquareMatrix₃ E n) + a • M).map s * D
    have e : ((1 : SquareMatrix₃ E n) + a • M).map s = 1 + a • aeval (A.map s) Q := by
      have h2 := map_aeval s A Q
      rw [hQs] at h2
      rw [← h2, ← hsa]
      ext i j
      simp [Matrix.one_apply, apply_ite s, hsa]
      exact Or.inl rfl
    rw [e, mul_add, add_mul, mul_one, one_mul, mul_smul_comm, smul_mul_assoc, hM, intertwine_aeval D A _ hDA]
  · intro B hB
    show B * (1 + a • M) = (1 + a • M) * B
    rw [mul_add, add_mul, mul_one, one_mul, mul_smul_comm, smul_mul_assoc, hM, intertwine_aeval B A A hB]
end NonSolubleDescent.SimpleEigenvalueCentraliser
end
end
section
open NumberField Matrix
open AutomorphicRepresentationsGL (GA finitePlaceEmbeddingGL rationalToAdelicGL₄ adelicDet cjE Hecke)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (GLv)
noncomputable section
namespace NonSolubleDescent.SimpleEigenvalueCentraliser
open SimpleTraceFormula
open SimpleTraceFormula.Glob (cp_jF_self₂ cp_jF_of_ne)
open SimpleTraceFormula.GeometricComparison (component_rational_eq_map)
section grp
variable {G : Type} [Group G] (θ : G →* G)
theorem nrm_succ (d : ℕ) (δ : G) : nrm θ (d + 1) δ = θ^[d] δ * nrm θ d δ := by
  unfold nrm
  rw [List.ofFn_succ']
  simp
theorem nrm_twist (d : ℕ) (δ : G) : θ (nrm θ d δ) * δ = θ^[d] δ * nrm θ d δ := by
  induction d with
  | zero => simp [nrm]
  | succ d ih =>
    rw [nrm_succ, map_mul, mul_assoc, ih, ← Function.iterate_succ_apply' θ d δ]
theorem nrm_comm (d : ℕ) {δ b : G} (h : (θ b)⁻¹ * δ * b = δ) : θ^[d] b * nrm θ d δ = nrm θ d δ * b := by
  have hb : δ * b = θ b * δ := by
    rw [mul_assoc, inv_mul_eq_iff_eq_mul] at h; exact h
  induction d with
  | zero => simp [nrm]
  | succ d ih =>
    have e : θ^[d + 1] b * θ^[d] δ = θ^[d] δ * θ^[d] b := by
      rw [Function.iterate_succ_apply, ← iterate_map_mul, ← hb, iterate_map_mul]
    rw [nrm_succ, ← mul_assoc, e, mul_assoc, ih, mul_assoc]
end grp
variable {L : Type} [Field L] {n : ℕ}
theorem iterate_galoisGL_eq_map_pow (σ : L ≃+* L) (k : ℕ) (x : GL (Fin n) L) :
    (sG σ)^[k] x = GeneralLinearGroup.map (σ ^ k).toRingHom x := by
  induction k with
  | zero => exact Units.ext (Matrix.ext fun _ _ => rfl)
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]
    exact Units.ext (Matrix.ext fun _ _ => by simp [pow_succ'])
variable [NumberField L]
theorem exists_continuous_completion_hom (σ : L ≃+* L) (w : Pl L) (h : AutomorphicRepresentationsGL.plE σ w = w) : ∃ s : Fv L w →+* Fv L w, Continuous s ∧
    (∀ e, s (algebraMap L _ e) = algebraMap L _ (σ e)) ∧ ∀ x : AutomorphicRepresentationsGL.FiniteAdeles₄ L, AutomorphicRepresentationsGL.ev w (AutomorphicRepresentationsGL.afH σ x) = s (AutomorphicRepresentationsGL.ev w x) := by
  have key : ∀ v, AutomorphicRepresentationsGL.plE σ w = v → ∃ s : Fv L v →+* Fv L w, Continuous s ∧
      (∀ e, s (algebraMap L _ e) = algebraMap L _ (σ e)) ∧ ∀ x : AutomorphicRepresentationsGL.FiniteAdeles₄ L, AutomorphicRepresentationsGL.ev w (AutomorphicRepresentationsGL.afH σ x) = s (AutomorphicRepresentationsGL.ev v x) := by
    rintro v rfl
    exact ⟨(AutomorphicRepresentationsGL.completionTransportEquiv σ w).toRingHom, AutomorphicRepresentationsGL.continuous_completionTransportEquiv w, AutomorphicRepresentationsGL.completionTransportEquiv_toV w, fun x => rfl⟩
  exact key w h
theorem conjEquiv_localEmbedding_eq_map (σ : L ≃+* L) (w : Pl L) (h : AutomorphicRepresentationsGL.plE σ w = w) (s : Fv L w →+* Fv L w)
    (hs : ∀ x : AutomorphicRepresentationsGL.FiniteAdeles₄ L, AutomorphicRepresentationsGL.ev w (AutomorphicRepresentationsGL.afH σ x) = s (AutomorphicRepresentationsGL.ev w x)) (g : GLv (Fin n) w) :
    cjE σ (finitePlaceEmbeddingGL w g) = finitePlaceEmbeddingGL w (GeneralLinearGroup.map s g) := by
  refine Prod.ext (Prod.ext rfl (funext fun u => ?_)) (AutomorphicRepresentationsGL.Loc.gl_ext fun u => ?_)
  · exact map_one _
  · change cp u (GeneralLinearGroup.map (AutomorphicRepresentationsGL.afH σ) (finitePlaceEmbeddingGL w g).2) = cp u (finitePlaceEmbeddingGL w _).2
    by_cases e : u = w
    · subst e
      rw [cp_jF_self₂]
      refine Units.ext (Matrix.ext fun a b => ?_)
      change AutomorphicRepresentationsGL.ev u (AutomorphicRepresentationsGL.afH σ _) = _
      rw [hs]
      exact congrArg (fun z : GLv (Fin n) u => s (z.val a b)) (cp_jF_self₂ u g)
    · rw [cp_jF_of_ne e, CompletionExtension₄.cp_map_afH, cp_jF_of_ne (fun e' => e ((AutomorphicRepresentationsGL.plE σ).injective (e'.trans h.symm))), map_one]
theorem rational_mul_localEmbedding_comm (w : Pl L) (b : GL (Fin n) L) (g g' : GLv (Fin n) w)
    (h : GeneralLinearGroup.map (algebraMap L (Fv L w)) b * g = g' * GeneralLinearGroup.map (algebraMap L (Fv L w)) b) :
    rationalToAdelicGL₄ L _ b * finitePlaceEmbeddingGL w g = finitePlaceEmbeddingGL w g' * rationalToAdelicGL₄ L _ b := by
  refine Prod.ext (by simp [AutomorphicRepresentationsGL.finitePlaceEmbeddingGL]) (AutomorphicRepresentationsGL.Loc.gl_ext fun u => ?_)
  change cp u ((rationalToAdelicGL₄ L _ b).2 * (finitePlaceEmbeddingGL w g).2) = cp u ((finitePlaceEmbeddingGL w g').2 * (rationalToAdelicGL₄ L _ b).2)
  rw [map_mul, map_mul]
  by_cases e : u = w
  · subst e
    rw [cp_jF_self₂, cp_jF_self₂, component_rational_eq_map]; exact h
  · rw [cp_jF_of_ne e, cp_jF_of_ne e, mul_one, one_mul]
theorem val_ne (κ : Hecke L) (w : Pl L) (hur : LocalCoefficients.BaseChangeRankOne.IsUnramifiedLocalChar (κ.loc w)) (hv : val κ w ≠ 1) (x : (Fv L w)ˣ)
    (hx : ‖x.val‖ = (SymplecticTransfer.qv w)⁻¹) : κ.χ (AutomorphicRepresentationsGL.localIdeleEmbedding₂ w x) ≠ 1 := by
  have hu : ‖(x * (SymplecticTransfer.unif w)⁻¹).val‖ = 1 := by
    have q : (SymplecticTransfer.qv w)⁻¹ ≠ 0 := by
      rw [← SymplecticTransfer.norm_unif w]; exact norm_ne_zero_iff.2 (Units.ne_zero _)
    rw [Units.val_mul, norm_mul, hx, Units.val_inv_eq_inv_val, norm_inv, SymplecticTransfer.norm_unif]
    exact mul_inv_cancel₀ q
  have h1 := hur _ hu
  rw [map_mul, map_inv, mul_inv_eq_one] at h1
  rw [← AutomorphicRepresentationsGL.Hecke.loc_apply, h1, AutomorphicRepresentationsGL.Hecke.loc_apply]
  exact fun e => hv (by simp only [NonSolubleDescent.val, e, Units.val_one])
end NonSolubleDescent.SimpleEigenvalueCentraliser
end
end
section
open NumberField Matrix Filter Polynomial
open AutomorphicRepresentationsGL (GA finitePlaceEmbeddingGL rationalToAdelicGL₄ adelicDet cjE Hecke)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (GLv)
noncomputable section
namespace NonSolubleDescent
open SimpleTraceFormula
theorem gT (hR : InertPlaceWithRootExists) (hM : DeterminantMultiplierProperties) : IrreducibleNormCentraliser := by
  intro K L _ _ p s σ κ hCy hU hN hne n δ hn hirr
  have hσ : σ ^ p = 1 := (hM K L p s σ κ hCy hU hN).1
  have hit : ∀ x : GL (Fin n) L, (sG σ)^[p] x = x := fun x => by
    rw [SimpleEigenvalueCentraliser.iterate_galoisGL_eq_map_pow, hσ]; exact Units.ext (Matrix.ext fun _ _ => rfl)
  set γ := nrm (sG σ) p δ with hγ
  have htw : sG σ γ * δ = δ * γ := by rw [hγ, SimpleEigenvalueCentraliser.nrm_twist, hit]
  have hconj : sG σ γ = δ * γ * δ⁻¹ := eq_mul_inv_of_mul_eq htw
  set P := γ.val.charpoly with hP
  have hPσ : P.map σ.toRingHom = P := by
    rw [hP, ← Matrix.charpoly_map]
    have : (γ.val.map σ.toRingHom) = (sG σ γ).val := rfl
    rw [this, hconj]
    simp [Matrix.charpoly_units_conj]
  obtain ⟨w, ⟨⟨hw, ⟨r, hrc, hroot⟩, a, haσ, hanorm⟩, hval⟩, hur⟩ :=
    (((hR K L p s σ hCy P hirr hPσ (Matrix.charpoly_monic _)).and_eventually hne).and_eventually
      (LocalCoefficients.BaseChangeRankOne.unr_ae κ)).exists
  have hval' := hval hw
  have hw' : AutomorphicRepresentationsGL.plE σ w = w := (BaseChangeAndInduction.TwistActionPoleCount.below_eq_placeEquiv₂ σ w).symm.trans hw
  obtain ⟨sw, hsc, hsalg, hsev⟩ := SimpleEigenvalueCentraliser.exists_continuous_completion_hom σ w hw'
  let ι := algebraMap L (Fv L w)
  have hsr : sw r = r := by
    have hcl : IsClosed {x | sw x = x} := isClosed_eq hsc continuous_id
    refine closure_minimal (fun x hx => ?_) hcl hrc
    obtain ⟨b, hb, e⟩ := hx
    show sw x = x
    rw [e, hsalg, hb]
  have ha0 : ι a ≠ 0 := fun e => by
    have q := SymplecticTransfer.norm_unif w
    rw [show ‖algebraMap L (Fv L w) a‖ = 0 by simp [show algebraMap L (Fv L w) a = 0 from e]] at hanorm
    rw [← hanorm] at q
    exact Units.ne_zero _ (norm_eq_zero.1 q)
  have hι : sw.comp ι = ι.comp σ.toRingHom := RingHom.ext hsalg
  have hcA : (γ.val.map ι).charpoly = P.map ι := Matrix.charpoly_map _ _
  obtain ⟨T, hdet, hDT, hcom⟩ := SimpleEigenvalueCentraliser.main (γ.val.map ι) (δ.val.map ι) sw r (ι a)
    (by rw [hcA]; exact (hirr.separable).map)
    (by rw [hcA, IsRoot, eval_map]; exact hroot)
    ha0 hsr (by rw [hsalg, haσ])
    (by rw [hcA, Polynomial.map_map, hι, ← Polynomial.map_map, hPσ])
    (by
      have e : (γ.val.map ι).map sw = (sG σ γ).val.map ι := by
        exact Matrix.ext fun i j => hsalg _
      have e2 := congrArg (fun z : GL (Fin n) L => z.val.map ι) htw
      simp only [Units.val_mul] at e2
      rw [e, ← Matrix.map_mul, ← Matrix.map_mul]
      exact e2.symm)
  refine ⟨finitePlaceEmbeddingGL w T, ?_, ?_, fun b hb => ?_⟩
  · have h1 := SimpleEigenvalueCentraliser.rational_mul_localEmbedding_comm w δ T (GeneralLinearGroup.map sw T) (Units.ext hDT)
    rw [SimpleEigenvalueCentraliser.conjEquiv_localEmbedding_eq_map σ w hw' sw hsev, mul_assoc, inv_mul_eq_iff_eq_mul, h1]
  · rw [AutomorphicRepresentationsGL.Loc.adelicDet_finiteEmbedding]
    exact SimpleEigenvalueCentraliser.val_ne κ w hur hval' _ (by
      show ‖(T.val.det)‖ = _
      rw [hdet]; exact hanorm)
  · have hbγ : b * γ = γ * b := by
      have := SimpleEigenvalueCentraliser.nrm_comm (sG σ) p hb
      rwa [hit] at this
    have h2 := congrArg (fun z : GL (Fin n) L => z.val.map ι) hbγ
    simp only [Units.val_mul, Matrix.map_mul] at h2
    exact (SimpleEigenvalueCentraliser.rational_mul_localEmbedding_comm w b T T (Units.ext (hcom _ h2))).symm
end NonSolubleDescent
end
end
section
open NumberField Filter
open scoped Classical Pointwise
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace NonSolubleDescent
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory hiding Mat
open CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
namespace CuspFormTwistConjugate

theorem sc_tw (gl : BaseChangeAndInduction.Glob) {k : Fld} [NumberField k] {n : ℕ} (hn : 0 < n) (π : Cusp k (Fin n)) (η : Hecke k)
    (w : AutomorphicTensorProduct.Pl k) (h : SCusp (π.loc w)) : SCusp ((π.tw η).loc w) := by
  have g := gl k n π w hn
  have c : LocalHarmonicAnalysis.LinkedSegments.Cu (localComponentClass π w) := LocalHarmonicAnalysis.LinkedSegments.isSupercuspidalClass_of_supercuspidal ⟨⟨0, hn⟩⟩ g.1 h
  have e : localComponentClass (π.tw η) w = BaseChangeAndInduction.tw (lch η w) (localComponentClass π w) := (g.2.2.2.2.2.2.2.1 η).1
  have c2 : LocalHarmonicAnalysis.LinkedSegments.Cu (localComponentClass (π.tw η) w) := e ▸ LocalHarmonicAnalysis.LinkedSegments.Cu.tw (AutomorphicRepresentationsGL.Hecke.loc_cont η w) c
  exact LocalHarmonicAnalysis.LinkedSegments.Cu.sc c2

theorem cuspForm_mk_inj {k : Fld} [NumberField k] {n : ℕ} {h : 0 < n} {a b : Cusp k (Fin n)} (e : cf a h = cf b h) : a = b := by
  have := congrArg Subtype.val e
  simpa using this

theorem conj_subgroup_eq_of_normalizes {Γ : Type} [Group Γ] {H₁ H : Subgroup Γ} {g : Γ} (hg : g ∈ H)
    (nrm : ∀ h ∈ H, ∀ x ∈ H₁, h * x * h⁻¹ ∈ H₁) : cj g H₁ = H₁ := by
  apply le_antisymm
  · rintro _ ⟨x, hx, rfl⟩
    exact nrm g hg x hx
  · intro x hx
    exact ⟨g⁻¹ * x * g, by simpa using nrm g⁻¹ (inv_mem hg) x hx, by simp [mul_assoc]⟩

section
variable {F M : Fld} [NumberField F] [NumberField M] {Γ : Type} [Group Γ] {Q : Quo F M Γ}
  {A : Type} [CommRing A] [Algebra ℂ A] (m : Mod Q A)

theorem chr_of (hA : FsA) (hU : AuA) (hl : Fl) [Fintype Γ] {H : Subgroup Γ} {k : Fld} [NumberField k] (hk : Q.IsFixedFieldOf₂ H k)
    {c : A} (h : c ∈ m.C H) (hu : m.u * c = m.u) : ∃ η : Hecke k, UH η ∧ m.Rep c (tf k {o1 η}) := by
  obtain ⟨k', nk', ρ, ik, uρ, rc⟩ := h
  obtain ⟨-, -, -, -, -, -, L⟩ := hl.2.2.2.2 F M Γ Q
  obtain ⟨le, -, un, -⟩ := L H k hk
  obtain rfl := un k' ik
  have e : ρ.rk = 1 := (TraceFunctionCharacters.rk_iff m hA hU le ρ 1 rc).1 (by simpa using hu)
  obtain ⟨η, rfl⟩ := (hU k').2.2.1 ρ e
  exact ⟨η, ((hU k').2.1 η).2.1.2 uρ, rc⟩

theorem mul_o1 (hA : FsA) (hU : AuA) {k : Fld} [NumberField k] (hFk : F ≤ k) {a b z : Hecke k} {c d : A}
    (hc : m.Rep c (tf k {o1 a})) (hd : m.Rep d (tf k {o1 b})) (e : ∀ x, z.χ x = a.χ x * b.χ x) :
    m.Rep (c * d) (tf k {o1 z}) := by
  have hm := m.mul hc hd
  have ht := ((hA F k hFk).2.2.2.2.2 (satI {o1 a}) (satI {o1 b})).2.1
  simp only [tf] at hm ⊢
  rw [← ht] at hm
  refine m.cong hm (((hA F k hFk).2.2.2.2.2 _ _).2.2.2.2.2.2.2.1 ?_)
  filter_upwards [((hU k).2.1 a).1, ((hU k).2.1 b).1, ((hU k).2.1 z).1] with v e1 e2 e3
  rw [e1, e2, e3]
  simp [tens, val, e]

theorem act_o1 (hA : FsA) (hU : AuA) (hc : HCj) {k : Fld} [NumberField k] (s : Gal F) (σ : k ≃+* k)
    (Hσ : ∀ t t' : AutomorphicTensorProduct.Pl k → Multiset ℂ, (∀ᶠ v in cofinite, t' (below σ.toRingHom v) = t v) →
      AgreeAtAlmostAllPrimes F (multisetTrace k t') (cjF s (multisetTrace k t))) {χ : Hecke k} {c : A} (h : m.Rep c (tf k {o1 χ})) :
    ∃ χ' : Hecke k, (∀ x, χ'.χ x = χ.χ (cjA σ x)) ∧ m.Rep (m.act (Q.q s) c) (tf k {o1 χ'}) := by
  have eqv := (hA F F le_rfl).1
  obtain ⟨χ', e, hv, -⟩ := hc k σ χ
  refine ⟨χ', e, m.cong (m.r_act s h) (eqv.symm (Hσ _ _ ?_))⟩
  filter_upwards [ae_below (σ := σ) ((hU k).2.1 χ').1, ((hU k).2.1 χ).1, hv] with v e1 e2 e3
  rw [e1, e2, e3]

theorem nm1 (hA : FsA) (hU : AuA) (hc : HCj) {L : Fld} [NumberField L] (hFL : F ≤ L) [Fintype Γ] {H₁ : Subgroup Γ}
    (iL : Q.IsFixedFieldOf₂ H₁ L) (s : Gal F) (σ : L ≃+* L) {p : ℕ} (hp : p.Prime)
    (Hσ : ∀ t t' : AutomorphicTensorProduct.Pl L → Multiset ℂ, (∀ᶠ v in cofinite, t' (below σ.toRingHom v) = t v) →
      AgreeAtAlmostAllPrimes F (multisetTrace L t') (cjF s (multisetTrace L t))) {κ : Hecke L} {c : A} (h : m.Rep c (tf L {o1 κ}))
    (hprod : ∏ j ∈ Finset.range p, m.act (Q.q s ^ j) c = m.cl (subgroupIndicator₂ H₁)) : HasTrivialNorm σ p κ := by
  have pw : ∀ j : ℕ, ∃ η : Hecke L, (∀ x, η.χ x = κ.χ ((cjA σ)^[j] x)) ∧ m.Rep (m.act (Q.q s ^ j) c) (tf L {o1 η}) := by
    intro j
    induction j with
    | zero => exact ⟨κ, fun x => rfl, by simpa using h⟩
    | succ j ih =>
      obtain ⟨η, e, r⟩ := ih
      obtain ⟨η', e', r'⟩ := act_o1 m hA hU hc s σ Hσ r
      refine ⟨η', fun x => by rw [e', e, Function.iterate_succ_apply], ?_⟩
      rw [pow_succ', map_mul]
      exact r'
  have pr : ∀ n : ℕ, ∃ z : Hecke L, (∀ x, z.χ x = ∏ j ∈ Finset.range (n + 1), κ.χ ((cjA σ)^[j] x)) ∧
      m.Rep (∏ j ∈ Finset.range (n + 1), m.act (Q.q s ^ j) c) (tf L {o1 z}) := by
    intro n
    induction n with
    | zero => exact ⟨κ, fun x => by simp, by simpa using h⟩
    | succ n ih =>
      obtain ⟨z, e, r⟩ := ih
      obtain ⟨η, e', r'⟩ := pw (n + 1)
      let y : Hecke L := ⟨z.χ * η.χ, z.cont.mul η.cont, fun x => by simp [z.triv, η.triv]⟩
      refine ⟨y, fun x => ?_, ?_⟩
      · rw [Finset.prod_range_succ, ← e, ← e']; rfl
      · rw [Finset.prod_range_succ]
        exact mul_o1 m hA hU hFL r r' fun x => rfl
  obtain ⟨n, rfl⟩ : ∃ n, p = n + 1 := ⟨p - 1, by have := hp.pos; omega⟩
  obtain ⟨z, e, r⟩ := pr n
  rw [hprod] at r
  have hk := hA F L hFL
  have h1 : m.Rep (m.cl (subgroupIndicator₂ H₁)) (inF L) := TraceFunctionCharacters.ind_ex iL ▸ m.r_cl (subgroupIndicator₂ H₁)
  have ae : AgreeAtAlmostAllPrimes F (tf L {o1 z}) (inF L) := (m.ext r h1).1 rfl
  have ae2 := hk.1.trans ae (hk.1.symm ((hk.2.2.2.2.2 (satI {o1 z}) fun _ => {1}).2.2.2.2.1))
  have ev := (hk.2.2.2.2.2 (satI {o1 z}) fun _ => {1}).2.2.2.2.2.2.2.2 ((hU L).1 {o1 z}).1
    (by simp [EventuallyNonzeroParameters]) ae2
  have e1 : z = Hecke.one L := ((hU L).2.1 z).2.2 _ (by
    filter_upwards [ev, ((hU L).2.1 z).1] with v a b
    rw [b] at a
    simpa [val, Hecke.one] using a)
  intro x
  rw [← e, e1]
  rfl
end
end CuspFormTwistConjugate
end NonSolubleDescent
end
end
section
open NumberField Filter
open scoped Classical Pointwise
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace NonSolubleDescent
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory hiding Mat
open CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
namespace CuspFormTwistConjugate
section
variable {F M : Fld} [NumberField F] [NumberField M] {Γ : Type} [Group Γ] {Q : Quo F M Γ}
  {A : Type} [CommRing A] [Algebra ℂ A] (m : Mod Q A)

theorem conj_eq_twist_of_act_eq_mul (hA : FsA) (hU : AuA) (smo : BaseChangeAndInduction.UnitaryIsobaricStrongMultiplicityOne) {L : Fld} [NumberField L] (hFL : F ≤ L) (s : Gal F) (σ : L ≃+* L)
    (Hσ : ∀ t t' : AutomorphicTensorProduct.Pl L → Multiset ℂ, (∀ᶠ v in cofinite, t' (below σ.toRingHom v) = t v) →
      AgreeAtAlmostAllPrimes F (multisetTrace L t') (cjF s (multisetTrace L t))) {π₁ : CF L} (u₁ : π₁.f.Unitary) {κ : Hecke L} (uκ : UH κ) {b c : A}
    (hb : m.Rep b (tf L {π₁})) (hc : m.Rep c (tf L {o1 κ})) (e : m.act (Q.q s) b = c * b) :
    π₁.f.cj σ = π₁.f.tw κ := by
  have eqv := (hA F F le_rfl).1
  have hk := hA F L hFL
  obtain ⟨a1, -, -, a4, -, a6⟩ := hU L
  have r1 : m.Rep (m.act (Q.q s) b) (tf L (BaseChangeAndInduction.cjI σ {π₁})) :=
    m.cong (m.r_act s hb) (eqv.symm (Hσ _ _ (a6 σ π₁).2))
  have r2 := TraceFunctionCharacters.tw_rep m hA hU hFL κ π₁ hc hb
  rw [← e] at r2
  have ae : AgreeAtAlmostAllPrimes F (tf L (BaseChangeAndInduction.cjI σ {π₁})) (tf L {cf (π₁.f.tw κ) π₁.2}) := (m.ext r1 r2).1 rfl
  have ev := (hk.2.2.2.2.2 (satI (BaseChangeAndInduction.cjI σ {π₁})) (satI {cf (π₁.f.tw κ) π₁.2})).2.2.2.2.2.2.2.2
    (a1 _).1 (a1 _).1 ae
  have eq1 : BaseChangeAndInduction.cjI σ {π₁} = {cf (π₁.f.cj σ) π₁.2} := by simp [BaseChangeAndInduction.cjI]
  have := smo L _ _ (by
      rw [eq1]; intro x hx; rw [Multiset.mem_singleton.1 hx]; exact (a6 σ π₁).1 u₁)
    (by intro x hx; rw [Multiset.mem_singleton.1 hx]; exact (a4 π₁ u₁).2.2.1 κ uκ) ev
  rw [eq1] at this
  exact cuspForm_mk_inj (Multiset.singleton_inj.1 this)

theorem wbc (hA : FsA) (hr : FsR) (hU : AuA) {L : Fld} [NumberField L] (hFL : F ≤ L) (hFM : F ≤ M) (h : L ≤ M)
    [Fintype Γ] (iM : Q.IsFixedFieldOf₂ ⊥ M) {π₁ : CF L} {π : CF M} {χ' : Hecke M} {a b c : A}
    (hb : m.Rep b (tf L {π₁})) (ha : m.Rep a (tf M {π})) (hc : m.Rep c (tf M {o1 χ'}))
    (e : m.cl (subgroupIndicator₂ ⊥) * b = c * a) : WBC h {π₁} {cf (π.f.tw χ') π.2} := by
  have eqv := (hA F F le_rfl).1
  have h0 : m.Rep (m.cl (subgroupIndicator₂ ⊥)) (inF M) := TraceFunctionCharacters.ind_ex iM ▸ m.r_cl (subgroupIndicator₂ ⊥)
  have r1 := m.cong (m.mul h0 hb) (eqv.symm ((hr F L M hFL (satI {π₁})).1 h))
  have r2 := TraceFunctionCharacters.tw_rep m hA hU hFM χ' π hc ha
  rw [e] at r1
  have ae := (m.ext r1 r2).1 rfl
  have nz : EventuallyNonzeroParameters fun w => (satI {π₁} (und h w)).map (· ^ fd h w) := by
    filter_upwards [eventually_placeUnder (h := h) ((hU L).1 {π₁}).1] with w hw h0
    obtain ⟨x, hx, e⟩ := Multiset.mem_map.1 h0
    have x0 : x = 0 := by
      by_contra hne
      exact pow_ne_zero _ hne e
    exact hw (x0 ▸ hx)
  have ev := ((hA F M hFM).2.2.2.2.2 _ _).2.2.2.2.2.2.2.2 nz ((hU M).1 _).1 ae
  filter_upwards [ev] with w e
  exact e.symm

end
end CuspFormTwistConjugate

theorem inR (h9 : HilbertNinetyDichotomy) (hR : Red) (hA : FsA) (hr : FsR) (hU : AuA) (hc : HCj) (hl : Fl) (I : AutomorphicTensorProduct.In) (smo : BaseChangeAndInduction.UnitaryIsobaricStrongMultiplicityOne) : InR := by
  intro F M _ _ Γ _ _ Q A _ _ m D hD tr π a uπ ra ⟨w, sw⟩ p H₁ H τ _ hS hpg τH τ1 χ hχ b hb κ hκ e1 e2
  obtain ⟨hp, h1H, nrm, idx⟩ := hS
  obtain ⟨eact, ecl, est, eu, eC⟩ := hD
  obtain ⟨gFM, -, -, iM, iT, -, Ls⟩ := hl.2.2.2.2 F M Γ Q
  obtain ⟨s, rfl⟩ := Q.surj τ
  obtain ⟨K, nK, iK⟩ := iT H
  obtain ⟨bC, br⟩ := hb
  rw [eC] at bC
  obtain ⟨L, nL, π₁, iL, u₁, rb⟩ := bC
  obtain ⟨hFK, hKM, -, -, cmp, cjK, -⟩ := Ls H K iK
  obtain ⟨hFL, hLM, -, -, -, cjL, -⟩ := Ls H₁ L iL
  obtain ⟨hKL', idxK⟩ := cmp H₁ L iL
  have hKL : K ≤ L := hKL'.1 h1H
  have hMF := (Ls ⊥ M iM).1
  obtain ⟨χ', uχ, rχ⟩ := CuspFormTwistConjugate.chr_of m hA hU hl iM (eC ▸ hχ.1) (eu ▸ hχ.2)
  obtain ⟨κ', uκ, rκ⟩ := CuspFormTwistConjugate.chr_of m hA hU hl iL (eC ▸ hκ.1) (eu ▸ hκ.2)
  have cjk : CjK s L L := (cjL s L).1 (by rw [CuspFormTwistConjugate.conj_subgroup_eq_of_normalizes τH nrm]; exact iL)
  obtain ⟨σ, eσ, -⟩ := (hr F L L hFL 0).2 s s.2 cjk
  have Hσ : ∀ t t' : AutomorphicTensorProduct.Pl L → Multiset ℂ, (∀ᶠ v in cofinite, t' (below σ.toRingHom v) = t v) →
      AgreeAtAlmostAllPrimes F (multisetTrace L t') (cjF s (multisetTrace L t)) := by
    intro t t' h
    obtain ⟨σ', e', H'⟩ := (hr F L L hFL t).2 s s.2 cjk
    have : σ' = σ := RingEquiv.ext fun a => Subtype.ext ((e' a).trans (eσ a).symm)
    subst this
    exact H' t' h
  have sK : (s : G) ∈ Gal K := (iK s).2 ⟨s.2, τH⟩
  have sL : (s : G) ∉ Gal L := fun c => τ1 ((iL s).1 c).choose_spec
  have gKL : GalOver K L := ⟨hKL, fun g hg x hx => by
    obtain ⟨g1, g2⟩ := (iK g).1 hg
    obtain ⟨x1, x2⟩ := (iL x).1 hx
    refine (iL _).2 ⟨mul_mem (mul_mem g1 x1) (inv_mem g1), ?_⟩
    have := nrm _ g2 _ x2
    rw [← map_inv, ← map_mul, ← map_mul] at this
    exact this⟩
  have gKM : GalOver K M := ⟨hKM, fun g hg x hx => gFM.2 g ((iK g).1 hg).choose x hx⟩
  have cy : IsCyclicPrimeDegree K L p (s : G)⁻¹ σ := ⟨gKL, hp, (by rw [← idxK h1H]; exact idx), inv_mem sK,
    fun c => sL (by simpa using inv_mem c), eσ⟩
  have nm : HasTrivialNorm σ p κ' := CuspFormTwistConjugate.nm1 m hA hU hc hFL iL s σ hp Hσ rκ (by rw [← eact, ← ecl]; exact e2)
  have ecj : π₁.f.cj σ = π₁.f.tw κ' := CuspFormTwistConjugate.conj_eq_twist_of_act_eq_mul m hA hU smo hFL s σ Hσ u₁ uκ rb rκ (by rw [← eact]; exact e1)
  have wb := CuspFormTwistConjugate.wbc m hA hr hU hFL hMF hLM iM rb ra rχ (by rw [← ecl]; exact br)
  have uπ' : (π.f.tw χ').Unitary := ((hU M).2.2.2.1 π uπ).2.2.1 χ' uχ
  have nh := hR K L p _ σ κ' cy uκ nm M hLM π₁ (cf (π.f.tw χ') π.2) w gKM tr u₁ uπ' ecj wb
    (CuspFormTwistConjugate.sc_tw I.glob π.2 π.f χ' w sw)
  obtain ⟨l, ul, hl'⟩ := (h9 K L p _ σ κ' cy uκ nm).resolve_left nh
  have hML : Gal M ≤ Gal L := (hl.1 L M).1 hLM
  obtain ⟨c, rc⟩ := TraceFunctionCharacters.ex_t m hA hFL hML (satI {o1 l})
  have rc' : m.Rep c (tf L {o1 l}) := rc
  obtain ⟨l', e', r'⟩ := CuspFormTwistConjugate.act_o1 m hA hU hc s σ Hσ rc'
  have uo : (o1 l).f.Unitary := ((hU L).2.1 l).2.1.1 ul
  refine ⟨c, ⟨eC ▸ ⟨L, nL, o1 l, iL, uo, rc'⟩, ?_⟩, ?_⟩
  · rw [eu, TraceFunctionCharacters.rk_u m hA hU hFL (o1 l) rc']
    exact (by simp : ((1 : ℕ) : ℂ) • m.u = m.u)
  · rw [eact]
    exact TraceFunctionCharacters.rep_eq m (hA F F le_rfl).1 (CuspFormTwistConjugate.mul_o1 m hA hU hFL r' rκ fun x => by rw [e', hl' x]) rc'
end NonSolubleDescent
end
end
section
open NumberField Filter
open scoped Classical Pointwise
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace NonSolubleDescent
namespace AveragedTracePoleCriterion
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory hiding Mat
open CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
section fam
variable {F k : Fld} [NumberField F] [NumberField k]
def dl (π : CF k) : CF k := cf π.f.dual π.2
theorem dual_one (π : CF k) : dualI {π} = {dl π} := by simp [dualI, dl]
theorem dual_dual_of_form_dual_dual (π : CF k) (e : π.f.dual.dual = π.f) : dl (dl π) = π := by
  have : ∀ g : Cusp k (Fin π.rk), g = π.f → cf g π.2 = π := by rintro _ rfl; rfl
  exact this _ e
def tt (h : F ≤ k) (t : AutomorphicTensorProduct.Pl k → Multiset ℂ) (v : AutomorphicTensorProduct.Pl F) : Multiset ℂ :=
  ∑ w ∈ ov h v, (t w).bind (Polynomial.nthRoots (fd h w))
theorem tt_eul (h : F ≤ k) (t : AutomorphicTensorProduct.Pl k → Multiset ℂ) (v : AutomorphicTensorProduct.Pl F) :
    eulerPolynomial₂ (tt h t v) = ∏ w ∈ ov h v, Polynomial.expand ℂ (fd h w) (eulerPolynomial₂ (t w)) := by
  rw [tt, BaseChangeAndInduction.eulerPoly_sum₃]
  exact Finset.prod_congr rfl fun w _ => BaseChangeAndInduction.eulerPoly_bind_nthRoots (AutomorphicTensorProduct.fd_pos h w) _
theorem tt_fin (h : F ≤ k) (t : AutomorphicTensorProduct.Pl k → Multiset ℂ) (v : AutomorphicTensorProduct.Pl F) :
    eulerPolynomial₂ (tt h t v) = ∏ᶠ w ∈ {w | und h w = v}, Polynomial.expand ℂ (fd h w) (eulerPolynomial₂ (t w)) := by
  rw [tt_eul]
  simp only [← AutomorphicTensorProduct.mem_placesOver₅, Set.mem_ofPred_eq, finprod_mem_finset_eq_prod]
theorem tt_nz (h : F ≤ k) {t : AutomorphicTensorProduct.Pl k → Multiset ℂ} (n : EventuallyNonzeroParameters t) : EventuallyNonzeroParameters (tt h t) := by
  filter_upwards [(BaseChangeAndInduction.eventually_iff_forall_placesOver (h := h)).1 n] with v hv h0
  obtain ⟨y, hy, e⟩ := Multiset.mem_sum.1 h0
  obtain ⟨a, ma, e2⟩ := Multiset.mem_bind.1 e
  have := (Polynomial.mem_nthRoots (AutomorphicTensorProduct.fd_pos h y)).1 e2
  rw [zero_pow (AutomorphicTensorProduct.fd_pos h y).ne'] at this
  exact hv y hy (this ▸ ma)
theorem tens_nz {t t' : AutomorphicTensorProduct.Pl k → Multiset ℂ} (n : EventuallyNonzeroParameters t) (n' : EventuallyNonzeroParameters t') : EventuallyNonzeroParameters fun v => tens (t v) (t' v) := by
  filter_upwards [n, n'] with v a b h0
  obtain ⟨x, hx, e⟩ := Multiset.mem_bind.1 h0
  obtain ⟨y, hy, e2⟩ := Multiset.mem_map.1 e
  rcases mul_eq_zero.1 e2 with r | r
  · exact a (r ▸ hx)
  · exact b (r ▸ hy)
theorem sum_nz {I : Type} (s : Finset I) {T : I → AutomorphicTensorProduct.Pl F → Multiset ℂ} (n : ∀ i, EventuallyNonzeroParameters (T i)) :
    EventuallyNonzeroParameters fun v => ∑ i ∈ s, T i v := by
  filter_upwards [(Filter.eventually_all_finset s).2 fun i _ => n i] with v hv h0
  obtain ⟨y, hy, e⟩ := Multiset.mem_sum.1 h0
  exact hv y hy e
theorem multisetTrace_sum (hA : FsA) {I : Type} (s : Finset I) (T : I → AutomorphicTensorProduct.Pl F → Multiset ℂ) :
    multisetTrace F (fun v => ∑ i ∈ s, T i v) = ∑ i ∈ s, multisetTrace F (T i) := by
  induction s using Finset.induction_on with
  | empty =>
    funext P g
    simp [multisetTrace]
  | insert a s h ih =>
    have e : (fun v => ∑ i ∈ insert a s, T i v) = T a + fun v => ∑ i ∈ s, T i v := by
      funext v; simp [Finset.sum_insert h]
    rw [e, Finset.sum_insert h, ((hA F F le_rfl).2.2.2.2.2 _ _).1, ih]
end fam
section md
variable {F M : Fld} [NumberField F] [NumberField M] {Γ : Type} [Group Γ] [Fintype Γ] {Q : Quo F M Γ}
  {A : Type} [CommRing A] [Algebra ℂ A] (m : Mod Q A)
theorem rep_sum {I : Type} (s : Finset I) (f : I → A) (g : I → Fn) (h : ∀ i, m.Rep (f i) (g i)) :
    m.Rep (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  induction s using Finset.induction_on with
  | empty => simpa using m.zero
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha]; exact m.add (h a) ih
theorem key (hA : FsA) (hI : FsI) (hU : AuA) (hl : Fl) (smo : BaseChangeAndInduction.UnitaryIsobaricStrongMultiplicityOne) (H : Subgroup Γ) {a b : A}
    (ma : a ∈ m.C H) (mb : b ∈ m.C H) :
    ∃ (p : UnitaryCuspFormPair F) (T : AutomorphicTensorProduct.Pl F → Multiset ℂ), EventuallyNonzeroParameters T ∧ (∀ v, eulerPolynomial₂ (T v) = p.eul v) ∧
      m.Rep ((Nat.card H : ℂ)⁻¹ • ∑ g, m.act g (a * m.st b)) (multisetTrace F T) ∧ (p.Pole ↔ a = b) := by
  obtain ⟨k, nk, π, ik, uπ, ra⟩ := ma
  obtain ⟨k', nk', π', ik', uπ', rb⟩ := mb
  obtain ⟨-, -, iT, -, -, -, L⟩ := hl.2.2.2.2 F M Γ Q
  obtain ⟨le, -, un, -⟩ := L H k ik
  obtain rfl := (un k' ik').symm
  have hk := hA F k le
  obtain ⟨eq, -, -, -, -, cl⟩ := hk
  have hu := hU k
  obtain ⟨u1, -, -, u4, -⟩ := hu
  obtain ⟨du', dd', -⟩ := u4 π' uπ'
  obtain ⟨-, dd, -⟩ := u4 π uπ
  have sat1 : ∀ ρ : CF k, satI {ρ} = fun w => sat (ρ.f.loc w) := fun ρ => by
    funext w; simp [satI]
  set t : AutomorphicTensorProduct.Pl k → Multiset ℂ := fun v => tens (satI {π} v) (satI {dl π'} v) with ht
  have nt : EventuallyNonzeroParameters t := tens_nz (u1 _).1 (by rw [← dual_one]; exact (u1 _).1)
  have rst : m.Rep (m.st b) (multisetTrace k (satI {dl π'})) := by
    have c := cl (satI {π'}) (satI {dl π'})
    have e1 := c.2.2.1
    have e2 : AgreeAtAlmostAllPrimes F (multisetTrace k (satI {dl π'})) (multisetTrace k fun v => (satI {π'} v).map (·⁻¹)) :=
      (cl _ _).2.2.2.2.2.2.2.1 (by
        have := (u1 {π'}).2.2.1
        rwa [dual_one] at this)
    exact m.cong (m.r_st rb) (eq.symm (eq.trans e2 e1))
  have rx : m.Rep (a * m.st b) (multisetTrace k t) := by
    rw [ht, ((cl _ _).2.1)]
    exact m.mul ra rst
  let r : (⊤ : Subgroup Γ) → Gal F := fun h => Classical.choose (Q.surj h)
  have hr : ∀ h, Q.q (r h) = h := fun h => Classical.choose_spec (Q.surj h)
  have LT := (L ⊤ F iT).2.2.2.2.2.2.2 H k (multisetTrace k t) le_top ik ((cl t t).2.2.2.2.2.1) r hr
  have rs : m.Rep ((Nat.card H : ℂ)⁻¹ • ∑ g, m.act g (a * m.st b)) (inducedWeilFunction F k (multisetTrace k t)) := by
    rw [← LT]
    refine m.smul _ ?_
    have e : ∑ g, m.act g (a * m.st b) = ∑ h : (⊤ : Subgroup Γ), m.act (Q.q (r h)) (a * m.st b) := by
      refine (Fintype.sum_equiv Subgroup.topEquiv.toEquiv _ _ fun h => ?_).symm
      simp [hr]
    rw [e]
    exact rep_sum m _ _ _ fun h => m.r_act (r h) rx
  have ae : AgreeAtAlmostAllPrimes F (multisetTrace F (tt le t)) (inducedWeilFunction F k (multisetTrace k t)) :=
    hI F F k le le_rfl _ t (tt_nz le nt) nt (Eventually.of_forall fun v => tt_fin le t v)
  refine ⟨{K := k, le := le, a := π, b := dl π', ua := uπ, ub := du'}, tt le t, tt_nz le nt, fun v => ?_,
    m.cong rs (eq.symm ae), ?_⟩
  · rw [tt_eul]
    simp only [ht, sat1, UnitaryCuspFormPair.eul]
  · show dualI {π} = {dl π'} ↔ a = b
    rw [dual_one, Multiset.singleton_inj]
    constructor
    · intro e
      have e2 : π = π' := by rw [← dual_dual_of_form_dual_dual π dd, e, dual_dual_of_form_dual_dual π' dd']
      subst e2
      exact (m.ext ra rb).2 (eq.refl _)
    · rintro rfl
      have e3 := (cl (satI {π}) (satI {π'})).2.2.2.2.2.2.2.2 (u1 _).1 (u1 _).1 ((m.ext ra rb).1 rfl)
      have e4 := smo k _ _ (fun ρ h => by rw [Multiset.mem_singleton.1 h]; exact uπ)
        (fun ρ h => by rw [Multiset.mem_singleton.1 h]; exact uπ') e3
      rw [Multiset.singleton_inj.1 e4]
end md
end AveragedTracePoleCriterion
open AveragedTracePoleCriterion in
theorem inC (hE : ExE) (hA : FsA) (hI : FsI) (hU : AuA) (hl : Fl) (ha : ClassFunctionEmbeddingProperties) (px : BaseChangeAndInduction.PoleOrderAtOneComparison) (smo : BaseChangeAndInduction.UnitaryIsobaricStrongMultiplicityOne) : InC := by
  intro F M _ _ Γ _ _ Q A _ _ m
  obtain ⟨-, -, -, sa, -, -, -, -, -, -, ia⟩ := ha F M Γ Q A m
  let J : Type := Σ H : Subgroup Γ, {c : A × A // c.1 ∈ m.C H ∧ c.2 ∈ m.C H}
  let y : J → A := fun j => (Nat.card j.1 : ℂ)⁻¹ • ∑ g, m.act g (j.2.1.1 * m.st j.2.1.2)
  have c1 : ∀ j : J, ∀ h ∈ j.1, m.act h (j.2.1.1 * m.st j.2.1.2) = j.2.1.1 * m.st j.2.1.2 := by
    rintro ⟨H, ⟨a, b⟩, ma, mb⟩ h hh
    show m.act h (a * m.st b) = a * m.st b
    rw [map_mul, ← sa, ((ia H).1 a ma).2.1 h hh, ((ia H).1 b mb).2.1 h hh]
  have c2 : ∀ (I I' : Type) [Fintype I] [Fintype I'] (p : I → J) (q : I' → J), ∑ i, y (p i) = ∑ i, y (q i) →
      (Finset.univ.filter fun i => (p i).2.1.1 = (p i).2.1.2).card =
        (Finset.univ.filter fun i => (q i).2.1.1 = (q i).2.1.2).card := by
    intro I I' _ _ p q e
    choose P T nz eu rp ip using fun j : J => key m hA hI hU hl smo j.1 j.2.2.1 j.2.2.2
    have ep := rep_sum m Finset.univ (fun i => y (p i)) (fun i => multisetTrace F (T (p i))) fun i => rp (p i)
    have eq' := rep_sum m Finset.univ (fun i => y (q i)) (fun i => multisetTrace F (T (q i))) fun i => rp (q i)
    rw [← multisetTrace_sum hA] at ep eq'
    have ae := ((hA F F le_rfl).2.2.2.2.2 _ _).2.2.2.2.2.2.2.2 (sum_nz _ fun i => nz (p i)) (sum_nz _ fun i => nz (q i))
      ((m.ext ep eq').1 e)
    have := px F I I' (fun i => P (p i)) (fun i => P (q i)) (by
      filter_upwards [ae] with v hv
      have := congrArg AutomorphicTensorProduct.eulerPolynomial₂ hv
      simpa only [BaseChangeAndInduction.eulerPoly_sum₃, eu] using this)
    simpa only [ip] using this
  obtain ⟨E, e1, e2⟩ := hE Γ A m.act J (fun j => j.1) (fun j => j.2.1.1 * m.st j.2.1.2) (fun j => j.2.1.1 = j.2.1.2) c1 c2
  refine ⟨E, e1, fun H a ma b mb => ?_⟩
  exact e2 ⟨H, ⟨(a, b), ma, mb⟩⟩
end NonSolubleDescent
end
end
section
open NumberField Filter
open scoped Classical Pointwise
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace NonSolubleDescent
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory hiding Mat
open CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
namespace GaloisInvariantCharacters
open TraceFunctionAlmostEqual (traceFunction_ae_eq_of_eventually_eq multisetTrace_tens t_inj nz eventually_cofinite_below sing tens_s tens_singleton_singleton)
open TraceFunctionModel (ae_mul ae_refl ae_symm ae_trans)
section v
variable {k k' : Fld} [NumberField k] [NumberField k']
theorem val_eq (χ : Hecke k) (v : AutomorphicTensorProduct.Pl k) : val χ v = (χ.loc v (SymplecticTransfer.unif v) : ℂˣ) := by rw [val, Hecke.loc_apply]
theorem val_pt (h : k ≤ k') (z : Hecke k) (P : Ideal Zb) (hP : P.IsMaximal) (u : LocalCoefficients.BaseChangeRankOne.IsUnramifiedLocalChar (z.loc (ptk k P hP).v)) :
    val (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm h z) (ptk k' P hP).v = val z (ptk k P hP).v ^ AutomorphicRepresentationsGL.relativeResidueDegree₂ k k' P := by
  have n := LocalCoefficients.BaseChangeRankOne.ur_norm_of_ur (LocalCoefficients.BaseChangeRankOne.lePt h P hP) u
  rw [val_eq, val_eq, LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm_loc]
  exact (congrArg Units.val n.2).trans (Units.val_pow_eq_pow_val _ _)
theorem val_heckeCharCompNorm₂ (h : k ≤ k') (z : Hecke k) :
    ∀ᶠ w in cofinite, val (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm h z) w = val z (und h w) ^ fd h w := by
  have e : ∀ᶠ w : AutomorphicTensorProduct.Pl k' in cofinite, LocalCoefficients.BaseChangeRankOne.IsUnramifiedLocalChar (z.loc (und h w)) :=
    BaseChangeAndInduction.ev_ov'.2 ((LocalCoefficients.BaseChangeRankOne.unr_ae z).mono fun v hv w e => by subst e; exact hv)
  filter_upwards [e] with w u
  have ey : (AutomorphicRepresentationsGL.ptk k' (ptV k' w).P (ptV k' w).max).v = w := IsDedekindDomain.HeightOneSpectrum.ext (ptV k' w).ov
  have eu : (AutomorphicRepresentationsGL.ptk k (ptV k' w).P (ptV k' w).max).v = und h w :=
    IsDedekindDomain.HeightOneSpectrum.ext (under_eq_placeUnder_of_under (h := h) (w := w) (ptV k' w).ov)
  have := val_pt h z (ptV k' w).P (ptV k' w).max (by rw [eu]; exact u)
  rw [ey, eu] at this
  rw [this, fd_eq_fdeg_ptV h w]
theorem val_mul (a b : Hecke k) (v : AutomorphicTensorProduct.Pl k) : val (a.mul b) v = val a v * val b v := by
  simp [val, Hecke.mul]
end v
section f
variable {F F' : Fld} [NumberField F] [NumberField F']
theorem in_sq (k : Fld) : inF k * inF k = inF k := by
  funext P g
  simp only [Pi.mul_apply, inF]
  split_ifs <;> simp
theorem conjFn_mul_distrib (s : G) (a b : Fn) : cjF s (a * b) = cjF s a * cjF s b := rfl
theorem ck (gal : GalOver F F') {s : G} (hs : s ∈ Gal F) : CjK s F' F' := fun g => by
  constructor
  · intro h
    have := gal.2 s⁻¹ (inv_mem hs) g h
    simpa using this
  · intro h
    have := gal.2 s hs _ h
    simpa [mul_assoc] using this
theorem conjFn_indicatorFn (gal : GalOver F F') {s : G} (hs : s ∈ Gal F) : cjF s (inF F') = inF F' := by
  funext P g
  simp only [cjF, inF]
  have := ck gal hs g
  by_cases h : g ∈ Gal F'
  · rw [if_pos h, if_pos (this.1 h)]
  · rw [if_neg h, if_neg fun c => h (this.2 c)]
theorem traceFn_heckeCharCompNorm_agree (hA : FsA) (hR : FsR) (hU : AuA) (h : F ≤ F') (z : Hecke F) :
    AgreeAtAlmostAllPrimes F (tf F' {o1 (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm h z)}) (inF F' * tf F {o1 z}) := by
  refine (hA F F le_rfl).1.trans (traceFunction_ae_eq_of_eventually_eq hA h _ _ ?_) ((hR F F F' le_rfl (satI {o1 z})).1 h)
  have e1 := ((hU F).2.1 z).1
  have e2 : ∀ᶠ w : AutomorphicTensorProduct.Pl F' in cofinite, satI {o1 z} (und h w) = {val z (und h w)} :=
    BaseChangeAndInduction.ev_ov'.2 (e1.mono fun v hv w e => by subst e; exact hv)
  filter_upwards [((hU F').2.1 (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm h z)).1, e2, val_heckeCharCompNorm₂ h z] with w a b c
  rw [a, b, c]; simp
theorem mul_ae (hA : FsA) (hU : AuA) (h : F ≤ F') (a b : Hecke F') :
    AgreeAtAlmostAllPrimes F (tf F' {o1 (a.mul b)}) (tf F' {o1 a} * tf F' {o1 b}) := by
  have e : tf F' {o1 a} * tf F' {o1 b} = multisetTrace F' fun v => tens (satI {o1 a} v) (satI {o1 b} v) :=
    (multisetTrace_tens hA h _ _).symm
  rw [e]
  refine traceFunction_ae_eq_of_eventually_eq hA h _ _ ?_
  filter_upwards [((hU F').2.1 (a.mul b)).1, ((hU F').2.1 a).1, ((hU F').2.1 b).1] with w x y z
  rw [x, y, z, tens_singleton_singleton, val_mul]
theorem tw_ae (hA : FsA) (hU : AuA) (z : Hecke F) (π : CF F) :
    AgreeAtAlmostAllPrimes F (tf F {cf (π.f.tw z) π.2}) (tf F {o1 z} * tf F {π}) := by
  have e : tf F {o1 z} * tf F {π} = multisetTrace F fun v => tens (satI {o1 z} v) (satI {π} v) :=
    (multisetTrace_tens hA le_rfl _ _).symm
  rw [e]
  refine traceFunction_ae_eq_of_eventually_eq hA le_rfl _ _ ?_
  filter_upwards [((hU F).1 {π}).2.2.2 z, ((hU F).2.1 z).1] with v x y
  rw [y, tens_s, ← x]
  simp [twI]
theorem inv_eta (hA : FsA) (hR : FsR) (hU : AuA) (hC : HCj) (gal : GalOver F F') (η : Hecke F')
    (hI : ∀ s ∈ Gal F, AgreeAtAlmostAllPrimes F (cjF s (tf F' {o1 η})) (tf F' {o1 η})) (s : G) (σ : F' ≃+* F') (hs : s ∈ Gal F)
    (hσ : ∀ a : F', (σ a : Qb) = s a) (x : IdeleGroup₃ F') : η.χ (cjA σ x) = η.χ x := by
  have hFF := gal.1
  obtain ⟨σ', e1, e2⟩ := (hR F F' F' hFF (satI {o1 η})).2 s⁻¹ (inv_mem hs) (ck gal (inv_mem hs))
  obtain rfl : σ' = σ := RingEquiv.ext fun a => Subtype.ext (by rw [e1 a, hσ a, inv_inv])
  obtain ⟨χ', c1, c2, -, -⟩ := hC F' σ' η
  have a1 : AgreeAtAlmostAllPrimes F (multisetTrace F' (satI {o1 χ'})) (cjF s⁻¹ (multisetTrace F' (satI {o1 η}))) := e2 _ (by
    filter_upwards [eventually_cofinite_below σ' ((hU F').2.1 χ').1, ((hU F').2.1 η).1, c2] with v a b c
    rw [a, b, c])
  have a3 := t_inj hA hFF _ _ (nz hU _) (nz hU _) ((hA F F le_rfl).1.trans a1 (hI s⁻¹ (inv_mem hs)))
  have a4 : χ' = η := ((hU F').2.1 χ').2.2 η (by
    filter_upwards [a3, ((hU F').2.1 χ').1, ((hU F').2.1 η).1] with v a b c
    rw [b, c] at a
    exact Multiset.singleton_inj.1 a)
  rw [← c1, a4]
theorem inv_chi (hG : AuG) (hl : Fl) (gal : GalOver F F') (χ : Gal F' →* ℂˣ) (fl : SolubleTowers.HasFiniteLevel₅ χ)
    (hT : ∀ s ∈ Gal F, AgreeAtAlmostAllPrimes F (cjF s (exF fun g => (χ g : ℂ))) (exF fun g => (χ g : ℂ))) : IsConjInvariantGaloisChar F χ := by
  intro s hs x y e
  have hFF := gal.1
  obtain ⟨N, fN, hN⟩ := fl
  have fX : FiniteDimensional ℚ (F' ⊔ N : Fld) := inferInstance
  obtain ⟨M, nM, gM, hXM⟩ := hl.2.2.2.1 F (F' ⊔ N) fX
  have l1 : Gal M ≤ Gal F' := (hl.1 _ _).1 (le_sup_left.trans hXM)
  have l2 : Gal M ≤ Gal N := (hl.1 _ _).1 (le_sup_right.trans hXM)
  have l0 : Gal F' ≤ Gal F := (hl.1 _ _).1 hFF
  let th : Gal F' → ℂ := fun g => (χ g : ℂ)
  have hb : ∀ (a b : G), b ∈ Gal M → subgroupExtendByZero₃ th (a * b) = subgroupExtendByZero₃ th a := by
    intro a b hb
    by_cases ha : a ∈ Gal F'
    · have hab : a * b ∈ Gal F' := mul_mem ha (l1 hb)
      rw [TraceFunctionCharacters.e0m _ hab, TraceFunctionCharacters.e0m _ ha]
      have e1 : (⟨a * b, hab⟩ : Gal F') = ⟨a, ha⟩ * ⟨b, l1 hb⟩ := rfl
      simp only [th, e1, map_mul, hN ⟨b, l1 hb⟩ (l2 hb)]
      simp
    · have hab : a * b ∉ Gal F' := fun c => ha (by simpa using mul_mem c (inv_mem (l1 hb)))
      rw [TraceFunctionCharacters.e0n _ hab, TraceFunctionCharacters.e0n _ ha]
  let f : Gal F → ℂ := fun g => subgroupExtendByZero₃ th (s * g * s⁻¹) - subgroupExtendByZero₃ th g
  have hf : f = 0 := by
    refine (hG F F' hFF).2.2 M f inferInstance gM (fun g h hh => ?_) ?_
    · have e2 : s * ((g * h : Gal F) : G) * s⁻¹ = (s * g * s⁻¹) * (s * h * s⁻¹) := by
        simp [mul_assoc]
      simp only [f]
      rw [e2, hb _ _ (gM.2 s hs _ hh), show ((g * h : Gal F) : G) = g * h from rfl, hb _ _ hh]
    · obtain ⟨B, hB⟩ := hT s⁻¹ (inv_mem hs)
      refine ⟨B, fun P hP o g hg => ?_⟩
      have := hB P hP o g hg
      simp only [cjF, exF, inv_inv] at this
      show subgroupExtendByZero₃ f g = 0
      by_cases h : g ∈ Gal F
      · rw [TraceFunctionCharacters.e0m _ h]
        exact sub_eq_zero.2 this
      · exact TraceFunctionCharacters.e0n _ h
  have h0 := congrFun hf ⟨x, l0 x.2⟩
  simp only [f, Pi.zero_apply] at h0
  rw [← e, TraceFunctionCharacters.e0m _ y.2, TraceFunctionCharacters.e0m _ x.2] at h0
  exact Units.ext (sub_eq_zero.1 h0)
end f
end GaloisInvariantCharacters
end NonSolubleDescent
end
end
section
open NumberField Filter
open scoped Classical Pointwise
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace NonSolubleDescent
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory hiding Mat
open CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
open GaloisInvariantCharacters TraceFunctionModel in
theorem cuspFormDescent_holds (hD : FormalDescent) (hc : CRc) (hi : Inst) (hr : InR) (hm : ModEx) (hf : InvariantCharNormTimesFiniteOrder) (hA : FsA) (hR : FsR) (hU : AuA)
    (hG : AuG) (hj : HCj) (hl : Fl) : CuspFormDescent₂ := by
  intro F F' _ _ π' gal tr un inv cond
  have le : F ≤ F' := gal.1
  obtain ⟨Γ, _, _, ⟨Q⟩⟩ := hl.2.2.1 F F' gal
  obtain ⟨A, _, _, ⟨m⟩⟩ := hm F F' Γ Q
  obtain ⟨-, card, iT, iB, -, -, L⟩ := hl.2.2.2.2 F F' Γ Q
  obtain ⟨D, hDm⟩ := hi F F' Γ Q A m ⊥ F' inferInstance iB tr
  have hDm' := hDm
  obtain ⟨dAct, dCl, dSt, dU, dC⟩ := hDm
  have eqv := (hA F F le_rfl).1
  obtain ⟨a, ra⟩ := TraceFunctionCharacters.ex_t m hA le le_rfl (satI {π'})
  have ra' : m.Rep a (tf F' {π'}) := ra
  have aC : a ∈ D.C ⊥ := by rw [dC]; exact ⟨F', inferInstance, π', iB, un, ra⟩
  have aI : D.Inv ⊤ a := fun h _ => by
    obtain ⟨s, rfl⟩ := Q.surj h
    rw [dAct]
    exact (m.ext (m.r_act s ra') ra').2 (inv s s.2)
  have aR : D.NonformalDescentInput a := by
    rcases cond with c | c
    · exact hr F F' Γ Q A m D hDm' tr π' a un ra c
    · refine hc Γ ⊥ A D a aC π'.rk ?_ (by rw [card]; exact c)
      show D.u * a = _ • D.u
      rw [dU]
      exact TraceFunctionCharacters.rk_u m hA hU le π' ra
  obtain ⟨χ₀, ⟨xC, xu⟩, xI, b, bC, br⟩ := hD Γ A D a aC aI aR
  rw [dC] at xC bC
  obtain ⟨k, nk, π₀, ik, uπ, r0⟩ := xC
  obtain ⟨k₁, nk₁, π₁, ik₁, u₁, rb⟩ := bC
  obtain rfl : F' = k := ((L ⊥ F' iB).2.2.1 k ik).symm
  obtain rfl : F = k₁ := ((L ⊤ F iT).2.2.1 k₁ ik₁).symm
  rw [dU] at xu
  have hr1 : π₀.rk = 1 := (TraceFunctionCharacters.rk_iff m hA hU le π₀ 1 r0).1 (by simpa using xu)
  obtain ⟨η, rfl⟩ := (hU F').2.2.1 π₀ hr1
  have uη : UH η := ((hU F').2.1 η).2.1.2 uπ
  have br' : m.cl (subgroupIndicator₂ ⊥) * b = χ₀ * a := by
    have : D.cl (subgroupIndicator₂ ⊥) * b = χ₀ * a := br
    rwa [dCl] at this
  have rin : m.Rep (m.cl (subgroupIndicator₂ ⊥)) (inF F') := by
    have := m.r_cl (subgroupIndicator₂ ⊥)
    rwa [TraceFunctionCharacters.ind_ex iB] at this
  have e1 : AgreeAtAlmostAllPrimes F (inF F' * tf F {π₁}) (tf F' {o1 η} * tf F' {π'}) :=
    (m.ext (m.mul rin rb) (m.mul r0 ra')).1 br'
  have hI : ∀ s ∈ Gal F, AgreeAtAlmostAllPrimes F (cjF s (tf F' {o1 η})) (tf F' {o1 η}) := fun s hs => by
    have := xI (Q.q ⟨s, hs⟩) trivial
    rw [dAct] at this
    exact (m.ext (m.r_act ⟨s, hs⟩ r0) r0).1 this
  obtain ⟨z, uz, fo⟩ := hf F F' le η gal uη fun s σ hs hσ x => inv_eta hA hR hU hj gal η hI s σ hs hσ x
  have en := traceFn_heckeCharCompNorm_agree hA hR hU le z
  have em := mul_ae hA hU le η (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm le z)
  obtain ⟨χ, fl, aχ⟩ := (hG F F' le).2.1 (η.mul (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm le z)) fo
  have eT : AgreeAtAlmostAllPrimes F (tf F' {o1 (η.mul (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm le z))}) (tf F' {o1 η} * (inF F' * tf F {o1 z})) :=
    eqv.trans em (ae_mul (ae_refl _) en)
  have hT : ∀ s ∈ Gal F, AgreeAtAlmostAllPrimes F (cjF s (exF fun g => (χ g : ℂ))) (exF fun g => (χ g : ℂ)) := fun s hs => by
    have cg := (hA F F le_rfl).2.2.1 s hs
    have c1 := cg _ _ (eqv.trans (eqv.symm aχ) eT)
    have ct : cjF s (tf F {o1 z}) = tf F {o1 z} := TraceFunctionAlmostEqual.conjFn_multisetTrace hA le_rfl _ s hs
    rw [GaloisInvariantCharacters.conjFn_mul_distrib, GaloisInvariantCharacters.conjFn_mul_distrib, conjFn_indicatorFn gal hs, ct] at c1
    exact eqv.trans c1 (eqv.trans (ae_mul (hI s hs) (ae_refl _)) (eqv.trans (eqv.symm eT) aχ))
  have uT := (hU F).2.2.2.1 π₁ u₁
  refine ⟨χ, cf (π₁.f.tw z) π₁.2, fl, inv_chi hG hl gal χ fl hT, uT.2.2.1 z uz, ?_, ?_⟩
  · have h1 : m.u * m.cl (subgroupIndicator₂ ⊥) = m.u := by
      rw [← dU, ← dCl, D.u_cl]; simp [subgroupIndicator₂]
    have h2 : m.u * a = (π₁.rk : ℂ) • m.u := by
      rw [← TraceFunctionCharacters.rk_u m hA hU le_rfl π₁ rb]
      calc m.u * a = (m.u * χ₀) * a := by rw [xu]
        _ = m.u * (χ₀ * a) := mul_assoc _ _ _
        _ = m.u * (m.cl (subgroupIndicator₂ ⊥) * b) := by rw [br']
        _ = m.u * b := by rw [← mul_assoc, h1]
    exact ((TraceFunctionCharacters.rk_iff m hA hU le π' π₁.rk ra).1 h2).symm
  · have s1 : AgreeAtAlmostAllPrimes F (inF F' * tf F {cf (π₁.f.tw z) π₁.2}) ((inF F' * tf F {o1 z}) * (inF F' * tf F {π₁})) := by
      have e : (inF F' * tf F {o1 z}) * (inF F' * tf F {π₁}) = inF F' * (tf F {o1 z} * tf F {π₁}) := by
        rw [mul_mul_mul_comm, in_sq]
      rw [e]
      exact ae_mul (ae_refl _) (tw_ae hA hU z π₁)
    have s2 : AgreeAtAlmostAllPrimes F ((inF F' * tf F {o1 z}) * (inF F' * tf F {π₁}))
        (tf F' {o1 (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm le z)} * (tf F' {o1 η} * tf F' {π'})) := ae_mul (eqv.symm en) e1
    have s3 : tf F' {o1 (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm le z)} * (tf F' {o1 η} * tf F' {π'}) =
        (tf F' {o1 η} * tf F' {o1 (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm le z)}) * tf F' {π'} := by
      rw [← mul_assoc, mul_comm (tf F' {o1 (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm le z)})]
    have s4 : AgreeAtAlmostAllPrimes F ((tf F' {o1 η} * tf F' {o1 (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm le z)}) * tf F' {π'}) (exF (fun g => (χ g : ℂ)) * tf F' {π'}) :=
      ae_mul (eqv.trans (eqv.symm em) aχ) (ae_refl _)
    exact eqv.trans s1 (eqv.trans s2 (s3 ▸ s4))
end NonSolubleDescent
end
end
