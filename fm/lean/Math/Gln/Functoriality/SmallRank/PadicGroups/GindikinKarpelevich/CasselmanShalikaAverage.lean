import Gln.Functoriality.SmallRank.LFunctions.UnitaryZetaIntegrals.ExtensionByZero
import Gln.Functoriality.SmallRank.PadicGroups.CasselmanShalika.FunctionBounds
import Gln.Functoriality.SmallRank.PadicGroups.QuasiSplitUnitaryGroups.EmbeddingInGeneralLinear
import Gln.Functoriality.SmallRank.PadicGroups.GindikinKarpelevich.RankOneIntegral
import Gln.Functoriality.SmallRank.LFunctions.UnitarySections.Admissibility
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryLift.CasselmanShalikaAveraging
open AdelicSymplecticBasics (Pl Fv toV)
open SymplecticTransfer
open UnitaryLift.SphericalIntertwiner
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {v : V E} {ψ : Psi v}
theorem avg_main {T : Type} [TopologicalSpace T] [MeasurableSpace T] [BorelSpace T] [SecondCountableTopology T]
    (h : IsUnramifiedAdditiveDatum ψ) (P : Measure T) [IsProbabilityMeasure P] {κ : T → LocalSiegelLevi n v}
    (hκ : Continuous κ) (hK : ∀ t, κ t ∈ SemilocalIntegralGL (Fin n) v) {W φ : FnL n v} {f s : LocalEvenUnitary n v → FnL n v}
    (hW : ∀ k ∈ SemilocalIntegralGL (Fin n) v, rt k W = W) (hφ : ∀ k ∈ SemilocalIntegralGL (Fin n) v, rt k φ = φ)
    (hA : ∀ g c, ∫ t, W (g * κ t * c) ∂P = (∫ t, φ (κ t * c) ∂P) * W g) (hf : IsSph W f) (hs : IsSph φ s) (g : LocalSiegelLevi n v)
    (hi : Integrable (fun b => f (xb b) g) (volU n v)) (hj : Integrable (fun b => s (xb b) 1) (volU n v)) :
    ∫ b, f (xb b) g ∂volU n v = (∫ b, s (xb b) 1 ∂volU n v) * W g := by
  have a := (avg_swap h hf hW P hκ hK g hi).2
  have b := (avg_swap h hs hφ P hκ hK 1 hj).2
  rw [← a, ← b, ← integral_mul_const]
  refine integral_congr_ae (.of_forall fun b => ?_)
  obtain ⟨c, β, k, hk, e⟩ := iwasawa_evenUnitary h (xb b)
  show ∫ t, f (xb b) (g * κ t) ∂P = (∫ t, s (xb b) (1 * κ t) ∂P) * W g
  rw [e]
  simp only [sph_val hf c β hk, sph_val hs c β hk, Pi.smul_apply, smul_eq_mul, rt, one_mul]
  rw [integral_const_mul, integral_const_mul, hA, mul_assoc]
abbrev IntegralGLProduct (n : ℕ) (v : V E) := ∀ w : Ov v, IntegralGLSubgroup w.1 (Fin n)
def IntegralGLProductMeasure (n : ℕ) (v : V E) : Measure (IntegralGLProduct n v) := Measure.pi fun w => normalizedHaar (IntegralGLSubgroup w.1 (Fin n)) Set.univ
instance : IsProbabilityMeasure (IntegralGLProductMeasure n v) := by unfold IntegralGLProductMeasure; infer_instance
def κK (t : IntegralGLProduct n v) : LocalSiegelLevi n v := semilocalGLOfComponents fun w => (t w).1
theorem κK_cont : Continuous (κK (n := n) (v := v)) :=
  continuous_semilocalGLOfComponents.comp (continuous_pi fun w => continuous_subtype_val.comp (continuous_apply w))
theorem κK_mem (t : IntegralGLProduct n v) : κK t ∈ SemilocalIntegralGL (Fin n) v := mem_semilocalIntegralGL_iff.2 fun w => by simpa [κK] using (t w).2
theorem integral_tensorOverPlaces (F : ∀ w : Ov v, GL (Fin n) (Fv E w.1) → ℂ) (g c : LocalSiegelLevi n v) :
    ∫ t, tensorOverPlaces F (g * κK t * c) ∂IntegralGLProductMeasure n v =
      ∏ w : Ov v, ∫ k : IntegralGLSubgroup w.1 (Fin n), F w (gw w g * k.1 * gw w c) ∂normalizedHaar _ Set.univ := by
  simp only [tensorOverPlaces, map_mul, κK, placeComponent_mkGL]
  exact integral_fintype_prod_eq_prod (fun (w : Ov v) (k : IntegralGLSubgroup w.1 (Fin n)) => F w (gw w g * k.1 * gw w c))
theorem rightTranslate_tensorOverPlaces_of_integral {F : ∀ w : Ov v, GL (Fin n) (Fv E w.1) → ℂ} (hF : ∀ (w : Ov v) (g : GL (Fin n) (Fv E w.1)), ∀ k ∈ IntegralGLSubgroup w.1 (Fin n), F w (g * k) = F w g) :
    ∀ k ∈ SemilocalIntegralGL (Fin n) v, rt k (tensorOverPlaces F) = tensorOverPlaces F := fun k hk => funext fun a => by
  simp only [rt, tensorOverPlaces, map_mul]
  exact Finset.prod_congr rfl fun w _ => hF w _ _ (mem_semilocalIntegralGL_iff.1 hk w)
theorem integral_tensorOverPlaces_average (h : IsUnramifiedAdditiveDatum ψ) (ho : Odd ψ) {y : Ov v → Fin n → ℂ} (hy : ∀ w i, y w i ≠ 0)
    {W' : ∀ w : Ov v, GL (Fin n) (Fv E w.1) → ℂ} (hW : ∀ w, IsCasselmanShalika (ψ w) (y w) (W' w)) :
    ∃ (σ : Ov v → Equiv.Perm (Fin n)) (φ : ∀ w : Ov v, GL (Fin n) (Fv E w.1) → ℂ),
      (∀ (w : Ov v) (u : GL (Fin n) (Fv E w.1)) (μ : Fin n → ℤ), ∀ k ∈ IntegralGLSubgroup w.1 (Fin n), UniT u → φ w (u * tμ n w.1 μ * k) = (∏ i, y w (σ w i) ^ μ i) * (δnh w.1 μ : ℂ)) ∧
      (∀ k ∈ SemilocalIntegralGL (Fin n) v, rt k (tensorOverPlaces φ) = tensorOverPlaces φ) ∧
      ∀ g c, ∫ t, tensorOverPlaces W' (g * κK t * c) ∂IntegralGLProductMeasure n v = (∫ t, tensorOverPlaces φ (κK t * c) ∂IntegralGLProductMeasure n v) * tensorOverPlaces W' g := by
  choose σ φ h1 h2 h3 using fun w : Ov v => csAvg (ho w) (h.cont w) (hy w) (hW w)
  refine ⟨σ, φ, h2, rightTranslate_tensorOverPlaces_of_integral fun w g k hk => ?_, fun g c => ?_⟩
  · obtain ⟨u, μ, k', hk', hu, rfl⟩ := iwasawa_GL g
    rw [mul_assoc, h2 w u μ _ (mul_mem hk' hk) hu, h2 w u μ _ hk' hu]
  · have e := integral_tensorOverPlaces φ 1 c
    simp only [one_mul, map_one] at e
    rw [integral_tensorOverPlaces, e, tensorOverPlaces, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun w _ => h3 w _ _
end UnitaryLift.CasselmanShalikaAveraging
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryLift.CasselmanShalikaAveraging
open AdelicSymplecticBasics (Pl Fv toV)
open SymplecticTransfer
open UnitaryLift.SphericalIntertwiner
section gen
variable {A : Type} [CommRing A] [StarRing A] {n : ℕ}
theorem evenFormMatrix_conj_apply (X : Matrix (EvenUnitaryIndex n) (EvenUnitaryIndex n) A) (i j) : (EvenFormMatrix n A * X * EvenFormMatrix n A) i j = X i.swap j.swap := by
  rcases i with i | i <;> rcases j with j | j <;>
    simp [EvenFormMatrix, mul_apply, Fintype.sum_sum_type, one_apply]
theorem evenUnitary_inv_apply (g : EvenUnitaryGroup n A) (i j) : mat g⁻¹ i j = star (mat g j.swap i.swap) := by
  rw [mat_inv evenFormMatrix_mul_self, evenFormMatrix_conj_apply]; rfl
theorem star_evenUnitary_apply (g : EvenUnitaryGroup n A) (i j) : star (mat g i j) = mat g⁻¹ j.swap i.swap := by simp [evenUnitary_inv_apply]
end gen
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {v : V E} {ψ : Psi v}
def pw (w : Ov v) : LocalEvenUnitary n v →* GL (EvenUnitaryIndex n) (Fv E w.1) := (gw w).comp (UG _).subtype
theorem evenUnitaryComponent_apply (w : Ov v) (g : LocalEvenUnitary n v) (a b) : (pw w g).val a b = evO w (mat g a b) := rfl
theorem eval_conjugatePlace_evenUnitary (w : Ov v) (g : LocalEvenUnitary n v) (a b) :
    evO (cO w) (mat g a b) = cW w (evO w (mat g⁻¹ b.swap a.swap)) := by
  rw [← star_evenUnitary_apply, ← evalAt_conjPlace_star_eq_completionConj, star_star]
theorem evenUnitaryComponent_injective (w : Ov v) : Function.Injective (pw (n := n) w) := fun g h e => unitaryGroup_ext_mat (by
  ext a b
  have e' : ∀ a b, evO w (mat g a b) = evO w (mat h a b) := fun a b => by rw [← evenUnitaryComponent_apply, e, evenUnitaryComponent_apply]
  have e2 : pw w g⁻¹ = pw w h⁻¹ := by rw [map_inv, map_inv, e]
  have e'' : ∀ a b, evO w (mat g⁻¹ a b) = evO w (mat h⁻¹ a b) := fun a b => by rw [← evenUnitaryComponent_apply, e2, evenUnitaryComponent_apply]
  refine localAlgebra_ext_conj_place w (e' a b) ?_
  rw [eval_conjugatePlace_evenUnitary, eval_conjugatePlace_evenUnitary, e''])
def splitUnitaryMatrix (w : Ov v) (γ : GL (EvenUnitaryIndex n) (Fv E w.1)) : Matrix (EvenUnitaryIndex n) (EvenUnitaryIndex n) (SemilocalCompletion v) :=
  of fun a b => conjugatePlacePair w (γ.val a b) (cW w ((γ⁻¹).val b.swap a.swap))
def θ (hs : Split v) (w : Ov v) (γ : GL (EvenUnitaryIndex n) (Fv E w.1)) : LocalEvenUnitary n v := mkU evenFormMatrix_mul_self (splitUnitaryMatrix w γ) (by
  refine herm_ext w (by simp [conjTranspose_mul, evenFormMatrix_conjTranspose, Matrix.mul_assoc]) evenFormMatrix_conjTranspose ?_
  let _ : StarRing (Fv E w.1) := starRingOfComm
  have e1 : (splitUnitaryMatrix w γ).map (evO w) = γ.val := Matrix.ext fun a b => evalAt_conjugatePlacePair hs _ _ _
  have e2 : (splitUnitaryMatrix w γ)ᴴ.map (evO w) = EvenFormMatrix n _ * (γ⁻¹).val * EvenFormMatrix n _ := Matrix.ext fun a b => by
    rw [evenFormMatrix_conj_apply, map_apply, conjTranspose_apply, evalAt_star_eq_completionConjInv, splitUnitaryMatrix, of_apply, evalAt_conjPlace_conjugatePlacePair hs, completionConj_leftInverse]
  rw [Matrix.map_mul, Matrix.map_mul, e1, e2, evenFormMatrix_map, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    Matrix.mul_assoc γ.val, evenFormMatrix_mul_self, Matrix.mul_one, γ.mul_inv, Matrix.one_mul])
theorem pw_theta_eq_self (hs : Split v) (w : Ov v) (γ : GL (EvenUnitaryIndex n) (Fv E w.1)) : pw w (θ hs w γ) = γ :=
  Units.ext (Matrix.ext fun a b => evalAt_conjugatePlacePair hs _ _ _)
theorem splitInverse_evenUnitaryComponent (hs : Split v) (w : Ov v) (g : LocalEvenUnitary n v) : θ hs w (pw w g) = g := evenUnitaryComponent_injective w (pw_theta_eq_self hs w _)
theorem mat_θ (hs : Split v) (w : Ov v) (γ : GL (EvenUnitaryIndex n) (Fv E w.1)) (a b) :
    evO (cO w) (mat (θ hs w γ) a b) = cW w ((γ⁻¹).val b.swap a.swap) := evalAt_conjPlace_conjugatePlacePair hs _ _ _
theorem θ_K (hs : Split v) (w : Ov v) {k : GL (EvenUnitaryIndex n) (Fv E w.1)} (hk : k ∈ IntegralGLSubgroup w.1 (EvenUnitaryIndex n)) : θ hs w k ∈ EvenUnitaryIntegralPoints n v := by
  obtain ⟨h1, h2⟩ := mem_integralGLSubgroup.1 hk
  refine mem_evenUnitaryIntegralPoints_iff.2 fun a b => ?_
  rw [semilocalCompletion_norm_eq_max w, mat_θ, norm_completionConj, show evO w (mat (θ hs w k) a b) = k.val a b from evalAt_conjugatePlacePair hs _ _ _]
  exact max_le (h1 _ _) (h2 _ _)
theorem evenBorelWeight_swap (a : EvenUnitaryIndex n) : wtB n a.swap = -wtB n a := by rcases a with a | a <;> simp [wtB]
theorem θ_rad (hs : Split v) (w : Ov v) {u : GL (EvenUnitaryIndex n) (Fv E w.1)} (hu : u ∈ unipotentRadicalGL (wtB n) (Fv E w.1)) :
    θ hs w u ∈ EvenUnitaryBorelRadical n (SemilocalCompletion v) := by
  have r1 := mem_unipotentRadicalGL.1 hu
  have r2 := mem_unipotentRadicalGL.1 (inv_mem hu)
  refine mem_unitaryRadical_iff.2 fun a b e => localAlgebra_ext_conj_place w ?_ ?_
  · rw [show evO w (mat (θ hs w u) a b) = u.val a b from evalAt_conjugatePlacePair hs _ _ _, r1 a b e]
    simp [one_apply, apply_ite (evO w)]
  · rw [mat_θ, r2 b.swap a.swap (by rw [evenBorelWeight_swap, evenBorelWeight_swap]; exact neg_le_neg e)]
    by_cases e : a = b
    · subst e; rw [one_apply_eq, one_apply_eq, map_one, map_one]
    · rw [one_apply_ne e, one_apply_ne fun e' => e (by simpa using (congrArg Sum.swap e').symm), map_zero, map_zero]
theorem skew_pair (hs : Split v) (w : Ov v) (β : Fin n → Fin n → Fv E w.1) :
    (of fun i j : Fin n => conjugatePlacePair w (β i.rev j.rev) (-cW w (β j.rev i.rev))) ∈ skewAdjoint (Matrix (Fin n) (Fin n) (SemilocalCompletion v)) := by
  rw [skewAdjoint.mem_iff]
  ext i j
  rw [star_eq_conjTranspose, conjTranspose_apply, neg_apply, of_apply, of_apply]
  refine localAlgebra_ext_conj_place w ?_ ?_
  · rw [evalAt_star_eq_completionConjInv, evalAt_conjPlace_conjugatePlacePair hs, map_neg, map_neg, evalAt_conjugatePlacePair hs, completionConj_leftInverse]
  · rw [evalAt_conjPlace_star_eq_completionConj, evalAt_conjugatePlacePair hs, map_neg, evalAt_conjPlace_conjugatePlacePair hs, neg_neg]
theorem skew_apply (b : Skew n (SemilocalCompletion v)) (i j) : b.1 i j = -star (b.1 j i) := by
  have hb : b.1ᴴ = -b.1 := b.2
  have := congrFun (congrFun hb i) j
  rw [conjTranspose_apply, neg_apply] at this
  rw [this, neg_neg]
theorem eval_conjugatePlace_skew (w : Ov v) (b : Skew n (SemilocalCompletion v)) (i j) : evO (cO w) (b.1 i j) = -cW w (evO w (b.1 j i)) := by
  rw [skew_apply b i j, map_neg, evalAt_conjPlace_star_eq_completionConj]
theorem continuous_pair_skewMatrix (hs : Split v) (w : Ov v) : Continuous fun β : Fin n → Fin n → Fv E w.1 =>
    (of fun i j : Fin n => conjugatePlacePair w (β i.rev j.rev) (-cW w (β j.rev i.rev)) : Matrix (Fin n) (Fin n) (SemilocalCompletion v)) :=
  continuous_matrix fun i j => continuous_conjugatePlacePair hs w ((continuous_apply j.rev).comp (continuous_apply i.rev))
    ((continuous_completionConj w).comp ((continuous_apply i.rev).comp (continuous_apply j.rev))).neg
def eS (hs : Split v) (w : Ov v) : Skew n (SemilocalCompletion v) ≃ₜ+ (Fin n → Fin n → Fv E w.1) where
  toFun b i j := evO w (b.1 i.rev j.rev)
  invFun β := ⟨of fun i j => conjugatePlacePair w (β i.rev j.rev) (-cW w (β j.rev i.rev)), skew_pair hs w β⟩
  left_inv b := Subtype.ext (Matrix.ext fun i j => localAlgebra_ext_conj_place w
    (by show evO w (conjugatePlacePair w _ _) = _; rw [evalAt_conjugatePlacePair hs]; simp)
    (by show evO (cO w) (conjugatePlacePair w _ _) = _; rw [evalAt_conjPlace_conjugatePlacePair hs, eval_conjugatePlace_skew]; simp))
  right_inv β := funext fun i => funext fun j => by
    show evO w (conjugatePlacePair w _ _) = _
    rw [evalAt_conjugatePlacePair hs]; simp
  map_add' a b := by ext; simp
  continuous_toFun := continuous_pi fun i => continuous_pi fun j =>
    (continuous_semilocalEval w).comp (continuous_subtype_val.matrix_elem _ _)
  continuous_invFun := (continuous_pair_skewMatrix hs w).subtype_mk _
theorem splitSkewEquiv_apply (hs : Split v) (w : Ov v) (b : Skew n (SemilocalCompletion v)) (i j) : eS hs w b i j = evO w (b.1 i.rev j.rev) := rfl
theorem norm_eS_le_one_iff (hs : Split v) (w : Ov v) (b : Skew n (SemilocalCompletion v)) : ‖eS hs w b‖ ≤ 1 ↔ ∀ i j, ‖b.1 i j‖ ≤ 1 := by
  simp only [pi_norm_le_iff_of_nonneg zero_le_one, splitSkewEquiv_apply]
  constructor
  · intro H i j
    have H' : ∀ i j, ‖evO w (b.1 i j)‖ ≤ 1 := fun i j => by
      have := H i.rev j.rev
      rwa [Fin.rev_rev, Fin.rev_rev] at this
    rw [semilocalCompletion_norm_eq_max w, eval_conjugatePlace_skew, norm_neg, norm_completionConj]
    exact max_le (H' i j) (H' j i)
  · exact fun H i j => (norm_semilocalEval_le _ _).trans (H _ _)
theorem map_splitSkewEquiv (hs : Split v) (w : Ov v) :
    letI : MeasurableSpace (Fin n → Fin n → Fv E w.1) := borel _
    (volU n v).map (eS hs w) = normalizedAddHaar _ {b | ‖b‖ ≤ 1} := by
  let _ : MeasurableSpace (Fin n → Fin n → Fv E w.1) := borel _
  have : BorelSpace (Fin n → Fin n → Fv E w.1) := ⟨rfl⟩
  have := (matrixVolume_isAddHaarMeasure_and_integral_eq_one (n := n) (v := v)).1
  have eb : {b : Fin n → Fin n → Fv E w.1 | ‖b‖ ≤ 1} = Metric.closedBall 0 1 := Set.ext fun _ => mem_closedBall_zero_iff.symm
  obtain ⟨h1, h2⟩ := normalizedAddHaar_spec (B := {b : Fin n → Fin n → Fv E w.1 | ‖b‖ ≤ 1}) (eb ▸ isCompact_closedBall _ _) le_rfl (by
    rw [eb, (IsUltrametricDist.isOpen_closedBall _ one_ne_zero).interior_eq]; exact ⟨0, by simp⟩)
  have h3 := (eS hs w).isAddHaarMeasure_map (volU n v)
  have h4 : (volU n v).map (eS hs w) {b | ‖b‖ ≤ 1} = 1 := by
    rw [Measure.map_apply (f := eS hs w) (eS hs w).continuous.measurable
      (isClosed_le continuous_norm continuous_const).measurableSet, ← matrixVolume_integral_eq_one (n := n) (v := v)]
    congr 1; ext b
    exact norm_eS_le_one_iff hs w b
  exact addHaar_unique _ _ (h4.trans h2.symm) (by simp [h2]) (by simp [h2])
theorem antidiagonal_mul_apply {A : Type} [CommRing A] (M : Matrix (Fin n) (Fin n) A) (i j) : ((Jn n A).val * M) i j = M i.rev j := by
  rw [mul_apply, Finset.sum_eq_single i.rev (fun b _ h => by simp [Jn_val, h]) (by simp)]
  simp [Jn_val]
theorem mul_antidiagonal_apply {A : Type} [CommRing A] (M : Matrix (Fin n) (Fin n) A) (i j) : (M * (Jn n A).val) i j = M i j.rev := by
  rw [mul_apply, Finset.sum_eq_single j.rev (fun b _ h => by
    have : j ≠ b.rev := fun e => h (by rw [e, Fin.rev_rev])
    simp [Jn_val, this]) (by simp)]
  simp [Jn_val]
theorem pw_conj_nH_eq_lowG (hs : Split v) (w : Ov v) (b : Skew n (SemilocalCompletion v)) :
    pw w (w0 n _ * nH b * w0 n _) = lowerBlockUnipotent₃ (eS hs w b) := Units.ext (by
  have e : (Jn n (SemilocalCompletion v)).val * (Jn n (SemilocalCompletion v)).val = 1 := by rw [← Units.val_mul, Jn_mul_self_eq_one]; rfl
  show (mat (w0 n _ * nH b * w0 n _)).map (evO w) = fromBlocks 1 0 (of (eS hs w b)) 1
  rw [mat_mul, mat_mul, mat_w0, mat_siegelUnipotent₃, fromBlocks_multiply, fromBlocks_multiply]
  simp only [Matrix.zero_mul, Matrix.mul_zero, Matrix.mul_one, zero_add, add_zero, e]
  have e1 : ((Jn n (SemilocalCompletion v)).val * b.1 * (Jn n (SemilocalCompletion v)).val).map (evO w) = of (eS hs w b) :=
    Matrix.ext fun i j => by rw [map_apply, mul_antidiagonal_apply, antidiagonal_mul_apply]; rfl
  rw [fromBlocks_map, e1, Matrix.map_one _ (map_zero _) (map_one _), Matrix.map_zero _ (map_zero _)])
end UnitaryLift.CasselmanShalikaAveraging
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryLift.CasselmanShalikaAveraging
open AdelicSymplecticBasics (Pl Fv toV)
open SymplecticTransfer
open UnitaryLift.SphericalIntertwiner
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {v : V E} {ψ : Psi v}
theorem arith (q : ℝ) (hq : 0 < q) (μ ν : Fin n → ℤ) :
    (((q ^ (-∑ i, μ i) * q ^ (-∑ i, ν i) : ℝ) : ℂ) ^ ((n : ℂ) / 2)) * ((∏ i : Fin n, q ^ (-(((n : ℝ) - 1) / 2 - i) * μ i) : ℝ) : ℂ) *
      ((∏ i : Fin n, q ^ (-(((n : ℝ) - 1) / 2 - i) * ν i) : ℝ) : ℂ) =
    ((∏ i : Fin n, q ^ (-((n : ℝ) - i - 1 / 2) * (μ i + ν i)) : ℝ) : ℂ) := by
  have r0 : 0 ≤ q ^ (-∑ i, μ i) * q ^ (-∑ i, ν i) := by positivity
  have e : ((n : ℂ) / 2) = (((n : ℝ) / 2 : ℝ) : ℂ) := by push_cast; rfl
  rw [e, ← Complex.ofReal_cpow r0, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
  congr 1
  rw [← Real.rpow_intCast, ← Real.rpow_intCast, ← Real.rpow_add hq, ← Real.rpow_mul hq.le,
    ← Real.rpow_sum_of_pos hq, ← Real.rpow_sum_of_pos hq, ← Real.rpow_sum_of_pos hq, ← Real.rpow_add hq, ← Real.rpow_add hq]
  congr 1
  push_cast
  rw [← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib, Finset.sum_mul, add_assoc,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring
theorem diag_K {ι : Type} [Fintype ι] [DecidableEq ι] {w : Pl E} {g g' : GL ι (Fv E w)} {d d' : ι → Fv E w}
    (hg : g.val = diagonal d) (hg' : g'.val = diagonal d') (h : ∀ i, ‖d i‖ = ‖d' i‖) (h0 : ∀ i, d i ≠ 0) :
    g⁻¹ * g' ∈ IntegralGLSubgroup w ι := by
  have hi : (g⁻¹).val = diagonal fun i => (d i)⁻¹ := by
    have : g.val * diagonal (fun i => (d i)⁻¹) = 1 := by
      rw [hg, diagonal_mul_diagonal, ← diagonal_one]; congr 1; funext i; exact mul_inv_cancel₀ (h0 i)
    calc (g⁻¹).val = (g⁻¹).val * (g.val * diagonal fun i => (d i)⁻¹) := by rw [this, Matrix.mul_one]
      _ = _ := by rw [← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
  have hv : (g⁻¹ * g').val = diagonal fun i => (d i)⁻¹ * d' i := by
    rw [Units.val_mul, hi, hg', diagonal_mul_diagonal]
  have n1 : ∀ i, ‖(d i)⁻¹ * d' i‖ = 1 := fun i => by
    rw [norm_mul, norm_inv, ← h, inv_mul_cancel₀ (norm_ne_zero_iff.2 (h0 i))]
  refine mem_integralGL_iff_norm_det.2 ⟨fun i j => ?_, ?_⟩
  · rw [hv, diagonal_apply]
    split_ifs
    · exact (n1 i).le
    · simp
  · rw [hv, det_diagonal, norm_prod]
    exact Finset.prod_eq_one fun i _ => n1 i
variable {Y : Ov v → Fin n → ℂ} {φ : ∀ w : Ov v, GL (Fin n) (Fv E w.1) → ℂ}
theorem F_val (h : IsUnramifiedAdditiveDatum ψ) (hs : Split v)
    (hφ : ∀ (w : Ov v) (u : GL (Fin n) (Fv E w.1)) (μ : Fin n → ℤ), ∀ k ∈ IntegralGLSubgroup w.1 (Fin n), UniT u →
      φ w (u * tμ n w.1 μ * k) = (∏ i, Y w i ^ μ i) * (δnh w.1 μ : ℂ))
    {s : LocalEvenUnitary n v → FnL n v} (hsph : IsSph (tensorOverPlaces φ) s) (w : Ov v) {u : GL (EvenUnitaryIndex n) (Fv E w.1)}
    (hu : u ∈ unipotentRadicalGL (wtB n) (Fv E w.1)) (μ ν : Fin n → ℤ) (t : GL (EvenUnitaryIndex n) (Fv E w.1)) {k : GL (EvenUnitaryIndex n) (Fv E w.1)}
    (hk : k ∈ IntegralGLSubgroup w.1 (EvenUnitaryIndex n)) (ht : t.val = diagonal fun a => (unif w.1 ^ Sum.elim μ (-ν) a).val) :
    s (θ hs w (u * t * k)) 1 =
      ∏ i, Y w i ^ μ i * Y (cO w) i ^ ν i * (qv w.1 ^ (-((n : ℝ) - i - 1 / 2) * (μ i + ν i)) : ℝ) := by
  classical
  have qc : qv (cO w).1 = qv w.1 := by rw [qv_placeOver_eq_qE, qv_placeOver_eq_qE]
  have hne := (split_iff' w).1 hs
  let μ' : LocalCocharacter n v := fun x => if x = w then μ else ν
  have m1 : μ' w = μ := if_pos rfl
  have m2 : μ' (cO w) = ν := if_neg hne
  obtain ⟨a, ha⟩ : ∃ a : LocalSiegelLevi n v, a = tA μ' := ⟨_, rfl⟩
  have hpv : (pw w (mH a)).val = diagonal (Sum.elim (fun i => evO w (tU μ' i).val) fun i => evO w (star ((tU μ' i)⁻¹).val)) := by
    show (mat (mH a)).map (evO w) = _
    rw [ha, mat_siegelLevi_torus_eq_diagonal, diagonal_map (map_zero _)]
    congr 1; funext c; rcases c with c | c <;> rfl
  have hn : ∀ c, ‖Sum.elim (fun i => evO w (tU μ' i).val) (fun i => evO w (star ((tU μ' i)⁻¹).val)) c‖ =
      ‖(unif w.1 ^ Sum.elim μ (-ν) c).val‖ := by
    rintro (i | i)
    · simp only [Sum.elim_inl]
      rw [norm_evalAt_uniformiserPower, norm_unif_zpow, qv_placeOver_eq_qE, m1]
    · simp only [Sum.elim_inr, Pi.neg_apply]
      rw [norm_semilocalEval_star, semilocalEval_cocharacterUnit_inv, ← _root_.zpow_neg, norm_unif_zpow, norm_unif_zpow, qc, m2]
  have hD : (pw w (mH a))⁻¹ * t ∈ IntegralGLSubgroup w.1 (EvenUnitaryIndex n) := diag_K hpv ht hn fun c =>
    norm_ne_zero_iff.1 (by rw [hn]; exact norm_ne_zero_iff.2 (Units.ne_zero _))
  obtain ⟨u', b, hu', eU⟩ := mem_NH'.1 (θ_rad hs w hu)
  have hk2 := θ_K hs w (mul_mem hD hk)
  have e : θ hs w (u * t * k) = nH b * mH u' * mH a * θ hs w ((pw w (mH a))⁻¹ * t * k) := evenUnitaryComponent_injective w (by
    rw [pw_theta_eq_self, map_mul, map_mul, ← eU, pw_theta_eq_self, pw_theta_eq_self]; simp only [mul_assoc, mul_inv_cancel_left])
  have e2 : nH b * mH u' * mH a = mH (u' * a) * nH (skC ((u' * a)⁻¹).val b) := by
    rw [mul_assoc, ← map_mul, evenUnipotent_mul_evenLevi]
  rw [e, e2, sph_val hsph _ _ (by simpa only [mul_assoc] using hk2)]
  simp only [Pi.smul_apply, rt, one_mul, smul_eq_mul]
  have t1 : tensorOverPlaces φ (u' * a) = ((∏ i, Y w i ^ μ i) * (δnh w.1 μ : ℂ)) * ((∏ i, Y (cO w) i ^ ν i) * (δnh (cO w).1 ν : ℂ)) := by
    have : ∀ x : Ov v, φ x (gw x (u' * a)) = (∏ i, Y x i ^ μ' x i) * (δnh x.1 (μ' x) : ℂ) := fun x => by
      have := hφ x (gw x u') (μ' x) 1 (one_mem _) (unitriangular_iff_components.1 hu' x)
      rwa [mul_one, ← placeComponent_tA, ← map_mul, ← ha] at this
    rw [tensorOverPlaces, prod_placesOver_of_split hs w, this, this, m1, m2]
  have t2 : abA (u' * a) = qv w.1 ^ (-∑ i, μ i) * qv w.1 ^ (-∑ i, ν i) := by
    rw [absDet_mul₂, absDet_eq_one_of_unitriangular hu', one_mul, ha, absDet_torus_eq_prod_zpow, prod_placesOver_of_split hs w, m1, m2, qc]
  have A := arith (qv w.1) (residueCard_pos₃ _) μ ν
  rw [t1, t2, Finset.prod_mul_distrib, Finset.prod_mul_distrib, ← Complex.ofReal_prod, ← A]
  simp only [δnh, qc]
  ring
theorem gindikinKarpelevich_split_value (h : IsUnramifiedAdditiveDatum ψ) (hs : Split v) (hne : ∀ w i, Y w i ≠ 0)
    (hl : ∀ i j, ‖Y (chosenPlaceAbove₂ v) i * Y (cO (chosenPlaceAbove₂ v)) j‖ < 1)
    (hφ : ∀ (w : Ov v) (u : GL (Fin n) (Fv E w.1)) (μ : Fin n → ℤ), ∀ k ∈ IntegralGLSubgroup w.1 (Fin n), UniT u →
      φ w (u * tμ n w.1 μ * k) = (∏ i, Y w i ^ μ i) * (δnh w.1 μ : ℂ))
    {s : LocalEvenUnitary n v → FnL n v} (hsph : IsSph (tensorOverPlaces φ) s) :
    Integrable (fun b => s (xb b) 1) (volU n v) ∧ ∫ b, s (xb b) 1 ∂volU n v =
      ∏ i, ∏ j, (1 - Y (chosenPlaceAbove₂ v) i * Y (cO (chosenPlaceAbove₂ v)) j / (qv (chosenPlaceAbove₂ v).1 : ℂ)) / (1 - Y (chosenPlaceAbove₂ v) i * Y (cO (chosenPlaceAbove₂ v)) j) := by
  obtain ⟨w, hw⟩ : ∃ w, w = chosenPlaceAbove₂ v := ⟨_, rfl⟩
  rw [← hw] at hl ⊢
  let F : GL (EvenUnitaryIndex n) (Fv E w.1) → ℂ := fun γ => s (θ hs w γ) 1
  have G := gindikinKarpelevichSiegelParabolic_holds E w.1 n (Y w) (Y (cO w)) F (fun i => ⟨hne _ _, hne _ _⟩) hl
    (fun u hu μ ν t k hk ht => F_val h hs hφ hsph w hu μ ν t hk ht)
  let _ : MeasurableSpace (Fin n → Fin n → Fv E w.1) := borel _
  have : BorelSpace (Fin n → Fin n → Fv E w.1) := ⟨rfl⟩
  have me := (eS (n := n) hs w).toHomeomorph.measurableEmbedding
  have ev : ∀ b, s (xb b) 1 = F (lowerBlockUnipotent₃ (eS hs w b)) := fun b => by
    show _ = s (θ hs w _) 1
    rw [← pw_conj_nH_eq_lowG hs w b, splitInverse_evenUnitaryComponent, sph_right h hsph _ antidiagWeyl_mem_evenUnitaryIntegralPoints, xb, w0_inv]
  have mp := map_splitSkewEquiv (n := n) hs w
  simp only [ev]
  rw [← mp] at G
  exact ⟨me.integrable_map_iff.1 G.1, (me.integral_map _).symm.trans G.2⟩
end UnitaryLift.CasselmanShalikaAveraging
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryLift.SphericalIntertwiner
open AdelicSymplecticBasics (Pl Fv toV)
open SymplecticTransfer
theorem split_gindikinKarpelevich {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {v : V E} {ψ : Psi v} (h : IsUnramifiedAdditiveDatum ψ) (ho : Odd ψ)
    (hs : Split v) {y : Ov v → Fin n → ℂ} (hy : ∀ w i, y w i ≠ 0)
    (hl : ∀ i j, ‖y (chosenPlaceAbove₂ v) i * y (cO (chosenPlaceAbove₂ v)) j‖ < 1) {W : FnL n v} {f f' : LocalEvenUnitary n v → FnL n v}
    (hW : IsTensorCasselmanShalika ψ y W) (hf : IsSph W f) (hf' : IsSph (dualWhittakerFunction₂ W) f')
    (hi : ∀ x a, Integrable (fun b => f ((w0 n _)⁻¹ * nH b * x) a) (volU n v)) (x : LocalEvenUnitary n v) (a : LocalSiegelLevi n v) :
    (∏ i, ∏ j, (1 - y (chosenPlaceAbove₂ v) i * y (cO (chosenPlaceAbove₂ v)) j)) * SiegelIntertwiningIntegral f x a = invAsaiLValueAtOne y * f' x a := by
  obtain ⟨W', hW', rfl⟩ := hW
  obtain ⟨σ, φ, h1, h2, h3⟩ := CasselmanShalikaAveraging.integral_tensorOverPlaces_average h ho hy hW'
  have hWK : ∀ k ∈ SemilocalIntegralGL (Fin n) v, rt k (tensorOverPlaces W') = tensorOverPlaces W' := CasselmanShalikaAveraging.rightTranslate_tensorOverPlaces_of_integral fun w g k hk => by
    obtain ⟨u, μ, k', hk', hu, rfl⟩ := iwasawa_GL g
    rw [mul_assoc, hW' w u μ _ (mul_mem hk' hk) hu, hW' w u μ _ hk' hu]
  have hI : IwasawaProperties n v := ⟨iwasawa_levi, iwasawa_evenUnitary h, iwasawa_oddUnitary_borel h, fun a b _ => Ht_eq a b, fun f hf hN =>
    ⟨(quotientIntegral_evenUnitary_eq_tsum h f hN).1, (quotientIntegral_evenUnitary_eq_tsum h f hN).2, quotientIntegral_rightTranslate (isClosed_unitaryUnipotentRadical _) isOpen_evenIntegralSubgroup isCompact_evenIntegralSubgroup (unimod_H h _) inferInstance f
      hf.continuous.measurable hN⟩⟩
  obtain ⟨s, hsph, -⟩ := Sec.f_sph hI (tensorOverPlaces φ) h2
  obtain ⟨I1, I2⟩ := CasselmanShalikaAveraging.gindikinKarpelevich_split_value (Y := fun w i => y w (σ w i)) h hs (fun w i => hy _ _) (fun i j => hl _ _) h1 hsph
  refine reduce h hf hf' (fun a => ?_) x a
  have hh : Integrable (fun b => f (CasselmanShalikaAveraging.xb b) (dSign n _ * stU a)) (volU n v) := by
    simpa only [mul_one] using hi 1 (dSign n _ * stU a)
  have M : SiegelIntertwiningIntegral f 1 a = (∫ b, s (CasselmanShalikaAveraging.xb b) 1 ∂volU n v) * dualWhittakerFunction₂ (tensorOverPlaces W') a := by
    have e := CasselmanShalikaAveraging.avg_main h (CasselmanShalikaAveraging.IntegralGLProductMeasure n v) CasselmanShalikaAveraging.κK_cont CasselmanShalikaAveraging.κK_mem hWK h2 h3 hf hsph (dSign n _ * stU a) hh I1
    simpa only [SiegelIntertwiningIntegral, mul_one, dualWhittakerFunction₂] using e
  have sym : ∀ G : Fin n → Fin n → ℂ, ∏ i, ∏ j, G (σ (chosenPlaceAbove₂ v) i) (σ (cO (chosenPlaceAbove₂ v)) j) = ∏ i, ∏ j, G i j := fun G => by
    rw [Equiv.prod_comp (σ (chosenPlaceAbove₂ v)) (fun i => ∏ j, G i (σ (cO (chosenPlaceAbove₂ v)) j))]
    exact Finset.prod_congr rfl fun i _ => Equiv.prod_comp (σ (cO (chosenPlaceAbove₂ v))) (G i)
  have z : ∀ i j, 1 - y (chosenPlaceAbove₂ v) i * y (cO (chosenPlaceAbove₂ v)) j ≠ 0 := fun i j e => by
    have := hl i j
    rw [← sub_eq_zero.1 e] at this
    simp at this
  rw [M, I2, invAsaiLValueAtOne, if_pos hs, ← mul_assoc]
  congr 1
  rw [← sym fun i j => 1 - y (chosenPlaceAbove₂ v) i * y (cO (chosenPlaceAbove₂ v)) j, ← sym fun i j => 1 - y (chosenPlaceAbove₂ v) i * y (cO (chosenPlaceAbove₂ v)) j / residueCardAbove v,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [mul_div_cancel₀ _ (z _ _)]
  rfl
end UnitaryLift.SphericalIntertwiner
end
end
