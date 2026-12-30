import Gln.AutomorphicForms.UnramifiedPlaces.Rigidity.Voronoi.LocalOperators

open NumberField IsDedekindDomain Filter Topology Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Matrix.Norms.Operator

noncomputable section
namespace UnramifiedPlaces.PotentialAutomorphy.CuspFormRigidity
open GeneralLinearForms GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.Main.Top
open GeneralLinearForms.Steinberg (AdicGeneralLinear)
open GeneralLinearForms.Arcs (Bump zInf archMatrixCharacterTwist intAt muAt FarRight FinOrder IsLocal IsStd placeNormNegPow pol eulerTw)
open Grand.Jacquet (realMat)

namespace VoronoiContinuation
variable {r : ℕ} {v : Pl ℚ}

theorem tr_eq (x : EE ℚ) : Automorphic.Tate.tr x = Algebra.trace ℝ (EE ℚ) x :=
  LinearMap.congr_fun ((mixedEmbedding.latticeBasis ℚ).ext (f₁ := (Automorphic.Tate.tr (F := ℚ)).toLinearMap) (f₂ := Algebra.trace ℝ (EE ℚ)) fun i => by
    rw [mixedEmbedding.latticeBasis_apply, GeneralLinearForms.Proofs₂.QuadraticExtensionData.trace_mixedEmbedding₂]; exact Automorphic.Tate.tr_embedding _) x

theorem psi_prod (S : Finset (Pl ℚ)) : ∀ z : Ad ℚ, (∀ v ∉ S, ‖pv v z‖ ≤ 1) → psi z = ee (pinf z) * ∏ v ∈ S, psi (RankinSelbergDefinitions.ev v (pv v z)) := by
  have P := adelic_analysis_additive_character ℚ
  induction S using Finset.induction_on with
  | empty => exact fun z h => by rw [Finset.prod_empty, mul_one, P.2.2.2.2 z fun v => h v (by simp)]
  | insert u S hu ih =>
    intro z h
    have B := (adelic_analysis_basis_statement ℚ).ev u (pv u z)
    have e (w) (c : w ≠ u) : pv w (z - RankinSelbergDefinitions.ev u (pv u z)) = pv w z := by rw [map_sub, B.2.2 w c, sub_zero]
    have := ih (z - RankinSelbergDefinitions.ev u (pv u z)) fun w hw => by
      by_cases c : w = u
      · subst c; rw [map_sub, B.2.1, sub_self, norm_zero]; exact zero_le_one
      · rw [e w c]; exact h w (by simp [c, hw])
    rw [map_sub, B.1, sub_zero, Finset.prod_congr rfl fun w hw => by rw [e w fun c => hu (c ▸ hw)]] at this
    rw [Finset.prod_insert hu, mul_left_comm, ← this, ← P.1, add_sub_cancel]

def lastCol (y : Fin r → Ad ℚ) : Matrix (Fin r) (Fin r) (Ad ℚ) := of fun i j => if j.val + 1 = r then y i else 0
theorem norm_lastCol {y : Fin r → Ad ℚ} {R : ℝ} (h : ∀ i, ‖pinf (y i)‖ ≤ R) : ‖realMat (lastCol y)‖ ≤ |R| := by
  refine (pi_norm_le_iff_of_nonneg (abs_nonneg R)).2 fun p => ?_
  change ‖pinf (if p.2.val + 1 = r then y p.1 else 0)‖ ≤ |R|
  split_ifs
  · exact (h _).trans (le_abs_self R)
  · rw [map_zero, norm_zero]; exact abs_nonneg R
theorem archMatrixCharacter_lastCol (hr : 1 ≤ r) (B : BumpFunctionData r) (y : Fin r → Ad ℚ) (h : G ℚ r) : archMatrixCharacterTwist B (lastCol y) (rm h) = B (rm h) * ee (pinf (lastRow₄ h ⬝ᵥ y)) := by
  obtain ⟨a, ha⟩ : ∃ a : Fin r, a.val + 1 = r := ⟨⟨r - 1, by omega⟩, by simp only; omega⟩
  have e : ((lastCol y).map pinf * of (rm h).curry).trace = pinf (lastRow₄ h ⬝ᵥ y) := by
    rw [lastRow_eq_of_succ_eq ha, dotProduct, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.diag_apply, Matrix.mul_apply, Finset.sum_eq_single a (fun b _ e => ?_) (by simp), map_mul, mul_comm]
    · rw [map_apply, lastCol, of_apply, of_apply, if_pos ha]; rfl
    · rw [map_apply, lastCol, of_apply, if_neg fun c => e (Fin.ext (by omega)), map_zero, zero_mul]
  rw [← e, ee, ← tr_eq, archMatrixCharacterTwist, Real.fourierChar_apply]
  congr 2
  push_cast
  exact mul_right_comm _ _ _
theorem norm_archMatrixCharacter_le (B : BumpFunctionData r) (ξ : Matrix (Fin r) (Fin r) (Ad ℚ)) (x) : ‖archMatrixCharacterTwist B ξ x‖ ≤ ‖B x‖ := by
  rw [archMatrixCharacterTwist, norm_mul, Circle.norm_coe, mul_one]

def kk (S : Finset (Pl ℚ)) (K : Cut r) (c : Coef) (y : Fin r → Ad ℚ) (v : Pl ℚ) (x : AdicGeneralLinear v r) : ℂ :=
  (if v ∈ S then K.κ v x else kv v (c · v) (r + 1) x) * lastRowCharacter₂ (fun i => pv v (y i)) x

variable {S T : Finset (Pl ℚ)} {K : Cut r} {c : Coef} {y : Fin r → Ad ℚ}

theorem ker_twist (hr : 1 ≤ r) (hkv : GodementJacquetKernelStatement) (ST : S ⊆ T) (hy : ∀ v ∉ T, ‖fun i => pv v (y i)‖ ≤ 1) (h : G ℚ r) :
    ker S K c h * psi (lastRow₄ h ⬝ᵥ y) = archMatrixCharacterTwist K.B (lastCol y) (rm h) * ∏ᶠ v, kk S K c y v (gv v h) := by
  have C := adelicAnalysis_aux_three_holds ℚ r
  have f := eventually_cofinite.1 ((C.ae h).and T.eventually_cofinite_notMem)
  have o (v) (hv : v ∉ f.toFinset) : gv v h ∈ KO v r ∧ v ∉ T := by_contra fun c => hv (f.mem_toFinset.2 c)
  have e (v) : pv v (lastRow₄ h ⬝ᵥ y) = lastRow₄ (gv v h) ⬝ᵥ fun i => pv v (y i) := by
    simp only [dotProduct, map_sum, map_mul, Proofs₂.ConverseMirabolicTranslates.localComponent_lastRow]
  have k (v) (hv : v ∉ f.toFinset) : (if v ∈ S then K.κ v (gv v h) else kv v (c · v) (r + 1) (gv v h)) = 1 := by
    rw [if_neg fun m => (o v hv).2 (ST m), ((hkv r hr v _ _).inv _ (o v hv).1).1]
  have d (v) (hv : v ∉ f.toFinset) : ‖lastRow₄ (gv v h) ⬝ᵥ fun i => pv v (y i)‖ ≤ 1 := dot_le hr (fun i j => ((C.ko v _).1 (o v hv).1 i j).1) (hy v (o v hv).2)
  rw [ker, archMatrixCharacter_lastCol hr, psi_prod f.toFinset _ fun v hv => (e v).symm ▸ d v hv,
    finprod_eq_prod_of_mulSupport_subset (s := f.toFinset) _ fun v hv => by_contra fun m => hv (k v m),
    finprod_eq_prod_of_mulSupport_subset (s := f.toFinset) _ fun v hv => by_contra fun m => hv (by
      show kk S K c y v (gv v h) = 1
      rw [kk, k v m, lastRowCharacter₂, psi_ev (d v m), mul_one])]
  simp only [kk, lastRowCharacter₂, e, Finset.prod_mul_distrib]
  ring

theorem foldr_left (k : ∀ v : Pl ℚ, AdicGeneralLinear v r → ℂ) (φ : Fn r) (g : G ℚ r) : ∀ l : List (Pl ℚ),
    l.foldr (fun v => convolutionAt v (k v)) (fun h => φ (g * h)) = fun h => l.foldr (fun v => convolutionAt v (k v)) φ (g * h)
  | [] => rfl
  | w :: l => by
    funext h
    simp only [List.foldr_cons, foldr_left k φ g l, convolutionAt_eq_integral, mul_assoc]

theorem pol_near {τ : Class r} {β γ} (hl : IsLocal v τ.al β γ) {a s : ℂ} (ha : ‖a‖ ≤ 1) (hs : 3 ≤ s.re) :
    pol β (a * placeNormNegPow v s) ≠ 0 ∧ ‖(pol β (a * placeNormNegPow v s))⁻¹ - 1‖ ≤ 2 ^ (r + 1) * q v ^ (-2 : ℝ) := by
  have q2 := q_two v
  have q0 : 0 < q v := by linarith
  refine factor_near β _ hl.roots.1 (by positivity) ?_ fun z hz => ?_
  · rw [Real.rpow_neg q0.le, Real.rpow_two, one_div]
    exact inv_anti₀ two_pos (by nlinarith)
  · have h1 : ‖z‖ ^ 2 < q v := hl.roots.2 z hz
    have h2 : ‖z‖ ≤ q v := by nlinarith [norm_nonneg z]
    have h3 : placeNormNegPow v s = (q v : ℂ) ^ (-s) := rfl
    have h4 : q v ^ (-s).re ≤ q v ^ (-3 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by rw [neg_re]; linarith)
    rw [norm_mul, norm_mul, h3, norm_cpow_eq_rpow_re_of_pos q0, show (-2 : ℝ) = 1 + -3 by norm_num, Real.rpow_add q0, Real.rpow_one]
    exact mul_le_mul h2 ((mul_le_of_le_one_left (by positivity) ha).trans h4) (by positivity) q0.le

theorem far (hr : 1 ≤ r) (hkv : GodementJacquetKernelStatement) (heu : St_euler) (ht : TamagawaIdentity) (hc : ∀ i v, ‖c i v‖ = if v ∈ S then 0 else 1) {τ : Class r} {β : Sys ℚ} {γ : Pl ℚ → ℂ → ℂ}
    (hl : ∀ v, IsLocal v τ.al (β v) (γ v)) {φ : Fn r} (hφ : τ.Has φ) (ST : S ⊆ T) (hy : ∀ v ∉ T, ‖fun i => pv v (y i)‖ ≤ 1) (sph : SphOff T φ) {s : ℂ} (hs : r + 3 ≤ s.re) (g : G ℚ r) :
    (∏ i ∈ Finset.range (r + 1), eulerTw (c i) β s) * zInf (archMatrixCharacterTwist K.B (lastCol y)) s ((T.toList.map fun v => ∏ i ∈ Finset.range (r + 1), pol (β v) (c i v * placeNormNegPow v s)).prod •
      T.toList.foldr (fun v => convolutionAt v fun x => kk S K c y v x * absPow₂ (s + (r - 1) / 2) x) φ) g = zeta S K c (twist y g φ) (s + (r - 1) / 2) := by
  have r1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have c1 (i v) : ‖c i v‖ ≤ 1 := by rw [hc]; split_ifs; exacts [zero_le_one, le_rfl]
  have p (i v) := pol_near (hl v) (c1 i v) (show 3 ≤ s.re by linarith)
  have hs' : (r : ℝ) + 1 ≤ (s + (r - 1) / 2).re := by simp; linarith
  have A (v) := hkv r hr v (c · v) (r + 1)
  have := heu r hr T c _ (kk S K c y) (fun h => φ (g * h)) _ _ (s + (r - 1) / 2) (fun i v _ => c1 i v) (Arcs.ZetaIntegralContinuation.bump_archMatrixCharacter K.bump (lastCol y))
    ⟨hφ.cont.comp (continuous_const_mul g), hφ.bdd.imp fun _ h _ => h _⟩ (fun v hv x hx h => by simp only [← mul_assoc, sph v hv x hx]) hs' (fun v _ => ?_) (fun v hv => ?_)
    (hasProd_off (r + 1) (fun i v => pol (β v) (c i v * placeNormNegPow v s)) (fun i v => (p i v).1) ((number_field_places_second_quadratic_statement ℚ 2 one_lt_two).mul_left _) (fun i v => (p i v).2) T)
  · rw [foldr_left, add_sub_cancel_right] at this
    rw [Finset.prod_map_toList, zeta]
    refine Eq.trans ?_ (this.symm.trans (integral_congr_ae (.of_forall fun h => ?_)))
    · rw [mul_assoc]
      refine congrArg₂ _ rfl ?_
      simp only [zInf, Pi.smul_apply, smul_eq_mul, ← integral_const_mul, one_mul]
      congr 1
      funext x
      ring
    · simp only [twist, ← ker_twist hr hkv ST hy]
      ring
  · by_cases m : v ∈ S
    · have e : kk S K c y v = fun x => K.κ v x * lastRowCharacter₂ (fun i => pv v (y i)) x := funext fun x => by rw [kk, if_pos m]
      have := step_mul (K.step v) (isLocallyConstant_additiveCharacter fun i => pv v (y i))
      rw [e]
      exact ⟨this.1.continuous, step_int (step_mul this (isLocallyConstant_absPow _))⟩
    · have e : kk S K c y v = fun x => kv v (c · v) (r + 1) x * lastRowCharacter₂ (fun i => pv v (y i)) x := funext fun x => by rw [kk, if_neg m]
      rw [e]
      refine ⟨(isLocallyConstant_localKernel (A v)).continuous.mul (isLocallyConstant_additiveCharacter _).continuous, ?_⟩
      simp only [mul_right_comm _ (lastRowCharacter₂ _ _)]
      exact ((A v).int (fun i => c1 i v) _ hs').1.mul_bdd (isLocallyConstant_additiveCharacter _).continuous.aestronglyMeasurable (.of_forall fun x => (norm_lastRowCharacter₂ _ x).le)
  · have m : v ∉ S := fun m => hv (ST m)
    have e : kk S K c y v = kv v (c · v) (r + 1) := funext fun x => by rw [kk, if_neg m, kv_mul_additiveCharacter_of_norm_le_one hr (A v) (hy v hv)]
    refine ⟨e, fun h _ => ?_⟩
    have := congrFun (ht r hr v τ _ _ (c · v) φ s (hl v) (fun i => (hc i v).trans (if_neg m)) hφ (sph v hv) (by linarith)) (g * h)
    rw [e, eq_inv_mul_iff_mul_eq₀ (Finset.prod_ne_zero_iff.2 fun i _ => (p i v).1), ← this]
    simp only [Pi.smul_apply, smul_eq_mul, convolutionAt_eq_integral, mul_assoc g]

theorem zeta_sum (hr : 1 ≤ r) (hker : St_ker) (hc : Disc S c) {ι : Type} (F : Finset ι) {φ : ι → Fn r} (h : ∀ i ∈ F, Bc (φ i)) (g : G ℚ r) {s : ℂ} (hs : r + 1 ≤ s.re) :
    ∑ i ∈ F, zeta S K c (twist y g (φ i)) s = zeta S K c (twist y g (∑ i ∈ F, φ i)) s := by
  have P := adelic_analysis_additive_character ℚ
  simp only [zeta, twist, Finset.sum_apply, Finset.mul_sum]
  refine (integral_finsetSum _ fun i hi => ?_).symm
  obtain ⟨C, hC⟩ := (h i hi).bdd
  exact ((hker r hr S K c hc).2.2.2.2 s hs).mul_bdd (c := C)
    ((P.2.2.1.comp (Proofs₂.ConverseWeightClass.continuous_lastRow₂.dotProduct continuous_const)).mul ((h i hi).cont.comp (continuous_const_mul g))).aestronglyMeasurable
    (.of_forall fun x => by rw [norm_mul, P.2.1, one_mul]; exact hC _)

theorem nrm_smul (a : ℂ) (f : Fn r) : nrm (a • f) = ‖a‖ * nrm f := by
  simp only [nrm, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, integral_const_mul]
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg a)]

theorem nrm_sum (H : HilbertSpaceProperties r) (hcl : ∀ σ : Class r, CuspidalClassProperties σ) (F : Finset (Class r)) {φ : Class r → Fn r} (h : ∀ τ ∈ F, τ.Has (φ τ)) :
    Fa (∑ τ ∈ F, φ τ) ∧ nrm (∑ τ ∈ F, φ τ) ^ 2 = ∑ τ ∈ F, nrm (φ τ) ^ 2 := by
  obtain ⟨e, he⟩ := H.emb
  have k : Fa (∑ τ ∈ F, φ τ) ∧ e (∑ τ ∈ F, φ τ) = ∑ τ ∈ F, e (φ τ) := by
    induction F using Finset.induction_on with
    | empty =>
      have z : Fa (0 : Fn r) := ⟨⟨⟨continuous_const, 0, by simp⟩, fun _ _ _ => rfl⟩, fun _ _ => rfl⟩
      exact ⟨z, by simpa using (he 1 0 0 z z).2.1⟩
    | insert τ F hτ ih =>
      obtain ⟨a, b⟩ := ih fun σ m => h σ (Finset.mem_insert_of_mem m)
      have := he 1 _ _ (h τ (Finset.mem_insert_self _ _)).toFa a
      rw [one_smul, one_smul, b] at this
      rw [Finset.sum_insert hτ, Finset.sum_insert hτ]
      exact ⟨this.1, this.2.1⟩
  refine ⟨k.1, ?_⟩
  rw [(he 1 _ _ k.1 k.1).2.2.2, k.2, norm_sum_sq F _ fun σ m τ m' ne => ?_]
  · exact Finset.sum_congr rfl fun τ m => by rw [(he 1 _ _ (h τ m).toFa k.1).2.2.2]
  · rw [← (he 1 _ _ (h τ m').toFa (h σ m).toFa).2.2.1]
    exact (hcl τ).orth σ _ _ ne.symm (h τ m') (h σ m)

theorem op_inf (H : HilbertSpaceProperties r) {β : BumpFunctionData r} (hβ : Bump β) (s : ℂ) : ∃ L, OperatorProperties {g | IsTrivialOff ∅ g ∧ rm g ∈ tsupport β} L (zInf β s) :=
  (H.opInf β hβ |s.re|).imp fun _ h => H.op _ _ _ (h β s hβ (fun _ => le_rfl) le_rfl)
theorem keep_inf (H : HilbertSpaceProperties r) {β : BumpFunctionData r} (hβ : Bump β) (s : ℂ) {U : Set (AdicGeneralLinear v r)} {f : Fn r} (hf : IsFixedByLocalSet v U f) : IsFixedByLocalSet v U (zInf β s f) := fun u hu g => by
  obtain ⟨L, O⟩ := op_inf H hβ s
  rw [O.right _ fun x hx => comm_of (hx.1 v (Set.notMem_empty v)) u]
  simp only [hf u hu]
theorem fixed_sum_smul {ι : Type} (F : Finset ι) (a : ι → ℂ) {f : ι → Fn r} {U : Set (AdicGeneralLinear v r)} (h : ∀ i ∈ F, IsFixedByLocalSet v U (f i)) : IsFixedByLocalSet v U (∑ i ∈ F, a i • f i) := fun u hu g => by
  simp only [Finset.sum_apply, Pi.smul_apply]
  exact Finset.sum_congr rfl fun i hi => by rw [h i hi u hu]
theorem has_smul {τ : Class r} (A : CuspidalClassProperties τ) (a : ℂ) {f : Fn r} (h : τ.Has f) : τ.Has (a • f) :=
  let ⟨V, hV⟩ := A.sub
  (hV _).1 (V.smul_mem a ((hV f).2 h))
theorem waves_sum (H : HilbertSpaceProperties r) {β : BumpFunctionData r} (hβ : Bump β) (s : ℂ) {ι : Type} (F : Finset ι) (a : ι → ℂ) {f : ι → Fn r} (h : ∀ i ∈ F, Bc (f i)) (l : List (Matrix (Fin r) (Fin r) (Ad ℚ))) :
    (∀ i ∈ F, Bc (l.foldr (fun ξ (f : Fn r) => zInf (archMatrixCharacterTwist β ξ) s f) (f i))) ∧
    l.foldr (fun ξ (f : Fn r) => zInf (archMatrixCharacterTwist β ξ) s f) (∑ i ∈ F, a i • f i) = ∑ i ∈ F, a i • l.foldr (fun ξ (f : Fn r) => zInf (archMatrixCharacterTwist β ξ) s f) (f i) := by
  induction l with
  | nil => exact ⟨h, rfl⟩
  | cons ξ l ih =>
    obtain ⟨L, O⟩ := op_inf H (Arcs.ZetaIntegralContinuation.bump_archMatrixCharacter hβ ξ) s
    simp only [List.foldr_cons, ih.2]
    exact ⟨fun i hi => (O.keep _).1 (ih.1 i hi), O.sum _ _ _ _ ih.1⟩

def At' (τ : Class r) (D : Finset (Pl ℚ)) (U : ∀ v : Pl ℚ, Set (AdicGeneralLinear v r)) (f : Fn r) : Prop := τ.Has f ∧ SphOff D f ∧ ∀ v ∈ D, IsFixedByLocalSet v (U v) f
def Size (τ : Class r) (D : Finset (Pl ℚ)) (β : BumpFunctionData r) (s : ℂ) (n N : ℕ) (C₁ C₂ b : ℝ) (Λ : ℂ) (Y φ : Fn r) : Prop := ∃ L γ : ℝ, 0 ≤ L ∧ 0 < γ ∧ ‖Λ‖ ≤ C₁ * L ^ n ∧
  nrm Y ≤ b * γ ^ n * nrm φ ∧ ∀ (ξ : Matrix (Fin r) (Fin r) (Ad ℚ)) f, τ.Has f → SphOff D f → L * γ * nrm (zInf (archMatrixCharacterTwist β ξ) s f) ^ 2 ≤ C₂ * (1 + ‖realMat ξ‖) ^ N * nrm f ^ 2

theorem bound (H : HilbertSpaceProperties r) (hcl : ∀ σ : Class r, CuspidalClassProperties σ) {β : BumpFunctionData r} (hβ : Bump β) {s : ℂ} {D : Finset (Pl ℚ)} {U : ∀ v : Pl ℚ, Set (AdicGeneralLinear v r)} (nice : ∀ v, Nice (U v))
    {n N : ℕ} {C₁ C₂ C₃ b : ℝ} (b0 : 0 ≤ b) {g : G ℚ r} (sob : ∀ (β' : BumpFunctionData r) f, Bump β' → (∀ y, ‖β' y‖ ≤ ‖β y‖) → Fa f → SphOff D f →
      (∀ v ∈ D, IsOpen (U v) ∧ U v ⊆ KO v r ∧ IsFixedByLocalSet v (U v) f) → ‖zInf β' s f g‖ ^ 2 * ∏ v ∈ D, vol (U v) ≤ C₃ * nrm f ^ 2)
    (F : Finset (Class r)) {φ Y : Class r → Fn r} {Λ : Class r → ℂ}
    (h : ∀ τ ∈ F, τ.Has (φ τ) ∧ At' τ D U (Y τ) ∧ Size τ D β s n N C₁ C₂ (b * ∏ v ∈ D, √(vol (U v))) (Λ τ) (Y τ) (φ τ))
    (l : List (Matrix (Fin r) (Fin r) (Ad ℚ))) (hl : l.length = 2 * n + 1) : ‖l.foldr (fun ξ (f : Fn r) => zInf (archMatrixCharacterTwist β ξ) s f) (∑ τ ∈ F, Λ τ • Y τ) g‖ ≤
      √|C₃| * |C₁| * |C₂| ^ n * b * nrm (∑ τ ∈ F, φ τ) * (l.map fun ξ => (1 + ‖realMat ξ‖) ^ N).prod := by
  obtain _ | ⟨ξ, l⟩ := l
  · simp at hl
  have hl : l.length = 2 * n := by simpa using hl
  have w1 (ξ : Matrix (Fin r) (Fin r) (Ad ℚ)) : 1 ≤ (1 + ‖realMat ξ‖) ^ N := one_le_pow₀ (by simp)
  obtain ⟨p1, p2⟩ := prod_le_sq |C₂| (abs_nonneg _) _ w1 l
  rw [List.foldr_cons, List.map_cons, List.prod_cons, (waves_sum H hβ s F Λ (fun τ m => (h τ m).2.1.1.toBc) l).2]
  set W := (l.map fun ξ => (1 + ‖realMat ξ‖) ^ N).prod
  set Z : Fn r → Fn r := fun f => l.foldr (fun ξ (f : Fn r) => zInf (archMatrixCharacterTwist β ξ) s f) f with hZ
  have V0 : 0 < ∏ v ∈ D, vol (U v) := Finset.prod_pos fun v _ => (nice v).2.2
  have V2 : (∏ v ∈ D, √(vol (U v))) ^ 2 = ∏ v ∈ D, vol (U v) := by
    rw [← Finset.prod_pow]
    exact Finset.prod_congr rfl fun v _ => Real.sq_sqrt (nice v).2.2.le
  have k (τ) (m : τ ∈ F) : At' τ D U (Z (Y τ)) ∧ nrm (Λ τ • Z (Y τ)) ^ 2 ≤ C₁ ^ 2 * (|C₂| ^ (2 * n) * W ^ 2) * (b ^ 2 * ∏ v ∈ D, vol (U v)) * nrm (φ τ) ^ 2 := by
    obtain ⟨-, a, L, γ, L0, γ0, h1, h3, h4⟩ := h τ m
    obtain ⟨i1, i2⟩ := fold_le (p := At' τ D U) (ν := fun f => nrm f ^ 2) (Y := fun ξ (f : Fn r) => zInf (archMatrixCharacterTwist β ξ) s f) (mul_nonneg L0 γ0.le)
      (b := fun ξ => |C₂| * (1 + ‖realMat ξ‖) ^ N) (fun ξ => by positivity) a l fun ξ _ f hf => by
        have B := Arcs.ZetaIntegralContinuation.bump_archMatrixCharacter hβ ξ
        refine ⟨⟨((hcl τ).keep f hf.1).2.2.1 _ s B, fun v hv => keep_inf H B s (hf.2.1 v hv), fun v hv => keep_inf H B s (hf.2.2 v hv)⟩, (h4 ξ f hf.1 hf.2.1).trans ?_⟩
        gcongr
        exact le_abs_self _
    rw [hl] at i2 p2
    rw [nrm_smul, ← V2, ← mul_pow b]
    exact ⟨i1, cancel (norm_nonneg _) γ0 (by positivity) (nrm_nonneg _) h1 (i2.trans (mul_le_mul_of_nonneg_right p2 (sq_nonneg _))) h3⟩
  obtain ⟨f1, f2⟩ := nrm_sum H hcl F fun τ m => has_smul (hcl τ) (Λ τ) (k τ m).1.1
  have f3 := f2.trans_le (Finset.sum_le_sum fun τ m => (k τ m).2)
  rw [← Finset.mul_sum, ← (nrm_sum H hcl F fun τ m => (h τ m).1).2] at f3
  have f4 := (sob _ _ (Arcs.ZetaIntegralContinuation.bump_archMatrixCharacter hβ ξ) (norm_archMatrixCharacter_le β ξ) f1 (fun v hv => fixed_sum_smul F Λ fun τ m => (k τ m).1.2.1 v hv)
    fun v hv => ⟨(nice v).1, (nice v).2.1, fixed_sum_smul F Λ fun τ m => (k τ m).1.2.2 v hv⟩).trans (mul_le_mul (le_abs_self _) f3 (sq_nonneg _) (abs_nonneg _))
  have n0 := nrm_nonneg (∑ τ ∈ F, φ τ)
  have W0 : 0 ≤ W := zero_le_one.trans p1
  refine le_trans (abs_le_of_sq_le_sq' (b := √|C₃| * |C₁| * |C₂| ^ n * b * nrm (∑ τ ∈ F, φ τ) * W) (le_of_mul_le_mul_right (f4.trans_eq ?_) V0) (by positivity)).2
    (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left W0 (w1 ξ)) (by positivity))
  simp only [mul_pow, Real.sq_sqrt (abs_nonneg C₃), sq_abs C₁]
  ring

theorem g_pos (hr : 1 ≤ r) (hloc : St_local) (hlow : St_low) {A : ℕ} (hA : r + 3 ≤ A) {τ : Class r} {β γ} (hl : IsLocal v τ.al β γ) {s : ℂ} (hs : s.re = 1 / 2 - A) :
    0 < ‖γ (placeNormNegPow v s)‖ := by
  obtain ⟨φ, z, h⟩ := τ.ex
  obtain ⟨S, m, a, b⟩ := (hloc.lvl r φ h.cont).1 h.lvl
  obtain ⟨c, c0, hc⟩ := hlow r hr v m A hA
  refine c0.trans_le (hc τ β γ s hl ⟨φ, z, h, ?_⟩ hs)
  by_cases e : v ∈ S
  exacts [b v e, fun x hx => a v e x hx.1]

end VoronoiContinuation
end UnramifiedPlaces.PotentialAutomorphy.CuspFormRigidity
