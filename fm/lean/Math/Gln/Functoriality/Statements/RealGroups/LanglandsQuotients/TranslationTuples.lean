import Gln.Functoriality.Statements.Statements.LanglandsQuotients.RealQuotients
section
open Matrix
open scoped ContDiff
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace InducedModule.TranslationTuples
open SymplecticTransfer (rt)
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.BadulescuRenardClassification AutomorphicRepresentationsGL.Loc
open LocalHarmonicAnalysis.Lr (Eqv)
open LocalHarmonicAnalysis.Lr.D (ch)
variable {n : ℕ}
def en (a b : Fin n) : GLFunction n ℝ := fun g => (g.val a b : ℝ)
def iv (a b : Fin n) : GLFunction n ℝ := fun g => ((g⁻¹).val a b : ℝ)
theorem smoothG_en (a b : Fin n) : SmoothG (en a b) :=
  ⟨fun x => (x a b : ℝ), (Complex.ofRealCLM.contDiff.comp (by fun_prop : ContDiff ℝ ∞ fun x : Fin n → Fin n → ℝ => x a b)).contDiffOn,
    fun _ => rfl⟩
theorem smoothG_iv (a b : Fin n) : SmoothG (iv a b) := by
  have := smoothG_comp_starGL (smoothG_en b.rev a.rev)
  convert this using 1
  funext g
  simp [iv, en, SymplecticTransfer.starGL_val]
theorem sum_en_mul_iv (a b : Fin n) (g) : ∑ j, en a j g * iv j b g = if a = b then 1 else 0 := by
  have := congrFun (congrFun g.mul_inv a) b
  rw [mul_apply, one_apply] at this
  simp only [en, iv]
  rw [show (if a = b then (1 : ℂ) else 0) = ((if a = b then (1 : ℝ) else 0 : ℝ) : ℂ) by split_ifs <;> simp, ← this]
  push_cast; rfl
theorem sum_iv_mul_en (a b : Fin n) (g) : ∑ j, iv a j g * en j b g = if a = b then 1 else 0 := by
  have := sum_en_mul_iv a b g⁻¹
  simp only [en, iv, inv_inv] at this ⊢
  exact this
theorem en_mul_eq_sum (a b : Fin n) (g k) : en a b (g * k) = ∑ j, en a j g * en j b k := by
  simp [en, mul_apply]
theorem iv_mul_eq_sum (a b : Fin n) (g k) : iv a b (g * k) = ∑ j, iv a j k * iv j b g := by
  have := en_mul_eq_sum a b k⁻¹ g⁻¹
  rw [← _root_.mul_inv_rev] at this
  exact this
theorem cancel {v : Fin n → ℂ} {g} (h : ∀ j, ∑ c, v c * en c j g = 0) (d) : v d = 0 := by
  have : ∑ j, (∑ c, v c * en c j g) * iv j d g = v d := by
    simp only [Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
    simp [← Finset.mul_sum, sum_en_mul_iv]
  rw [← this]; simp [h]
def hh : (Fin n → GLFunction n ℝ) →ₗ[ℂ] (Fin n → GLFunction n ℝ) where
  toFun H j := ∑ c, H c * en c j
  map_add' a b := by funext j; simp [add_mul, Finset.sum_add_distrib]
  map_smul' a b := by funext j; simp [Finset.smul_sum]
def TupleInverseContraction : (Fin n → GLFunction n ℝ) →ₗ[ℂ] (Fin n → GLFunction n ℝ) where
  toFun H j := ∑ c, H c * iv c j
  map_add' a b := by funext j; simp [add_mul, Finset.sum_add_distrib]
  map_smul' a b := by funext j; simp [Finset.smul_sum]
theorem hh_apply (H : Fin n → GLFunction n ℝ) (j g) : hh H j g = ∑ c, H c g * en c j g := by simp [hh]
theorem HH_apply₂ (H : Fin n → GLFunction n ℝ) (j g) : TupleInverseContraction H j g = ∑ c, H c g * iv c j g := by simp [TupleInverseContraction]
theorem hh_HH_cancel (h : Fin n → GLFunction n ℝ) : hh (TupleInverseContraction h) = h := by
  funext j g
  simp only [hh_apply, HH_apply₂, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  simp [← Finset.mul_sum, sum_iv_mul_en]
theorem HH_hh_cancel (h : Fin n → GLFunction n ℝ) : TupleInverseContraction (hh h) = h := by
  funext j g
  simp only [hh_apply, HH_apply₂, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  simp [← Finset.mul_sum, sum_en_mul_iv]
def TT (N : Submodule ℂ (GLFunction n ℝ)) : Submodule ℂ (Fin n → GLFunction n ℝ) := (Submodule.pi Set.univ fun _ => N).comap hh
theorem mem_TT {N : Submodule ℂ (GLFunction n ℝ)} {H} : H ∈ TT N ↔ ∀ j, hh H j ∈ N := by simp [TT, Submodule.mem_pi]
variable {N : Submodule ℂ (GLFunction n ℝ)} {H : Fin n → GLFunction n ℝ}
theorem smoothG_of_mem_TT (gk : IsGK N) (h : H ∈ TT N) (c) : SmoothG (H c) := by
  rw [← HH_hh_cancel H]
  show ∑ j, hh H j * iv j c ∈ SmS ℝ (Fin n)
  exact (SmS ℝ (Fin n)).sum_mem fun j _ => smoothG_mul (gk _ (mem_TT.1 h j)).1 (smoothG_iv j c)
theorem TT_fin (gk : IsGK N) (h : H ∈ TT N) (c) : IsRightTranslationFinite (UnitaryMaximalCompact ℝ (Fin n)) (H c) := by
  have fd : ∀ j, FiniteDimensional ℂ (Submodule.span ℂ ((fun k => rt k (hh H j)) '' UnitaryMaximalCompact ℝ (Fin n))) :=
    fun j => (gk _ (mem_TT.1 h j)).2.1
  let W : Submodule ℂ (GLFunction n ℝ) := ⨆ p : Fin n × Fin n,
    (Submodule.span ℂ ((fun k => rt k (hh H p.1)) '' UnitaryMaximalCompact ℝ (Fin n))).map (LinearMap.mulRight ℂ (iv p.2 c))
  refine AutomorphicRepresentationsGL.BadulescuRenardClassification.finiteUnder_of_rightTranslate_mem W fun k hk => ?_
  have : rt k (H c) = ∑ j, ∑ i, iv j i k • (rt k (hh H j) * iv i c) := by
    funext g
    conv_lhs => rw [← HH_hh_cancel H]
    simp only [rt, HH_apply₂, iv_mul_eq_sum, Finset.sum_apply, Pi.smul_apply, Pi.mul_apply, Finset.mul_sum, smul_eq_mul]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
  rw [this]
  exact W.sum_mem fun j _ => W.sum_mem fun i _ => W.smul_mem _
    (Submodule.mem_iSup_of_mem (j, i) ⟨_, rightTranslate_mem_span_translates (hh H j) hk, rfl⟩)
theorem hasDerivAt_en_mul_expG (X : Matrix (Fin n) (Fin n) ℝ) (c j g) :
    HasDerivAt (fun t => en c j (g * matrixExpGL X t)) (∑ i, en c i g * (X i j : ℝ)) 0 := by
  have := (hasDerivAt_pi.1 (hasDerivAt_pi.1 (ent_deriv g X) c) j).ofReal_comp
  exact this.congr_deriv (by simp [en, mul_apply])
theorem hh_lD_eq_lD_hh_sub (s : ∀ c, SmoothG (H c)) (X j) :
    hh (fun c => lD X (H c)) j = lD X (hh H j) - ∑ i, ((X i j : ℝ) : ℂ) • hh H i := by
  funext g
  have : lD X (hh H j) g = ∑ c, (lD X (H c) g * en c j g + H c g * ∑ i, en c i g * (X i j : ℝ)) := lD_eq_of_hasDerivAt (by
    simp only [hh_apply]
    exact HasDerivAt.fun_sum fun c _ => by simpa [expG_zero] using (hasDerivAt_lD_of_smoothG (s c) X g).fun_mul (hasDerivAt_en_mul_expG X c j g))
  simp only [Pi.sub_apply, this, Finset.sum_apply, Pi.smul_apply, hh_apply, Finset.sum_add_distrib, Finset.mul_sum, smul_eq_mul]
  rw [Finset.sum_comm (f := fun c i => H c g * _), add_sub_assoc, ← Finset.sum_sub_distrib]
  simp only [← Finset.sum_sub_distrib]
  rw [Finset.sum_eq_zero (s := Finset.univ) (f := fun i => ∑ c, (H c g * _ - _)) fun i _ => Finset.sum_eq_zero fun c _ => by ring, add_zero]
theorem lD_mem_TT (gk : IsGK N) (h : H ∈ TT N) (X) : (fun c => lD X (H c)) ∈ TT N := mem_TT.2 fun j => by
  rw [hh_lD_eq_lD_hh_sub (smoothG_of_mem_TT gk h)]
  exact N.sub_mem ((gk _ (mem_TT.1 h j)).2.2.2 X) (N.sum_mem fun i _ => N.smul_mem _ (mem_TT.1 h i))
theorem cB_update_mul_en_of_blockTriangular (e : Fin n → ℕ) (u : Fin n → ℂ) (a) {b : GLn n ℝ} (hb : b.val.BlockTriangular id) :
    cB (ch (Function.update e a (e a + 1)) (Function.update u a (u a - 1))) b * en a a b = cB (ch e u) b := by
  simp only [cB]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ a), ← Finset.mul_prod_erase _ _ (Finset.mem_univ a),
    Finset.prod_congr rfl (g := fun c => ch e u c (b.val c c) * (‖b.val c c‖ : ℂ) ^ ((Module.finrank ℝ ℝ : ℂ) * rhoB n c))
      fun c hc => by simp only [ch, Function.update_of_ne (Finset.ne_of_mem_erase hc)]]
  have h0 := tri_ne hb a
  have h1 : chR 1 1 (b.val a a) = en a a b := by
    simp only [chR, en, pow_one, Complex.cpow_one, ← Complex.ofReal_mul, sign_mul_abs]
  have h2 := chR_mul (e a + 1) (u a - 1) 1 1 h0
  rw [realChar_congr_mod_two (e := e a + 1 + 1) (e' := e a) (by omega) (sub_add_cancel _ _) h0, h1] at h2
  simp only [ch, Function.update_self]
  rw [← h2]; ring
theorem TT_eqv {e : Fin n → ℕ} {u : Fin n → ℂ} (le : N ≤ PrincipalSeriesSubmodule₂ (ch e u)) (h : H ∈ TT N) (a) (z : ∀ c < a, H c = 0) :
    Eqv (ch (Function.update e a (e a + 1)) (Function.update u a (u a - 1))) (H a) := fun b g hb => by
  have k := cancel (v := fun d => ∑ c, H c (b * g) * en c d b - cB (ch e u) b * H d g) (g := g) (fun j => by
    have := (show Eqv (ch e u) _ from (le (mem_TT.1 h j)).2.2) b g hb
    simp only [hh_apply, en_mul_eq_sum, Finset.mul_sum] at this
    simp only [sub_mul, Finset.sum_sub_distrib, Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm, this, sub_self]) a
  rw [Finset.sum_eq_single a (fun c _ hc => by
    rcases lt_or_gt_of_ne hc with l | l
    · simp [z c l]
    · simp [en, hb l]) (by simp), ← cB_update_mul_en_of_blockTriangular e u a hb] at k
  have h0 : en a a b ≠ 0 := Complex.ofReal_ne_zero.2 (tri_ne hb a)
  exact mul_right_cancel₀ h0 (by linear_combination k)
end InducedModule.TranslationTuples
end
end
section
open Matrix
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace InducedModule.TranslationTuples
open SymplecticTransfer (rt)
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.BadulescuRenardClassification AutomorphicRepresentationsGL.Loc
open LocalHarmonicAnalysis.Lr (Eqv)
open LocalHarmonicAnalysis.Lr.D (ch)
variable {n : ℕ}
theorem exL (X : Matrix (Fin n) (Fin n) ℝ) : ∃ L : GLFunction n ℝ →ₗ[ℂ] GLFunction n ℝ, ∀ f, SmoothG f → L f = lD X f :=
  let ⟨L, h⟩ := (lL X).exists_extend
  ⟨L, fun f hf => LinearMap.congr_fun h ⟨f, hf⟩⟩
def LL (X : Matrix (Fin n) (Fin n) ℝ) := (exL X).choose
theorem LL_eq_lD (X : Matrix (Fin n) (Fin n) ℝ) {f} (h : SmoothG f) : LL X f = lD X f := (exL X).choose_spec f h
def CasimirOperatorGL (n : ℕ) : GLFunction n ℝ →ₗ[ℂ] GLFunction n ℝ := ∑ i, ∑ j, LL (single i j (1 : ℝ)) ∘ₗ LL (single j i (1 : ℝ))
theorem CC_eq {f : GLFunction n ℝ} (h : SmoothG f) :
    CasimirOperatorGL n f = ∑ i, ∑ j, lD (single i j (1 : ℝ)) (lD (single j i (1 : ℝ)) f) := by
  simp only [CasimirOperatorGL, LinearMap.sum_apply, LinearMap.comp_apply, LL_eq_lD _ h, LL_eq_lD _ (smoothG_lieDerivative h _)]
variable {N : Submodule ℂ (GLFunction n ℝ)} {H : Fin n → GLFunction n ℝ}
theorem TT_CC (gk : IsGK N) (h : H ∈ TT N) : (fun c => CasimirOperatorGL n (H c)) ∈ TT N := by
  have : (fun c => CasimirOperatorGL n (H c)) = ∑ i, ∑ j, fun c => lD (single i j (1 : ℝ)) (lD (single j i (1 : ℝ)) (H c)) := by
    funext c; rw [CC_eq (smoothG_of_mem_TT gk h c)]; simp only [Finset.sum_apply]
  rw [this]
  exact Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ => lD_mem_TT gk (lD_mem_TT gk h _) _
def ShiftedOperatorProduct (n : ℕ) (c : ℕ → ℂ) : ℕ → GLFunction n ℝ →ₗ[ℂ] GLFunction n ℝ
  | 0 => LinearMap.id
  | k + 1 => (CasimirOperatorGL n - c k • LinearMap.id) ∘ₗ ShiftedOperatorProduct n c k
theorem QQ_eq_prod_smul_of_CC_eigenvector {c : ℕ → ℂ} {g : GLFunction n ℝ} {z : ℂ} (h : CasimirOperatorGL n g = z • g) (k) :
    ShiftedOperatorProduct n c k g = (∏ i ∈ Finset.range k, (z - c i)) • g := by
  induction k with
  | zero => simp [ShiftedOperatorProduct]
  | succ k ih =>
    simp only [ShiftedOperatorProduct, LinearMap.comp_apply, ih, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, h,
      Finset.prod_range_succ, ← sub_smul, smul_smul]
theorem QQ_mem_TT_and_eq_zero_of_lt {e : Fin n → ℕ} {u : Fin n → ℂ} {c : ℕ → ℂ} (hc : ∀ (a : Fin n) f, SmoothG f →
      Eqv (ch (Function.update e a (e a + 1)) (Function.update u a (u a - 1))) f → CasimirOperatorGL n f = c a • f)
    (le : N ≤ PrincipalSeriesSubmodule₂ (ch e u)) (gk : IsGK N) (h : H ∈ TT N) (k : ℕ) :
    (fun a => ShiftedOperatorProduct n c k (H a)) ∈ TT N ∧ ∀ a : Fin n, a.val < k → ShiftedOperatorProduct n c k (H a) = 0 := by
  induction k with
  | zero => exact ⟨h, fun a l => absurd l (Nat.not_lt_zero _)⟩
  | succ k ih =>
    refine ⟨Submodule.sub_mem _ (TT_CC gk ih.1) (Submodule.smul_mem _ (c k) ih.1), fun a l => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 l with l | l
    · simp only [ShiftedOperatorProduct, LinearMap.comp_apply, ih.2 a l, map_zero]
    · have := hc a _ (smoothG_of_mem_TT gk ih.1 a) (TT_eqv le ih.1 a fun d ld => ih.2 d (l ▸ ld))
      simp only [ShiftedOperatorProduct, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, this, l, sub_self]
theorem sum_update_sub_one_sq (u : Fin n → ℂ) (a) : ∑ b, Function.update u a (u a - 1) b ^ 2 = ∑ b, u b ^ 2 - 2 * u a + 1 := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a), ← Finset.add_sum_erase _ (fun b => u b ^ 2) (Finset.mem_univ a),
    Finset.sum_congr rfl (g := fun b => u b ^ 2) fun c hc => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hc)],
    Function.update_self]
  ring
theorem hh_eq_lastRow_mul_last {G : Fin (n + 1) → GLFunction (n + 1) ℝ} (z : ∀ a : Fin (n + 1), a.val < n → G a = 0) (j) :
    hh G j = lastRow j * G (Fin.last n) := by
  funext g
  rw [hh_apply, Fin.sum_univ_castSucc, Finset.sum_eq_zero fun a _ => by rw [z _ a.2]; simp, zero_add, mul_comm]; rfl
end InducedModule.TranslationTuples
namespace InducedModule
open TranslationTuples AutomorphicRepresentationsGL AutomorphicRepresentationsGL.BadulescuRenardClassification AutomorphicRepresentationsGL.Loc
open LocalHarmonicAnalysis.Lr (Eqv)
open LocalHarmonicAnalysis.Lr.D (ch)
theorem translationCoreImplication_holds : TranslationCoreImplication := fun cas n e u hu => by
  obtain ⟨c₀, hc₀⟩ := cas (n + 1)
  let c : ℕ → ℂ := fun k => ∑ b, u b ^ 2 - 2 * (if h : k < n + 1 then u ⟨k, h⟩ else 0) + 1 + c₀
  have hc : ∀ (a : Fin (n + 1)) f, SmoothG f →
      Eqv (ch (Function.update e a (e a + 1)) (Function.update u a (u a - 1))) f → CasimirOperatorGL (n + 1) f = c a • f := fun a f s q => by
    rw [CC_eq s, hc₀ _ _ f s q, sum_update_sub_one_sq]
    simp only [c, dif_pos a.2]
  have s0 : ∏ i ∈ Finset.range n, (c (Fin.last n) - c i) ≠ 0 := Finset.prod_ne_zero_iff.2 fun i hi x => by
    have l := Finset.mem_range.1 hi
    refine hu ⟨i, by omega⟩ (fun y => l.ne (congrArg Fin.val y)) ?_
    simp only [c, dif_pos (Fin.last n).2, dif_pos (show i < n + 1 by omega), Fin.eta] at x
    linear_combination x / 2
  refine ⟨(∏ i ∈ Finset.range n, (c (Fin.last n) - c i))⁻¹ • (ShiftedOperatorProduct (n + 1) c n ∘ₗ LinearMap.proj (Fin.last n) ∘ₗ TupleInverseContraction),
    fun g hg => ?_, fun N le gk h hN => ?_⟩
  · have : (fun j => lastRow j * g) = hh (Pi.single (Fin.last n) g) := funext fun j => by
      rw [hh_eq_lastRow_mul_last fun a l => Pi.single_eq_of_ne (fun y => l.ne (congrArg Fin.val y)) _, Pi.single_eq_same]
    simp only [this, LinearMap.smul_apply, LinearMap.comp_apply, HH_hh_cancel, LinearMap.proj_apply, Pi.single_eq_same]
    rw [QQ_eq_prod_smul_of_CC_eigenvector (hc (Fin.last n) g hg.1 hg.2.2), smul_smul, inv_mul_cancel₀ s0, one_smul]
  · have m : TupleInverseContraction h ∈ TT N := mem_TT.2 (by rw [hh_HH_cancel]; exact hN)
    obtain ⟨a, z⟩ := QQ_mem_TT_and_eq_zero_of_lt hc le gk m n
    simp only [LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.proj_apply]
    refine ⟨Submodule.smul_mem _ _ ⟨smoothG_of_mem_TT gk a _, TT_fin gk a _, TT_eqv le a (Fin.last n) fun d l => z d l⟩, fun j => ?_⟩
    rw [mul_smul_comm]
    have := mem_TT.1 a j
    rw [hh_eq_lastRow_mul_last z] at this
    exact N.smul_mem _ this
end InducedModule
end
end
