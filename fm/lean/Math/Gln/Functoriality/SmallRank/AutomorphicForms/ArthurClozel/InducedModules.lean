import Gln.Functoriality.SmallRank.AutomorphicForms.LocalBaseChange.IteratedInduction
import Gln.Functoriality.SmallRank.RealGroups.LanglandsClassification.SmoothIwasawa
import Gln.Functoriality.SmallRank.RealGroups.LanglandsClassification.ComplexStandardModules
open Matrix Finset
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
noncomputable section
namespace AutomorphicRepresentationsGL.ArchimedeanBaseChange
open BadulescuRenardClassification Loc ShintaniLocalBaseChange
open SymplecticTransfer (rt)
section
variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {β : SymplecticTransfer.Blocks n} {d : Fin β.r → Md 𝕜} {o : ∀ i, Fin (d i).1 ≃o β.B i}
theorem exists_hasDerivAt_of_mem_ten (g : ∀ i, IsGK (d i).2) (i) (Y) {F} (h : F ∈ leviTensor d) : ∃ F' ∈ leviTensor d, ∀ l,
    HasDerivAt (fun t => F (l * Pi.mulSingle i (matrixExpGL Y t))) (F' l) 0 := by
  induction h using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨φ, h, rfl⟩ := h
    refine ⟨_, Submodule.subset_span ⟨Function.update φ i (lD Y (φ i)), fun j => ?_, rfl⟩, fun l => ?_⟩
    · by_cases e : j = i
      · subst e; simpa using (g j _ (h j)).2.2.2 Y
      · simpa [e] using h j
    · simp only [← mul_prod_erase _ _ (mem_univ i), Pi.mul_apply, Pi.mulSingle_eq_same, Function.update_self]
      rw [prod_congr rfl fun j e => by rw [Function.update_of_ne (ne_of_mem_erase e)]]
      refine ((hasDerivAt_lD_of_smoothG (g i _ (h i)).1 Y (l i)).mul_const _).congr_of_eventuallyEq (.of_forall fun t => ?_)
      exact congrArg _ (prod_congr rfl fun j e => by rw [Pi.mulSingle_eq_of_ne (ne_of_mem_erase e), mul_one])
  | zero => exact ⟨0, zero_mem _, fun _ => hasDerivAt_const _ _⟩
  | add _ _ _ _ a b => exact let ⟨_, a, e⟩ := a; let ⟨_, b, e'⟩ := b; ⟨_, add_mem a b, fun l => (e l).add (e' l)⟩
  | smul c _ _ a => exact let ⟨_, a, e⟩ := a; ⟨_, Submodule.smul_mem _ c a, fun l => (e l).const_mul c⟩
theorem ind_fin : ∀ f ∈ ind β d o, IsRightTranslationFinite (UnitaryMaximalCompact 𝕜 (Fin n)) f := fun f hf => by
  induction hf using Submodule.span_induction with
  | mem _ h => exact h.2.1
  | zero => exact BadulescuRenardClassification.finiteUnder_of_rightTranslate_mem ⊥ fun _ _ => rfl
  | add x y _ _ a b =>
    unfold IsRightTranslationFinite at a b
    exact BadulescuRenardClassification.finiteUnder_of_rightTranslate_mem _ fun k hk => Submodule.add_mem_sup (rightTranslate_mem_span_translates x hk) (rightTranslate_mem_span_translates y hk)
  | smul c x _ a => unfold IsRightTranslationFinite at a; exact BadulescuRenardClassification.finiteUnder_of_rightTranslate_mem _ fun k hk => Submodule.smul_mem _ c (rightTranslate_mem_span_translates x hk)
theorem ind_K {h} (hh : h ∈ ind β d o) {Z : Matrix (Fin n) (Fin n) 𝕜} (z : Zᴴ = -Z) : lD Z h ∈ ind β d o := by
  have K (t : ℝ) : matrixExpGL Z t ∈ UnitaryMaximalCompact 𝕜 (Fin n) := mem_unitaryMaximalCompact.2 (by
    have : ((t : 𝕜) • Z)ᴴ = ((-t : ℝ) : 𝕜) • Z := by simp [z]
    rw [expG_val, ← Matrix.exp_conjTranspose, this, ← expG_val, ← expG_val, ← Units.val_mul, ← expG_add]
    simp [expG_zero])
  have := ind_fin h hh
  unfold IsRightTranslationFinite at this
  obtain ⟨s, a, b⟩ := interp (Submodule.span ℂ ((fun k => rt k h) '' (UnitaryMaximalCompact 𝕜 (Fin n) : Set _)))
  have le : Submodule.span ℂ ((fun k => rt k h) '' (UnitaryMaximalCompact 𝕜 (Fin n) : Set _)) ≤ ind β d o :=
    Submodule.span_le.2 (by rintro _ ⟨k, hk, rfl⟩; exact rightTranslate_mem_ind hk h hh)
  have : lD Z h = ∑ t ∈ s, lD Z h t.1 • t.2 := funext fun g => lD_eq_of_hasDerivAt (by
    have e (t : ℝ) : h (g * matrixExpGL Z t) = ∑ x ∈ s, h (x.1 * matrixExpGL Z t) * x.2 g := by
      simpa [rt] using congrFun (b _ (rightTranslate_mem_span_translates h (K t))) g
    simp only [e, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact HasDerivAt.fun_sum fun x _ => (hasDerivAt_lD_of_smoothG (ind_le_unipotentInvariantSmooth hh).1 Z x.1).mul_const _)
  exact this ▸ sum_mem fun t ht => Submodule.smul_mem _ _ (le (a t ht))
theorem isLieKModule_ind (g : ∀ i, IsGK (d i).2) : IsGK (ind β d o) := fun f hf => by
  refine ⟨(ind_le_unipotentInvariantSmooth hf).1, ind_fin f hf, fun k hk => rightTranslate_mem_ind hk f hf, fun X => Submodule.subset_span
    ⟨smoothG_lieDerivative (ind_le_unipotentInvariantSmooth hf).1 X, finiteUnder_lieDerivative (ind_le_unipotentInvariantSmooth hf).1 (ind_fin f hf) X, fun k hk => ?_⟩⟩
  have hh := rightTranslate_mem_ind hk f hf
  change ∃ F ∈ leviTensor d, ∀ l p, InP β o l p → rt k (lD X f) p = dl β l * F l
  rw [rt_lD_eq_lD_conj]
  generalize rt k f = h at hh
  have sm := (ind_le_unipotentInvariantSmooth hh).1
  let S : AddSubgroup (Matrix (Fin n) (Fin n) 𝕜) :=
    { carrier := {Y | ∃ F ∈ leviTensor d, ∀ l p, InP β o l p → lX sm Y p = dl β l * F l}
      add_mem' := fun ⟨_, a, e⟩ ⟨_, b, e'⟩ => ⟨_, add_mem a b, fun l p q => by simp [e l p q, e' l p q, mul_add]⟩
      zero_mem' := ⟨0, zero_mem _, fun l p q => by simp⟩
      neg_mem' := fun ⟨_, a, e⟩ => ⟨_, neg_mem a, fun l p q => by simp [e l p q]⟩ }
  have red (Y F) (a : F ∈ leviTensor d) (e : ∀ l, lD Y h (lev o l) = dl β l * F l) : Y ∈ S := ⟨F, a, fun l p q => by
    rw [← e, ← mul_one p, ← mul_one (lev o l)]; exact ((isLieStable_unipotentInvariantSmooth o h (ind_le_unipotentInvariantSmooth hh)).2 Y).2 l p q 1⟩
  have lt (a b z) (e : β.blk a < β.blk b) : single a b z ∈ S := red _ 0 (zero_mem _) fun l => by
    simp [N_of_mem_VN o (ind_le_unipotentInvariantSmooth hh) e]
  change _ ∈ S
  rw [matrix_eq_sum_single (k.val * X * (k⁻¹).val)]
  refine sum_mem fun a _ => sum_mem fun b _ => ?_
  generalize (k.val * X * (k⁻¹).val) a b = z
  rcases lt_trichotomy (β.blk a) (β.blk b) with e | e | e
  · exact lt a b z e
  · obtain ⟨j, a, rfl⟩ := ex_o o a
    obtain ⟨j', b, rfl⟩ := ex_o o b
    obtain rfl : j = j' := by rwa [blk_o, blk_o] at e
    obtain ⟨F, a1, a2⟩ := ind_ev h hh
    obtain ⟨F', b1, b2⟩ := exists_hasDerivAt_of_mem_ten g j (single a b z) a1
    refine red _ _ (add_mem (Submodule.smul_mem _ (lD (single a b z) (nuCpow (β.rho j)) 1) a1) b1) fun l => lD_eq_of_hasDerivAt ?_
    simp only [← lev_exp, ← map_mul, a2 _ _ (lev_P o _), leviModulus_mul, leviModulus_mulSingle]
    have := hasDerivAt_lD_of_smoothG (smoothG_nuCpow (β.rho j)) (single a b z) 1
    simp only [one_mul] at this
    refine ((this.const_mul (dl β l)).fun_mul (b2 l)).congr_deriv ?_
    simp [expG_zero]; ring
  · rw [← sub_add_cancel (single a b z) (single b a (star z))]
    obtain ⟨F, a1, a2⟩ := ind_ev _ (ind_K hh (Z := single a b z - single b a (star z)) (by simp [conjTranspose_single]))
    exact add_mem ⟨F, a1, fun l p q => a2 p l q⟩ (lt _ _ _ e)
end
variable {n : ℕ}
theorem complex_principalSeries_ne_bot (a : Fin n → ℤ × ℂ) : PrincipalSeriesSubmodule₂ (fun i => chC (a i).1 (a i).2) ≠ ⊥ := by
  let P : (GL (Fin n) ℂ → ℂ) → Prop := fun f => SmoothG f ∧ IsRightTranslationFinite (UnitaryMaximalCompact ℂ (Fin n)) f
  have m {f g} (a : P f) (b : P g) : P (f * g) := ⟨smoothG_mul a.1 b.1, LocalHarmonicAnalysis.Lr.G.finiteUnder_mul_of_finiteUnder a.2 b.2⟩
  have o : P 1 := ⟨smoothG_const 1, BadulescuRenardClassification.finiteUnder_of_rightTranslate_mem (ℂ ∙ 1) fun _ _ => Submodule.mem_span_singleton_self _⟩
  have pw {f} (a : P f) (k : ℕ) : P (f ^ k) := by
    induction k with
    | zero => exact o
    | succ k ih => exact pow_succ f k ▸ m ih a
  have en (i) : P fun g => g.val i i := ⟨⟨fun x => x i i, by fun_prop, fun _ => rfl⟩,
    have := FiniteDimensional.span_of_finite ℂ (Set.finite_range fun c (g : GL (Fin n) ℂ) => g.val i c)
    BadulescuRenardClassification.finiteUnder_of_rightTranslate_mem (Submodule.span ℂ (Set.range fun c (g : GL (Fin n) ℂ) => g.val i c)) fun k _ => by
      have : rt k (fun g : GL (Fin n) ℂ => g.val i i) = ∑ c, k.val c i • fun g : GL (Fin n) ℂ => g.val i c := by
        funext g; simp [rt, mul_apply, mul_comm]
      exact this ▸ sum_mem fun c _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨c, rfl⟩)⟩
  have st {f} (a : P f) : P (star f) := ⟨smoothG_star a.1, finiteUnder_semilinear_map a.2 (starLinearEquiv ℂ (A := _ → ℂ)).toLinearMap
    fun k hk => ⟨k, hk, 1, (one_smul _ _).symm⟩⟩
  let F : GL (Fin n) ℂ → ℂ := ∏ i, (fun g => g.val i i) ^ (a i).1.toNat * star (fun g => g.val i i) ^ (-(a i).1).toNat
  have hF : P F := prod_induction _ P (fun _ _ => m) o fun i _ => m (pw (en i) _) (pw (st (en i)) _)
  obtain ⟨f, -, f1, -, f2⟩ := (LocalHarmonicAnalysis.Lr.ext n).2.2 (fun i => chC (a i).1 (a i).2) F (fun i => LocalHarmonicAnalysis.Lr.G.qcC _ _) fun t ht tb k _ => by
    have e : (t⁻¹).val = t.valᴴ := Units.inv_eq_of_mul_eq_one_left (mem_unitaryMaximalCompact.1 ht)
    have := tri_inv tb
    rw [e] at this
    simp only [F, prod_apply, Pi.mul_apply, Pi.pow_apply, Pi.star_apply, ← prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    have r : (t * k).val i i = t.val i i * k.val i i := by
      rw [Units.val_mul, mul_apply, sum_eq_single i (fun c _ h => ?_) (by simp)]
      rcases h.lt_or_gt with h | h
      · rw [tb h, zero_mul]
      · rw [show t.val i c = 0 from star_eq_zero.1 (this.1 h), zero_mul]
    have s : star (t.val i i) = (t.val i i)⁻¹ := this.2 i
    have nz := tri_ne tb i
    have n1 : ‖t.val i i‖ = 1 := by
      have := congrArg norm s
      rw [norm_star, norm_inv] at this
      exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 (by rw [sq, one_pow]; nth_rw 1 [this]; exact inv_mul_cancel₀ (norm_ne_zero_iff.2 nz))
    rw [r, star_mul', s, chC, n1, mul_pow, mul_pow, inv_pow, ← zpow_natCast (t.val i i), ← zpow_natCast (t.val i i)]
    conv_rhs => rw [← Int.toNat_sub_toNat_neg (a i).1, zpow_sub₀ (by simpa using nz)]
    simp; ring
  intro z
  have := hF.2
  unfold IsRightTranslationFinite at this
  have := congrFun (z.le (f2 hF.1 (Submodule.finiteDimensional_of_le (S₂ := (Submodule.span ℂ ((fun k => rt k F) ''
    (UnitaryMaximalCompact ℂ (Fin n) : Set _))).map (LinearMap.funLeft ℂ ℂ Subtype.val)) (Submodule.span_le.2 (by
      rintro _ ⟨k, rfl⟩; exact ⟨_, rightTranslate_mem_span_translates F k.2, rfl⟩))))) 1
  rw [f1 1 (one_mem _)] at this
  simp [F] at this
theorem infinitesimalCharacter_conj {τ τ' : ComplexifiedSimpleFactor ℂ} (h1 : τ'.α = τ.α) (h2 : τ'.γ = -τ.γ) {X : Submodule ℂ (GL (Fin n) ℂ → ℂ)}
    (s : ∀ f ∈ X, SmoothG f) {U} (h : Inf τ X U) : Inf τ' (X.map (LinearMap.funLeft ℂ ℂ cjG)) U := by
  let L : SmS ℂ (Fin n) →ₗ[ℂ] SmS ℂ (Fin n) := (LinearMap.funLeft ℂ ℂ cjG).restrict fun f hf =>
    smoothG_comp hf fun a b => ⟨fun x => RCLike.conjCLE (x a b), by fun_prop, fun _ => rfl⟩
  have e (a b z v) : op isLieStable_smooth (single a b z) (L v) = L (op isLieStable_smooth (single a b (star z)) v) := Subtype.ext (funext fun g => by
    have (t : ℝ) : cjG (matrixExpGL (single a b z) t) = matrixExpGL (single a b (star z)) t := by
      ext x y; rw [conjGL_val, exp_s, exp_s]
      simp only [Matrix.add_apply, one_apply, single_apply, ← Complex.exp_eq_exp_ℂ]
      split_ifs <;> simp [← Complex.exp_conj]
    change deriv (fun t => v.1 (cjG (g * matrixExpGL _ t))) 0 = _
    simp only [map_mul, this]; rfl)
  rintro ⟨_, sv⟩ ⟨f, hf, rfl⟩ c k
  refine (map_trace_pow_of_intertwining L (A := ShiftedGeneratorMatrix τ isLieStable_smooth c) (fun a b v => ?_) k ⟨f, s f hf⟩).symm.trans (by rw [h _ hf, map_smul]; rfl)
  have : op isLieStable_smooth (single a b (-Complex.I)) = (-1 : ℂ) • op isLieStable_smooth (single a b Complex.I) := by
    simpa [← single_neg] using op_smul isLieStable_smooth (-1 : ℂ) (single a b Complex.I)
  rw [Em_ap, Em_ap]
  split_ifs <;> simp [D_ap, e, h1, h2, this]
end AutomorphicRepresentationsGL.ArchimedeanBaseChange
