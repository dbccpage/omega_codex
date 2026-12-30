import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.InertiaAction.Lemmas.Part11

noncomputable section
namespace ProPGrothendieck.IR.J2
open Multiplicative Filter Topology
section
variable {G C : Type} [Group G] [Field C] {ψ ψ' : G →* C} {F F' b : G → C}
def duD (ψ F : G → C) (x y : G) : C := F x * (ψ y - 1) - F y * (ψ x - 1)
theorem character_apply_ne_zero (ψ : G →* C) (y : G) : ψ y ≠ 0 := ((Group.isUnit y).map ψ).ne_zero
theorem twistedCocycle_apply_one₃ (h : ∀ u v, F (u * v) = F u + ψ u * F v) : F 1 = 0 := by simpa using h 1 1
theorem character_eq_of_mul_eq_mul (ψ : G →* C) {q y z : G} (e : q * y = z * q) : ψ z = ψ y :=
  mul_right_cancel₀ (character_apply_ne_zero ψ q) (by rw [← map_mul, ← e, map_mul, mul_comm])
theorem cocycle_apply_of_conj (h : ∀ u v, F (u * v) = F u + ψ u * F v) {q y z : G} (e : q * y = z * q) : F z = ψ q * F y + (1 - ψ y) * F q := by
  have := congrArg F e
  rw [h, h, character_eq_of_mul_eq_mul ψ e] at this
  linear_combination -this
variable (i : ∀ y, ψ' y = (ψ y)⁻¹) (h : ∀ u v, F (u * v) = F u + ψ u * F v) (h' : ∀ u v, F' (u * v) = F' u + ψ' u * F' v) (k : ∀ u v, b (u * v) = b u + b v + F u * ψ' u * F' v)
include i h h' k
theorem primitive_expression_conj_invariant {q y z : G} (e : q * y = z * q) : b z * (ψ z - 1) + F z * F' z = b y * (ψ y - 1) + F y * F' y := by
  have a := congrArg b e
  rw [k, k] at a
  have := character_apply_ne_zero ψ q
  have := character_apply_ne_zero ψ y
  rw [show b z = b y + F q * ψ' q * F' y - F z * ψ' z * F' q by linear_combination -a, cocycle_apply_of_conj h e, cocycle_apply_of_conj h' e, i, i, i, character_eq_of_mul_eq_mul ψ e]
  field_simp
  ring
theorem three_term_sum_eq_duD_mul_duD {x y z : G} (e : x * y * z = 1) : (b x * (ψ x - 1) + F x * F' x) * (ψ y - 1) * (ψ z - 1) + (b y * (ψ y - 1) + F y * F' y) * (ψ x - 1) * (ψ z - 1)
    + (b z * (ψ z - 1) + F z * F' z) * (ψ x - 1) * (ψ y - 1) = duD ψ F x y * duD ψ' F' x y := by
  have b1 : b 1 = 0 := by simpa [twistedCocycle_apply_one₃ h] using k 1 1
  have a1 := congrArg b e
  have a2 := congrArg F e
  have a3 := congrArg F' e
  have a4 := congrArg ψ e
  have := character_apply_ne_zero ψ x
  have := character_apply_ne_zero ψ y
  simp only [k, h, h', b1, twistedCocycle_apply_one₃ h, twistedCocycle_apply_one₃ h', map_mul, map_one, i] at a1 a2 a3 a4
  have e1 : b z = -(b x + b y + F x * (ψ x)⁻¹ * F' y + (F x + ψ x * F y) * ((ψ x)⁻¹ * (ψ y)⁻¹) * F' z) := by linear_combination a1
  have e2 : F z = -(F x + ψ x * F y) / (ψ x * ψ y) := by field_simp; linear_combination a2
  have e3 : F' z = -(F' x + (ψ x)⁻¹ * F' y) * (ψ x * ψ y) := by
    rw [← eq_neg_of_add_eq_zero_right a3]; field_simp
  rw [e1, e2, e3, eq_inv_of_mul_eq_one_right a4]
  simp only [duD, i]
  field_simp
  ring
end
variable {p : ℕ} [Fact p.Prime]
theorem continuous_additive_padicInt_eq_mul {h : ℤ_[p] → ℂ_[p]} (c : Continuous h) (a : ∀ s t, h (s + t) = h s + h t) (s : ℤ_[p]) : h s = algebraMap ℚ_[p] _ s * h 1 := by
  refine PadicInt.denseRange_natCast.induction_on s (isClosed_eq c (((continuous_algebraMap _ _).comp continuous_subtype_val).mul continuous_const)) fun n => ?_
  have := map_nsmul (AddMonoidHom.mk' h a) n 1
  simpa using this
theorem padicComplex_norm_add_le_of_le {x d : ℂ_[p]} {ε : ℝ} (a : ‖x‖ ≤ ε) (b : ‖d‖ ≤ ε) : ‖x + d‖ ≤ ε := (IsUltrametricDist.norm_add_le_max x d).trans (max_le a b)
variable (Y : InertiaTripod p)
theorem exists_continuous_with_right_differences (tr : TripodTreeStatement) (f : Fin 2 → Y.T → ℂ_[p]) (c : ∀ i, Continuous (f i)) : ∃ B : Y.T → ℂ_[p], Continuous B ∧ B 1 = 0 ∧ ∀ i y, B (y * Y.x i.castSucc) = B y + f i y := by
  have a (k : ℕ) : ∃ (g : Fin 2 → Y.T → ℂ_[p]) (B : C(Y.T, ℂ_[p])), B 1 = 0 ∧ (∀ i y, B (y * Y.x i.castSucc) = B y + g i y) ∧ ∀ i y, ‖g i y - f i y‖ ≤ 1 / (k + 1) := by
    have u := isCompact_univ.eventually_forall_of_forall_eventually (x₀ := (1 : Y.T)) (P := fun n y => ∀ i, ‖f i (y * n) - f i y‖ < 1 / (k + 1)) fun y _ => eventually_all.2 fun i =>
      (Continuous.tendsto' (f := fun z : Y.T × Y.T => ‖f i (z.2 * z.1) - f i z.2‖) (by have := c i; fun_prop) _ 0 (by simp)).eventually_lt_const Nat.one_div_pos_of_nat
    obtain ⟨U, u1, u2, u3⟩ := mem_nhds_iff.1 u
    obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one u2 u3
    obtain ⟨B, ⟨b1, b2⟩, -⟩ := (tr p Y N (fun i y => f i (y : Y.T ⧸ N.toSubgroup).out) fun i n m y => by
      rw [QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff n).2 m, one_mul]).1
    refine ⟨_, ⟨B, b1.1⟩, b1.2.1, b2, fun i y => ?_⟩
    obtain ⟨n, e⟩ := QuotientGroup.mk_out_eq_mul N.toSubgroup y
    rw [e]
    exact (u1 (hN n.2) y trivial i).le
  choose g B b1 b2 b3 using a
  obtain ⟨L, l⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_tendsto_0 (s := B) (fun k : ℕ => 1 / ((k : ℝ) + 1)) (fun n m N u v => (ContinuousMap.dist_le Nat.one_div_pos_of_nat.le).2 fun y => by
    rw [dist_eq_norm]
    refine tr_ind Y (C := {y | ‖B n y - B m y‖ ≤ 1 / ((N : ℝ) + 1)}) (isClosed_le (by fun_prop) continuous_const) (by simpa [b1] using by positivity) (fun i y => ?_) y
    have d : ‖g n i y - g m i y‖ ≤ 1 / ((N : ℝ) + 1) := by
      rw [← sub_add_sub_cancel _ (f i y)]
      exact padicComplex_norm_add_le_of_le ((b3 n i y).trans (Nat.one_div_le_one_div u)) (norm_sub_rev (f i y) _ ▸ (b3 m i y).trans (Nat.one_div_le_one_div v))
    simp only [Set.mem_ofPred_eq, b2, add_sub_add_comm]
    exact ⟨fun o => by simpa only [add_neg_cancel_right] using padicComplex_norm_add_le_of_le o ((norm_neg _).trans_le d), fun o => padicComplex_norm_add_le_of_le o d⟩) tendsto_one_div_add_atTop_nhds_zero_nat)
  have t (y) : Tendsto (fun k => B k y) atTop (𝓝 (L y)) := ((continuous_eval_const y).tendsto L).comp l
  refine ⟨L, L.continuous, tendsto_nhds_unique (t 1) (by simp only [b1]; exact tendsto_const_nhds), fun i y => tendsto_nhds_unique (t _) ?_⟩
  simp only [b2]
  exact (t y).add (tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) (fun k => b3 k i y) tendsto_one_div_add_atTop_nhds_zero_nat))
variable {Y} {ψ : Y.T →* ℂ_[p]} {F : Y.T → ℂ_[p]}
theorem continuous_cocycle_of_mem_twistedCocycles (h : F ∈ ContinuousTwistedCocycles ψ) : Continuous F ∧ ∀ u v, F (u * v) = F u + ψ u * F v := by
  induction h using Submodule.span_induction with
  | mem _ h => exact h
  | zero => exact ⟨continuous_zero, by simp⟩
  | add _ _ _ _ a b => exact ⟨a.1.add b.1, fun u v => by simp only [Pi.add_apply, a.2, b.2]; ring⟩
  | smul r _ _ a => exact ⟨a.1.const_smul r, fun u v => by simp only [Pi.smul_apply, a.2, smul_eq_mul]; ring⟩
theorem duD_eq_zero_of_mem_Bc (h : F ∈ TwistedCoboundaries ψ) (x y) : duD ψ F x y = 0 := by
  obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 h
  simp only [duD, Pi.smul_apply, smul_eq_mul]
  ring
theorem character_generator_sub_one_ne_zero_or (c : Continuous ψ) (n : ψ ≠ 1) : ψ (Y.x 0) - 1 ≠ 0 ∨ ψ (Y.x 1) - 1 ≠ 0 := by
  by_contra! o
  refine n (MonoidHom.ext (tr_ind Y (C := {y | ψ y = 1}) (isClosed_eq c continuous_const) (map_one ψ) fun i y => ?_))
  have : ψ (Y.x i.castSucc) = 1 := by
    fin_cases i
    exacts [sub_eq_zero.1 o.1, sub_eq_zero.1 o.2]
  simp only [Set.mem_ofPred_eq, map_mul, this, mul_one]
theorem mem_Bc_of_duD_eq_zero (c : Continuous ψ) (n : ψ ≠ 1) (h : F ∈ ContinuousTwistedCocycles ψ) (d : duD ψ F (Y.x 0) (Y.x 1) = 0) : F ∈ TwistedCoboundaries ψ := by
  obtain ⟨r, r0, r1⟩ : ∃ r, F (Y.x 0) = r * (ψ (Y.x 0) - 1) ∧ F (Y.x 1) = r * (ψ (Y.x 1) - 1) := by
    rw [duD] at d
    rcases character_generator_sub_one_ne_zero_or c n with o | o
    · exact ⟨F (Y.x 0) / (ψ (Y.x 0) - 1), by field_simp, by field_simp; linear_combination -d⟩
    · exact ⟨F (Y.x 1) / (ψ (Y.x 1) - 1), by field_simp; linear_combination d, by field_simp⟩
  obtain ⟨a, b⟩ := continuous_cocycle_of_mem_twistedCocycles h
  refine Submodule.mem_span_singleton.2 ⟨r, funext (tr_eq Y (F := fun u => r * (ψ u - 1)) (isClosed_eq (by fun_prop) a) (by simp [twistedCocycle_apply_one₃ b]) (fun i y => ?_) fun i y => b _ _)⟩
  have : F (Y.x i.castSucc) = r * (ψ (Y.x i.castSucc) - 1) := by
    fin_cases i
    exacts [r0, r1]
  rw [this, map_mul]
  ring
theorem exists_twistedCocycle_with_generator_values (tr : TripodTreeStatement) (c : Continuous ψ) (w : Fin 2 → ℂ_[p]) : ∃ F ∈ ContinuousTwistedCocycles ψ, F (Y.x 0) = w 0 ∧ F (Y.x 1) = w 1 := by
  obtain ⟨F, a, b, d⟩ := exists_continuous_with_right_differences Y tr (fun i y => ψ y * w i) fun i => by fun_prop
  exact ⟨F, Submodule.subset_span ⟨a, fun u => tr_eq Y (F := fun v => F (u * v)) (f := fun i v => ψ (u * v) * w i) (isClosed_eq (by fun_prop) (by fun_prop)) (by simp [b])
    (fun i y => by rw [← mul_assoc, d]) fun i y => by rw [d, map_mul]; ring⟩, by simpa [b] using d 0 1, by simpa [b] using d 1 1⟩
theorem tripodCohomologyDuality_of (tr : TripodTreeStatement) : TripodCohomologyDuality := by
  intro p _ Y ψ ψ' lc n1 pp
  have c := lc.continuous
  have e3 : Y.x 0 * Y.x 1 * Y.x 2 = 1 := by simpa [CuspidalExtension.rel, mul_assoc] using Y.S.one
  have lin (ψ F F' : Y.T → ℂ_[p]) (a : ℂ_[p]) : duD ψ (F' - a • F) (Y.x 0) (Y.x 1) = duD ψ F' (Y.x 0) (Y.x 1) - a * duD ψ F (Y.x 0) (Y.x 1) := by
    simp only [duD, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  refine ⟨?_, fun F hF => ?_⟩
  · rcases character_generator_sub_one_ne_zero_or c n1 with o | o
    · obtain ⟨F, a, b, d⟩ := exists_twistedCocycle_with_generator_values tr c ![0, 1]
      exact ⟨F, lc, n1, a, fun m => o (by simpa [duD, b, d] using duD_eq_zero_of_mem_Bc m (Y.x 1) (Y.x 0))⟩
    · obtain ⟨F, a, b, d⟩ := exists_twistedCocycle_with_generator_values tr c ![1, 0]
      exact ⟨F, lc, n1, a, fun m => o (by simpa [duD, b, d] using duD_eq_zero_of_mem_Bc m (Y.x 0) (Y.x 1))⟩
  have d0 : duD ψ F (Y.x 0) (Y.x 1) ≠ 0 := fun d => hF.2.2.2 (mem_Bc_of_duD_eq_zero c n1 hF.2.2.1 d)
  obtain ⟨cF, h⟩ := continuous_cocycle_of_mem_twistedCocycles hF.2.2.1
  refine ⟨fun F' m => ⟨duD ψ F' (Y.x 0) (Y.x 1) / duD ψ F (Y.x 0) (Y.x 1), mem_Bc_of_duD_eq_zero c n1 (sub_mem m (Submodule.smul_mem _ _ hF.2.2.1)) (by rw [lin, div_mul_cancel₀ _ d0, sub_self]),
    fun a o => eq_div_of_mul_eq d0 (sub_eq_zero.1 ((lin _ _ _ _).symm.trans (duD_eq_zero_of_mem_Bc o _ _))).symm⟩, ?_, fun e a inv m => ?_⟩
  · have u : ψ (Y.x 0 * Y.x 1 * (Y.x 1 * Y.x 0)⁻¹) = 1 := by rw [map_mul, map_mul, mul_comm (ψ _) (ψ _), ← map_mul, ← map_mul, mul_inv_cancel, map_one]
    refine ⟨_, u, fun o => d0 ?_⟩
    have := h (Y.x 0 * Y.x 1 * (Y.x 1 * Y.x 0)⁻¹) (Y.x 1 * Y.x 0)
    rw [inv_mul_cancel_right, o, u, h, h] at this
    rw [duD]
    linear_combination -this
  have cc (i) : Continuous fun s : ℤ_[p] => Y.S.c i (ofAdd s) := (Y.S.c i).continuous.comp continuous_ofAdd
  choose q hq using fun i => Y.ex e i
  replace hq (i) : (q i).1 * Y.S.c i (ofAdd (Y.η e : ℤ_[p])) = Y.τ e (Y.x i) * q i := hq i
  have ps (i) : ψ (Y.S.c i (ofAdd (Y.η e : ℤ_[p]))) = ψ (Y.x i) := (character_eq_of_mul_eq_mul ψ (hq i)).symm.trans (inv _)
  refine ⟨fun ⟨i, o⟩ => ⟨q i, ?_⟩, fun F' a' o hF' m' => ?_⟩
  · have s1 (s : ℤ_[p]) : ψ (Y.S.c i (ofAdd s)) = 1 := PadicInt.denseRange_natCast.induction_on s (isClosed_eq (c.comp (cc i)) continuous_const) fun n => by
      rw [← nsmul_one, ofAdd_nsmul, map_pow, map_pow, o, one_pow]
    have s2 : F _ = Y.e e * F (Y.x i) := continuous_additive_padicInt_eq_mul (cF.comp (cc i)) (fun s t => by simp only [Function.comp, ofAdd_add, map_mul, h, s1, one_mul]) (Y.η e)
    have s3 := cocycle_apply_of_conj h (hq i)
    obtain ⟨r, s4⟩ := Submodule.mem_span_singleton.1 m
    replace s4 := congrFun s4 (Y.x i)
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Function.comp, s3, s2, s1, o] at s4
    refine mul_right_cancel₀ (b := F (Y.x i)) (fun z => d0 ?_) (by linear_combination s4)
    have a2 := congrArg F e3
    have a4 := congrArg ψ e3
    rw [h, h, twistedCocycle_apply_one₃ h] at a2
    rw [map_mul, map_mul, map_one] at a4
    rw [duD]
    obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
    · rw [z, o]; ring
    · rw [z, o]; ring
    · rw [o] at a4
      rw [z] at a2
      linear_combination (ψ (Y.x 1) - 1) * a2 - F (Y.x 1) * a4
  have i1 (y) : ψ' y = (ψ y)⁻¹ := eq_inv_of_mul_eq_one_right (DFunLike.congr_fun pp y)
  have c' := hF'.1.continuous
  have d1 : duD ψ' F' (Y.x 0) (Y.x 1) ≠ 0 := fun d => hF'.2.2.2 (mem_Bc_of_duD_eq_zero c' hF'.2.1 hF'.2.2.1 d)
  obtain ⟨cF', h'⟩ := continuous_cocycle_of_mem_twistedCocycles hF'.2.2.1
  obtain ⟨b, cb, b1, b2⟩ := exists_continuous_with_right_differences Y tr (fun i y => F y * ψ' y * F' (Y.x i.castSucc)) fun i => by fun_prop
  have k (u) : ∀ v, b (u * v) = b u + b v + F u * ψ' u * F' v := tr_eq Y (F := fun v => b (u * v)) (f := fun i v => F (u * v) * ψ' (u * v) * F' (Y.x i.castSucc))
    (isClosed_eq (by fun_prop) (by fun_prop)) (by simp [b1, twistedCocycle_apply_one₃ h']) (fun i y => by rw [← mul_assoc, b2]) fun i y => by
      have := character_apply_ne_zero ψ u
      rw [b2, h, h', map_mul, i1 u]
      field_simp
      ring
  have w0 := three_term_sum_eq_duD_mul_duD i1 h h' k e3
  have w1 := three_term_sum_eq_duD_mul_duD (F := F ∘ Y.τ e) (F' := F' ∘ Y.τ e) (b := b ∘ Y.τ e) i1 (fun u v => by simp only [Function.comp, map_mul, h, inv]) (fun u v => by simp only [Function.comp, map_mul, h', i1, inv])
    (fun u v => by simp only [Function.comp, map_mul, k, i1, inv]) e3
  have w2 (i) : (b ∘ Y.τ e) (Y.x i) * (ψ (Y.x i) - 1) + (F ∘ Y.τ e) (Y.x i) * (F' ∘ Y.τ e) (Y.x i) = Y.e e * (b (Y.x i) * (ψ (Y.x i) - 1) + F (Y.x i) * F' (Y.x i)) := by
    have s0 := primitive_expression_conj_invariant i1 h h' k (hq i)
    rw [inv, ps] at s0
    have s1 (s : ℤ_[p]) : F (Y.S.c i (ofAdd s)) * (ψ (Y.x i) - 1) = F (Y.x i) * (ψ (Y.S.c i (ofAdd s)) - 1) := by
      have := cocycle_apply_of_conj h (q := Y.x i) (y := Y.S.c i (ofAdd s)) (z := Y.S.c i (ofAdd s)) (by rw [← map_mul, mul_comm, map_mul])
      linear_combination -this
    have s2 := s1 (Y.η e)
    rw [ps, mul_left_inj' (sub_ne_zero.2 (o i))] at s2
    rw [s2] at s0
    have := cc i
    refine s0.trans (continuous_additive_padicInt_eq_mul (h := fun s => b (Y.S.c i (ofAdd s)) * (ψ (Y.x i) - 1) + F (Y.x i) * F' (Y.S.c i (ofAdd s))) (by fun_prop) (fun s t => ?_) _)
    have u : ψ (Y.S.c i (ofAdd s)) * ψ' (Y.S.c i (ofAdd s)) = 1 := DFunLike.congr_fun pp _
    simp only [ofAdd_add, map_mul, k, h']
    linear_combination ψ' (Y.S.c i (ofAdd s)) * F' (Y.S.c i (ofAdd t)) * s1 s + F (Y.x i) * F' (Y.S.c i (ofAdd t)) * u
  rw [w2, w2, w2, sub_eq_zero.1 ((lin _ _ _ _).symm.trans (duD_eq_zero_of_mem_Bc m _ _)), sub_eq_zero.1 ((lin _ _ _ _).symm.trans (duD_eq_zero_of_mem_Bc m' _ _))] at w1
  refine mul_right_cancel₀ (mul_ne_zero d0 d1) ?_
  linear_combination Y.e e * w0 - w1
end ProPGrothendieck.IR.J2
