import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.InertiaAction.Statements.Tripod
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.SurfaceGroups.LiftingFiniteQuotients

noncomputable section
namespace ProPGrothendieck.IR.J2
open Module
section
variable {G C : Type} [Group G] [Field C] {h : G → C}
omit [Field C] in
theorem eq_of_quotient_mk_eq_of_right_invariant {V : Subgroup G} (H : ∀ v ∈ V, ∀ g, h (g * v) = h g) {a b : G} (e : (a : G ⧸ V) = b) : h a = h b := by
  rw [← H _ (QuotientGroup.eq.1 e) a, mul_inv_cancel_left]
theorem sum_quotient_out_mul_left (V : Subgroup G) [Fintype (G ⧸ V)] (H : ∀ v ∈ V, ∀ g, h (g * v) = h g) (a : G) : ∑ q : G ⧸ V, h (a * q.out) = ∑ q : G ⧸ V, h q.out :=
  Fintype.sum_equiv (MulAction.toPerm a) _ _ fun q => eq_of_quotient_mk_eq_of_right_invariant H (by rw [QuotientGroup.out_eq']; exact MulAction.Quotient.mk_smul_out V a q)
theorem sum_quotient_out_mul_right (V : Subgroup G) [V.Normal] [Fintype (G ⧸ V)] (H : ∀ v ∈ V, ∀ g, h (g * v) = h g) (a : G) : ∑ q : G ⧸ V, h (q.out * a) = ∑ q : G ⧸ V, h q.out :=
  Fintype.sum_equiv (Equiv.mulRight (a : G ⧸ V)) _ _ fun q => eq_of_quotient_mk_eq_of_right_invariant H (by simp)
theorem index_mul_sum_quotient_out_comm (V N : Subgroup G) [N.Normal] [Fintype (G ⧸ V)] [Fintype (G ⧸ N)] (H : ∀ v ∈ V, ∀ g, h (g * v) = h g) (K : ∀ v ∈ N, ∀ g, h (g * v) = h g) :
    N.index * ∑ q : G ⧸ V, h q.out = V.index * ∑ q : G ⧸ N, h q.out := by
  have := Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun (a : G ⧸ N) (q : G ⧸ V) => h (a.out * q.out))
  simpa only [sum_quotient_out_mul_left V H, sum_quotient_out_mul_right N K, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card, ← Subgroup.index_eq_card] using this
theorem exists_linear_mean_of_finite_index [CharZero C] : ∃ m : (G → C) →ₗ[C] C, ∀ (V : Subgroup G) [Fintype (G ⧸ V)] h, (∀ v ∈ V, ∀ g, h (g * v) = h g) → V.index * m h = ∑ q : G ⧸ V, h q.out := by
  let S : Submodule C (G → C) :=
    { carrier := {h | ∃ N : Subgroup G, N.Normal ∧ N.FiniteIndex ∧ ∀ v ∈ N, ∀ g, h (g * v) = h g}
      zero_mem' := ⟨⊤, inferInstance, inferInstance, fun _ _ _ => rfl⟩
      add_mem' := fun ⟨N, _, _, a⟩ ⟨M, _, _, b⟩ => ⟨N ⊓ M, inferInstance, inferInstance, fun v m g => by simp only [Pi.add_apply, a v m.1, b v m.2]⟩
      smul_mem' := fun c _ ⟨N, i, k, a⟩ => ⟨N, i, k, fun v m g => by simp only [Pi.smul_apply, a v m]⟩ }
  have ex (h : S) : ∃ c : C, ∀ (V : Subgroup G) [Fintype (G ⧸ V)], (∀ v ∈ V, ∀ g, h.1 (g * v) = h.1 g) → V.index * c = ∑ q : G ⧸ V, h.1 q.out := by
    obtain ⟨N, _, i, a⟩ := h.2
    have := Fintype.ofFinite (G ⧸ N)
    have : (N.index : C) ≠ 0 := Nat.cast_ne_zero.2 i.1
    exact ⟨(∑ q : G ⧸ N, h.1 q.out) / N.index, fun V _ H => by rw [← mul_div_assoc, ← index_mul_sum_quotient_out_comm V N H a, mul_div_cancel_left₀ _ this]⟩
  choose c hc using ex
  let m : S →ₗ[C] C :=
    { toFun := c
      map_add' := fun x y => by
        obtain ⟨N, _, _, a⟩ := x.2
        obtain ⟨M, _, _, b⟩ := y.2
        have := Fintype.ofFinite (G ⧸ N ⊓ M)
        refine mul_left_cancel₀ (Nat.cast_ne_zero.2 (Subgroup.FiniteIndex.index_ne_zero (H := N ⊓ M))) ?_
        rw [mul_add, hc x (N ⊓ M) fun v m => a v m.1, hc y (N ⊓ M) fun v m => b v m.2, hc (x + y) (N ⊓ M) fun v m g => congrArg₂ (· + ·) (a v m.1 g) (b v m.2 g), ← Finset.sum_add_distrib]; rfl
      map_smul' := fun r x => by
        obtain ⟨N, _, i, a⟩ := x.2
        have := Fintype.ofFinite (G ⧸ N)
        refine mul_left_cancel₀ (Nat.cast_ne_zero.2 i.1) ?_
        rw [smul_eq_mul, mul_left_comm, hc x _ a, hc _ _ fun v m g => congrArg (r * ·) (a v m g), Finset.mul_sum]; rfl }
  obtain ⟨m', e⟩ := LinearMap.exists_extend m
  refine ⟨m', fun V _ h H => ?_⟩
  have := Subgroup.finiteIndex_of_finite_quotient (H := V)
  exact (congrArg _ (LinearMap.congr_fun e ⟨h, V.normalCore, inferInstance, inferInstance, fun v m => H v (V.normalCore_le m)⟩)).trans (hc _ V H)
end
variable {p : ℕ} [Fact p.Prime] {Y : InertiaTripod p} {δ : (Y.H → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p]} {N : OpenNormalSubgroup Y.T} {F : Y.T → ℂ_[p]}
theorem exists_openNormal_invariant_of_locallyConstant (f : LocallyConstant Y.T ℂ_[p]) : ∃ N : OpenNormalSubgroup Y.T, ∀ n ∈ N, ∀ y, f (n * y) = f y := by
  have h1 : ∀ᶠ v in nhds (1 : Y.T), ∀ t ∈ (Set.univ : Set Y.T), f (v * t) = f t :=
    isCompact_univ.eventually_forall_of_forall_eventually fun t _ => by
      filter_upwards [(f.2.comp_continuous (f := fun z : Y.T × Y.T => z.1 * z.2) (by fun_prop)).eventually_eq (1, t),
        (f.2.comp_continuous (f := fun z : Y.T × Y.T => z.2) (by fun_prop)).eventually_eq (1, t)] with z k1 k2
      simp only [Function.comp_apply, one_mul] at k1 k2
      exact k1.trans k2.symm
  obtain ⟨V, hV⟩ := CuspidalExtension.exists_openNormalSubgroup_coset_subset_nhds h1
  exact ⟨V, fun n m y => hV n ((map_one _).trans ((QuotientGroup.eq_one_iff _).2 m).symm) y trivial⟩
theorem Zn_translate_sub (h : Zn N F) (q) : Zn N fun x => F (q * x) - F q := by
  refine ⟨(h.1.comp (continuous_const_mul q)).sub continuous_const, by simp, fun n m y => ?_⟩
  have a := h.2.2 _ (N.isNormal'.conj_mem n m q)
  have b := a q
  have c := a (q * y)
  simp only [mul_assoc, inv_mul_cancel, mul_one, inv_mul_cancel_left] at b c
  simp only [b, c]; ring
theorem exists_linear_primitive_of_differences (tr : TripodTreeStatement) : ∃ Φ : (Fin 2 → Y.T → ℂ_[p]) →ₗ[ℂ_[p]] Y.T → ℂ_[p], ∀ N F f, Zn N F → (∀ i y, F (y * Y.x i.castSucc) = F y + f i y) → Φ f = F := by
  let Z : Submodule ℂ_[p] (Y.T → ℂ_[p]) :=
    { carrier := {F | ∃ N, Zn N F}
      zero_mem' := ⟨⟨⊤, inferInstanceAs (⊤ : Subgroup Y.T).Normal⟩, continuous_const, rfl, by simp⟩
      add_mem' := fun ⟨N, a⟩ ⟨M, b⟩ => ⟨N ⊓ M, a.1.add b.1, by simp [a.2.1, b.2.1], fun n m y => by simp only [Pi.add_apply, a.2.2 n m.1, b.2.2 n m.2]; ring⟩
      smul_mem' := fun c _ ⟨N, a⟩ => ⟨N, a.1.const_smul c, by simp [a.2.1], fun n m y => by simp only [Pi.smul_apply, a.2.2 n m, smul_add]⟩ }
  let d : Z →ₗ[ℂ_[p]] Fin 2 → Y.T → ℂ_[p] := (LinearMap.pi fun i => LinearMap.funLeft _ _ (· * Y.x i.castSucc) - LinearMap.id) ∘ₗ Z.subtype
  obtain ⟨Φ, e⟩ := d.exists_leftInverse_of_injective (LinearMap.ker_eq_bot'.2 fun ⟨F, N, a⟩ e => Subtype.ext
    ((tr p Y N 0 fun _ _ _ _ => rfl).1.unique ⟨a, fun i y => (sub_eq_zero.1 (congrFun₂ e i y)).trans (add_zero _).symm⟩ ⟨⟨continuous_const, rfl, by simp⟩, by simp⟩))
  refine ⟨Z.subtype ∘ₗ Φ, fun N F f a b => ?_⟩
  rw [show f = d ⟨F, N, a⟩ from funext₂ fun i y => eq_sub_of_add_eq' (b i y).symm]
  exact congrArg Subtype.val (LinearMap.congr_fun e _)
theorem additive_derivative_pow_and_translate (dk : DK) (z : IsSenTangentVector δ) (j : ℕ) (h : Zn N F) : Zn N ((TripodInducedOperator δ ^ j) F) ∧ ∀ q, (TripodInducedOperator δ ^ j) (fun x => F (q * x) - F q) = fun y => (TripodInducedOperator δ ^ j) F (q * y) - (TripodInducedOperator δ ^ j) F q := by
  induction j with
  | zero => exact ⟨h, fun _ => rfl⟩
  | succ j i =>
    have := dk p Y δ z N _ i.1
    simp only [pow_succ', End.mul_apply, i.2]
    exact ⟨this.2.1, fun q => funext (this.2.2.1 q)⟩
theorem norm_Dt_pow_le_pow (dk : DK) (z : IsSenTangentVector δ) {b : ℝ} (b0 : 0 ≤ b) (H : ∀ F, Zn N F → (∀ y, ‖F y‖ ≤ 1) → ∀ y, ‖TripodInducedOperator δ F y‖ ≤ b) (h : Zn N F) (o : ∀ y, ‖F y‖ ≤ 1) (j : ℕ) : ∀ y, ‖(TripodInducedOperator δ ^ j) F y‖ ≤ b ^ j := by
  induction j with
  | zero => simpa using o
  | succ j i =>
    intro y
    have a := (additive_derivative_pow_and_translate dk z j h).1
    rw [pow_succ', End.mul_apply]
    generalize (TripodInducedOperator δ ^ j) F = G at a i
    obtain ⟨t, -, m⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty a.1.norm.continuousOn
    have m : ∀ y, ‖G y‖ ≤ ‖G t‖ := fun y => m (Set.mem_univ y)
    rcases eq_or_ne (G t) 0 with e | e
    · obtain rfl : G = 0 := funext fun y => by simpa [e] using m y
      simpa using pow_nonneg b0 _
    · have := H ((G t)⁻¹ • G) ⟨a.1.const_smul _, by simp [a.2.1], fun n m y => by simp only [Pi.smul_apply, a.2.2 n m, smul_add]⟩
        (fun y => by rw [Pi.smul_apply, norm_smul, norm_inv]; exact inv_mul_le_one_of_le₀ (m y) (norm_nonneg _)) y
      rw [map_smul, Pi.smul_apply, norm_smul, norm_inv, inv_mul_le_iff₀ (norm_pos_iff.2 e)] at this
      exact this.trans (pow_succ b j ▸ mul_le_mul_of_nonneg_right (i t) b0)
theorem continuous_cocycle_of_mem_Zv {V : Subgroup Y.T} {ψ : Y.T → ℂ_[p]} (h : F ∈ SubgroupCharacterCocycles V ψ) : Continuous F ∧ F 1 = 0 ∧ ∀ v ∈ V, ∀ y, F (v * y) = F v + ψ v * F y := by
  induction h using Submodule.span_induction with
  | mem _ a => exact a
  | zero => exact ⟨continuous_const, rfl, by simp⟩
  | add _ _ _ _ a b => exact ⟨a.1.add b.1, by simp [a.2.1, b.2.1], fun n m y => by simp only [Pi.add_apply, a.2.2 n m, b.2.2 n m]; ring⟩
  | smul c _ _ a => exact ⟨a.1.const_smul c, by simp [a.2.1], fun n m y => by simp only [Pi.smul_apply, a.2.2 n m, smul_eq_mul]; ring⟩
end ProPGrothendieck.IR.J2
