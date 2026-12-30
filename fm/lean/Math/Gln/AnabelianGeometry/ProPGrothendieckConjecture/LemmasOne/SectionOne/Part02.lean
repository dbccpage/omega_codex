import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasOne.SectionOne.Part03

noncomputable section
namespace ProPGrothendieck.ProPGrothendieckLemmas
open PadicSections.G.LocalCurveModels Filter
variable {l r : ℕ} {S K : Type} [NormedCommRing S] [NormedCommRing K] (L : Lr r S K)
theorem norm_coeff_le_norm₂ (x j i) : ‖L.co x j i‖ ≤ ‖x‖ := (L.nr x _ (norm_nonneg _)).1 le_rfl j i
theorem eq_of_forall_coeff_eq {x y} (h : ∀ j i, L.co x j i = L.co y j i) : x = y := sub_eq_zero.1 (norm_le_zero_iff.1 ((L.nr _ 0 le_rfl).2 fun j i => by simp [h]))
theorem coeff_const_mul₂ (s x j n) : L.co (L.c s * x) j n = s * L.co x j n := (L.mu _ x j n).unique (by
  convert hasSum_single (0 : ℤ) fun i o => ?_ using 1 <;> simp [L.cs, *])
theorem norm_const_le₃ (s) : ‖L.c s‖ ≤ ‖s‖ := (L.nr _ _ (norm_nonneg _)).2 fun j i => by rw [L.cs]; split_ifs <;> simp
theorem continuous_addHom_of_norm_le {M N : Type} [NormedAddCommGroup M] [NormedAddCommGroup N] (φ : M →+ N) (h : ∀ s, ‖φ s‖ ≤ ‖s‖) : Continuous φ := AddMonoidHomClass.continuous_of_bound φ 1 fun z => (h z).trans (one_mul _).ge
theorem exists_coefficientwise_extension (φ : S →+ S) (h : ∀ s, ‖φ s‖ ≤ ‖s‖) : ∃ d : K →+ K, L.Up L φ d ∧ (AdditiveMapCondition φ → AdditiveMapCondition d) := by
  choose d e using fun x => (L.rg fun j i => φ (L.co x j i)).2 ⟨⟨_, fun j i => (h _).trans (norm_coeff_le_norm₂ L x j i)⟩, fun j => ((continuous_addHom_of_norm_le φ h).tendsto' _ _ φ.map_zero).comp (((L.rg _).1 ⟨x, rfl⟩).2 j)⟩
  refine ⟨.mk' d fun x y => eq_of_forall_coeff_eq L fun j i => by simp [e], fun x j i => congrFun₂ (e x) j i, fun D => ⟨continuous_addHom_of_norm_le _ fun x => (L.nr _ _ (norm_nonneg _)).2 fun j i => (congrArg norm (congrFun₂ (e x) j i)).trans_le ((h _).trans (norm_coeff_le_norm₂ L x j i)), fun x y => eq_of_forall_coeff_eq L fun j n => ?_⟩⟩
  rw [mul_comm y, map_add]
  exact (congrFun₂ (e _) j n).trans (((L.mu x y j n).map φ D.1).unique (((L.mu x (d y) j n).add (L.mu (d x) y j n)).congr_fun fun i => by simp only [Function.comp, e, D.2]; ring))
theorem co_de_eq_succ_mul_co (x j n) : L.co (L.de x) j n = (n + 1 : ℤ) * L.co x j (n + 1) := by
  have := L.ul.1
  have b : ∀ j (n : ℤ), ‖((n + 1 : ℤ) : S) * L.co x j (n + 1)‖ ≤ ‖L.co x j (n + 1)‖ := fun j n => by rw [← zsmul_eq_mul]; exact IsUltrametricDist.norm_zsmul_le ..
  exact congrFun₂ (Classical.epsilon_spec ((L.rg _).2 ⟨⟨_, fun j i => (b j i).trans (norm_coeff_le_norm₂ L x j _)⟩, fun j => squeeze_zero_norm (b j) (tendsto_zero_iff_norm_tendsto_zero.1 ((((L.rg _).1 ⟨x, rfl⟩).2 j).comp (tendsto_atBot_add_const_right _ 1 tendsto_id)))⟩)) j n
theorem exists_addMonoidHom_derivative (h1 : L1) : ∃ d : K →+ K, ⇑d = L.de ∧ AdditiveMapCondition d ∧ (∀ x, ‖d x‖ ≤ ‖x‖) ∧ ∀ s, d (L.c s) = 0 :=
  have h := (h1 r S K L).2.1
  ⟨.mk' L.de fun x y => (h x y).2.1, rfl, ⟨continuous_addHom_of_norm_le _ fun x => (h x x).2.2.1, fun x y => (h x y).1⟩, fun x => (h x x).2.2.1, fun s => eq_of_forall_coeff_eq L fun j n => (co_de_eq_succ_mul_co L _ j n).trans (by rw [L.cs]; split_ifs with o <;> simp [-Int.cast_add, *])⟩
include L in
theorem bq_of_bq_of_l1 (h1 : L1) (l0 : 0 < l) (q : NormedRingCondition l S) : NormedRingCondition l K := by
  have p : (0 : ℝ) < l := Nat.cast_pos.2 l0
  have e : ∀ x j i, ‖L.co (l * x) j i‖ = ‖L.co x j i‖ / l := fun x j i => by rw [← map_natCast L.c, coeff_const_mul₂, q.2.2]
  refine ⟨(h1 r S K L).1, map_natCast L.c l ▸ q.2.1.map L.c, fun x => le_antisymm ((L.nr _ _ (by positivity)).2 fun j i => by rw [e]; gcongr; exact norm_coeff_le_norm₂ ..) ((div_le_iff₀ p).2 ((L.nr _ _ (by positivity)).2 fun j i => ?_))⟩
  exact (div_le_iff₀ p).1 ((e x j i).ge.trans (norm_coeff_le_norm₂ ..))
theorem exists_closed_subring_coeff_mem (R : Subring S) (c : IsClosed (R : Set S)) : ∃ T : Subring K, IsClosed (T : Set K) ∧ (∀ s ∈ R, L.c s ∈ T) ∧ ∀ x, x ∈ T ↔ ∀ j n, L.co x j n ∈ R :=
  have k : ∀ s ∈ R, ∀ j n, L.co (L.c s) j n ∈ R := fun s m j n => by rw [L.cs]; split_ifs; exacts [m, zero_mem _]
  ⟨{ carrier := {x | ∀ j n, L.co x j n ∈ R}, mul_mem' := fun a b j n => c.mem_of_tendsto (L.mu _ _ j n) (.of_forall fun _ => sum_mem fun _ _ => mul_mem (a ..) (b ..)), one_mem' := map_one L.c ▸ k 1 (one_mem _),
      add_mem' := fun a b j n => by rw [map_add]; exact add_mem (a j n) (b j n), zero_mem' := map_zero L.c ▸ k 0 (zero_mem _), neg_mem' := fun a j n => by rw [map_neg]; exact neg_mem (a j n) }, by
    change IsClosed {x | ∀ j n, _}
    simp only [Set.setOf_forall]
    exact isClosed_iInter fun j => isClosed_iInter fun n => c.preimage (continuous_addHom_of_norm_le (.mk' (fun x => L.co x j n) fun x y => by simp) fun x => norm_coeff_le_norm₂ L x j n), k, fun _ => .rfl⟩
theorem exists_inverse_sub_mem_closed_subring (u : IsCompleteUltrametricRing K) {T : Subring K} (c : IsClosed (T : Set K)) {a b i : K} (e : a * i = 1) (n : ‖i‖ ≤ 1) (m : i ∈ T) (h : ‖b‖ < 1) (k : b ∈ T) : ∃ j ∈ T, ‖j‖ ≤ 1 ∧ (a - b) * j = 1 := by
  obtain ⟨_, _, o⟩ := u
  replace h : ‖b * i‖ < 1 := ((norm_mul_le ..).trans (mul_le_of_le_one_right (norm_nonneg _) n)).trans_lt h
  refine ⟨i * ∑' n, (b * i) ^ n, mul_mem m (c.mem_of_tendsto (summable_geometric_of_norm_lt_one h).hasSum (.of_forall fun _ => sum_mem fun _ _ => pow_mem (mul_mem k m) _)),
    (norm_mul_le ..).trans (mul_le_one₀ n (norm_nonneg _) (IsUltrametricDist.norm_tsum_le_of_forall_le fun t => ?_)), by rw [← mul_assoc, sub_mul, e, mul_neg_geom_series _ h]⟩
  induction t with
  | zero => rwa [pow_zero]
  | succ t q => rw [pow_succ]; exact (norm_mul_le ..).trans (mul_le_one₀ q (norm_nonneg _) h.le)
theorem h_eq_zero_of_mem_A (C : Ce K) {x} (m : x ∈ C.A) : C.h x = 0 := by
  obtain ⟨a, -, -, b, -, -, -, c, -⟩ := C.sp x
  rw [b.1 m] at a c
  simpa [c] using a
theorem projection_mul_of_mem_inter (C : Ce K) {c} (a : c ∈ C.A) (b : c ∈ C.B) {x} (h : C.h (c * x) = c * C.h x) : C.a (c * x) = c * C.a x := by
  have k : ∀ y, C.a (C.h y) = 0 := fun y => by simpa [(C.sp y).2.2.2.2.2.1, (C.sp y).2.2.2.2.2.2.1] using congrArg C.a (C.sp y).1
  conv_lhs => rw [← (C.sp x).1, mul_add, mul_add, map_add, map_add, ← h, k, ← (C.sp x).2.2.2.2.2.2.2.2 c b, (C.sp _).2.2.2.2.2.2.1, (C.sp _).2.2.2.1.1 (mul_mem a ((C.sp _).2.2.2.1.2 (C.sp x).2.2.2.2.2.1)), add_zero, add_zero]
theorem projection_eq_zero_of_derivative_mem {O F : Type} [NormedCommRing O] [NormedField F] [CharZero F] {D : PolarGapData r O} (C : PolarGapLaurentChart D F K) {z} (h : C.de z ∈ C.B) : C.h z = 0 := ((C.sp z).2.2.2.2.1.1 ((C.ft z).2.1.2 (funext fun γ => by
  have := (co_de_eq_succ_mul_co C.toLr z γ.1 _).symm.trans (congrFun ((C.ft _).2.1.1 h) (γ.1, γ.2 + 1))
  rw [show (-(((γ.1, γ.2 + 1).2 : ℕ) + 1) + 1 : ℤ) = -(γ.2 + 1) by push_cast; ring] at this
  exact (mul_eq_zero.1 this).resolve_left (Int.cast_ne_zero.2 (by omega))))).1
end ProPGrothendieck.ProPGrothendieckLemmas
