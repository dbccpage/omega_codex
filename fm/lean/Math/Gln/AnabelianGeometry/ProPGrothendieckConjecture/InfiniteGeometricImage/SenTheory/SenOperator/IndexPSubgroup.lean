import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.SenTheory.SenOperator.TraceNorm
import Gln.ForMathlib.Compatibility.MemLp

noncomputable section
namespace ProPGrothendieck.SO.G
open Finset AbsoluteGrothendieck.CharacterOnH2FromWeights.Adm
open scoped Classical
section
variable {E A : Type} [Field E] [Group A] [MulSemiringAction A E]
variable (E) in
def sen_F (C : Subgroup A) : Subfield E := FixedPoints.subfield C E
theorem mem_fixedField_iff_forall_smul_eq {C : Subgroup A} {y : E} : y ∈ sen_F E C ↔ ∀ h ∈ C, h • y = y := Subtype.forall
theorem sen_fixedField_top_le₂ {C : Subgroup A} : sen_F E (⊤ : Subgroup A) ≤ sen_F E C := fun _ m => mem_fixedField_iff_forall_smul_eq.2 fun h _ => mem_fixedField_iff_forall_smul_eq.1 m h trivial
theorem sen_out {C : Subgroup A} {y : E} (m : y ∈ sen_F E C) (g : A) : (g : A ⧸ C).out • y = g • y := by
  obtain ⟨h, e⟩ := QuotientGroup.mk_out_eq_mul C g
  rw [e, mul_smul, mem_fixedField_iff_forall_smul_eq.1 m _ h.2]
theorem sen_go {C : Subgroup A} {y : E} (m : y ∈ sen_F E C) (g : A) (q : A ⧸ C) : (g • q).out • y = g • q.out • y := by
  rw [← mul_smul, ← sen_out m (g * q.out), ← smul_eq_mul, ← MulAction.Quotient.smul_mk, QuotientGroup.out_eq']
theorem sen_bij [Fintype A] {M : Type} [AddCommMonoid M] (C : Subgroup A) (f : A → M) : ∑ g, f g = ∑ q : A ⧸ C, ∑ h with h ∈ C, f (q.out * h) := by
  rw [← sum_fiberwise univ (QuotientGroup.mk (s := C))]
  refine sum_congr rfl fun q _ => sum_nbij' (q.out⁻¹ * ·) (q.out * ·) (fun g m => ?_) (fun g m => ?_) (by simp) (by simp) (by simp)
  · simpa [← QuotientGroup.eq, eq_comm] using m
  · simpa using (QuotientGroup.mk_mul_of_mem q.out (by simpa using m)).trans q.out_eq
end
variable {E A : Type} [NormedField E] [IsUltrametricDist E] [CharZero E] [Group A] [Fintype A] [MulSemiringAction A E] {p : ℕ}
  (iso : ∀ (g : A) (y : E), ‖g • y‖ = ‖y‖) (res : ∀ z : E, ‖z‖ = 1 → ∃ a ∈ sen_F E (⊤ : Subgroup A), ‖z - a‖ < 1) (disc : ∀ C : Subgroup A, ∃ π, sen_U (sen_F E C) π)
include iso res disc
omit [IsUltrametricDist E] [CharZero E] in
theorem sen_nu (C : Subgroup A) : ∃ π ν, sen_U (sen_F E C) π ∧ ν ∈ sen_F E (⊤ : Subgroup A) ∧ ‖ν‖ = ‖π‖ ^ C.index ∧ ∀ x ∈ sen_F E C, ∀ y ∈ sen_F E C, ∀ (i : ℕ) (t : ℤ), (y ≠ 0 → ‖y‖ = ‖x‖ ^ i * ‖π‖ ^ (C.index * t)) →
    ∃ a ∈ sen_F E (⊤ : Subgroup A), ‖y - a * x ^ i‖ ≤ ‖π‖ * ‖y‖ := by
  obtain ⟨π, u⟩ := disc C
  have m : ∏ q : A ⧸ C, q.out • π ∈ sen_F E (⊤ : Subgroup A) := mem_fixedField_iff_forall_smul_eq.2 fun g _ => by
    rw [smul_prod']
    exact Fintype.prod_equiv (MulAction.toPerm g) _ _ fun q => (sen_go u.1 g q).symm
  have n : ‖∏ q : A ⧸ C, q.out • π‖ = ‖π‖ ^ C.index := by simp [iso, Subgroup.index]
  exact ⟨π, _, u, m, n, fun x mx y my i t e => sen_ap u sen_fixedField_top_le₂ res (pow_mem mx i) (zpow_mem m t) my fun o => by rw [e o, norm_pow, norm_zpow, n, zpow_mul, zpow_natCast]⟩
omit [CharZero E] in
theorem sen_x (ft : ∀ g : A, (∀ y : E, g • y = y) → g = 1) : ∃ μ : A → ℝ, (∀ g, 0 ≤ μ g ∧ μ g ≤ 1) ∧ ∀ C : Subgroup A, ∃ w : E, ∑ g with g ∈ C, g • w = 1 ∧ ‖w‖ * ∏ g ∈ ({g | g ∈ C} : Finset A).erase 1, μ g = 1 ∧
    ∀ y : E, ‖∑ g with g ∈ C, g • y‖ ≤ (∏ g ∈ ({g | g ∈ C} : Finset A).erase 1, μ g) * ‖y‖ := by
  obtain ⟨x, -, u, -, -, k⟩ := sen_nu iso res disc ⊥
  have b : ∀ y, y ∈ sen_F E (⊥ : Subgroup A) := fun y => mem_fixedField_iff_forall_smul_eq.2 (by simp)
  have x0 := norm_pos_iff.1 u.2.1
  have ap : ∀ y : E, ∃ a ∈ sen_F E (⊤ : Subgroup A), ∃ i : ℕ, ‖y - a * x ^ i‖ ≤ ‖x‖ * ‖y‖ := fun y => by
    rcases eq_or_ne y 0 with rfl | n
    · exact ⟨0, zero_mem _, 0, by simp⟩
    obtain ⟨n, e⟩ := u.2.2.2 y (b y) n
    have i : (((⊥ : Subgroup A).index : ℕ) : ℤ) ≠ 0 := Nat.cast_ne_zero.2 Subgroup.index_ne_zero_of_finite
    obtain ⟨a, m, l⟩ := k x (b x) y (b y) (n % (⊥ : Subgroup A).index).toNat (n / (⊥ : Subgroup A).index) fun _ => by
      rw [e, ← zpow_natCast, Int.toNat_of_nonneg (Int.emod_nonneg _ i), ← zpow_add₀ u.2.1.ne', Int.emod_add_mul_ediv]
    exact ⟨a, m, _, l⟩
  have inj : Function.Injective fun g : A => g • x := fun g h e => by
    refine (inv_mul_eq_one.1 (ft _ fun y => sub_eq_zero.1 (norm_le_zero_iff.1 ?_))).symm
    have e : (h⁻¹ * g) • x = x := by rw [mul_smul, inv_smul_eq_iff]; exact e
    rw [← zero_mul ‖y‖]
    exact norm_le_of_approx_norm_le ⊤ (DistribSMul.toAddMonoidHom E (h⁻¹ * g) - .id E) (c := 1) (t := 0) u.2.1.le u.2.2.1 le_rfl (fun y => by simpa using adm_sub_le (iso _ y).le le_rfl) (fun y _ => by
      obtain ⟨a, m, i, l⟩ := ap y
      exact ⟨_, trivial, l, by simp [mem_fixedField_iff_forall_smul_eq.1 m _ trivial, e]⟩) (y := y) trivial
  refine ⟨fun g => ‖x - g • x‖ / ‖x‖, fun g => ⟨by positivity, (div_le_one u.2.1).2 (adm_sub_le le_rfl (iso _ _).le)⟩, fun C => ?_⟩
  have := sen_E iso ({g | g ∈ C} : Finset A) id x0 rfl inj.injOn (mem_image.2 ⟨1, by simp, one_smul _ _⟩) (fun g m v l => ?_) (F := ⊤) trivial u.2.1.le u.2.2.1 fun y _ => ?_
  · rw [show Finset.erase _ x = (({g | g ∈ C} : Finset A).erase 1).image (· • x) by rw [image_erase inj, one_smul]; rfl, prod_image inj.injOn] at this
    exact ⟨_, this.1, this.2.1, fun y => this.2.2 y trivial⟩
  · obtain ⟨h, k, rfl⟩ := mem_image.1 l
    exact mem_image.2 ⟨g * h, mem_filter.2 ⟨mem_univ _, mul_mem (mem_filter.1 m).2 (mem_filter.1 k).2⟩, mul_smul _ _ _⟩
  · obtain ⟨a, m, i, l⟩ := ap y
    exact ⟨a, i, trivial, fun g _ => mem_fixedField_iff_forall_smul_eq.1 m _ trivial, l⟩
theorem sen_C (hp : p.Prime) (p1 : ‖(p : E)‖ < 1) {μ : A → ℝ} (μ1 : ∀ g, 0 ≤ μ g ∧ μ g ≤ 1) (h : ∀ C : Subgroup A, ∃ w : E, ∑ g with g ∈ C, g • w = 1 ∧ ‖w‖ * ∏ g ∈ ({g | g ∈ C} : Finset A).erase 1, μ g = 1 ∧
    ∀ y : E, ‖∑ g with g ∈ C, g • y‖ ≤ (∏ g ∈ ({g | g ∈ C} : Finset A).erase 1, μ g) * ‖y‖) (C : Subgroup A) [N : C.Normal] (ix : C.index = p) {B : ℝ} (hB : B = ∏ g with g ∉ C, μ g) :
    ‖(p : E)‖ ≤ B ∧ B < 1 ∧ (∀ m ∈ sen_F E C, (∀ g ∉ C, ‖g • m - m‖ = 1) → ∃ a ∈ sen_F E (⊤ : Subgroup A), ‖m - a‖ ^ (p - 1) * B ≤ 1) ∧
      ∀ (s : A) (m c : E) (D : ℝ), 1 ≤ D → c ∈ sen_F E (⊤ : Subgroup A) → ‖p * c‖ = 1 → (∀ h ∈ C, ‖h • m - m‖ ≤ D) → ‖s • m - m - c‖ ≤ D → ∏ g ∈ univ.erase 1, μ g ≤ B ^ 2 * D := by
  have := Fact.mk hp
  obtain ⟨W, a1, a2, a3⟩ := h ⊤
  obtain ⟨w, b1, b2, b3⟩ := h C
  simp only [Subgroup.mem_top, filter_true] at a1 a2 a3
  have e : ∏ g ∈ univ.erase 1, μ g = (∏ g ∈ ({g | g ∈ C} : Finset A).erase 1, μ g) * B := by
    rw [hB, ← prod_union (disjoint_left.2 (by simp +contextual))]
    exact prod_congr (by ext g; by_cases g ∈ C <;> by_cases e : g = 1 <;> simp_all) fun _ _ => rfl
  have B0 : 0 ≤ B := hB ▸ prod_nonneg fun g _ => (μ1 g).1
  have B1 : B ≤ 1 := hB ▸ prod_le_one₀ (fun g _ => (μ1 g).1) fun g _ => (μ1 g).2
  have t0 : 0 ≤ ∏ g ∈ ({g | g ∈ C} : Finset A).erase 1, μ g := prod_nonneg fun g _ => (μ1 g).1
  have t1 : ∏ g ∈ ({g | g ∈ C} : Finset A).erase 1, μ g ≤ 1 := prod_le_one₀ (fun g _ => (μ1 g).1) fun g _ => (μ1 g).2
  rw [e] at a2 a3 ⊢
  generalize ∏ g ∈ ({g | g ∈ C} : Finset A).erase 1, μ g = t at *
  have cq : Fintype.card (A ⧸ C) = p := by rw [← ix, Subgroup.index, Nat.card_eq_fintype_card]
  have tr : ∀ y : E, ∑ g : A, g • y = ∑ q : A ⧸ C, q.out • ∑ h with h ∈ C, h • y := fun y => by simp only [sen_bij C (· • y), smul_sum, mul_smul]
  have fx : ∀ y : E, ∑ h with h ∈ C, h • y ∈ sen_F E C := fun y => mem_fixedField_iff_forall_smul_eq.2 fun g m => by
    rw [smul_sum]
    exact sum_nbij' (g * ·) (g⁻¹ * ·) (by simp +contextual [mul_mem m]) (by simp +contextual [mul_mem (inv_mem m)]) (by simp) (by simp) (by simp [mul_smul])
  have tq : ∀ u ∈ sen_F E C, ‖∑ q : A ⧸ C, q.out • u‖ ≤ B * ‖u‖ := fun u m => by
    have := a3 (w * u)
    rw [tr, show ∑ h with h ∈ C, h • (w * u) = u by rw [sum_congr rfl (g := fun h => h • w * u) fun h l => by rw [smul_mul', mem_fixedField_iff_forall_smul_eq.1 m h (mem_filter.1 l).2], ← sum_mul, b1, one_mul], norm_mul] at this
    exact this.trans_eq (by linear_combination B * ‖u‖ * b2)
  rw [tr] at a1
  have v1 := fx W
  have v2 : ‖∑ h with h ∈ C, h • W‖ * B ≤ 1 := (mul_le_mul_of_nonneg_right (b3 W) B0).trans_eq (by linear_combination a2)
  generalize ∑ h with h ∈ C, h • W = v at *
  refine ⟨by simpa [cq] using tq 1 (one_mem _), B1.lt_of_ne fun o => ?_, fun m l k => ?_, fun s m c D D1 c1 c2 k1 k2 => ?_⟩
  · rw [o, mul_one] at v2
    obtain ⟨a, l, k⟩ : ∃ a ∈ sen_F E (⊤ : Subgroup A), ‖v - a‖ < 1 := v2.eq_or_lt.elim (res v) fun o => ⟨0, zero_mem _, by simpa⟩
    have a1' : ‖a‖ ≤ 1 := by simpa using adm_sub_le v2 k.le
    have : (1 : E) = ∑ q : A ⧸ C, q.out • (v - a) + p * a := by simp [smul_sub, a1, mem_fixedField_iff_forall_smul_eq.1 l _ trivial, cq]
    exact absurd (congrArg norm this) (by
      rw [norm_one]
      exact (adm_add_lt ((IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) fun q _ => (iso _ _).le).trans_lt k) (by rw [norm_mul]; exact mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) p1 a1')).ne')
  · obtain ⟨π, -, u, -, -, ap⟩ := sen_nu iso res disc C
    rw [ix] at ap
    suffices ∀ n : ℕ, ∀ a ∈ sen_F E (⊤ : Subgroup A), ‖m - a‖ * ‖π‖ ^ n ≤ 1 → ∃ a ∈ sen_F E (⊤ : Subgroup A), ‖m - a‖ ^ (p - 1) * B ≤ 1 by
      obtain ⟨n, o⟩ := exists_pow_lt_of_lt_one (show 0 < (‖m‖ + 1)⁻¹ by positivity) u.2.2.1
      refine this n 0 (zero_mem _) ?_
      rw [sub_zero]
      exact (mul_le_mul (le_add_of_nonneg_right zero_le_one) o.le (by positivity) (by positivity)).trans_eq (mul_inv_cancel₀ (by positivity))
    intro n
    induction n with
    | zero => exact fun a l o => ⟨a, l, mul_le_one₀ (pow_le_one₀ (norm_nonneg _) (by simpa using o)) B0 B1⟩
    | succ n ih =>
    intro a la o
    have ly := sub_mem l (sen_fixedField_top_le₂ la)
    have ky : ∀ g ∉ C, ‖g • (m - a) - (m - a)‖ = 1 := fun g o => by rw [smul_sub, mem_fixedField_iff_forall_smul_eq.1 la g trivial, sub_sub_sub_cancel_right, k g o]
    rcases eq_or_ne (m - a) 0 with z | y0
    · exact ih a la (by simp [z])
    obtain ⟨j, ej⟩ := u.2.2.2 _ ly y0
    by_cases d : (p : ℤ) ∣ j
    · obtain ⟨j, rfl⟩ := d
      obtain ⟨b, lb, o'⟩ := ap 1 (one_mem _) _ ly 0 j fun _ => by simpa using ej
      refine ih (a + b) (add_mem la lb) (le_trans ?_ o)
      rw [pow_succ', ← mul_assoc, mul_comm _ ‖π‖, ← sub_sub]
      exact mul_le_mul_of_nonneg_right (by simpa using o') (by positivity)
    refine ⟨a, la, ?_⟩
    generalize m - a = y at *
    have iq : Function.Injective fun q : A ⧸ C => q.out • y := fun q q' e => by
      rw [← q.out_eq, ← q'.out_eq]
      refine QuotientGroup.eq.2 (by_contra fun o => ?_)
      have := ky _ o
      rw [mul_smul, ← show q.out • y = q'.out • y from e, inv_smul_smul, sub_self, norm_zero] at this
      exact zero_ne_one this
    have st : ∀ g : A, ∀ z ∈ univ.image fun q : A ⧸ C => q.out • y, g • z ∈ univ.image fun q : A ⧸ C => q.out • y := fun g z o => by
      obtain ⟨q, -, rfl⟩ := mem_image.1 o
      exact mem_image.2 ⟨g • q, mem_univ _, sen_go ly g q⟩
    have my : y ∈ univ.image fun q : A ⧸ C => q.out • y := mem_image.2 ⟨(1 : A), mem_univ _, (sen_out ly 1).trans (one_smul _ _)⟩
    have := (sen_E iso univ (fun q : A ⧸ C => q.out) y0 rfl iq.injOn my (fun q _ => st _) (F := sen_F E C) (mem_fixedField_iff_forall_smul_eq.2 fun g o => by rw [smul_orbit_expression_of_stable_via_sen g (st g), mem_fixedField_iff_forall_smul_eq.1 ly g o]) u.2.1.le u.2.2.1 fun z lz => ?_).2.2 v v1
    · rw [a1, norm_one, prod_congr rfl (g := fun _ => 1 / ‖y‖) fun z o => ?_, prod_const, card_erase_of_mem my, card_image_of_injective _ iq, card_univ, cq, one_div, inv_pow, le_inv_mul_iff₀ (pow_pos (norm_pos_iff.2 y0) _), mul_one] at this
      · exact (mul_le_mul_of_nonneg_right this B0).trans v2
      · obtain ⟨q, -, rfl⟩ := mem_image.1 (mem_of_mem_erase o)
        rw [norm_sub_rev, ky _ fun m => ne_of_mem_erase o (mem_fixedField_iff_forall_smul_eq.1 ly _ m)]
    rcases eq_or_ne z 0 with rfl | z0
    · exact ⟨0, 0, by simp⟩
    obtain ⟨n, en⟩ := u.2.2.2 z lz z0
    have j0 : (j : ZMod p) ≠ 0 := mt (ZMod.intCast_zmod_eq_zero_iff_dvd j p).1 d
    obtain ⟨r, er⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (n - j * ((n : ZMod p) / j).val) p).1 (by simp [mul_div_cancel₀ _ j0])
    obtain ⟨b, lb, o⟩ := ap y ly z lz ((n : ZMod p) / j).val r fun _ => by rw [en, ej, ← zpow_natCast, ← zpow_mul, ← zpow_add₀ u.2.1.ne', ← er, add_sub_cancel]
    exact ⟨b, _, mul_mem (sen_fixedField_top_le₂ lb) (pow_mem ly _), fun q _ => mem_fixedField_iff_forall_smul_eq.1 lb _ trivial, o⟩
  have D0 : 0 ≤ D := zero_le_one.trans D1
  have w1 : 1 ≤ ‖w‖ := b2.symm.trans_le (mul_le_of_le_one_right (norm_nonneg _) t1)
  have m1 := fx (w * m)
  have m2 : ‖m - ∑ h with h ∈ C, h • (w * m)‖ ≤ ‖w‖ * D := by
    nth_rw 1 [← one_mul m]
    rw [← b1, sum_mul, ← sum_sub_distrib]
    exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun h o => by
      rw [smul_mul', ← mul_sub, norm_mul, iso, norm_sub_rev]; exact mul_le_mul_of_nonneg_left (k1 h (by simpa using o)) (norm_nonneg _)
  generalize ∑ h with h ∈ C, h • (w * m) = n at *
  have m3 : s • n - n ∈ sen_F E C := sub_mem (mem_fixedField_iff_forall_smul_eq.2 fun h o => by rw [← mul_smul, show h * s = s * (s⁻¹ * h * s) by group, mul_smul, mem_fixedField_iff_forall_smul_eq.1 m1 _ (N.conj_mem' h o s)]) m1
  have z : ∑ q : A ⧸ C, q.out • (s • n - n) = 0 := by
    have := tr (s • n - n)
    rw [sum_congr rfl fun h (o : h ∈ ({h | h ∈ C} : Finset A)) => mem_fixedField_iff_forall_smul_eq.1 m3 h (by simpa using o), sum_const] at this
    simp only [smul_sub (_ : A) (s • n), ← mul_smul, sum_sub_distrib, smul_comm (_ : A) (#_), ← smul_sum] at this
    rw [Fintype.sum_equiv (Equiv.mulRight s) (fun x => (x * s) • n) (· • n) fun _ => rfl, sub_self, eq_comm, smul_eq_zero_iff_right (card_pos.2 ⟨1, by simp⟩).ne'] at this
    simpa only [smul_sub (_ : A) (s • n), ← mul_smul, sum_sub_distrib] using this
  have := tq _ (sub_mem (sen_fixedField_top_le₂ c1) m3)
  simp only [smul_sub (_ : A) c, sum_sub_distrib, z, mem_fixedField_iff_forall_smul_eq.1 c1 _ trivial, sum_const, card_univ, cq, nsmul_eq_mul, sub_zero, c2] at this
  have l : ‖c - (s • n - n)‖ ≤ ‖w‖ * D := by
    rw [show c - (s • n - n) = s • (m - n) - (m - n) - (s • m - m - c) by rw [smul_sub]; ring]
    exact adm_sub_le (adm_sub_le ((iso _ _).trans_le m2) m2) (k2.trans (le_mul_of_one_le_left D0 w1))
  have := mul_le_mul_of_nonneg_left (this.trans (mul_le_mul_of_nonneg_left l B0)) (mul_nonneg t0 B0)
  exact (mul_one _).symm.trans_le (this.trans_eq (by linear_combination B ^ 2 * D * b2))
end ProPGrothendieck.SO.G
