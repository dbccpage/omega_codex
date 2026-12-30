import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedLine.Statements

noncomputable section
namespace ProPGrothendieck.MarkedLine
open NoncommPowerSeries
variable {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] {n : ℕ}
def lengthFiltration₂ (μ : Q →* NoncommPowerSeries p n) (j : ℕ) : Subgroup Q where
  carrier := {q | μ q - 1 ∈ J p n j}
  one_mem' := by simp
  mul_mem' := fun {a b} ha hb => by
    have := add_mem (J_mul_right ha (μ b)) hb
    rwa [sub_mul, one_mul, sub_add_sub_cancel, ← map_mul] at this
  inv_mem' := fun {a} ha => by
    have := neg_mem (J_mul_left (μ a⁻¹) ha)
    rwa [mul_sub, ← map_mul, inv_mul_cancel, map_one, mul_one, neg_sub] at this
variable {μ : Q →* NoncommPowerSeries p n} {j : ℕ}
theorem mem_lengthFiltration_iff₂ {q : Q} : q ∈ lengthFiltration₂ μ j ↔ μ q - 1 ∈ J p n j := Iff.rfl
instance lengthFiltration_normal : (lengthFiltration₂ μ j).Normal := ⟨fun a ha g => by
  have := J_mul_right (J_mul_left (μ g) ha) (μ g⁻¹)
  rwa [mul_sub, sub_mul, mul_one, ← map_mul, ← map_mul, ← map_mul, mul_inv_cancel, map_one] at this⟩
theorem lengthFiltration_antitone₂ {i : ℕ} (h : i ≤ j) : lengthFiltration₂ μ j ≤ lengthFiltration₂ μ i := fun _ ha => J_mono h ha
theorem sub_mem_lengthIdeal_of_mk_eq {a b : Q} (h : (a : Q ⧸ lengthFiltration₂ μ j) = b) : μ b - μ a ∈ J p n j := by
  have := J_mul_left (μ a) (QuotientGroup.eq.1 h)
  rwa [mul_sub, ← map_mul, mul_inv_cancel_left, mul_one] at this
theorem lengthFiltration_central_in_quotient (h1 : ∀ q, μ q [] = 1) {a : Q} (ha : a ∈ lengthFiltration₂ μ j) (g : Q ⧸ lengthFiltration₂ μ (j + 1)) : g * a * g⁻¹ = a := by
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective g
  have hg : μ g - 1 ∈ J p n 1 := J_one.2 (by simp [h1])
  have := J_mul_left (μ (g * a)⁻¹) (sub_mem (J_mul ha hg) (add_comm 1 j ▸ J_mul hg ha))
  rw [mul_inv_eq_iff_eq_mul, ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, QuotientGroup.eq, mem_lengthFiltration_iff₂]
  convert this using 1
  rw [show (μ a - 1) * (μ g - 1) - (μ g - 1) * (μ a - 1) = μ (a * g) - μ (g * a) by simp only [map_mul]; noncomm_ring, mul_sub, ← map_mul, ← map_mul,
    inv_mul_cancel, map_one]
theorem coeff_mul_sub_one_eq_add_of_length {a b : Q} (ha : a ∈ lengthFiltration₂ μ (j + 1)) (hb : b ∈ lengthFiltration₂ μ (j + 1)) {w : List (Fin n)} (hw : w.length = j + 1) :
    (μ (a * b) - 1 : NoncommPowerSeries p n) w = (μ a - 1 : NoncommPowerSeries p n) w + (μ b - 1 : NoncommPowerSeries p n) w := by
  have := J_mul ha hb w (by omega)
  rw [show (μ a - 1) * (μ b - 1) = μ (a * b) - 1 - ((μ a - 1) + (μ b - 1)) by simp only [map_mul]; noncomm_ring] at this
  exact sub_eq_zero.1 this
theorem coeff_sub_one_eq_of_mk_lengthFiltration_eq {a b : Q} (h : (a : Q ⧸ lengthFiltration₂ μ (j + 1)) = b) {w : List (Fin n)} (hw : w.length = j) : (μ a - 1 : NoncommPowerSeries p n) w = (μ b - 1 : NoncommPowerSeries p n) w := by
  have := sub_mem_lengthIdeal_of_mk_eq h w (by omega)
  simp only [noncommSeries_sub_apply] at this ⊢
  rw [sub_eq_zero.1 this]
theorem mem_lengthFiltration_succ_iff {a : Q} : a ∈ lengthFiltration₂ μ (j + 1) ↔ a ∈ lengthFiltration₂ μ j ∧ ∀ w : List (Fin n), w.length = j → (μ a - 1 : NoncommPowerSeries p n) w = 0 :=
  ⟨fun h => ⟨lengthFiltration_antitone₂ (by omega) h, fun w e => h w (by omega)⟩, fun h w e => (Nat.lt_succ_iff_lt_or_eq.1 e).elim (h.1 w) (h.2 w)⟩
theorem mem_lengthFiltration_two_iff (h1 : ∀ q, μ q [] = 1) {a : Q} : a ∈ lengthFiltration₂ μ 2 ↔ ∀ i, μ a [i] = 0 := by
  refine ⟨fun h i => by simpa using h [i] (by simp), fun h w e => ?_⟩
  match w, e with
  | [], _ => simp [h1]
  | [i], _ => simp [h]
variable [TopologicalSpace Q] {x : Fin n → Q}
theorem isClosed_lengthFiltration (h : Continuous μ) : IsClosed (lengthFiltration₂ μ j : Set Q) := (J_closed j).preimage (h.sub continuous_const)
theorem mem_lengthFiltration_and_coeff_eq_pow_mul {μ : Fin n → Q →* NoncommPowerSeries p n} (h : IsMagnusEmbeddingFamily p x μ) (o) {c a} (s : PreservesMarks p x c a) {q} (hq : q ∈ lengthFiltration₂ (μ o) j) :
    c q ∈ lengthFiltration₂ (μ o) j ∧ ∀ w : List (Fin n), w.length = j → (μ o (c q) - 1 : NoncommPowerSeries p n) w = a ^ j * (μ o q - 1 : NoncommPowerSeries p n) w := by
  obtain ⟨S, -, e, f⟩ := (h o).2.2.2.2.2.2.2.1 c a s
  have := f j _ hq
  rw [map_sub, e, map_one] at this
  refine ⟨fun w hw => ?_, fun w hw => sub_eq_zero.1 (this w (by omega))⟩
  have t := this w (by omega)
  rwa [noncommSeries_sub_apply, noncommSeries_smul_apply, hq w hw, mul_zero, sub_zero] at t
theorem pz_map_continuous {G : Type} [Group G] [TopologicalSpace G] {y w : Q} {u} (f : Q →* G) (hf : Continuous f) : IsPadicPower₅ p y u w → IsPadicPower₅ p (f y) u (f w) :=
  fun ⟨e, c, a, b⟩ => ⟨f.comp e, hf.comp c, by simp [a], by simp [b]⟩
theorem toAdd_eq_mul_of_pz {y w : Multiplicative ℤ_[p]} {u} : IsPadicPower₅ p y u w → w.toAdd = u * y.toAdd := by
  rintro ⟨e, c, rfl, rfl⟩
  induction u using PadicInt.denseRange_intCast.induction_on with
  | hp => exact isClosed_eq (continuous_toAdd.comp (c.comp continuous_ofAdd)) (continuous_id.mul continuous_const)
  | ih m => rw [show Multiplicative.ofAdd (m : ℤ_[p]) = Multiplicative.ofAdd 1 ^ m by rw [← ofAdd_zsmul]; simp, map_zpow]; simp
theorem pz_one_iff_eq (g : ∀ (y : Q) u, ∃! w, IsPadicPower₅ p y u w) {y w : Q} : IsPadicPower₅ p y 1 w ↔ w = y :=
  ⟨fun ⟨_, _, a, b⟩ => b.symm.trans a, by rintro rfl; obtain ⟨_, ⟨e, c, a, -⟩, -⟩ := g w 1; exact ⟨e, c, a, a⟩⟩
end ProPGrothendieck.MarkedLine
