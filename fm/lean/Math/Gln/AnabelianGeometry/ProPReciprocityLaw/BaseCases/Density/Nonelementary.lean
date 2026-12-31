import Gln.AnabelianGeometry.ProPReciprocityLaw.BaseCases.Steps

set_option autoImplicit false

open scoped MatrixGroups commutatorElement
open Matrix

namespace MainClauses.AnabelianReciprocity.ProP.Seeds.Density

section Ring

variable {F : Type} [CommRing F]

def commutatorParam (a b : Matrix (Fin 2) (Fin 2) F) : F := -(a * b - b * a).det

theorem commutatorParam_comm (a b : Matrix (Fin 2) (Fin 2) F) :
    commutatorParam a b = commutatorParam b a := by
  simp only [commutatorParam, det_fin_two, Matrix.sub_apply]
  ring

theorem commutatorParam_affine (u v : F) (a b : Matrix (Fin 2) (Fin 2) F) :
    commutatorParam (u • a + v • 1) b = u ^ 2 * commutatorParam a b := by
  simp [commutatorParam, det_fin_two, mul_apply]
  ring

theorem mul_self_eq (a : SL(2, F)) : a.1 * a.1 = a.1.trace • a.1 - 1 := by
  have h (a : Matrix (Fin 2) (Fin 2) F) : a * a = a.trace • a - a.det • 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [det_fin_two, trace_fin_two, mul_apply] <;> ring
  simpa using h a.1

theorem trace_conj (a b : SL(2, F)) : (b * a * b⁻¹).1.trace = a.1.trace := by
  rw [Matrix.SpecialLinearGroup.coe_mul, trace_mul_comm, ← Matrix.SpecialLinearGroup.coe_mul,
    inv_mul_cancel_left]

theorem trace_commutator (a b : SL(2, F)) : ⁅a, b⁆.1.trace = commutatorParam a.1 b.1 + 2 := by
  have h (a b : Matrix (Fin 2) (Fin 2) F) :
      (a * b * a.adjugate * b.adjugate).trace = commutatorParam a b + 2 * a.det * b.det := by
    simp [commutatorParam, det_fin_two, trace_fin_two, mul_apply, adjugate_fin_two]
    ring
  simpa [commutatorElement_def] using h a.1 b.1

theorem trace_mul_conj (a b : SL(2, F)) :
    (a * (b * a * b⁻¹)).1.trace = a.1.trace ^ 2 - 2 - commutatorParam a.1 b.1 := by
  have h (a b : Matrix (Fin 2) (Fin 2) F) :
      (a * (b * a * b.adjugate)).trace = b.det * (a.trace ^ 2 - 2 * a.det) - commutatorParam a b := by
    simp [commutatorParam, det_fin_two, trace_fin_two, mul_apply, adjugate_fin_two]
    ring
  simpa using h a.1 b.1

theorem commutatorParam_conj (a b : SL(2, F)) : commutatorParam a.1 (b * a * b⁻¹).1 =
    commutatorParam a.1 b.1 * (commutatorParam a.1 b.1 - (a.1.trace ^ 2 - 4)) := by
  have h (a b : Matrix (Fin 2) (Fin 2) F) : commutatorParam a (b * a * b.adjugate) =
      commutatorParam a b * (commutatorParam a b - b.det * (a.trace ^ 2 - 4 * a.det)) := by
    simp [commutatorParam, det_fin_two, trace_fin_two, mul_apply, adjugate_fin_two]
    ring
  simpa using h a.1 b.1

theorem commutatorParam_commutator (a b : SL(2, F)) :
    commutatorParam a.1 ⁅a, b⁆.1 = commutatorParam a.1 (b * a * b⁻¹).1 := by
  have h (a c : Matrix (Fin 2) (Fin 2) F) :
      commutatorParam a (a * c.adjugate) = a.det * commutatorParam a c := by
    simp [commutatorParam, det_fin_two, mul_apply, adjugate_fin_two]
    ring
  rw [show ⁅a, b⁆ = a * (b * a * b⁻¹)⁻¹ by group]
  exact (h a.1 (b * a * b⁻¹).1).trans (by rw [a.2, one_mul])

end Ring

variable {F : Type} [NormedField F]

def IsHyperbolic (a : SL(2, F)) : Prop := 1 < ‖a.1.trace‖

def IsNonelementary {G : Type} [Group G] (φ : G →* SL(2, F)) (H : Subgroup G) : Prop :=
  ∃ a ∈ H, ∃ b ∈ H, IsHyperbolic (φ a) ∧ IsHyperbolic (φ b) ∧ commutatorParam (φ a).1 (φ b).1 ≠ 0

theorem IsHyperbolic.conj {a : SL(2, F)} (ha : IsHyperbolic a) (b : SL(2, F)) :
    IsHyperbolic (b * a * b⁻¹) := by
  rwa [IsHyperbolic, trace_conj]

variable [IsUltrametricDist F]

theorem norm_add_of_lt {x y : F} (h : ‖y‖ < ‖x‖) : ‖x + y‖ = ‖x‖ := by
  rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm h.ne', max_eq_left h.le]

theorem norm_two_le : ‖(2 : F)‖ ≤ 1 := by simpa using IsUltrametricDist.norm_natCast_le_one F 2

theorem not_isHyperbolic {a : SL(2, F)} (h : a = 1 ∨ a = -1) : ¬IsHyperbolic a := by
  rcases h with rfl | rfl <;> simpa [IsHyperbolic] using norm_two_le

namespace IsHyperbolic

variable {a : SL(2, F)} (ha : IsHyperbolic a)
include ha

theorem exists_pow_eq (n : ℕ) : ∃ u v : F, (a ^ (n + 1)).1 = u • a.1 + v • 1 ∧
    ‖u‖ = ‖a.1.trace‖ ^ n ∧ ‖v‖ < ‖a.1.trace‖ ^ (n + 1) := by
  induction n with
  | zero => exact ⟨1, 0, by simp, by simp, by simpa using one_pos.trans ha⟩
  | succ n ih =>
    obtain ⟨u, v, h, hu, hv⟩ := ih
    have hut : ‖u * a.1.trace‖ = ‖a.1.trace‖ ^ (n + 1) := by rw [norm_mul, hu, pow_succ]
    refine ⟨u * a.1.trace + v, -u, ?_, by rw [norm_add_of_lt (hut ▸ hv), hut], ?_⟩
    · rw [pow_succ, Matrix.SpecialLinearGroup.coe_mul, h, add_mul, smul_mul_assoc, smul_mul_assoc,
        mul_self_eq, one_mul]
      module
    · rw [norm_neg, hu]
      exact pow_lt_pow_right₀ ha (by omega)

theorem pow (n : ℕ) : IsHyperbolic (a ^ (n + 1)) := by
  obtain ⟨u, v, h, hu, hv⟩ := ha.exists_pow_eq n
  have hut : ‖u * a.1.trace‖ = ‖a.1.trace‖ ^ (n + 1) := by rw [norm_mul, hu, pow_succ]
  rw [IsHyperbolic, h, show (u • a.1 + v • 1).trace = u * a.1.trace + v * 2 by simp, norm_add_of_lt, hut]
  · exact one_lt_pow₀ ha n.succ_ne_zero
  · rw [hut, norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) norm_two_le).trans_lt hv

theorem le_norm_commutatorParam (n : ℕ) (b : Matrix (Fin 2) (Fin 2) F) :
    ‖a.1.trace‖ ^ n * ‖commutatorParam a.1 b‖ ≤ ‖commutatorParam b (a ^ (n + 1)).1‖ := by
  obtain ⟨u, v, h, hu, -⟩ := ha.exists_pow_eq n
  rw [commutatorParam_comm b, h, commutatorParam_affine, norm_mul, norm_pow, hu]
  exact mul_le_mul_of_nonneg_right (le_self_pow₀ (one_le_pow₀ ha.le) two_ne_zero) (norm_nonneg _)

theorem commutatorParam_pow_ne_zero (n : ℕ) {b : Matrix (Fin 2) (Fin 2) F}
    (h : commutatorParam a.1 b ≠ 0) : commutatorParam b (a ^ (n + 1)).1 ≠ 0 :=
  norm_pos_iff.1 ((mul_pos (pow_pos (one_pos.trans ha) n) (norm_pos_iff.2 h)).trans_le
    (ha.le_norm_commutatorParam n b))

theorem exists_pow {b : SL(2, F)} (h : commutatorParam a.1 b.1 ≠ 0) :
    ∃ n : ℕ, IsHyperbolic ⁅b, a ^ n⁆ ∧ commutatorParam b.1 (a ^ n * b * (a ^ n)⁻¹).1 ≠ 0 := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (max 1 ‖b.1.trace ^ 2 - 4‖ / ‖commutatorParam a.1 b.1‖) ha
  obtain ⟨h₁, h₂⟩ := max_lt_iff.1
    (((div_lt_iff₀ (norm_pos_iff.2 h)).1 hn).trans_le (ha.le_norm_commutatorParam n b.1))
  refine ⟨n + 1, ?_, ?_⟩
  · rwa [IsHyperbolic, trace_commutator, norm_add_of_lt (norm_two_le.trans_lt h₁)]
  · rw [commutatorParam_conj]
    exact mul_ne_zero (ha.commutatorParam_pow_ne_zero n h) (sub_ne_zero.2 (ne_of_apply_ne _ h₂.ne'))

end IsHyperbolic

namespace IsNonelementary

variable {G : Type} [Group G] {φ : G →* SL(2, F)} {H : Subgroup G}

theorem of_pow_mem (h : IsNonelementary φ H) {K : Subgroup G} (hK : ∀ x ∈ H, ∃ n : ℕ, x ^ (n + 1) ∈ K) :
    IsNonelementary φ K := by
  obtain ⟨a, haH, b, hbH, ha, hb, h⟩ := h
  obtain ⟨m, hm⟩ := hK a haH
  obtain ⟨n, hn⟩ := hK b hbH
  refine ⟨_, hm, _, hn, ?_⟩
  rw [map_pow, map_pow]
  exact ⟨ha.pow m, hb.pow n, hb.commutatorParam_pow_ne_zero n (ha.commutatorParam_pow_ne_zero m h)⟩

theorem commutator (h : IsNonelementary φ H) : IsNonelementary φ ⁅H, H⁆ := by
  obtain ⟨a, haH, b, hbH, ha, hb, h⟩ := h
  obtain ⟨m, hc, hm⟩ := ha.exists_pow h
  rw [← commutatorParam_commutator] at hm
  obtain ⟨n, -, hn⟩ := hb.exists_pow hm
  refine ⟨⁅b, a ^ m⁆, Subgroup.commutator_mem_commutator hbH (pow_mem haH m),
    b ^ n * ⁅b, a ^ m⁆ * (b ^ n)⁻¹, ?_, ?_⟩
  · have hconj {x : G} (hx : x ∈ H) : b ^ n * x * (b ^ n)⁻¹ ∈ H :=
      mul_mem (mul_mem (pow_mem hbH n) hx) (inv_mem (pow_mem hbH n))
    rw [conjugate_commutatorElement]
    exact Subgroup.commutator_mem_commutator (hconj hbH) (hconj (pow_mem haH m))
  · simp only [map_mul, map_inv, map_pow, map_commutatorElement]
    exact ⟨hc, hc.conj _, hn⟩

theorem notVirtuallySolvable (h : IsNonelementary φ H) {G' : Type} [Group G'] (ψ : G →* G')
    (hψ : ∀ x ∈ H, ψ x = 1 → φ x = 1 ∨ φ x = -1) : NotVirtuallySolvable (H.map ψ) := by
  intro L hL hsolv
  have key (n : ℕ) : ∃ K ≤ H, IsNonelementary φ K ∧
      K.map ψ ≤ (derivedSeries L n).map ((H.map ψ).subtype.comp L.subtype) := by
    induction n with
    | zero =>
      refine ⟨H ⊓ _, inf_le_left, h.of_pow_mem fun x hx => ?_,
        Subgroup.map_le_iff_le_comap.2 inf_le_right⟩
      obtain ⟨n, hn, -, hxn⟩ := L.exists_pow_mem_of_index_ne_zero hL.index_ne_zero ⟨ψ x, x, hx, rfl⟩
      obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one.2 hn
      exact ⟨n, pow_mem hx _, ⟨_, hxn⟩, trivial, by simp⟩
    | succ n ih =>
      obtain ⟨K, hKH, hK, hle⟩ := ih
      refine ⟨⁅K, K⁆, K.commutator_le_self.trans hKH, hK.commutator, ?_⟩
      rw [derivedSeries_succ, Subgroup.map_commutator, Subgroup.map_commutator]
      exact Subgroup.commutator_mono hle hle
  obtain ⟨n, hn⟩ := hsolv
  obtain ⟨K, hKH, ⟨a, haK, -, -, ha, -⟩, hle⟩ := key n
  rw [hn, Subgroup.map_bot] at hle
  exact not_isHyperbolic (hψ a (hKH haK) (hle ⟨a, haK, rfl⟩)) ha

end IsNonelementary

end MainClauses.AnabelianReciprocity.ProP.Seeds.Density
