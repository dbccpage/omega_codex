import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersToLine.Statement

namespace AbsoluteGrothendieck.TowerFormsPoints.ComponentSums
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.L0 AbsoluteGrothendieck.CrossedProductTowers
noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : Ctx p} {M : Mod X} (z : Pt M)

theorem frm_sum_mul {h : ℕ} (c : Fin h → ℂ_[p]) {α : Type} (s : Finset α) (a : α → z.G.CC)
    (v : α → Fin h → z.G.CC) : z.G.frm c (fun i => ∑ x ∈ s, a x * v x i) = ∑ x ∈ s, a x * z.G.frm c (v x) := by
  simp only [GaussField₂.frm, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun i _ => by ring

open Classical in
theorem frm_etaAt (XX : Finset z.G.CC) (y : Fin (M.d + 1) → z.G.CC) (j k : Fin (M.d + 1)) :
    z.G.frm (z.c j) (fun i => z.etaAt XX y i k) =
      ∑ x ∈ XX.filter (fun x => z.HasBlockPointAt x y), (z.m x : z.G.CC) * z.E x j k := by
  classical
  unfold Pt.etaAt Pt.E
  convert frm_sum_mul z (z.c j) (XX.filter fun x => z.HasBlockPointAt x y) (fun x => (z.m x : z.G.CC)) fun x i => z.eta x i k

theorem at_smul_iff {x : z.G.CC} {y : Fin (M.d + 1) → z.G.CC} {c : z.G.CC} (hc : c ≠ 0) :
    z.HasBlockPointAt x (c • y) ↔ z.HasBlockPointAt x y := by
  constructor
  · rintro ⟨h0, h1⟩
    refine ⟨h0, fun k => ?_⟩
    obtain ⟨la, hla⟩ := h1 k
    exact ⟨la * c, fun j => by rw [hla j, Pi.smul_apply, smul_eq_mul]; ring⟩
  · rintro ⟨h0, h1⟩
    refine ⟨h0, fun k => ?_⟩
    obtain ⟨la, hla⟩ := h1 k
    exact ⟨la / c, fun j => by rw [hla j, Pi.smul_apply, smul_eq_mul]; field_simp⟩

theorem class_matrix_eq_rankOne_on_hyperplane (h : In p) (hf : M.IsFull) (hl : z.Level) {x : z.G.CC} (hx : z.Cl x) :
    ∃ (r : z.G.CC) (q : Fin (M.d + 1) → z.G.CC), r ≠ 0 ∧ q ≠ 0 ∧ (∀ j k, z.E x j k = r * q j * q k) ∧
      ∑ j, z.G.θ j * q j = 0 := by
  obtain ⟨⟨r, Y, hr, hY⟩, -⟩ := h.r1 X M z hf hl x hx
  set q : Fin (M.d + 1) → z.G.CC := fun j => z.G.frm (z.c j) Y with hq
  have hE : ∀ j k, z.E x j k = r * q j * q k := fun j k => by
    have h1 : ∀ i, z.eta x i k = (r * q k) * Y i := fun i => by rw [hY]; ring
    have e1 : z.E x j k = ∑ i, z.G.io (z.c j i) * ((r * q k) * Y i) := by
      unfold Pt.E GaussField₂.frm
      simp only [h1]
    have e2 : q j = ∑ i, z.G.io (z.c j i) * Y i := rfl
    rw [e1, e2, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hq0 : q ≠ 0 := by
    intro h0
    apply hl x hx
    funext i k
    rw [hY, show z.G.frm (z.c k) Y = q k from rfl, h0]
    simp
  refine ⟨r, q, hr, hq0, hE, ?_⟩
  obtain ⟨k, hk⟩ := Function.ne_iff.mp hq0
  have h1 := (h.cl X M z).2.2.2.2.2.2.2.2 x hx
  have h2 := h1.2.1 k
  simp only [hE] at h2
  have h3 : r * q k * ∑ j, z.G.θ j * q j = 0 := by
    rw [Finset.mul_sum, ← h2]
    exact Finset.sum_congr rfl fun j _ => by ring
  exact (mul_eq_zero.mp h3).resolve_left (mul_ne_zero hr hk)

theorem at_iff_exists_smul {x : z.G.CC} (hl : z.Level) (hx : z.Cl x) {r : z.G.CC} {q : Fin (M.d + 1) → z.G.CC}
    (hr : r ≠ 0) (hq : q ≠ 0) (hE : ∀ j k, z.E x j k = r * q j * q k) (y : Fin (M.d + 1) → z.G.CC) :
    z.HasBlockPointAt x y ↔ ∃ c : z.G.CC, c ≠ 0 ∧ y = c • q := by
  constructor
  · rintro ⟨-, h1⟩
    obtain ⟨k, hk⟩ := Function.ne_iff.mp hq
    obtain ⟨la, hla⟩ := h1 k
    have hla0 : la ≠ 0 := by
      rintro rfl
      apply hq
      funext j
      have := hla j
      rw [hE, zero_mul] at this
      exact (mul_eq_zero.mp ((mul_eq_zero.mp this).resolve_right hk)).resolve_left hr
    refine ⟨r * q k / la, div_ne_zero (mul_ne_zero hr hk) hla0, funext fun j => ?_⟩
    have := hla j
    rw [hE] at this
    rw [Pi.smul_apply, smul_eq_mul]
    field_simp
    linear_combination this.symm
  · rintro ⟨c, hc, rfl⟩
    exact ⟨hl x hx, fun k => ⟨r * q k / c, fun j => by rw [hE, Pi.smul_apply, smul_eq_mul]; field_simp⟩⟩
end
end AbsoluteGrothendieck.TowerFormsPoints.ComponentSums
