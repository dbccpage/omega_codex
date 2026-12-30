import Gln.AnabelianGeometry.TameKummerData.MetabelianModel.Basic

namespace TameKummerData
namespace G5Data

variable {R : Type} [CommRing R] (D : G5Data R)

def kernelSpanningVector : Fin 2 → R := ![D.e1, -D.e0]

@[simp] theorem kernelSpanningVector_zero : D.kernelSpanningVector 0 = D.e1 := by simp [kernelSpanningVector]
@[simp] theorem kernelSpanningVector_one : D.kernelSpanningVector 1 = -D.e0 := by simp [kernelSpanningVector]

theorem pa_kernelSpanningVector : D.pa D.kernelSpanningVector = 0 := by simp only [pa, kernelSpanningVector_zero, kernelSpanningVector_one]; ring

theorem quotientCoordinate_kernelSpanningVector : D.QuotientCoordinate₂ D.kernelSpanningVector = -((D.T1 : R) * D.e2) := by
  rw [← D.g5_key]; simp only [QuotientCoordinate₂, kernelSpanningVector_zero, kernelSpanningVector_one]; ring

theorem exists_smul_kernelSpanningVector_of_pa_eq_zero [IsDomain R] (hc : D.Coprime) (m : Fin 2 → R) (h : D.pa m = 0) :
    ∃ t : R, m = t • D.kernelSpanningVector := by
  simp only [pa] at h
  obtain ⟨t, ht⟩ := hc.e1_e0 (m 0) ⟨-(m 1), by linear_combination h⟩
  have h2 : D.e1 * (D.e0 * t + m 1) = 0 := by linear_combination h - D.e0 * ht
  have h3 : D.e0 * t + m 1 = 0 := (mul_eq_zero.mp h2).resolve_left hc.e1_ne
  refine ⟨t, fin_two_vec_ext ?_ ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul, kernelSpanningVector_zero]; rw [ht, mul_comm]
  · simp only [Pi.smul_apply, smul_eq_mul, kernelSpanningVector_one]; linear_combination h3

theorem eq_one_of_quotientCoordinate_eq_zero [IsDomain R] (hc : D.Coprime) (g : D.Pr) (hg : D.Mem' g) (hM : D.QuotientCoordinate₂ g.2 = 0) :
    g = D.one := by
  obtain ⟨u, m⟩ := g
  simp only [Mem', pa] at hg
  obtain ⟨rfl, hp⟩ := hg
  simp only [QuotientCoordinate₂] at hM
  have hk := D.g5_key
  have hne : (D.T1 : R) * D.e2 ≠ 0 := mul_ne_zero D.T1.ne_zero hc.e2_ne
  have h1 : m 1 = 0 := by
    have : ((D.T1 : R) * D.e2) * m 1 = 0 := by
      linear_combination (m 1) * hk - hp + D.e0 * hM
    exact (mul_eq_zero.mp this).resolve_left hne
  have h0 : m 0 = 0 := by linear_combination hM + ((D.T0⁻¹ : Rˣ) : R) * h1
  simp only [one, Prod.mk.injEq, true_and]
  exact fin_two_vec_ext (by simpa using h0) (by simpa using h1)

theorem exists_quotientCoordinate_eq_iff_e2_dvd [IsDomain R] (hc : D.Coprime) (r : R) :
    (∃ g : D.Pr, D.Mem' g ∧ D.QuotientCoordinate₂ g.2 = r) ↔ D.e2 ∣ r := by
  constructor
  · rintro ⟨g, hg, rfl⟩
    obtain ⟨t, ht⟩ := D.exists_smul_kernelSpanningVector_of_pa_eq_zero hc g.2 hg.2
    rw [ht, quotientCoordinate_smul, quotientCoordinate_kernelSpanningVector]
    exact ⟨-(t * D.T1), by ring⟩
  · rintro ⟨k, rfl⟩
    refine ⟨(1, (-(((D.T1⁻¹ : Rˣ) : R) * k)) • D.kernelSpanningVector), ⟨rfl, ?_⟩, ?_⟩
    · simp only [pa_map_smul, pa_kernelSpanningVector, mul_zero]
    · simp only [quotientCoordinate_smul, quotientCoordinate_kernelSpanningVector]; linear_combination (D.e2 * k) * D.T1_mul_inv_T1

theorem pa_lin_eq_pa (b : D.Pr × D.Pr) (h1 : D.pa b.1.2 = 0) (h2 : D.pa b.2.2 = 0)
    (m : Fin 2 → R) : D.pa (D.lin b m) = D.pa m := by
  simp only [pa] at h1 h2 ⊢
  rw [magnusPair_lin_apply_zero, magnusPair_lin_apply_one]
  linear_combination (m 0 * D.e0) * h1 + (m 1 * D.e1) * h2

theorem magnusPair_lin_add_smul (b : D.Pr × D.Pr) (m n : Fin 2 → R) (r : R) :
    D.lin b (m + r • n) = D.lin b m + r • D.lin b n := by
  apply fin_two_vec_ext <;>
  simp only [magnusPair_lin_apply_zero, magnusPair_lin_apply_one, Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;> ring

theorem be_generators_eq_conj_and_map_mul (b : D.Pr × D.Pr) (h1 : D.Mem' b.1) (h2 : D.Mem' b.2) :
    D.be b D.x = D.mul (D.mul (D.inv b.1) D.x) b.1 ∧
    D.be b D.y = D.mul (D.mul (D.inv b.2) D.y) b.2 ∧
    (∀ g, D.Mem g → D.Mem (D.be b g)) ∧
    (∀ g h : D.Pr, D.be b (D.mul g h) = D.mul (D.be b g) (D.be b h)) := by
  obtain ⟨⟨u1, β⟩, ⟨u2, γ⟩⟩ := b
  obtain ⟨hu1, hβ⟩ := h1
  obtain ⟨hu2, hγ⟩ := h2
  simp only at hu1 hu2 hβ hγ
  subst hu1 hu2
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [be, x, mul, inv, inv_one, one_mul, mul_one, Units.val_one, one_smul,
      Prod.mk.injEq, true_and]
    apply fin_two_vec_ext <;> simp [magnusPair_lin_apply_zero, magnusPair_lin_apply_one, e0] <;> ring
  · simp only [be, y, mul, inv, inv_one, one_mul, mul_one, Units.val_one, one_smul,
      Prod.mk.injEq, true_and]
    apply fin_two_vec_ext <;> simp [magnusPair_lin_apply_zero, magnusPair_lin_apply_one, e1] <;> ring
  · intro g hg
    exact ⟨hg.1, by rw [be, D.pa_lin_eq_pa _ hβ hγ, hg.2]⟩
  · intro g h
    simp only [be, mul, Prod.mk.injEq, true_and]
    exact D.magnusPair_lin_add_smul _ _ _ _

end G5Data
end TameKummerData
