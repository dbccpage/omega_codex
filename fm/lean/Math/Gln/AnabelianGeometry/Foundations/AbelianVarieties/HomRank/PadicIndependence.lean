import Mathlib

noncomputable section

open Classical

namespace PadicSections.G.HomBasisIndependence

open Matrix

variable {l : ℕ} [Fact l.Prime]

theorem dvd_iff (x : ℤ_[l]) : (l : ℤ_[l]) ∣ x ↔ PadicInt.toZMod x = 0 := by
  rw [← RingHom.mem_ker, PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton]

theorem eq_zero_of_dvd (x : ℤ_[l]) (h : ∀ k : ℕ, (l : ℤ_[l]) ^ k ∣ x) : x = 0 := by
  by_contra hx
  have := (PadicInt.mem_span_pow_iff_le_valuation x hx (x.valuation + 1)).1
    (Ideal.mem_span_singleton.2 (h _))
  omega

variable {H : Type} [AddCommGroup H] {N : ℕ} {ι : Type} [Fintype ι]

theorem mod_l (r : H →+ (Fin N → ℤ_[l])) (hr : ∀ u, (∀ i, (l : ℤ_[l]) ∣ r u i) → ∃ u', u = l • u')
    (b : Module.Basis ι ℤ H) (c : ι → ℤ_[l]) (hc : ∑ j, c j • r (b j) = 0) : ∀ j, (l : ℤ_[l]) ∣ c j := by
  set n : ι → ℤ := fun j => ((PadicInt.toZMod (c j)).val : ℤ) with hn
  have hnc : ∀ j, PadicInt.toZMod ((n j : ℤ) : ℤ_[l]) = PadicInt.toZMod (c j) := by
    intro j; simp only [hn]; rw [Int.cast_natCast, map_natCast, ZMod.natCast_zmod_val]
  set w : H := ∑ j, n j • b j with hw
  have hrw : ∀ i, (l : ℤ_[l]) ∣ r w i := by
    intro i
    rw [dvd_iff]
    have e1 : r w i = ∑ j, ((n j : ℤ) : ℤ_[l]) * r (b j) i := by
      simp [hw, map_sum, map_zsmul, Finset.sum_apply, zsmul_eq_mul]
    have e2 : ∑ j, c j * r (b j) i = 0 := by
      have := congrFun hc i
      simpa [Finset.sum_apply] using this
    rw [e1, map_sum]
    simp_rw [map_mul, hnc, ← map_mul]
    rw [← map_sum, e2, map_zero]
  obtain ⟨w', hw'⟩ := hr w hrw
  have hrep : b.equivFun w = n := by
    rw [hw, ← b.equivFun_symm_apply, LinearEquiv.apply_symm_apply]
  intro j
  rw [dvd_iff, ← hnc j]
  have : n j = (l : ℤ) * b.equivFun w' j := by
    rw [← hrep, hw']
    rw [show (l • w' : H) = (l : ℤ) • w' from (Nat.cast_smul_eq_nsmul ℤ l w').symm]
    rw [map_zsmul]
    simp
  rw [this]
  simp

theorem basis_indep (r : H →+ (Fin N → ℤ_[l])) (hr : ∀ u, (∀ i, (l : ℤ_[l]) ∣ r u i) → ∃ u', u = l • u')
    (b : Module.Basis ι ℤ H) (c : ι → ℤ_[l]) (hc : ∑ j, c j • r (b j) = 0) : ∀ j, c j = 0 := by
  have key : ∀ k : ℕ, ∀ c : ι → ℤ_[l], ∑ j, c j • r (b j) = 0 → ∀ j, (l : ℤ_[l]) ^ k ∣ c j := by
    intro k
    induction k with
    | zero => intro c _ j; simp
    | succ k ih =>
      intro c hc j
      let d : ι → ℤ_[l] := fun j => Classical.choose (ih c hc j)
      have hcd : ∀ j, c j = (l : ℤ_[l]) ^ k * d j := fun j => Classical.choose_spec (ih c hc j)
      have hd : ∑ j, d j • r (b j) = 0 := by
        have h1 : ((l : ℤ_[l]) ^ k) • ∑ j, d j • r (b j) = 0 := by
          rw [Finset.smul_sum]; simp_rw [smul_smul, ← hcd]; exact hc
        rcases smul_eq_zero.1 h1 with h | h
        · exact absurd h (pow_ne_zero _ (by exact_mod_cast (Fact.out : l.Prime).ne_zero))
        · exact h
      rw [hcd j, pow_succ, mul_comm ((l : ℤ_[l]) ^ k) (l : ℤ_[l]), mul_comm ((l : ℤ_[l]) ^ k)]
      exact mul_dvd_mul_right (mod_l r hr b d hd j) _
  intro j
  exact eq_zero_of_dvd _ fun k => key k c hc j

theorem indep (r : H →+ (Fin N → ℤ_[l])) (hr : ∀ u, (∀ i, (l : ℤ_[l]) ∣ r u i) → ∃ u', u = l • u')
    [Module.Finite ℤ H] (htf : ∀ (m : ℤ) (u : H), m • u = 0 → m = 0 ∨ u = 0) {s : ℕ} (u : Fin s → H)
    (hu : LinearIndependent ℤ u) : ∀ g : Fin s → ℤ_[l], ∑ i, g i • r (u i) = 0 → ∀ i, g i = 0 := by
  have : Module.IsTorsionFree ℤ H := Module.IsTorsionFree.of_smul_eq_zero (fun m x h => htf m x h)
  let b := Module.Free.chooseBasis ℤ H
  let M : Matrix (Fin s) (Module.Free.ChooseBasisIndex ℤ H) ℤ := fun i j => b.equivFun (u i) j
  have hu_exp : ∀ i, u i = ∑ j, M i j • b j := fun i => (b.sum_equivFun (u i)).symm
  have hru : ∀ i, r (u i) = ∑ j, ((M i j : ℤ) : ℤ_[l]) • r (b j) := by
    intro i
    conv_lhs => rw [hu_exp i]
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_zsmul, Int.cast_smul_eq_zsmul]
  intro g hg
  have hcol : ∀ j, ∑ i, g i * (M i j : ℤ_[l]) = 0 := by
    apply basis_indep r hr b
    rw [← hg]
    simp_rw [hru, Finset.smul_sum, smul_smul, Finset.sum_smul]
    rw [Finset.sum_comm]
  set G : Matrix (Fin s) (Fin s) ℤ := M * M.transpose with hG
  have hdet : G.det ≠ 0 := by
    intro h0
    obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
    set w := v ᵥ* M with hw
    have hww : w ⬝ᵥ w = 0 := by
      have e : v ⬝ᵥ (G *ᵥ v) = w ⬝ᵥ w := by
        rw [Matrix.dotProduct_mulVec, hG, ← Matrix.vecMul_vecMul, Matrix.vecMul_transpose,
          dotProduct_comm, Matrix.dotProduct_mulVec]
      rw [← e, hv, dotProduct_zero]
    have hw0 : ∀ j, w j = 0 := by
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => mul_self_nonneg (w j))).1 hww
      intro j; exact mul_self_eq_zero.1 (this j (Finset.mem_univ _))
    have hsum : ∑ i, v i • u i = 0 := by
      apply b.equivFun.injective
      rw [map_zero]
      funext j
      have := hw0 j
      rw [hw, Matrix.vecMul] at this
      simp only [map_sum, map_zsmul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      rw [← this]
      rfl
    exact hv0 (funext fun i => Fintype.linearIndependent_iff.1 hu v hsum i)
  by_contra hne
  push Not at hne
  obtain ⟨i0, hi0⟩ := hne
  have hg0 : g ≠ 0 := fun h => hi0 (by rw [h]; rfl)
  let M' := M.map (Int.castRingHom ℤ_[l])
  have hG' : (G.map (Int.castRingHom ℤ_[l])).det = 0 := by
    apply Matrix.exists_vecMul_eq_zero_iff.1
    refine ⟨g, hg0, ?_⟩
    rw [hG, Matrix.map_mul, Matrix.transpose_map, ← Matrix.vecMul_vecMul]
    have : g ᵥ* M.map (Int.castRingHom ℤ_[l]) = 0 := by
      funext j; rw [Matrix.vecMul]; simp only [Matrix.map_apply, eq_intCast, Pi.zero_apply]
      have := hcol j
      rw [← this]; rfl
    rw [this, Matrix.zero_vecMul]
  have hmd := RingHom.map_det (Int.castRingHom ℤ_[l]) G
  rw [RingHom.mapMatrix_apply] at hmd
  rw [← hmd] at hG'
  rw [eq_intCast] at hG'
  exact hdet (Int.cast_eq_zero.1 hG')

end PadicSections.G.HomBasisIndependence
