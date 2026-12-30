import Gln.AnabelianGeometry.Foundations.LieTheory.LieLatticeGluing.ProductMatrixAlgebra

noncomputable section

namespace PadicSections
namespace G
namespace Hzk

section
variable {p : ℕ} [Fact p.Prime] {A B : Type} [Ring A] [Algebra ℤ_[p] A] [Ring B] [Algebra ℤ_[p] B]

theorem isDivisibleByPrimePow_fst {k : ℕ} {x : A × B} (h : IsDivisibleByPrimePow p k x) : IsDivisibleByPrimePow p k x.1 := by
  obtain ⟨y, hy⟩ := h; exact ⟨y.1, by rw [hy]; rfl⟩

theorem isDivisibleByPrimePow_snd {k : ℕ} {x : A × B} (h : IsDivisibleByPrimePow p k x) : IsDivisibleByPrimePow p k x.2 := by
  obtain ⟨y, hy⟩ := h; exact ⟨y.2, by rw [hy]; rfl⟩

theorem isDivisibleByPrimePow_prodMk {k : ℕ} {a : A} {b : B} (ha : IsDivisibleByPrimePow p k a) (hb : IsDivisibleByPrimePow p k b) :
    IsDivisibleByPrimePow p k ((a, b) : A × B) := by
  obtain ⟨y, hy⟩ := ha; obtain ⟨z, hz⟩ := hb
  exact ⟨(y, z), by rw [hy, hz]; rfl⟩

theorem isPadicLog_fst {g X : A × B} (h : IsPadicLog p g X) : IsPadicLog p g.1 X.1 := by
  intro m
  have := isDivisibleByPrimePow_fst (h m)
  simpa using this

theorem isPadicLog_snd {g X : A × B} (h : IsPadicLog p g X) : IsPadicLog p g.2 X.2 := by
  intro m
  have := isDivisibleByPrimePow_snd (h m)
  simpa using this

theorem isPadicLog_prod_mk {a X : A} {b Y : B} (h1 : IsPadicLog p a X) (h2 : IsPadicLog p b Y) :
    IsPadicLog p ((a, b) : A × B) ((X, Y) : A × B) := by
  intro m
  have e : ((a, b) : A × B) ^ (p ^ m) - 1 - ((p : ℤ_[p]) ^ m) • ((X, Y) : A × B) =
      (a ^ (p ^ m) - 1 - ((p : ℤ_[p]) ^ m) • X, b ^ (p ^ m) - 1 - ((p : ℤ_[p]) ^ m) • Y) := by
    ext <;> simp
  rw [e]
  exact isDivisibleByPrimePow_prodMk (h1 m) (h2 m)

theorem isPadicLog_one (X : A) : IsPadicLog p (1 : A) 0 := by
  intro m; exact ⟨0, by simp⟩

end

theorem exists_pow_sub_one_isDivisibleByPrimePow_two (p : ℕ) [Fact p.Prime] {A : Type} [Ring A] [Algebra ℤ_[p] A] [Module.Free ℤ_[p] A]
    [Module.Finite ℤ_[p] A] (g : Aˣ) : ∃ N : ℕ, 1 ≤ N ∧ IsDivisibleByPrimePow p 2 ((g : A) ^ N - 1) := by
  classical
  let b := Module.Free.chooseBasis ℤ_[p] A
  let q : ℕ → (Module.Free.ChooseBasisIndex ℤ_[p] A → ZMod (p ^ 2)) :=
    fun i k => PadicInt.toZModPow 2 (b.repr ((g : A) ^ i) k)
  have key : ∀ i j, i < j → q i = q j → ∃ N : ℕ, 1 ≤ N ∧ IsDivisibleByPrimePow p 2 ((g : A) ^ N - 1) := by
    intro i j hij hq
    have hc : ∀ k, ∃ c : ℤ_[p], c * (p : ℤ_[p]) ^ 2 = b.repr ((g : A) ^ j - (g : A) ^ i) k := by
      intro k
      have h1 := congrFun hq k
      have : b.repr ((g : A) ^ j - (g : A) ^ i) k ∈ RingHom.ker (PadicInt.toZModPow (p := p) 2) := by
        rw [RingHom.mem_ker, map_sub, Finsupp.sub_apply, map_sub]
        simp only [q] at h1
        rw [h1, sub_self]
      rw [PadicInt.ker_toZModPow, Ideal.mem_span_singleton'] at this
      exact this
    choose c hc using hc
    let y : A := b.equivFun.symm c
    have hxy : (g : A) ^ j - (g : A) ^ i = ((p : ℤ_[p]) ^ 2) • y := by
      apply b.equivFun.injective
      funext k
      rw [map_smul]
      simp only [y, LinearEquiv.apply_symm_apply, Pi.smul_apply, smul_eq_mul, Module.Basis.equivFun_apply]
      rw [← hc k, mul_comm]
    refine ⟨j - i, by omega, ((↑g⁻¹ : A) ^ i * y), ?_⟩
    have hgi : (↑g⁻¹ : A) ^ i * (g : A) ^ i = 1 := by
      rw [← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, ← Units.val_mul, inv_pow,
        inv_mul_cancel, Units.val_one]
    have hj : (g : A) ^ j = (g : A) ^ i * (g : A) ^ (j - i) := by
      rw [← pow_add]; congr 1; omega
    rw [← mul_smul_comm, ← hxy, mul_sub, hj, ← mul_assoc, hgi, one_mul]
  obtain ⟨i, j, hij, hq⟩ := Finite.exists_ne_map_eq_of_infinite q
  rcases lt_or_gt_of_ne hij with h | h
  · exact key i j h hq
  · exact key j i h hq.symm

end Hzk
end G
end PadicSections
