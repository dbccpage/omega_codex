import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Algebra.Polynomial.FieldDivision
set_option autoImplicit false
open Matrix
noncomputable section
namespace ArtinGaloisProofs.CommutingStableLattice

variable {L : Type} [Field L] {n : ℕ}

def Stab (W : Submodule L (Fin n → L)) (A : Matrix (Fin n) (Fin n) L) : Prop := ∀ w ∈ W, A *ᵥ w ∈ W

def CommuteModulo (Z B : Submodule L (Fin n → L)) (A C : Matrix (Fin n) (Fin n) L) : Prop :=
  ∀ v ∈ Z, A *ᵥ (C *ᵥ v) - C *ᵥ (A *ᵥ v) ∈ B

theorem stab_pow {W : Submodule L (Fin n → L)} {A : Matrix (Fin n) (Fin n) L} (hA : Stab W A) :
    ∀ m : ℕ, Stab W (A ^ m) := by
  intro m
  induction m with
  | zero => intro w hw; rw [pow_zero, Matrix.one_mulVec]; exact hw
  | succ m ih => intro w hw; rw [pow_succ', ← Matrix.mulVec_mulVec]; exact hA _ (ih w hw)

theorem stab_aeval {W : Submodule L (Fin n → L)} {A : Matrix (Fin n) (Fin n) L} (hA : Stab W A)
    (p : Polynomial L) : Stab W (Polynomial.aeval A p) := by
  intro w hw
  rw [Polynomial.aeval_eq_sum_range, Matrix.sum_mulVec]
  exact Submodule.sum_mem _ fun i _ => by rw [Matrix.smul_mulVec]; exact W.smul_mem _ (stab_pow hA i w hw)

theorem commuteModulo_symm {Z B : Submodule L (Fin n → L)} {A C : Matrix (Fin n) (Fin n) L} (h : CommuteModulo Z B A C) :
    CommuteModulo Z B C A := by
  intro v hv
  have := B.neg_mem (h v hv)
  rwa [neg_sub] at this

theorem commuteModulo_pow {Z B : Submodule L (Fin n → L)} {A C : Matrix (Fin n) (Fin n) L}
    (hZ : Stab Z C) (hB : Stab B C) (h : CommuteModulo Z B A C) : ∀ m : ℕ, CommuteModulo Z B A (C ^ m) := by
  intro m
  induction m with
  | zero => intro v _; rw [pow_zero, Matrix.one_mulVec, Matrix.one_mulVec, sub_self]; exact B.zero_mem
  | succ m ih =>
    intro v hv
    rw [pow_succ', ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    have e : A *ᵥ (C *ᵥ (C ^ m *ᵥ v)) - C *ᵥ (C ^ m *ᵥ (A *ᵥ v)) =
        (A *ᵥ (C *ᵥ (C ^ m *ᵥ v)) - C *ᵥ (A *ᵥ (C ^ m *ᵥ v))) +
          C *ᵥ (A *ᵥ (C ^ m *ᵥ v) - C ^ m *ᵥ (A *ᵥ v)) := by
      rw [Matrix.mulVec_sub]; abel
    rw [e]
    exact B.add_mem (h _ (stab_pow hZ m v hv)) (hB _ (ih v hv))

theorem commuteModulo_aeval {Z B : Submodule L (Fin n → L)} {A C : Matrix (Fin n) (Fin n) L}
    (hZ : Stab Z C) (hB : Stab B C) (h : CommuteModulo Z B A C) (p : Polynomial L) :
    CommuteModulo Z B A (Polynomial.aeval C p) := by
  intro v hv
  rw [Polynomial.aeval_eq_sum_range, Matrix.sum_mulVec, Matrix.sum_mulVec, Matrix.mulVec_sum,
    ← Finset.sum_sub_distrib]
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.mulVec_smul, ← smul_sub]
  exact B.smul_mem _ (commuteModulo_pow hZ hB h i v hv)

theorem exists_proj (A : Matrix (Fin n) (Fin n) L) (M0 : ℕ) :
    ∃ M, M0 ≤ M ∧ ∃ P s : Polynomial L, Polynomial.aeval A (Polynomial.X ^ M * P) = 0 ∧
      P + s * Polynomial.X ^ M = 1 := by
  obtain ⟨g, hg, hnd⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd A.charpoly
    (Matrix.charpoly_monic A).ne_zero 0
  simp only [map_zero, sub_zero] at hg hnd
  set e := Polynomial.rootMultiplicity 0 A.charpoly
  have hcop : IsCoprime (Polynomial.X ^ (M0 + e)) g :=
    ((Polynomial.irreducible_X.coprime_iff_not_dvd).mpr hnd).pow_left
  obtain ⟨a, b, hab⟩ := hcop
  refine ⟨M0 + e, Nat.le_add_right _ _, b * g, a, ?_, by rw [← hab]; ring⟩
  have e1 : (Polynomial.X ^ (M0 + e) * (b * g) : Polynomial L) = (Polynomial.X ^ M0 * b) * (Polynomial.X ^ e * g) := by
    ring
  rw [e1, ← hg, map_mul, Matrix.aeval_self_charpoly, mul_zero]


section fit
variable {κ : Type} (Z B U : Submodule L (Fin n → L)) (A : κ → Matrix (Fin n) (Fin n) L)

theorem exists_pow_mulVec_mem_finset (hZ : ∀ k, Stab Z (A k)) (hB : ∀ k, Stab B (A k)) (hU : ∀ k, Stab U (A k)) (hBU : B ≤ U)
    (hc : ∀ k l, CommuteModulo Z B (A k) (A l)) (q : Fin n → L) (hq : q ∈ Z) (hqU : ∀ k, ∃ m : ℕ, A k ^ m *ᵥ q ∈ U)
    (F : Finset κ) : ∃ a ∈ Z, (∀ k ∈ F, ∃ m : ℕ, A k ^ m *ᵥ a ∈ B) ∧ q - a ∈ U ∧ ∀ k, ∃ m : ℕ, A k ^ m *ᵥ a ∈ U := by
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨q, hq, by simp, by rw [sub_self]; exact U.zero_mem, hqU⟩
  | insert k0 F _ ih =>
    obtain ⟨a, haZ, haB, haq, haU⟩ := ih
    obtain ⟨m0, hm0⟩ := haU k0
    obtain ⟨M, hM, P, s, hP, hPs⟩ := exists_proj (A k0) m0
    set Q := Polynomial.aeval (A k0) P
    have hQZ : Stab Z Q := stab_aeval (hZ k0) P
    have hQB : Stab B Q := stab_aeval (hB k0) P
    have hQU : Stab U Q := stab_aeval (hU k0) P
    have hQc : ∀ k m, CommuteModulo Z B Q (A k ^ m) := fun k m =>
      commuteModulo_pow (hZ k) (hB k) (commuteModulo_symm (commuteModulo_aeval (hZ k0) (hB k0) (hc k k0) P)) m
    refine ⟨Q *ᵥ a, hQZ a haZ, ?_, ?_, ?_⟩
    · intro k hk
      rcases Finset.mem_insert.mp hk with rfl | hk
      · refine ⟨M, ?_⟩
        rw [Matrix.mulVec_mulVec]
        have : A k ^ M * Q = Polynomial.aeval (A k) (Polynomial.X ^ M * P) := by
          rw [map_mul, map_pow, Polynomial.aeval_X]
        rw [this, hP, Matrix.zero_mulVec]; exact B.zero_mem
      · obtain ⟨m, hm⟩ := haB k hk
        refine ⟨m, ?_⟩
        have h1 := hQc k m a haZ
        have h2 := hQB _ hm
        have := B.sub_mem h2 h1
        rwa [sub_sub_cancel] at this
    · have e1 : a = Q *ᵥ a + Polynomial.aeval (A k0) s *ᵥ (A k0 ^ M *ᵥ a) := by
        rw [Matrix.mulVec_mulVec, ← Matrix.add_mulVec]
        have : Q + Polynomial.aeval (A k0) s * A k0 ^ M = 1 := by
          have h := congrArg (Polynomial.aeval (A k0)) hPs
          rw [map_add, map_mul, map_pow, Polynomial.aeval_X, map_one] at h
          exact h
        rw [this, Matrix.one_mulVec]
      have e3 : a - Q *ᵥ a = Polynomial.aeval (A k0) s *ᵥ (A k0 ^ M *ᵥ a) := by
        rw [sub_eq_iff_eq_add']; exact e1
      have e2 : q - Q *ᵥ a = (q - a) + Polynomial.aeval (A k0) s *ᵥ (A k0 ^ M *ᵥ a) := by
        rw [← e3]; abel
      rw [e2]
      refine U.add_mem haq (stab_aeval (hU k0) s _ ?_)
      have : A k0 ^ M = A k0 ^ (M - m0) * A k0 ^ m0 := by rw [← pow_add, Nat.sub_add_cancel hM]
      rw [this, ← Matrix.mulVec_mulVec]
      exact stab_pow (hU k0) _ _ hm0
    · intro k
      obtain ⟨m, hm⟩ := haU k
      refine ⟨m, ?_⟩
      have h1 := hBU (hQc k m a haZ)
      have h2 := hQU _ hm
      have := U.sub_mem h2 h1
      rwa [sub_sub_cancel] at this

def GeneralizedKernelModulo (hB : ∀ k, Stab B (A k)) (F : Finset κ) : Submodule L (Fin n → L) where
  carrier := {a | a ∈ Z ∧ ∀ k ∈ F, ∃ m : ℕ, A k ^ m *ᵥ a ∈ B}
  zero_mem' := ⟨Z.zero_mem, fun k _ => ⟨0, by rw [Matrix.mulVec_zero]; exact B.zero_mem⟩⟩
  add_mem' := by
    rintro a b ⟨haZ, ha⟩ ⟨hbZ, hb⟩
    refine ⟨Z.add_mem haZ hbZ, fun k hk => ?_⟩
    obtain ⟨m1, h1⟩ := ha k hk
    obtain ⟨m2, h2⟩ := hb k hk
    refine ⟨m1 + m2, ?_⟩
    rw [Matrix.mulVec_add]
    refine B.add_mem ?_ ?_
    · rw [add_comm, pow_add, ← Matrix.mulVec_mulVec]; exact stab_pow (hB k) _ _ h1
    · rw [pow_add, ← Matrix.mulVec_mulVec]; exact stab_pow (hB k) _ _ h2
  smul_mem' := by
    rintro c a ⟨haZ, ha⟩
    refine ⟨Z.smul_mem c haZ, fun k hk => ?_⟩
    obtain ⟨m, h⟩ := ha k hk
    exact ⟨m, by rw [Matrix.mulVec_smul]; exact B.smul_mem c h⟩

theorem exists_fin_all (hB : ∀ k, Stab B (A k)) :
    ∃ F0 : Finset κ, ∀ a ∈ GeneralizedKernelModulo Z B A hB F0, ∀ k, ∃ m : ℕ, A k ^ m *ᵥ a ∈ B := by
  classical
  have hex : ∃ d, ∃ F : Finset κ, Module.finrank L (GeneralizedKernelModulo Z B A hB F) = d := ⟨_, ∅, rfl⟩
  obtain ⟨F0, hF0⟩ := Nat.find_spec hex
  refine ⟨F0, fun a ha k => ?_⟩
  have hle : GeneralizedKernelModulo Z B A hB (insert k F0) ≤ GeneralizedKernelModulo Z B A hB F0 := fun b hb =>
    ⟨hb.1, fun l hl => hb.2 l (Finset.mem_insert_of_mem hl)⟩
  have hmin := Nat.find_min' hex ⟨insert k F0, rfl⟩
  rw [← hF0] at hmin
  have heq := Submodule.eq_of_le_of_finrank_le hle hmin
  rw [← heq] at ha
  exact ha.2 k (Finset.mem_insert_self k F0)

theorem exists_pow_mulVec_mem_forall (hZ : ∀ k, Stab Z (A k)) (hB : ∀ k, Stab B (A k)) (hU : ∀ k, Stab U (A k)) (hBU : B ≤ U)
    (hc : ∀ k l, CommuteModulo Z B (A k) (A l)) (q : Fin n → L) (hq : q ∈ Z) (hqU : ∀ k, ∃ m : ℕ, A k ^ m *ᵥ q ∈ U) :
    ∃ a ∈ Z, (∀ k, ∃ m : ℕ, A k ^ m *ᵥ a ∈ B) ∧ q - a ∈ U := by
  obtain ⟨F0, hF0⟩ := exists_fin_all Z B A hB
  obtain ⟨a, haZ, haB, haq, -⟩ := exists_pow_mulVec_mem_finset Z B U A hZ hB hU hBU hc q hq hqU F0
  exact ⟨a, haZ, hF0 a ⟨haZ, haB⟩, haq⟩

theorem mem_of_scalar (hZ : ∀ k, Stab Z (A k)) (hB : ∀ k, Stab B (A k)) (hU : ∀ k, Stab U (A k)) (hBU : B ≤ U)
    (hc : ∀ k l, CommuteModulo Z B (A k) (A l)) (N : Matrix (Fin n) (Fin n) L) (hNU : Stab U N) (σ : L) (hσ : σ ≠ 0)
    (hN : ∀ a ∈ Z, (∀ k, ∃ m : ℕ, A k ^ m *ᵥ a ∈ B) → N *ᵥ a - σ • a ∈ B)
    (q : Fin n → L) (hq : q ∈ Z) (hqU : ∀ k, ∃ m : ℕ, A k ^ m *ᵥ q ∈ U) (hNq : N *ᵥ q ∈ U) : q ∈ U := by
  obtain ⟨a, haZ, haB, haq⟩ := exists_pow_mulVec_mem_forall Z B U A hZ hB hU hBU hc q hq hqU
  have h1 : N *ᵥ a ∈ U := by
    have := U.sub_mem hNq (hNU _ haq)
    rwa [Matrix.mulVec_sub, sub_sub_cancel] at this
  have h2 : σ • a ∈ U := by
    have := U.sub_mem h1 (hBU (hN a haZ haB))
    rwa [sub_sub_cancel] at this
  have h3 : a ∈ U := by
    have := U.smul_mem σ⁻¹ h2
    rwa [inv_smul_smul₀ hσ] at this
  have := U.add_mem haq h3
  rwa [sub_add_cancel] at this

end fit

end ArtinGaloisProofs.CommutingStableLattice
