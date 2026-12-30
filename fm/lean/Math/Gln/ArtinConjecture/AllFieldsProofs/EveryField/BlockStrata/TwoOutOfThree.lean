import Gln.ArtinConjecture.AllFieldsProofs.EveryField.BlockStrata.Unipotent.Defs
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Strata.Annihilators
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical
namespace ArtinAllFieldsProofs.StrataBlockAnnihilation
open ArtinAllFields.Ch

section generic
variable {R M N P : Type} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [AddCommGroup P] [Module R P] [DifferentialGrading M] [DifferentialGrading N] [DifferentialGrading P]

theorem three_kills {i : M →ₗ[R] N} {q : N →ₗ[R] P} (s : IsSES i q) (hN : IsDifferentialGraded R N)
    (T₁ : Module.End R M) (T₂ : Module.End R N) (T₃ : Module.End R P)
    (hi : ∀ x, i (T₁ x) = T₂ (i x)) (hq : ∀ y, q (T₂ y) = T₃ (q y)) (hd : ∀ y, d (T₂ y) = T₂ (d y))
    (c : R) (a b : ℕ)
    (h₁ : ∀ x : M, d x = 0 → ∃ y, d y = ((T₁ - c • LinearMap.id : Module.End R M) ^ a) x)
    (h₂ : ∀ x : N, d x = 0 → ∃ y, d y = ((T₂ - c • LinearMap.id : Module.End R N) ^ b) x) :
    ∀ x : P, d x = 0 → ∃ y, d y = ((T₃ - c • LinearMap.id : Module.End R P) ^ (a + b)) x := by
  have dA : ∀ y, d ((T₂ - c • LinearMap.id : Module.End R N) y) = (T₂ - c • LinearMap.id : Module.End R N) (d y) := by
    intro y; simp [map_sub, hd, hN.d_smul]
  have pd : ∀ (k : ℕ) y, d (((T₂ - c • LinearMap.id : Module.End R N) ^ k) y)
      = ((T₂ - c • LinearMap.id : Module.End R N) ^ k) (d y) := by
    intro k; induction k with
    | zero => intro y; simp
    | succ k ih => intro y; rw [pow_succ', Module.End.mul_apply, Module.End.mul_apply, dA, ih]
  have pi' : ∀ (k : ℕ) x, i (((T₁ - c • LinearMap.id : Module.End R M) ^ k) x)
      = ((T₂ - c • LinearMap.id : Module.End R N) ^ k) (i x) := by
    intro k; induction k with
    | zero => intro x; simp
    | succ k ih => intro x; rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, ← ih]; simp [hi]
  have pq : ∀ (k : ℕ) y, q (((T₂ - c • LinearMap.id : Module.End R N) ^ k) y)
      = ((T₃ - c • LinearMap.id : Module.End R P) ^ k) (q y) := by
    intro k; induction k with
    | zero => intro y; simp
    | succ k ih => intro y; rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, ← ih]; simp [hq]
  intro x hx
  obtain ⟨y, rfl⟩ := s.surj x
  obtain ⟨w, hw⟩ := (s.exact (d y)).1 (by rw [← s.right, hx])
  obtain ⟨z, hz⟩ := h₁ w (s.inj (by rw [← s.left, hw, s.dd, map_zero]))
  obtain ⟨u, hu⟩ := h₂ (((T₂ - c • LinearMap.id : Module.End R N) ^ a) y - i z)
    (by rw [map_sub, pd, s.left, hz, pi', hw, sub_self])
  refine ⟨q u, ?_⟩
  rw [s.right, hu, map_sub, map_sub, pq, pq, pq, (s.exact (i z)).2 ⟨z, rfl⟩, map_zero, sub_zero, add_comm a b,
    pow_add, Module.End.mul_apply]

theorem three_exactAt {i : M →ₗ[R] N} {q : N →ₗ[R] P} (s : IsSES i q) (hM : IsDifferentialGraded R M) (hN : IsDifferentialGraded R N) (hP : IsDifferentialGraded R P)
    (gi : ∀ (n : ℤ) (x : M), x ∈ DifferentialGrading.X n → i x ∈ DifferentialGrading.X n) (gq : ∀ (n : ℤ) (y : N), y ∈ DifferentialGrading.X n → q y ∈ DifferentialGrading.X n) (n : ℤ)
    (h₁ : ExactAt M (n - 1)) (h₂ : ExactAt N n) : ExactAt P n := by
  intro x hx dx
  have ei : Deg 0 i := fun m v hv => by simpa using gi m v hv
  have eq' : Deg 0 q := fun m v hv => by simpa using gq m v hv
  have ed : Deg (-1) (DifferentialGrading.d (M := M)) := fun m v hv => by simpa [sub_eq_add_neg] using hM.d_mem hv
  obtain ⟨y₀, hy₀⟩ := s.surj x
  obtain ⟨y, hyn, rfl⟩ : ∃ y, y ∈ DifferentialGrading.X n ∧ q y = x :=
    ⟨hN.part n y₀, hN.part_mem n y₀, by rw [eq'.map_part hN hP, add_zero, hy₀, hP.part_self hx]⟩
  obtain ⟨w₀, hw₀⟩ := (s.exact (d y)).1 (by rw [← s.right, dx])
  obtain ⟨w, hwn, hw⟩ : ∃ w, w ∈ DifferentialGrading.X (n - 1) ∧ i w = d y :=
    ⟨hM.part (n - 1) w₀, hM.part_mem _ _,
      by rw [ei.map_part hM hN, add_zero, hw₀, hN.part_self (hN.d_mem hyn)]⟩
  obtain ⟨z, hz⟩ := h₁ w hwn (s.inj (by rw [← s.left, hw, s.dd, map_zero]))
  have hz' : d (hM.part n z) = w := by
    rw [ed.map_part hM hM, ← sub_eq_add_neg, hz, hM.part_self hwn]
  obtain ⟨u, hu⟩ := h₂ (y - i (hM.part n z)) (sub_mem hyn (gi n _ (hM.part_mem n z)))
    (by rw [map_sub, s.left, hz', hw, sub_self])
  exact ⟨q u, by rw [s.right, hu, map_sub, (s.exact (i (hM.part n z))).2 ⟨_, rfl⟩, sub_zero]⟩

end generic

section sys
variable {R Γ₁ Γ₂ Γ₃ I A : Type} [CommRing R] [AddCommGroup A] [Module R A]
  {Φ : Sys R Γ₁ I A} {Ψ : Sys R Γ₂ I A} {Θ : Sys R Γ₃ I A}

theorem three_killsBy {i : Φ.Ch →ₗ[R] Ψ.Ch} {q : Ψ.Ch →ₗ[R] Θ.Ch} (s : IsSES i q) (hΨ : IsDifferentialGraded R Ψ.Ch)
    (T₁ : Φ.Ch →ₗ[R] Φ.Ch) (T₂ : Ψ.Ch →ₗ[R] Ψ.Ch) (T₃ : Θ.Ch →ₗ[R] Θ.Ch)
    (hi : ∀ x, i (T₁ x) = T₂ (i x)) (hq : ∀ y, q (T₂ y) = T₃ (q y)) (hd : ∀ y, DifferentialGrading.d (T₂ y) = T₂ (DifferentialGrading.d y))
    (c : R) (a b : ℕ) (h₁ : KillsBy Φ T₁ c a) (h₂ : KillsBy Ψ T₂ c b) : KillsBy Θ T₃ c (a + b) := 
  three_kills s hΨ T₁ T₂ T₃ hi hq hd c a b h₁ h₂

theorem three_hbound {i : Φ.Ch →ₗ[R] Ψ.Ch} {q : Ψ.Ch →ₗ[R] Θ.Ch} (s : IsSES i q)
    (hΦ : IsDifferentialGraded R Φ.Ch) (hΨ : IsDifferentialGraded R Ψ.Ch) (hΘ : IsDifferentialGraded R Θ.Ch)
    (gi : ∀ (n : ℤ) (x : Φ.Ch), x ∈ DifferentialGrading.X n → i x ∈ DifferentialGrading.X n) (gq : ∀ (n : ℤ) (y : Ψ.Ch), y ∈ DifferentialGrading.X n → q y ∈ DifferentialGrading.X n)
    (L : ℕ) (h₁ : HBound Φ L) (h₂ : HBound Ψ L) : HBound Θ (L + 1) := by
  intro n hn
  exact three_exactAt s hΦ hΨ hΘ gi gq n (h₁ (n - 1) (by push_cast at hn ⊢; omega)) (h₂ n (by push_cast at hn ⊢; omega))

end sys

end ArtinAllFieldsProofs.StrataBlockAnnihilation
