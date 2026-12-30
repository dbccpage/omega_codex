import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AllJets.Semisimplicity.NilpotentPerturbations

namespace AbsoluteGrothendieck.DepthThreeToAllJets.DirectionExistence
open AbsoluteGrothendieck.SenOperatorOnFunctions (PP)
variable {K N : Type} [Field K] [AddCommGroup N] [Module K N]

theorem map_fallingFactorial_of_intertwining {Q : Type} [AddCommGroup Q] [Module K Q] (π : N →ₗ[K] Q) (B : Module.End K N) (B2 : Module.End K Q)
    (h : ∀ g, π (B g) = B2 (π g)) (n : ℕ) (g : N) : π (PP B n g) = PP B2 n (π g) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [PP, h, ih]

theorem map_pow_apply_of_intertwines {Q : Type} [AddCommGroup Q] [Module K Q] (π : N →ₗ[K] Q) (B : Module.End K N) (B2 : Module.End K Q)
    (h : ∀ g, π (B g) = B2 (π g)) (n : ℕ) (g : N) : π ((B ^ n) g) = (B2 ^ n) (π g) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [pow_succ', h, ih]

theorem sub_pow_succ_of_commute_of_mul_self_eq_zero {R : Type} [Ring R] (X B : R) (hc : Commute X B) (hB : B * B = 0) (m : ℕ) :
    (X - B) ^ (m + 1) = (X - ((m + 1 : ℕ) : R) * B) * X ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 : B * (((m + 1 : ℕ) : R) * B) = 0 := by rw [← mul_assoc, ← Nat.cast_comm, mul_assoc, hB, mul_zero]
    have h2 : X * (((m + 1 : ℕ) : R) * B) = ((m + 1 : ℕ) : R) * B * X := by
      rw [← mul_assoc, ← Nat.cast_comm, mul_assoc, hc.eq, mul_assoc]
    rw [pow_succ' (X - B), ih, ← mul_assoc, pow_succ' X m, ← mul_assoc]
    congr 1
    rw [sub_mul, mul_sub, mul_sub, h1, h2, Nat.cast_succ (m + 1)]
    noncomm_ring

theorem sub_smul_sub_eq_zero_of_commute_sq_zero [CharZero K] (T A : Module.End K N) (hc : Commute T A) (hA : A * A = 0) (n : ℕ)
    (hP : ∀ g, PP (T - A) n g = 0) (k m : ℕ) (f : N) (hf : ((T - (k : K) • 1) ^ m) f = 0) :
    T f - (k : K) • f - A f = 0 := by
  have hX : Commute (T - (k : K) • 1) A := hc.sub_left ((Commute.one_left A).smul_left _)
  have hXT : Commute (T - (k : K) • 1) T := (Commute.refl T).sub_left ((Commute.one_left T).smul_left _)
  have h := (JetSemisimplicity.sub_smul_mem_of_fallingFactorial_mem_of_nilpotent (T - A) k (LinearMap.ker ((T - (k : K) • 1) ^ m)) ⊥ (fun g hg => by
      rw [LinearMap.mem_ker] at hg ⊢
      rw [← Module.End.mul_apply, ((hXT.sub_right hX).pow_left m).eq, Module.End.mul_apply, hg, map_zero])
    (fun g hg => ⟨m + 1, by
      rw [LinearMap.mem_ker] at hg
      rw [sub_right_comm, sub_pow_succ_of_commute_of_mul_self_eq_zero _ _ hX hA, Module.End.mul_apply, hg, map_zero]⟩)
    (fun g _ hg => by rw [Submodule.mem_bot] at hg ⊢; rw [hg, map_zero]) n).1 f hf (by rw [hP]; exact zero_mem _)
  rw [Submodule.mem_bot, LinearMap.sub_apply] at h
  rw [sub_right_comm, h]

theorem sub_smul_sub_mem_of_fallingFactorial_mem [CharZero K] (T A : Module.End K N) (S Z : Submodule K N) (hT : ∀ g ∈ S, T g ∈ S) (hA : ∀ g ∈ S, A g ∈ S)
    (hTZ : ∀ g ∈ S, g ∈ Z → T g ∈ Z) (hAZ : ∀ g ∈ S, g ∈ Z → A g ∈ Z) (hAA : ∀ g ∈ S, A (A g) ∈ Z)
    (hc : ∀ g ∈ S, T (A g) - A (T g) ∈ Z) (n : ℕ) (hP : ∀ g ∈ S, PP (T - A) n g ∈ Z) (k m : ℕ) (f : N) (hf : f ∈ S)
    (hm : ((T - (k : K) • 1) ^ m) f = 0) : T f - (k : K) • f - A f ∈ Z := by
  let Z2 := Z.comap S.subtype
  let T1 : Module.End K S := T.restrict hT
  let A1 : Module.End K S := A.restrict hA
  let T2 : Module.End K (S ⧸ Z2) := Z2.mapQ Z2 T1 fun g hg => hTZ g g.2 hg
  let A2 : Module.End K (S ⧸ Z2) := Z2.mapQ Z2 A1 fun g hg => hAZ g g.2 hg
  have e1 : ∀ g, T2 (Z2.mkQ g) = Z2.mkQ (T1 g) := fun g => rfl
  have e2 : ∀ g, A2 (Z2.mkQ g) = Z2.mkQ (A1 g) := fun g => rfl
  have hz : ∀ g : S, Z2.mkQ g = 0 ↔ (g : N) ∈ Z := fun g => Submodule.Quotient.mk_eq_zero Z2
  have h := sub_smul_sub_eq_zero_of_commute_sq_zero T2 A2 (LinearMap.ext fun q => by
      obtain ⟨g, rfl⟩ := Z2.mkQ_surjective q
      rw [Module.End.mul_apply, Module.End.mul_apply, e1, e2, e1, e2, ← sub_eq_zero, ← map_sub, hz]
      exact hc g g.2)
    (LinearMap.ext fun q => by
      obtain ⟨g, rfl⟩ := Z2.mkQ_surjective q
      rw [Module.End.mul_apply, e2, e2, LinearMap.zero_apply, hz]
      exact hAA g g.2) n
    (fun q => by
      obtain ⟨g, rfl⟩ := Z2.mkQ_surjective q
      rw [← map_fallingFactorial_of_intertwining Z2.mkQ (T1 - A1) (T2 - A2) (fun g => by simp only [LinearMap.sub_apply, map_sub, e1, e2]), hz]
      have := map_fallingFactorial_of_intertwining S.subtype (T1 - A1) (T - A) (fun g => rfl) n g
      rw [Submodule.subtype_apply] at this
      rw [this]
      exact hP g g.2) k m (Z2.mkQ ⟨f, hf⟩) (by
      rw [← map_pow_apply_of_intertwines Z2.mkQ (T1 - (k : K) • 1) (T2 - (k : K) • 1) (fun g => by
        simp only [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, map_sub, map_smul, e1]), hz]
      have := map_pow_apply_of_intertwines S.subtype (T1 - (k : K) • 1) (T - (k : K) • 1) (fun g => rfl) m ⟨f, hf⟩
      rw [Submodule.subtype_apply] at this
      rw [this]
      exact hm ▸ Z.zero_mem)
  rw [e1, e2, ← map_smul, ← map_sub, ← map_sub, hz] at h
  exact h

end AbsoluteGrothendieck.DepthThreeToAllJets.DirectionExistence
