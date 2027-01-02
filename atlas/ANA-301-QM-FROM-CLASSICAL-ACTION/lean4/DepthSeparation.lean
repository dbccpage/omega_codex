/-
  ANA-301 Upgrade Module 3: Formal Separation of Closure Depth `ν` and Extraction Depth `τ`
  Toolchain: leanprover/lean4:v4.35.0 (Lean 4 core ONLY; no Mathlib/Batteries; zero `sorry`).
-/

namespace ANA301.DepthSeparation

structure ObstructionSystem (V : Type) where
  target : V → Prop
  ker : Nat → V → Prop
  ker_anti : ∀ (n : Nat) (v : V), ker (n + 1) v → ker n v
  target_le_ker : ∀ (n : Nat) (v : V), target v → ker n v

def HasFiniteClosure {V : Type} (S : ObstructionSystem V) (n : Nat) : Prop :=
  1 ≤ n ∧ ∀ v : V, S.ker n v ↔ S.target v

def IsMinimalClosureDepth {V : Type} (S : ObstructionSystem V) (n : Nat) : Prop :=
  HasFiniteClosure S n ∧ ∀ m : Nat, HasFiniteClosure S m → n ≤ m

def HasInfiniteClosureDepth {V : Type} (S : ObstructionSystem V) : Prop :=
  ∀ n : Nat, ¬ HasFiniteClosure S n

structure ExtractionSystem (V : Type) where
  target : V → Prop
  O_avail : V → Prop
  T_step : Nat → V → V
  IsDecisive : V → Prop
  sound : ∀ (k : Nat) (v : V), O_avail v → IsDecisive (T_step k v) → target v
  stepCost : Nat → Nat

def ExtractsAt {V : Type} (E : ExtractionSystem V) (k : Nat) (v : V) : Prop :=
  E.IsDecisive (E.T_step k v)

def IsMinimalExtractionAt {V : Type} (E : ExtractionSystem V) (k : Nat) (v : V) : Prop :=
  ExtractsAt E k v ∧ ∀ m : Nat, ExtractsAt E m v → k ≤ m

def HasUniformExtractionBound {V : Type} (E : ExtractionSystem V) (B : Nat) : Prop :=
  ∀ v : V, E.O_avail v → ∃ k : Nat, k ≤ B ∧ ExtractsAt E k v

structure TaggedObj where
  deg : Nat
  isQuad : Prop

def sysIterDelta : ExtractionSystem TaggedObj where
  target := fun v => v.isQuad
  O_avail := fun v => v.isQuad
  T_step := fun k v => ⟨v.deg - k, v.isQuad⟩
  IsDecisive := fun w => w.deg ≤ 3
  sound := fun _ _ hO _ => hO
  stepCost := fun _ => 1

def sysOneShot : ExtractionSystem TaggedObj where
  target := fun v => v.isQuad
  O_avail := fun v => v.isQuad
  T_step := fun k v => if k = 0 then v else ⟨0, v.isQuad⟩
  IsDecisive := fun w => w.deg ≤ 3
  sound := fun _ _ hO _ => hO
  stepCost := fun _ => 1

/-- Proof-language dependence of `τ`: same `(V, target, O_avail)`, `τ₁ = N - 3` vs `τ₂ = 1`. -/
theorem extraction_depth_language_dependent (N : Nat) (hN : 4 ≤ N) :
    let v : TaggedObj := ⟨N, True⟩
    IsMinimalExtractionAt sysIterDelta (N - 3) v ∧
    IsMinimalExtractionAt sysOneShot 1 v := by
  dsimp only [IsMinimalExtractionAt, ExtractsAt, sysIterDelta, sysOneShot]
  refine ⟨⟨by omega, fun m hm => by omega⟩, ⟨by simp, fun m hm => ?_⟩⟩
  cases m with
  | zero => simp at hm; omega
  | succ _ => omega

structure BoundedTagged (M : Nat) where
  deg : Nat
  isQuad : Prop
  hBound : deg ≤ M + 3

def obsSmallNu (M : Nat) : ObstructionSystem (BoundedTagged M) where
  target := fun v => v.isQuad
  ker := fun n v =>
    match n with
    | 0 => True
    | 1 => True
    | _ + 2 => v.isQuad
  ker_anti := by
    intro n v h
    cases n with
    | zero => trivial
    | succ n' => cases n' with | zero => trivial | succ _ => exact h
  target_le_ker := by
    intro n v ht
    cases n with
    | zero => trivial
    | succ n' => cases n' with | zero => trivial | succ _ => exact ht

def extLargeTau (M : Nat) : ExtractionSystem (BoundedTagged M) where
  target := fun v => v.isQuad
  O_avail := fun v => v.isQuad
  T_step := fun k v => ⟨v.deg - k, v.isQuad, Nat.le_trans (Nat.sub_le _ _) v.hBound⟩
  IsDecisive := fun w => w.deg ≤ 3
  sound := fun _ _ hO _ => hO
  stepCost := fun _ => 1

/-- Regime 1: `ν = 2`, arbitrarily large finite `τ = M`. -/
theorem regime1_small_nu_large_tau (M : Nat) :
    IsMinimalClosureDepth (obsSmallNu M) 2 ∧
    IsMinimalExtractionAt (extLargeTau M) M ⟨M + 3, True, Nat.le_refl _⟩ := by
  refine ⟨⟨⟨by omega, fun _ => Iff.rfl⟩, ?_⟩, ⟨by simp [ExtractsAt, extLargeTau], ?_⟩⟩
  · intro m ⟨hm1, hmEq⟩
    cases m with
    | zero => omega
    | succ m' =>
        cases m' with
        | zero => exact False.elim ((hmEq ⟨0, False, Nat.zero_le _⟩).mp trivial)
        | succ _ => omega
  · intro m hm
    simp only [ExtractsAt, extLargeTau] at hm
    omega

def obsFixedNuUnbounded : ObstructionSystem TaggedObj where
  target := fun v => v.isQuad
  ker := fun n v =>
    match n with
    | 0 => True
    | 1 => True
    | _ + 2 => v.isQuad
  ker_anti := by
    intro n v h
    cases n with
    | zero => trivial
    | succ n' => cases n' with | zero => trivial | succ _ => exact h
  target_le_ker := by
    intro n v ht
    cases n with
    | zero => trivial
    | succ n' => cases n' with | zero => trivial | succ _ => exact ht

/-- Regime 2: Fixed `ν = 2`, finite object-dependent `τ`, unbounded uniformly. -/
theorem regime2_fixed_nu_unbounded_tau :
    IsMinimalClosureDepth obsFixedNuUnbounded 2 ∧
    (∀ v : TaggedObj, ∃ k : Nat, ExtractsAt sysIterDelta k v) ∧
    (∀ B : Nat, ¬ HasUniformExtractionBound sysIterDelta B) := by
  refine ⟨⟨⟨by omega, fun _ => Iff.rfl⟩, ?_⟩, ?_, ?_⟩
  · intro m ⟨hm1, hmEq⟩
    cases m with
    | zero => omega
    | succ m' =>
        cases m' with
        | zero => exact False.elim ((hmEq ⟨0, False⟩).mp trivial)
        | succ _ => omega
  · intro v
    exact ⟨v.deg, by simp [ExtractsAt, sysIterDelta]⟩
  · intro B hUnif
    have ⟨k, hkLe, hkExt⟩ := hUnif ⟨B + 4, True⟩ trivial
    simp only [ExtractsAt, sysIterDelta] at hkExt
    omega

def sysExpensiveOneStep : ExtractionSystem TaggedObj where
  target := fun v => v.isQuad
  O_avail := fun v => v.isQuad
  T_step := fun k v => if k = 0 then v else ⟨0, v.isQuad⟩
  IsDecisive := fun w => w.deg ≤ 3
  sound := fun _ _ hO _ => hO
  stepCost := fun d => 2 ^ d

theorem two_pow_gt (d : Nat) : d < 2 ^ d := by
  induction d with
  | zero => decide
  | succ n ih =>
      have h : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by simp [Nat.pow_succ, Nat.mul_two]
      omega

/-- Regime 3: Uniform `τ = 1`, unbounded per-step cost `2^d`. -/
theorem regime3_finite_tau_unbounded_cost :
    HasUniformExtractionBound sysExpensiveOneStep 1 ∧
    (∀ C : Nat, ∃ d : Nat, C < sysExpensiveOneStep.stepCost d) := by
  refine ⟨fun v _ => ⟨1, Nat.le_refl 1, by simp [ExtractsAt, sysExpensiveOneStep]⟩,
          fun C => ⟨C, two_pow_gt C⟩⟩

def obsInfExact : ObstructionSystem (Nat → Bool) where
  target := fun f => ∀ k : Nat, f k = false
  ker := fun n f => ∀ k : Nat, k < n → f k = false
  ker_anti := fun _ _ h k hk => h k (Nat.lt_succ_of_lt hk)
  target_le_ker := fun _ _ ht k _ => ht k

/-- Regime 4: `ν = ∞` with `⋂ K_n = Q`. -/
theorem regime4_inf_nu_exact_intersection :
    HasInfiniteClosureDepth obsInfExact ∧
    (∀ f : Nat → Bool, (∀ n : Nat, obsInfExact.ker n f) ↔ obsInfExact.target f) := by
  refine ⟨?_, ?_⟩
  · intro n ⟨_, hEq⟩
    let w : Nat → Bool := fun k => decide (k = n)
    have hker : obsInfExact.ker n w := fun k hk => by simp [w, Nat.ne_of_lt hk]
    have hwn := ((hEq w).mp hker) n
    simp [w] at hwn
  · intro f
    exact ⟨fun hall k => hall (k + 1) k (Nat.lt_succ_self k), fun ht _ _ _ => ht _⟩

def obsInfProper : ObstructionSystem (Option (Nat → Bool)) where
  target := fun
    | some f => ∀ k : Nat, f k = false
    | none => False
  ker := fun n x =>
    match x with
    | some f => ∀ k : Nat, k < n → f k = false
    | none => True
  ker_anti := by
    intro n x h
    cases x with
    | none => trivial
    | some f => exact fun k hk => h k (Nat.lt_succ_of_lt hk)
  target_le_ker := by
    intro n x ht
    cases x with
    | none => exact False.elim ht
    | some f => exact fun k _ => ht k

/-- Regime 5: `ν = ∞` with `⋂ K_n ⊃neq Q`. -/
theorem regime5_inf_nu_proper_intersection :
    HasInfiniteClosureDepth obsInfProper ∧
    (∃ x : Option (Nat → Bool), (∀ n : Nat, obsInfProper.ker n x) ∧ ¬ obsInfProper.target x) := by
  refine ⟨?_, ⟨none, fun _ => trivial, fun h => h⟩⟩
  intro n ⟨_, hEq⟩
  exact (hEq none).mp trivial

def obsLargeNu (m : Nat) : ObstructionSystem (Fin m → Bool) where
  target := fun v => ∀ i : Fin m, v i = false
  ker := fun n v => ∀ i : Fin m, i.val < n → v i = false
  ker_anti := fun _ _ h i hi => h i (Nat.lt_succ_of_lt hi)
  target_le_ker := fun _ _ ht i _ => ht i

def extZeroTau (m : Nat) : ExtractionSystem (Fin m → Bool) where
  target := fun v => ∀ i : Fin m, v i = false
  O_avail := fun v => ∀ i : Fin m, v i = false
  T_step := fun _ v => v
  IsDecisive := fun _ => True
  sound := fun _ _ hO _ => hO
  stepCost := fun _ => 0

/-- Independence: arbitrarily large `ν = m` with `τ = 0`. -/
theorem regime6_large_nu_zero_tau (m : Nat) (hm : 1 ≤ m) :
    IsMinimalClosureDepth (obsLargeNu m) m ∧
    (∀ v : Fin m → Bool, IsMinimalExtractionAt (extZeroTau m) 0 v) := by
  refine ⟨⟨⟨hm, fun v => ⟨fun h i => h i i.isLt, fun h i _ => h i⟩⟩, ?_⟩,
          fun v => ⟨trivial, fun _ _ => Nat.zero_le _⟩⟩
  intro k ⟨_, hkEq⟩
  by_cases hlt : k < m
  · let w : Fin m → Bool := fun i => decide (i.val = k)
    have hker : (obsLargeNu m).ker k w := fun i hi => by simp [w, Nat.ne_of_lt hi]
    have hwk := ((hkEq w).mp hker) ⟨k, hlt⟩
    simp [w] at hwk
  · omega

end ANA301.DepthSeparation
