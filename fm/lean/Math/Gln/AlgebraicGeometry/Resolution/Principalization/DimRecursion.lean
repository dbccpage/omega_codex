import Mathlib
import Gln.AlgebraicGeometry.Resolution.Principalization.AlgorithmSpec
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.MarkedTriple

universe u

noncomputable section

namespace Hironaka

structure AlgorithmRules where
  divisorRed : ∀ T : MarkedTriple.{u},
    (∀ S : MarkedTriple.{u}, S.dim < T.dim → S.Seq) → ℕ → T.Seq
  maxOrderRed : ∀ T : MarkedTriple.{u},
    (∀ S : MarkedTriple.{u}, S.dim ≤ T.dim → S.Seq) → T.Seq
  orderRed : ∀ T : MarkedTriple.{u},
    (∀ S : MarkedTriple.{u}, S.dim ≤ T.dim → ℕ → S.Seq) → T.Seq

namespace AlgorithmRules

def divisorFamily (B : AlgorithmRules.{u}) (L : Principalization.{u}) (j : ℕ) :
    Principalization.{u} :=
  fun T => B.divisorRed T (fun S _ => L S) j

theorem divisorFamily_apply (B : AlgorithmRules.{u}) (L : Principalization.{u}) (j : ℕ)
    (T : MarkedTriple.{u}) :
    B.divisorFamily L j T = B.divisorRed T (fun S _ => L S) j := rfl

def orderFamily (B : AlgorithmRules.{u}) (D : ℕ → Principalization.{u}) :
    Principalization.{u} :=
  fun T => B.orderRed T (fun S _ j => D j S)

theorem orderFamily_apply (B : AlgorithmRules.{u}) (D : ℕ → Principalization.{u})
    (T : MarkedTriple.{u}) :
    B.orderFamily D T = B.orderRed T (fun S _ j => D j S) := rfl

def maxOrderFamily (B : AlgorithmRules.{u}) (A : Principalization.{u}) :
    Principalization.{u} :=
  fun T => B.maxOrderRed T (fun S _ => A S)

theorem maxOrderFamily_apply (B : AlgorithmRules.{u}) (A : Principalization.{u})
    (T : MarkedTriple.{u}) :
    B.maxOrderFamily A T = B.maxOrderRed T (fun S _ => A S) := rfl

def step (B : AlgorithmRules.{u}) (L : LevelData.{u}) : LevelData.{u} where
  maxOrderRed := B.maxOrderFamily (B.orderFamily (fun j => B.divisorFamily L.maxOrderRed j))
  orderRed := B.orderFamily (fun j => B.divisorFamily L.maxOrderRed j)

@[simp] theorem step_orderRed (B : AlgorithmRules.{u}) (L : LevelData.{u}) :
    (B.step L).orderRed = B.orderFamily (fun j => B.divisorFamily L.maxOrderRed j) := rfl

@[simp] theorem step_maxOrderRed (B : AlgorithmRules.{u}) (L : LevelData.{u}) :
    (B.step L).maxOrderRed =
      B.maxOrderFamily (B.orderFamily (fun j => B.divisorFamily L.maxOrderRed j)) := rfl

def stageIn (B : AlgorithmRules.{u}) : ℕ → LevelData.{u}
  | 0 => trivialLevelData.{u}
  | n + 1 => B.step (B.stageIn n)

def stageOut (B : AlgorithmRules.{u}) (n : ℕ) : LevelData.{u} := B.step (B.stageIn n)

@[simp] theorem stageIn_zero (B : AlgorithmRules.{u}) :
    B.stageIn 0 = trivialLevelData.{u} := rfl

theorem stageOut_eq (B : AlgorithmRules.{u}) (n : ℕ) :
    B.stageOut n = B.step (B.stageIn n) := rfl

@[simp] theorem stageIn_succ (B : AlgorithmRules.{u}) (n : ℕ) :
    B.stageIn (n + 1) = B.stageOut n := rfl

def stageDivisor (B : AlgorithmRules.{u}) (n : ℕ) (j : ℕ) : Principalization.{u} :=
  B.divisorFamily (B.stageIn n).maxOrderRed j

theorem stageOut_orderRed_eq (B : AlgorithmRules.{u}) (n : ℕ) :
    (B.stageOut n).orderRed = B.orderFamily (fun j => B.stageDivisor n j) := rfl

theorem stageOut_maxOrderRed_eq (B : AlgorithmRules.{u}) (n : ℕ) :
    (B.stageOut n).maxOrderRed = B.maxOrderFamily (B.stageOut n).orderRed := rfl

structure Correct (B : AlgorithmRules.{u}) : Prop where
  divisorSpec : ∀ (n : ℕ) (L O : Principalization.{u}),
    IsMaxOrderRedSpec (fun d => d < n) L O →
    ∀ j : ℕ, IsDivisorRedSpec (fun d => d ≤ n) j (B.divisorFamily L j) L
  divisorShift : ∀ (n : ℕ) (L O : Principalization.{u}),
    IsMaxOrderRedSpec (fun d => d < n) L O →
    IsDivisorShiftSpec (fun d => d ≤ n) (fun j => B.divisorFamily L j)
  maxOrderSpec : ∀ (n : ℕ) (A L : Principalization.{u}),
    IsOrderRedSpec (fun d => d ≤ n) A L →
    IsMaxOrderRedSpec (fun d => d ≤ n) (B.maxOrderFamily A) A
  orderSpec : ∀ (n : ℕ) (D : ℕ → Principalization.{u}) (L O : Principalization.{u}),
    IsMaxOrderRedSpec (fun d => d < n) L O →
    (∀ j : ℕ, IsDivisorRedSpec (fun d => d ≤ n) j (D j) L) →
    IsDivisorShiftSpec (fun d => d ≤ n) D →
    IsOrderRedSpec (fun d => d ≤ n) (B.orderFamily D) L

private theorem step_orderRed_congr (B : AlgorithmRules.{u}) (L L' : LevelData.{u})
    (T : MarkedTriple.{u})
    (h : ∀ S : MarkedTriple.{u}, S.dim < T.dim → L.maxOrderRed S = L'.maxOrderRed S) :
    (B.step L).orderRed T = (B.step L').orderRed T := by
  have hfun : (fun (S : MarkedTriple.{u}) (_ : S.dim ≤ T.dim) (j : ℕ) =>
        B.divisorFamily L.maxOrderRed j S)
      = (fun (S : MarkedTriple.{u}) (_ : S.dim ≤ T.dim) (j : ℕ) =>
        B.divisorFamily L'.maxOrderRed j S) := by
    funext S hS j
    have hinner : (fun (S' : MarkedTriple.{u}) (_ : S'.dim < S.dim) => L.maxOrderRed S')
        = (fun (S' : MarkedTriple.{u}) (_ : S'.dim < S.dim) => L'.maxOrderRed S') := by
      funext S' h'
      exact h S' (lt_of_lt_of_le h' hS)
    show B.divisorRed S (fun S' _ => L.maxOrderRed S') j
        = B.divisorRed S (fun S' _ => L'.maxOrderRed S') j
    exact congrArg (fun f => B.divisorRed S f j) hinner
  show B.orderRed T (fun S _ j => B.divisorFamily L.maxOrderRed j S)
      = B.orderRed T (fun S _ j => B.divisorFamily L'.maxOrderRed j S)
  exact congrArg (B.orderRed T) hfun

private theorem step_maxOrderRed_congr (B : AlgorithmRules.{u}) (L L' : LevelData.{u})
    (T : MarkedTriple.{u})
    (h : ∀ S : MarkedTriple.{u}, S.dim < T.dim → L.maxOrderRed S = L'.maxOrderRed S) :
    (B.step L).maxOrderRed T = (B.step L').maxOrderRed T := by
  have hfun : (fun (S : MarkedTriple.{u}) (_ : S.dim ≤ T.dim) => (B.step L).orderRed S)
      = (fun (S : MarkedTriple.{u}) (_ : S.dim ≤ T.dim) => (B.step L').orderRed S) := by
    funext S hS
    exact step_orderRed_congr B L L' S (fun S' h' => h S' (lt_of_lt_of_le h' hS))
  show B.maxOrderRed T (fun S _ => (B.step L).orderRed S)
      = B.maxOrderRed T (fun S _ => (B.step L').orderRed S)
  exact congrArg (B.maxOrderRed T) hfun

private theorem stageIn_stable (B : AlgorithmRules.{u}) :
    ∀ (d : ℕ) (T : MarkedTriple.{u}), T.dim ≤ d → ∀ m M : ℕ, d < m → m ≤ M →
      (B.stageIn m).maxOrderRed T = (B.stageIn M).maxOrderRed T ∧
        (B.stageIn m).orderRed T = (B.stageIn M).orderRed T := by
  intro d
  induction d with
  | zero =>
      intro T hT m M hm hmM
      obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      obtain ⟨M', rfl⟩ : ∃ M', M = M' + 1 := ⟨M - 1, by omega⟩
      have h0 : ∀ S : MarkedTriple.{u}, S.dim < T.dim →
          (B.stageIn m').maxOrderRed S = (B.stageIn M').maxOrderRed S := by
        intro S hS
        exact absurd (lt_of_lt_of_le hS hT) (Nat.not_lt_zero _)
      exact ⟨step_maxOrderRed_congr B (B.stageIn m') (B.stageIn M') T h0,
        step_orderRed_congr B (B.stageIn m') (B.stageIn M') T h0⟩
  | succ d ih =>
      intro T hT m M hm hmM
      obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      obtain ⟨M', rfl⟩ : ∃ M', M = M' + 1 := ⟨M - 1, by omega⟩
      have h0 : ∀ S : MarkedTriple.{u}, S.dim < T.dim →
          (B.stageIn m').maxOrderRed S = (B.stageIn M').maxOrderRed S := by
        intro S hS
        exact (ih S (by omega) m' M' (by omega) (by omega)).1
      exact ⟨step_maxOrderRed_congr B (B.stageIn m') (B.stageIn M') T h0,
        step_orderRed_congr B (B.stageIn m') (B.stageIn M') T h0⟩

private theorem stageIn_maxOrderRed_spec (B : AlgorithmRules.{u}) (hB : B.Correct)
    (n : ℕ) :
    IsMaxOrderRedSpec (fun d => d < n) (B.stageIn n).maxOrderRed (B.stageIn n).orderRed := by
  induction n with
  | zero => exact isMaxOrderRedSpec_of_empty _ (fun m => Nat.not_lt_zero m) _ _
  | succ n ih =>
      have hord : IsOrderRedSpec (fun d => d ≤ n) (B.stageOut n).orderRed
          (B.stageIn n).maxOrderRed :=
        hB.orderSpec n (fun j => B.divisorFamily (B.stageIn n).maxOrderRed j)
          (B.stageIn n).maxOrderRed (B.stageIn n).orderRed ih
          (fun j => hB.divisorSpec n (B.stageIn n).maxOrderRed (B.stageIn n).orderRed ih j)
          (hB.divisorShift n (B.stageIn n).maxOrderRed (B.stageIn n).orderRed ih)
      have hmax : IsMaxOrderRedSpec (fun d => d ≤ n) (B.stageOut n).maxOrderRed
          (B.stageOut n).orderRed :=
        hB.maxOrderSpec n (B.stageOut n).orderRed (B.stageIn n).maxOrderRed hord
      exact hmax.mono (fun d => d < n + 1) (fun m hm => Nat.lt_succ_iff.mp hm)

theorem stageOut_orderRed_spec (B : AlgorithmRules.{u}) (hB : B.Correct) (n : ℕ) :
    IsOrderRedSpec (fun d => d ≤ n) (B.stageOut n).orderRed (B.stageIn n).maxOrderRed :=
  hB.orderSpec n (fun j => B.divisorFamily (B.stageIn n).maxOrderRed j)
    (B.stageIn n).maxOrderRed (B.stageIn n).orderRed
    (stageIn_maxOrderRed_spec B hB n)
    (fun j => hB.divisorSpec n (B.stageIn n).maxOrderRed (B.stageIn n).orderRed
      (stageIn_maxOrderRed_spec B hB n) j)
    (hB.divisorShift n (B.stageIn n).maxOrderRed (B.stageIn n).orderRed
      (stageIn_maxOrderRed_spec B hB n))

theorem stageOut_maxOrderRed_spec (B : AlgorithmRules.{u}) (hB : B.Correct) (n : ℕ) :
    IsMaxOrderRedSpec (fun d => d ≤ n) (B.stageOut n).maxOrderRed (B.stageOut n).orderRed :=
  hB.maxOrderSpec n (B.stageOut n).orderRed (B.stageIn n).maxOrderRed
    (stageOut_orderRed_spec B hB n)

theorem stageOut_maxOrderRed_stable (B : AlgorithmRules.{u}) {n N : ℕ} (hnN : n ≤ N)
    (T : MarkedTriple.{u}) (hT : T.dim ≤ n) :
    (B.stageOut N).maxOrderRed T = (B.stageOut n).maxOrderRed T :=
  (stageIn_stable B n T hT (n + 1) (N + 1) (Nat.lt_succ_self n)
    (Nat.succ_le_succ hnN)).1.symm

theorem stageOut_maxOrderRed_eq_dim (B : AlgorithmRules.{u}) (T : MarkedTriple.{u}) {N : ℕ}
    (hT : T.dim ≤ N) :
    (B.stageOut N).maxOrderRed T = (B.stageOut T.dim).maxOrderRed T :=
  stageOut_maxOrderRed_stable B hT T le_rfl

theorem stageOut_orderRed_stable (B : AlgorithmRules.{u}) {n N : ℕ} (hnN : n ≤ N)
    (T : MarkedTriple.{u}) (hT : T.dim ≤ n) :
    (B.stageOut N).orderRed T = (B.stageOut n).orderRed T :=
  (stageIn_stable B n T hT (n + 1) (N + 1) (Nat.lt_succ_self n)
    (Nat.succ_le_succ hnN)).2.symm

theorem stageOut_orderRed_eq_dim (B : AlgorithmRules.{u}) (T : MarkedTriple.{u}) {N : ℕ}
    (hT : T.dim ≤ N) :
    (B.stageOut N).orderRed T = (B.stageOut T.dim).orderRed T :=
  stageOut_orderRed_stable B hT T le_rfl

end AlgorithmRules

end Hironaka
