import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Basic.Complex.Basic
import Mathlib.Computability.Primrec.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.Tactic.Bound
import Mathlib.Tactic.Field

namespace Abc.Computability.PrimrecRules

open Encodable
variable {α : Type*} [Primcodable α]

def intRange (b : ℕ) : List ℤ := (List.range (2 * b + 1)).map fun n : ℕ => (n : ℤ) - (b : ℤ)

end Abc.Computability.PrimrecRules

namespace Abc.ThetaFunction

open Complex Matrix

variable {n : Type} [Fintype n] [DecidableEq n]

abbrev LevelIndex (n : Type) (m : ℕ) : Type := (n → Fin m) × (n → Fin m)

end Abc.ThetaFunction

namespace Abc.ModularCone

open Complex Module

variable {σ : Type} [Fintype σ]

def relationDegree (B : ℕ) : ℕ := (B + 1) * (B * (B ^ 2 * (B + 1) + 1) ^ B + 1)

def relationLength (B : ℕ) : ℕ := (relationDegree B + 1) ^ (B + 1)

def relationSize (B : ℕ) : ℕ :=
  (2 * (B ^ 2 * relationDegree B + 2) ^ (2 * B * relationDegree B) *
    (relationLength B + 1)) ^ 3 ^ relationLength B

def heightLoss (B : ℕ) : ℕ := relationLength B + relationSize B * B

end Abc.ModularCone

section
open Abc.ThetaFunction
namespace Abc.ThetaBound

open Matrix

def detPower (g : ℕ) : ℕ := 4 * 4 ^ g

def familyDegree (g : ℕ) : ℕ := (g + 3) * detPower g + 1

variable {g : ℕ}

def conjugateBound (g M : ℕ) : ℕ := (M ^ (2 * g) * (4 * M)) ^ (2 * M ^ (2 * g))

def expansionBound (g : ℕ) : ℕ := familyDegree g * ((g + 1).factorial + 10 * (g + 2) ^ 3)

def valueBound (g M R : ℕ) : ℕ :=
  ((g + 1).factorial * (M * (10 * R) ^ (g + 1)) ^ (g + 1)) ^ familyDegree g

def systemBound (g M R : ℕ) : ℕ :=
  conjugateBound g M + expansionBound g + 2 ^ familyDegree g * valueBound g M R +
  M ^ 2 * (2 * g + 2) * R + M ^ (2 * g * (g + 2)) + (g + 1) ^ 2

end Abc.ThetaBound

end

section
open Abc.ThetaFunction
namespace Abc.ThetaBound

open Matrix Complex

variable {g : ℕ}

def siegelLevel (g : ℕ) : ℕ := 2 ^ (g + 4) * (g + 2).factorial

end Abc.ThetaBound

end

namespace Abc.ThetaFunction

open Complex Matrix

variable {n : Type} [Fintype n] [DecidableEq n] {Ω Ω' : Matrix n n ℂ} {m : ℕ}

section
section
omit [Fintype n] [DecidableEq n]

def integralLift (b : LevelIndex n m) : (n → ℤ) × (n → ℤ) :=
  (fun i => (b.1 i : ℕ), fun i => (b.2 i : ℕ))

end

end

end Abc.ThetaFunction

namespace Abc.FibrePower

open Module Function Set

def step (e : ℕ → ℕ) (n : ℕ) : ℕ := n + 1 + e n ^ (e n + 1) + e n * (2 * e n + 1) ^ (e n + 1) ^ n

def bound (e : ℕ → ℕ) (n : ℕ) : ℕ := (step e)^[n + 1] n

end Abc.FibrePower

section
open Abc.ThetaFunction
namespace Abc.ThetaBound

open Matrix Complex

variable {g M : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

def gaussianWidthBound (g : ℕ) : ℕ :=
  8 * (g + 1).factorial + 8 * g * ((4 * (g + 1).factorial * g ^ 2 + 1) ^ g) ^ 2

end Abc.ThetaBound

end

section
open Abc.ThetaFunction
namespace Abc.ThetaBound

open Matrix Complex ModularCone

def gainSize (g N : ℕ) : ℕ :=
  (N ^ (2 * g) * (4 * N ^ 2)) ^ (2 * N ^ (2 * g)) + N ^ (2 * g * (g + 1)) + g * N ^ 2 +
  4 * ((g + 2) * (N ^ 2 + N + 2 + 2 * g + (g + 2) ^ 2) + (g + 1).factorial) + N ^ 2 *
    (4 * g + 8) * gaussianWidthBound g +
  N ^ (8 * (g + 1)) * ((g + 1).factorial * (3 ^ ((g + 4) * (2 * gaussianWidthBound g)) * 4 ^ g) ^ (g +
    1)) ^ 4

end Abc.ThetaBound

end

namespace Abc.ModularCone

def familyBound (A k m e : ℕ) : ℕ := (48 ^ (A + 1) * (A + 1)) ^ ((k + m + 1) * e + 5)

end Abc.ModularCone

section
open Abc.Computability Abc.ThetaFunction
namespace Abc.ThetaBound

open Module

def equationDegree (g N : ℕ) : ℕ := (g + 1) * ((g + 1) * N ^ 2) ^ g

def equationBound (g N : ℕ) : ℕ :=
  N ^ g * N ^ g * ((g + 2) ^ equationDegree g N *
    ((g + 2) ^ equationDegree g N + equationDegree g N)) +
    equationDegree g N

end Abc.ThetaBound

end

section
open Abc.Computability Abc.ThetaFunction
namespace Abc.ThetaBound

open FibrePower Module Function Set

def parameters (k g N : ℕ) : ℕ := N ^ (2 * g) * (g + 2) ^ k

def copies (k g N : ℕ) : ℕ := (parameters k g N + 1) * k + 2

def descentSize (k g N : ℕ) : ℕ :=
  parameters k g N + copies k g N * N ^ (2 * g) + copies k g N + k + 1

def degree (e : ℕ → ℕ) (k g N : ℕ) : ℕ :=
  bound e (descentSize k g N) + copies k g N * N ^ (2 * g) * k + k

end Abc.ThetaBound

end

section
open Abc.Computability
namespace Abc.ThetaHeight

open Module Real Finset

def towerConst (n : ℕ) : ℕ := ((n ^ n + 1) * (2 * (n ^ n) ^ 2) + n) * (n ^ n + 1)

end Abc.ThetaHeight

end

section
open Abc.Computability
namespace Abc.ThetaBound

open ModularCone

def thetaHeightLevel (e : ℕ → ℕ) (g : ℕ) : ℕ :=
  siegelLevel g * (degree e (equationBound g (siegelLevel g)) g (siegelLevel g)).factorial

def gaussMapSystemSize (e : ℕ → ℕ) (g : ℕ) : ℕ :=
  FibrePower.bound e (descentSize (equationBound g (siegelLevel g)) g (siegelLevel g))

def constantAt (e : ℕ → ℕ) (C : ℕ → ℕ → ℕ) (g M d : ℕ) : ℕ :=
  gaussMapSystemSize e g * (heightLoss (systemBound g M (4 * (g + 1).factorial)) + 1) * d +
    ∑ n ∈ Finset.range (gaussMapSystemSize e g), C n d

def thetaHeightConstant (e : ℕ → ℕ) (C : ℕ → ℕ → ℕ) (g d : ℕ) : ℕ := constantAt e C g (thetaHeightLevel e g) d

end Abc.ThetaBound

end

section
open Abc.ThetaFunction
namespace Abc.ThetaHeight

open Matrix Module

def nullDegree (n : ℕ) : ℕ :=
  ((2 * n ^ 2) ^ (2 * (8 * n))).factorial * (((8 * n) ^ (2 * n)).factorial * (n * (2 * n ^ 2))) + n

end Abc.ThetaHeight

end

section
open Abc.ThetaFunction
namespace Abc.ThetaBound

open ModularCone

def nullSystemBound (g M : ℕ) : ℕ :=
  (M ^ (2 * g) * (4 * M ^ 2)) ^ M ^ (2 * g) + 2 * 12 ^ (4 * (g + 1).factorial * g) +
  M ^ 2 * (2 * g + 2) * (4 * (g + 1).factorial) + (g + 2) ^ 2

end Abc.ThetaBound

end
