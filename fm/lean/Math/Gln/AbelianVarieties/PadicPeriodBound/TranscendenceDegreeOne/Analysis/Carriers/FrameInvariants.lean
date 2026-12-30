import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Analysis.Carriers.CellsAndAtoms
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Analysis.Carriers.RiseAndFall

open Filter Topology Matrix Fintype
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E.Ca
open AbcFoundations HCone HeightLimitLattices PeriodBoundConeSystems HadamardCones
open JetTheory (NameSampleSpace Ren coord variableMap₂ Loc Indep FunOf pair finsetBoxSum)
open JetModuleSystems MumfordTateTateForms.LG Classical Cx Function
attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
variable {K₀ : IntermediateField ℚ ℂ} {n g : ℕ} {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ} [NumberField K] {A : Arith} {l k δ : ℕ} {Ax : Type}
  [Fintype Ax] [DecidableEq Ax] {c : Cx A Φ K l k δ Ax}
open JetTheory.FiniteVariables
variable {v : Win c.F} {σ σ' σ₁ σ₂ τ : Type} [Fintype σ] [Fintype σ'] [Fintype σ₁] [Fintype σ₂] [Fintype τ] {Γ Δ : ℕ → Type} {Y : Vr Γ} {Y' : Vr Δ} {N N' m M R R' D s μ : ℕ → ℕ}
  {ν ν' : σ → ℕ → ℕ} {ρ : ∀ j, σ → c.LevelRowIndex j} {B : σ → Prop} {h h' : c.IntegralMapPair} {p : σ → LetterRow g δ × ℕ} {X X' : Set ℕ} {f f' : ℕ → ℕ} {b i a x x' : ℕ} {y y' : Lt}
abbrev TT (g : ℕ) := Fin (g + g) × Bool
def mu (U : Mx g ℤ) (m : ℕ → ℕ) (t : TT g) (j : ℕ) : Fin (g + g) → ℤ := Pi.single t.1 (cond t.2 (m j) 1 : ℕ) ᵥ* U
variable (c) in
abbrev nS (z z' : TT g → Lt) (U : Mx g ℤ) (m : ℕ → ℕ) (j : ℕ) : RowCopyMatrix g δ (c.J j) := ∑ t, SignedMove.nil [(1, z t, z' t)] Φ.E (mu U m t j)
variable (c) in
def Sml (R : ℕ → ℕ) : Prop := ∀ C, ∀ᶠ j in c.UU, 0 < R j ∧ C * R j < c.LP 1 j
theorem mu_bd (U : Mx g ℤ) : ∃ C : ℕ, ∀ m t j i, 0 < m j → |mu U m t j i| ≤ (C * m j : ℕ) := (vec_bd U).imp fun C q m t j i o => (q _ (m j) (fun b => by
  rw [Pi.single_apply]; rcases t with ⟨t, _ | _⟩ <;> split_ifs <;> simp <;> omega) i).trans_eq (by simp)
variable (c) in
def FrameInvariantSequenceCondition (R m : ℕ → ℕ) : Prop := Tendsto (fun j => Real.log (R j / m j) / c.lg j) c.UU (𝓝 0)
def IsFixedByMove (v : Win c.F) (m : SignedMove) (M : ℕ → ℕ) (w : c.S.X (P v)) : Prop := ∀ μ : ℕ → Fin (g + g) → ℤ, (∀ j i, |μ j i| ≤ M j * c.τ j) → CarriesTo v (shE m μ) w w
theorem pos_N (d : IsPowerInCellRange (c := c) N) : ∀ᶠ j in c.UU, 0 < N j := d.mono fun _ d => Nat.pos_of_dvd_of_pos d (NeZero.pos _)
def Con (v : Win c.F) (w : c.S.X (P v)) : Prop := (∀ σ : ∀ j, c.Gx.ι j, o₁ c.S (ι := c.Fx) (κ := c.Fx) (P v) (fun j => c.pm K (θ j (σ j))) (ind c.S w) = ind c.S w) ∧
  ∀ (o : c.CommutativeCoefficients₂ fun _ => K) (t : ∀ j, (Mx g (o.𝔞 j))ˣ × (o.𝔞 j)ˣ), c.S.op (o.on (M := P v) fun j => tq v j (tens (t j).1.1 (t j).2.1)) (c.S.cp 1 w) = c.S.cp 1 w

end TranscendenceDegreeOne.E.Ca
