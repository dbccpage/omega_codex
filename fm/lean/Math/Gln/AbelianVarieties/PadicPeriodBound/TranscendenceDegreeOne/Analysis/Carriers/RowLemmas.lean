import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Analysis.Carriers.SmallShiftsFixCells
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
variable (c) in
abbrev ra (p : σ → LetterRow g δ × ℕ) (j : ℕ) (α : σ) : c.LevelRowIndex j := at' (c.J j) (p α)
abbrev kw (v : Win c.F) (N : ℕ → ℕ) (ν : σ → ℕ → ℕ) (p : σ → LetterRow g δ × ℕ) (B : σ → Prop) := km v N ν (ra c p) B 1
variable (c) in
theorem big (F : σ → ℕ) : ∀ᶠ j in c.UU, ∀ α, F α < c.J j := eventually_all.2 fun _ => c.J_top.eventually_gt_atTop _
theorem inj (i : Injective p) : Inj (ra c p) := (big c fun α => (p α).2).mono fun _ q _ _ e => i ((at_inj (q _) (q _)).1 e)
theorem one_row {L : Type} [DecidableEq L] (r : L) : (1 : Matrix L L ℤ) r = Pi.single r 1 := funext fun y => by simp [one_apply, Pi.single_apply, eq_comm]

end TranscendenceDegreeOne.E.Ca
