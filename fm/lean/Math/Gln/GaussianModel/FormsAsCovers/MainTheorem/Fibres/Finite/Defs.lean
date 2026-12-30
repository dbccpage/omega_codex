import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.CuspFormClass.Line.CuspFormClass
import Gln.GaussianModel.FormsAsCovers.Period.Shtukas
import Gln.GaussianModel.FormsAsCovers.SheafTests.DivisorAlgebra.ReesAlgebra

noncomputable section
namespace FormsAsCovers.Summit.Fibres
open FormsAsCovers.Tests FormsAsCovers.Tests.Global NumberField Filter
open Grand (HasField Fld frank)
open Grand.Limit (Divisors IsConvex)
open FormsAsCovers.Graph (Pair graph step)
open FormsAsCovers.Near.Copy (whole)
open FormsAsCovers.Infinity.True (FiniteCharts)
open GaussianFoundations.Ideles (Place)

variable {P Λ : Type} [Divisors P] [PseudoMetricSpace Λ] {Ω : Set P} {k : ℕ}

def IsTrue (d : ℕ) [NeZero d] (T : Sheaves P) : Prop :=
  ∃ (A : Type) (_ : Ring A) (Y : Space P) (F : Tests.Filtration Y d A) (H : Y.Convex) (R : Type) (_ : Ring R) (_ : Algebra ℚ R) (_ : RamanujanBound.BigLength R),
    T = (F.cox H).sheaves (F.regular H) R

variable (P) in
def theories (d : ℕ) [NeZero d] : Filter (Sheaves P) := (whole P).rich ⊓ 𝓟 {T | IsTrue d T}

instance {d : ℕ} [NeZero d] : CountableInterFilter (theories P d) := by unfold theories; infer_instance

theorem exists_up (u : Ω → ℝ) : ∃ v ∈ (whole P).Div, (0 ≤ u → 0 ≤ v) ∧ (u ∈ (space Ω).Div → v ∘ Subtype.val = u) := by
  by_cases d : u ∉ (space Ω).Div
  · exact ⟨0, zero_mem _, fun _ => le_rfl, (absurd · d)⟩
  obtain ⟨v, m, rfl⟩ := Period.total_lift u (of_not_not d)
  by_cases p : (0 : Ω → ℝ) ≤ v ∘ Subtype.val
  · exact ⟨v ⊔ 0, Space.sup_div m (zero_mem _), fun _ => le_sup_right, fun _ => sup_eq_left.2 p⟩
  · exact ⟨v, m, (absurd · p), fun _ => rfl⟩

def up (u : Ω → ℝ) : P → ℝ := (exists_up u).choose

def outer (π : Patch (space Ω) k Λ) : P → ℝ := ∑ x : Fin k × Fin k, up (π.piece x.1 x.2)

structure IsFar (π : Patch (space Ω) k Λ) (T : Sheaves P) (w : Weight Λ) (Z : P → ℝ) (χ t : T.Ob → ℝ) : Prop where
  additive : T.Additive (T.LiesOn Z) t
  cycle {i j M} : T.LiesOn Z M → T.LiesOn (up (π.piece i j)) M → t M = T.op ((π.form w i j).rename up) χ M
  main : ∃ m : ℕ, ∀ M, T.LiesOn (Z - (m : ℝ) • outer π) M → t M = 0

variable {n N : ℕ} [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))] [NeZero n] [NeZero N]

def term {c τ} (K : Charts Ω (n := n) c τ N) (T : Sheaves P) (f : Lattices n N → ℝ) (Z : P → ℝ) (χ : T.Ob → ℝ) (l : ℕ) : T.Ob → ℝ :=
  Classical.epsilon (IsFar (K.patch (K.net.chart l)) T (K.atlas.weight (K.net.chart l) (K.net.part l * f)) Z χ)

variable (pr : P → Pair n)

abbrev sharp : Set P := {p | (pr p).chain.z = 0}

open Classical in
def test (T : Sheaves P) (f : Lattices n N → ℝ) (Z : P → ℝ) (χ : T.Ob → ℝ) (M : T.Ob) : ℝ :=
  if h : Nonempty (FiniteCharts N pr) then ∑' l, term h.some T f Z χ l M else 0

def leg (𝔭 : Place (Fld n)) (p : P) : ℝ := (pr p).det.zFin 𝔭 * step 𝔭

def leg' (𝔭 : Place (Fld n)) (p : P) : ℝ := (pr p).det.fieldMirror.zFin 𝔭 * step 𝔭

def special (𝔭 : Place (Fld n)) : P → ℝ := leg pr 𝔭 ⊓ leg' pr 𝔭

structure IsShort (f : Lattices n N → ℝ) (σ : ℝ) : Prop where
  weight : Cusp.IsWeight f
  near {z} : f z ≠ 0 → |spot z - σ| ≤ 1 / 4

end FormsAsCovers.Summit.Fibres
