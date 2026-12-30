import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CapelliSpectralMeasure.HolomorphicDerivative
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField Filter Topology Complex MeasureTheory Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.CapelliSmoothing
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AutomorphicHeckeAnalysis.CapelliSmoothingStatements
variable {k : Type} [Field k] [NumberField k] [IsTotallyComplex k] {r : ℕ}

def step (p : InfinitePlace k) (cj : Bool) (u : ℂ) (σ : Equiv.Perm (Fin r)) (b : Fin r)
    (s : List (ℂ × List (LieAlgebraBasisIndex k r))) : List (ℂ × List (LieAlgebraBasisIndex k r)) :=
  scale₃ (1 / 2) (pre (p, σ b, b, false) s) ++ scale₃ ((if cj then I else -I) / 2) (pre (p, σ b, b, true) s) ++
    (if σ b = b then scale₃ (u + ((r : ℂ) - 1) / 2 - (b.val : ℂ)) s else [])

def ColumnExpansionTerms (p : InfinitePlace k) (cj : Bool) (u : ℂ) (σ : Equiv.Perm (Fin r)) (L : List (Fin r)) : List (ℂ × List (LieAlgebraBasisIndex k r)) :=
  L.foldr (fun b s => step p cj u σ b s) [(1, [])]

lemma length_le_of_mem_columnWords (p : InfinitePlace k) (cj : Bool) (u : ℂ) (σ : Equiv.Perm (Fin r)) :
    ∀ L : List (Fin r), ∀ q ∈ ColumnExpansionTerms p cj u σ L, q.2.length ≤ L.length := by
  intro L
  induction L with
  | nil => intro q hq; simp [ColumnExpansionTerms] at hq; simp [hq]
  | cons b L ih =>
    intro q hq
    have e : ColumnExpansionTerms p cj u σ (b :: L) = step p cj u σ b (ColumnExpansionTerms p cj u σ L) := rfl
    rw [e] at hq
    simp only [step, scale₃, pre, List.mem_append, List.map_map, List.mem_map, Function.comp] at hq
    rcases hq with (⟨q', hq', rfl⟩ | ⟨q', hq', rfl⟩) | h
    · simp only [List.length_cons]; exact Nat.succ_le_succ (ih q' hq')
    · simp only [List.length_cons]; exact Nat.succ_le_succ (ih q' hq')
    · split_ifs at h
      · simp only [scale₃, List.mem_map] at h
        obtain ⟨q', hq', rfl⟩ := h
        exact (ih q' hq').trans (Nat.le_succ _)
      · simp at h

lemma foldr_eq_evalWords_columnWords (p : InfinitePlace k) (cj : Bool) (u : ℂ) (σ : Equiv.Perm (Fin r)) (j : ℕ) (w : RamanujanSelberg.G k r → ℂ)
    (hw : HasContinuousRightDerivatives j w) : ∀ L : List (Fin r), L.length ≤ j →
    L.foldr (fun b f x => RamanujanSelberg.elementaryLieDerivative (jJ p cj) (σ b) b f x +
      if σ b = b then (u + ((r : ℂ) - 1) / 2 - b.val) * f x else 0) w = ev (ColumnExpansionTerms p cj u σ L) w := by
  intro L
  induction L with
  | nil => intro _; funext g; simp [ColumnExpansionTerms, ev, der]
  | cons b L ih =>
    intro hL
    have hL' : L.length < j := by simp at hL; omega
    rw [List.foldr_cons, ih hL'.le]
    funext x
    have hd : ∀ (a : LieAlgebraBasisIndex k r), a.1 = p → ∀ q ∈ ColumnExpansionTerms p cj u σ L, DifferentiableAt ℝ
        (fun t : ℝ => der q.2 w (x * complexPlaceInclusion₂ a.1 (Matrix.isUnit_exp ((t : ℂ) • a.X)).unit)) 0 :=
      fun a _ q hq => (hw q.2 ((length_le_of_mem_columnWords p cj u σ L q hq).trans hL'.le)).2
        (lt_of_le_of_lt (length_le_of_mem_columnWords p cj u σ L q hq) hL') a x
    have e : ColumnExpansionTerms p cj u σ (b :: L) = step p cj u σ b (ColumnExpansionTerms p cj u σ L) := rfl
    rw [holomorphicDerivative_eq_real_add_imag, der_one, der_one, (ev_lie _ _ w x (hd _ rfl)).2, (ev_lie _ _ w x (hd _ rfl)).2, e]
    have e0 : ev ([] : List (ℂ × List (LieAlgebraBasisIndex k r))) w x = 0 := rfl
    by_cases hb : σ b = b
    · simp only [step, ev_append, evalWords_scale, hb, if_true]
    · simp only [step, ev_append, evalWords_scale, hb, if_false, e0]

end ArtinGaloisProofs.CapelliSmoothing
