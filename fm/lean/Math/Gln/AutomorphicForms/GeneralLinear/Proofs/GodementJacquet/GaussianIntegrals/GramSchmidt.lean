import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.GaussianIntegrals.GramDeterminant

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.GodementJacquet.GramSchmidtColumns
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory

variable {n : ℕ}

def col (p : ℕ) (i : Fin n) : Fin n := if i.val < p then i else if h : i.val + 1 < n then ⟨i.val + 1, h⟩ else i

def Good (p : ℕ) (i : Fin n) (Vi : Fin n → Pol n) (ei : Fin n → ℕ) : Prop :=
  ∀ κ : GL (Fin n) ℝ, transposeInverse₃ κ = κ → ∀ b : Tri n → ℝ, (∀ i : Fin n, p ≤ i.val → b (dgT i) = 0) → ∀ a : Fin n, i.val + 1 < n →
    evM (Vi a) (κ.val * tri b) =
      (∏ j, ((skewDiagonalEntry p (tri b) j : ℝ) : ℂ) ^ (2 * ei j)) * (skewDiagonalEntry p (tri b) i : ℝ) * (κ.val a i : ℝ)

theorem orth {κ : GL (Fin n) ℝ} (h : transposeInverse₃ κ = κ) : (κ.val.map ofRealHom)ᵀ * κ.val.map ofRealHom = 1 := by
  have h1 : κ.invᵀ = κ.val := congrArg Units.val h
  have h2 : κ.valᵀ = κ.inv := by rw [← h1, transpose_transpose]
  rw [← Matrix.transpose_map, h2, ← Matrix.map_mul, κ.inv_val]
  simp

theorem tri_low (b : Tri n → ℝ) (a c : Fin n) (h : c < a) : tri b a c = 0 := by
  simp [tri, not_le.2 h]

theorem tri_diag (b : Tri n → ℝ) (i : Fin n) : tri b i i = b (dgT i) := by
  simp [tri, dgT]

theorem evX (x y : Matrix (Fin n) (Fin n) ℝ) (a c : Fin n) :
    MvPolynomial.eval (fun p : Fin n × Fin n => (((x * y) p.1 p.2 : ℝ) : ℂ)) (MvPolynomial.X (a, c)) =
      (x.map ofRealHom * y.map ofRealHom) a c := by
  rw [MvPolynomial.eval_X, ← Matrix.map_mul]; rfl

theorem step (p : ℕ) (i : Fin n) (V : Fin n → Fin n → Pol n) (e : Fin n → Fin n → ℕ)
    (hV : ∀ j, j < i → Good p j (V j) (e j)) : ∃ Vi ei, Good p i Vi ei := by
  let S : Finset (Fin n) := Finset.univ.filter (· < i)
  have hS : ∀ j, j ∈ S ↔ j < i := fun j => by simp [S]
  refine ⟨fun a => (∏ j ∈ S, ∑ a', V j a' * V j a') * MvPolynomial.X (a, col p i) -
      ∑ j ∈ S, (∏ j' ∈ S.erase j, ∑ a', V j' a' * V j' a') * (∑ a', MvPolynomial.X (a', col p i) * V j a') * V j a,
    fun l => ∑ j ∈ S, (2 * e j l + if l = j then 1 else 0), ?_⟩
  intro κ hκ b hb a hi
  set β : Fin n → ℂ := fun l => ((skewDiagonalEntry p (tri b) l : ℝ) : ℂ) with hβ
  have hbet : ((tri b).map ofRealHom) i (col p i) = β i := by
    simp only [hβ, skewDiagonalEntry, col, Matrix.map_apply]
    split_ifs <;> rfl
  have hz : ∀ l, l ∉ S → l ≠ i → ((tri b).map ofRealHom) l (col p i) = 0 := by
    intro l hl hli
    have hlt : i < l := lt_of_le_of_ne (not_lt.1 fun h => hl ((hS l).2 h)) (Ne.symm hli)
    have : tri b l (col p i) = 0 := by
      unfold col
      split_ifs with h1
      · exact tri_low b _ _ hlt
      · rcases lt_or_eq_of_le (show i.val + 1 ≤ l.val from hlt) with h2 | h2
        · exact tri_low b _ _ h2
        · have : (⟨i.val + 1, hi⟩ : Fin n) = l := Fin.ext h2
          rw [this, tri_diag]; exact hb l (by omega)
    rw [Matrix.map_apply, this]; simp
  unfold evM
  simp only [map_sub, map_mul, map_prod, map_sum, evX]
  refine (core (κ.val.map ofRealHom) ((tri b).map ofRealHom) (orth hκ) S i (fun h => lt_irrefl _ ((hS i).1 h)) (col p i) hz
    (fun j => (∏ l, β l ^ (2 * e j l)) * β j)
    (fun j a => MvPolynomial.eval (fun p : Fin n × Fin n => (((κ.val * tri b) p.1 p.2 : ℝ) : ℂ)) (V j a))
    (fun j hj a => hV j ((hS j).1 hj) κ hκ b hb a (by have := (hS j).1 hj; have := Fin.lt_def.1 this; omega)) a).trans ?_
  rw [expo, hbet]; rfl

theorem all (p : ℕ) (i : Fin n) : ∃ Vi ei, Good p i Vi ei := by
  induction i using WellFoundedLT.induction with
  | _ i ih =>
    have : ∀ j, ∃ (Vj : Fin n → Pol n) (ej : Fin n → ℕ), j < i → Good p j Vj ej := fun j => by
      by_cases h : j < i
      · obtain ⟨V, e, g⟩ := ih j h; exact ⟨V, e, fun _ => g⟩
      · exact ⟨0, 0, fun h' => absurd h' h⟩
    choose V e hV using this
    exact step p i V e hV

theorem main : PolynomialGramSchmidt := by
  intro n p _
  choose V e hV using all (n := n) p
  refine ⟨V, e, (of fun i j : {i : Fin n // i.val < p} =>
    ∑ a, (MvPolynomial.X (a, i.1) * MvPolynomial.X (a, j.1) : Pol n)).det, fun κ hκ b => ⟨?_, fun hb i a hi => hV i κ hκ b hb a hi⟩⟩
  unfold evM
  rw [RingHom.map_det]
  have := gram (κ.val.map ofRealHom) ((tri b).map ofRealHom) (orth hκ)
    (fun a c h => by rw [Matrix.map_apply, tri_low b a c h]; simp) p
  simp only [Matrix.map_apply, tri_diag] at this
  refine Eq.trans ?_ this
  congr 1
  ext i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, of_apply, map_sum, map_mul, evX]

end GeneralLinearForms.GodementJacquet.GramSchmidtColumns
