import Gln.AutomorphicForms.GeneralLinear.ProductsFromTransfers.IsobaricSums

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Set
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.TransferMultisetCounts
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.FieldsBelow GeneralLinearForms.IsobaricUniqueness GeneralLinearForms.WhittakerExponentBound GeneralLinearForms.ProductsFromTransfers

def co {X : Type} (M : Multiset X) : X →₀ ℂ := (Multiset.toFinsupp M).mapRange (Nat.cast : ℕ → ℂ) Nat.cast_zero

theorem co_sum {X V : Type} [AddCommGroup V] [Module ℂ V] (φ : X → V) (M : Multiset X) :
    Finsupp.linearCombination ℂ φ (co M) = (M.map φ).sum := by
  induction M using Multiset.induction_on with
  | empty => simp [co]
  | cons a M ih =>
    have h : co (a ::ₘ M) = Finsupp.single a 1 + co M := by
      ext x
      simp [co, Multiset.count_cons, Finsupp.single_apply, add_comm, eq_comm]
    rw [h, map_add, ih]; simp

theorem pure {X V : Type} [AddCommGroup V] [Module ℂ V] (φ : X → V) (h : LinearIndependent ℂ φ) (M M' : Multiset X)
    (e : (M.map φ).sum = (M'.map φ).sum) : M = M' := by
  have h1 : co M = co M' := h (by rw [co_sum, co_sum, e])
  ext x
  have := DFunLike.congr_fun h1 x
  simpa [co] using this

theorem ev_cons {k : Type} [Field k] [NumberField k] (a : ℝ × Sys k) (m : Multiset (ℝ × Sys k)) (v : Pl k) :
    ev (a ::ₘ m) v = ev {a} v + ev m v := by
  simp [ev]

theorem sum_map_apply_eq_powerSum_eval {k : Type} [Field k] [NumberField k] (S : Finset (Pl k)) (A : Pl k → Prop) (M : Multiset (ShiftedCuspidalTerm S)) (u : {u : Pl k // A u}) :
    (M.map fun (x : ShiftedCuspidalTerm S) (u : {u : Pl k // A u}) => fn x.1 (u.1, 1)).sum u = ps 1 (ev (M.map Subtype.val)) (u.1, 1) := by
  induction M using Multiset.induction_on with
  | empty => simp [ps, ev]
  | cons a M ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, Pi.add_apply, ih, Multiset.map_cons]
    simp only [ps, fn]
    rw [ev_cons a.1, Multiset.map_add, Multiset.sum_add]

theorem main : SumsEqualOfIndependentTraces := by
  intro k _ _ S A m m' hL hm hm' he
  have l : ∀ m : Multiset (ℝ × Sys k), IsSum satakeSystemTheory S m → ∃ M : Multiset (ShiftedCuspidalTerm S), M.map Subtype.val = m := by
    intro m hm
    have hp : ∀ x ∈ m, IsSum satakeSystemTheory S {x} := by
      intro x hx
      unfold IsSum
      intro y hy
      rw [Multiset.mem_singleton] at hy; subst hy; exact hm _ hx
    refine ⟨m.pmap (fun x hx => (⟨x, hx⟩ : ShiftedCuspidalTerm S)) hp, ?_⟩
    rw [Multiset.map_pmap, Multiset.pmap_eq_map _ (fun a => a), Multiset.map_id']
  obtain ⟨M, rfl⟩ := l m hm
  obtain ⟨M', rfl⟩ := l m' hm'
  congr 1
  refine pure _ hL M M' (funext fun u => ?_)
  rw [sum_map_apply_eq_powerSum_eval, sum_map_apply_eq_powerSum_eval]
  simp only [ps]
  rw [he u.1 u.2]

end GeneralLinearForms.Proofs₂.TransferMultisetCounts
