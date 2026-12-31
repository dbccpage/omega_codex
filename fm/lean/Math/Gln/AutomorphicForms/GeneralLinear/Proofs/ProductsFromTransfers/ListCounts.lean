import Gln.AutomorphicForms.GeneralLinear.ProductsFromTransfers.SolubleExtensions

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.TransferListCounts
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.WeakTransferTowers GeneralLinearForms.WhittakerRays GeneralLinearForms.SolubleTowerLemmas GeneralLinearForms.ProductsFromTransfers

theorem c1 (c t : ℂ) : ([c] : List ℂ).count t = if t = c then 1 else 0 := by
  by_cases h : t = c
  · simp [h]
  · have : c ≠ t := fun e => h e.symm
    simp [h, this]

theorem cnt (f : ℕ) (c Q z : ℂ) (hc : c ≠ 0) (hQ : Q ≠ 0) : ∀ α : List ℂ, 0 ∉ α →
    (α.map fun b => (((([c] : List ℂ).count ((z / b) ^ f) : ℕ) : ℤ) - (([c] : List ℂ).count ((z / b) ^ f / Q) : ℕ))).sum
      = (((α.map (· ^ f)).count (z ^ f / c) : ℕ) : ℤ) - ((α.map (· ^ f)).count (z ^ f / c / Q) : ℕ) := by
  intro α
  induction α with
  | nil => simp
  | cons b α ih =>
    intro h0
    have hb : b ≠ 0 := fun e => h0 (by simp [e])
    have hα : 0 ∉ α := fun e => h0 (by simp [e])
    have hbf : b ^ f ≠ 0 := pow_ne_zero _ hb
    have e1 : (z / b) ^ f = c ↔ b ^ f = z ^ f / c := by
      rw [div_pow, div_eq_iff hbf, eq_div_iff hc, mul_comm, eq_comm]
    have e2 : (z / b) ^ f / Q = c ↔ b ^ f = z ^ f / c / Q := by
      rw [div_pow, div_eq_iff hQ, div_eq_iff hbf, eq_div_iff hQ, eq_div_iff hc]
      constructor <;> intro h
      · rw [h]; ring
      · rw [← h]; ring
    rw [List.map_cons, List.sum_cons, ih hα, List.map_cons, c1, c1, List.count_cons, List.count_cons]
    simp only [e1, e2, beq_iff_eq]
    push_cast
    ring

theorem sum_map {ι : Type} (s : Finset ι) (g : ι → ℂ → ℤ) (α : List ℂ) :
    ∑ m ∈ s, (α.map (g m)).sum = (α.map fun b => ∑ m ∈ s, g m b).sum := by
  induction α with
  | nil => simp
  | cons b α ih => simp [Finset.sum_add_distrib, ih]

theorem eigen_of_Exq {k : Type} [Field k] [NumberField k] (v : Pl k) (f : Form k) (α : List ℂ) (h : HasIwahoriExponents v f α) : Eigen f := by
  obtain ⟨_, _, g, hg, _⟩ := h
  exact hg.mono fun w ⟨a, h1, _⟩ => ⟨a, h1⟩

theorem multisetTensor_singleton (a : Multiset ℂ) (t : ℂ) : ten a {t} = a.map (· * t) := by
  unfold ten
  simp only [Multiset.map_singleton]
  exact Multiset.bind_singleton _ _

end GeneralLinearForms.Proofs₂.TransferListCounts
