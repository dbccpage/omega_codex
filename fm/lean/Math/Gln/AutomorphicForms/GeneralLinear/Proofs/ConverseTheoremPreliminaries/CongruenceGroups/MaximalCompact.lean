import Gln.AutomorphicForms.GeneralLinear.ConverseTheoremPreliminaries.UnfoldingMellinInversion

open NumberField IsDedekindDomain Matrix
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.IntegralGroupCriterion
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis RamanujanSelberg

variable {k : Type} [Field k] [NumberField k] {n : ℕ}
theorem mem_maximalCompact_iff_valued_le_one {v : Pl k} {g : GL (Fin n) (v.adicCompletion k)} :
    g ∈ KO v n ↔ ∀ a b, Valued.v (g.val a b) ≤ 1 ∧ Valued.v (g.inv a b) ≤ 1 :=
  ⟨by rintro ⟨h, rfl⟩ a b; exact ⟨(h.val a b).2, (h.inv a b).2⟩, fun h =>
    have i := Matrix.map_injective (m := Fin n) (n := Fin n) (v.adicCompletionIntegers k).subtype_injective
    ⟨⟨of fun a b => ⟨_, (h a b).1⟩, of fun a b => ⟨_, (h a b).2⟩, i (Matrix.map_mul.trans (g.val_inv.trans (by simp))),
      i (Matrix.map_mul.trans (g.inv_val.trans (by simp)))⟩, rfl⟩⟩
