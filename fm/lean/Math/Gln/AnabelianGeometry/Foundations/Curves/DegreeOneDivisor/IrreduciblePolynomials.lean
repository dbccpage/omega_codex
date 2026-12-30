import Mathlib

noncomputable section

open Polynomial

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

theorem natDegree_dvd_of_root_pow_card_pow_eq₂ {ka : Type} [Field ka] [Finite ka] {f : ka[X]} (hf : Irreducible f)
    {j : ℕ} (hj : (AdjoinRoot.root f) ^ (Nat.card ka ^ j) = AdjoinRoot.root f) :
    f.natDegree ∣ j := by
  haveI : Fact (Irreducible f) := ⟨hf⟩
  haveI : Fintype ka := Fintype.ofFinite ka
  have hf0 : f ≠ 0 := hf.ne_zero
  haveI : Module.Finite ka (AdjoinRoot f) := (AdjoinRoot.powerBasis hf0).finite
  haveI : Finite (AdjoinRoot f) := Module.finite_of_finite ka
  have hfr : Module.finrank ka (AdjoinRoot f) = f.natDegree := by
    rw [(AdjoinRoot.powerBasis hf0).finrank, AdjoinRoot.powerBasis_dim]
  rw [← hfr, ← FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic ka (AdjoinRoot f)]
  apply orderOf_dvd_of_pow_eq_one
  apply AlgEquiv.coe_toAlgHom_injective
  apply AdjoinRoot.algHom_ext
  change ((FiniteField.frobeniusAlgEquivOfAlgebraic ka (AdjoinRoot f)) ^ j) (AdjoinRoot.root f) =
    AdjoinRoot.root f
  rw [AlgEquiv.coe_pow, FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate, ← Nat.card_eq_fintype_card]
  exact hj

theorem natDegree_dvd_of_root_pow_card_pow_eq {ka : Type} [Field ka] [Finite ka] {f : ka[X]} (hf : Irreducible f)
    {E : Type} [Field E] [Algebra ka E] {r : E} (hr : aeval r f = 0) {j : ℕ}
    (hj : r ^ (Nat.card ka ^ j) = r) : f.natDegree ∣ j := by
  haveI : Fact (Irreducible f) := ⟨hf⟩
  apply natDegree_dvd_of_root_pow_card_pow_eq₂ hf
  let ι : AdjoinRoot f →ₐ[ka] E := AdjoinRoot.liftAlgHom f (Algebra.ofId ka E) r hr
  have hι : ι (AdjoinRoot.root f) = r := AdjoinRoot.liftAlgHom_root _ _ _ _
  apply ι.toRingHom.injective
  change ι _ = ι _
  rw [map_pow, hι]
  exact hj

theorem exists_monic_irreducible_natDegree_eq (ka : Type) [Field ka] [Finite ka] (d : ℕ) (hd : 1 ≤ d) :
    ∃ f : ka[X], f.Monic ∧ Irreducible f ∧ f.natDegree = d := by
  haveI : NeZero d := ⟨by omega⟩
  obtain ⟨p, hp⟩ := CharP.exists ka
  haveI := hp
  haveI : Fintype ka := Fintype.ofFinite ka
  obtain ⟨-, hpp, -⟩ := FiniteField.card ka p
  haveI : Fact p.Prime := ⟨hpp⟩
  obtain ⟨α, hα⟩ := Field.exists_primitive_element ka (FiniteField.Extension ka p d)
  have hint : IsIntegral ka α := Algebra.IsIntegral.isIntegral α
  refine ⟨minpoly ka α, minpoly.monic hint, minpoly.irreducible hint, ?_⟩
  rw [← IntermediateField.adjoin.finrank hint, hα, IntermediateField.finrank_top',
    FiniteField.finrank_extension]

end FunctionFieldLFunctionRoots
end G
end PadicSections
