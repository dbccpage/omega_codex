import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.GraphsAndZeros.PointsOverPoint.Conjugacy
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.GraphsAndZeros.PointsOverPoint.Fibres

noncomputable section
namespace ProPGrothendieck.CurvesOverTowers
open Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.PadicSimpsonCocycles Topology
open scoped Pointwise
theorem lm_of : SimpleZerosLiftsValues := by
  intro p _ X hp A
  refine ⟨fun e d => zero_order_one_iff_isSimpleZeroOffCusps hp, fun A₁ le => ⟨fun e k d μ j e₁ h h1 q => ?_, fun d d₁ h h₁ y =>
    ⟨fun b μ hb => formVanishesToOrder_iff_of_liesOverPoint hp h le h₁ y hb, fun d₂ nm h₂ y₂ => exists_conj_formVanishesToOrder_of_liesOverPoint hp h h₁ y nm h₂ y₂⟩⟩⟩
  have ix := relIndex_ne_zero_of_Op hp le.1
  have : (A₁.J.subgroupOf A.J).FiniteIndex := ⟨ix⟩
  have := Fintype.ofFinite (A.J ⧸ A₁.J.subgroupOf A.J)
  have R := isCosetRepresentativeSystem_out A.J A₁.J
  choose D hD using fun i => lm_loc hp (h i).1.1 le R
  choose φ hφ using fun i c => exists_isFormSeriesOnSheet (hD i c).1 h1
  have key : ∀ i c ν, FormVanishesToOrder A e (d i) ν ↔ FormVanishesToOrder A₁ e₁ (D i c) ν := fun i c ν =>
    (formVanishesToOrder_iff_of_liesOverPoint hp (h i).1.1 le (hD i c).1 (hD i c).2.1 (h i).1.2.1.2.2.1).trans (by rw [q]; exact lm_sc hp (hD i c).1 h1 j)
  let E : Fin (k * A₁.J.relIndex A.J) ≃ Fin k × (A.J ⧸ A₁.J.subgroupOf A.J) := finProdFinEquiv.symm.trans ((Equiv.refl _).prodCongr (Finite.equivFin _).symm)
  refine ⟨_, fun i => { D (E i).1 (E i).2 with φ := φ (E i).1 (E i).2 }, fun i => (E i).1, fun i =>
    ⟨⟨(hD _ _).1, hφ _ _, (h _).1.2.2.1, (key _ _ _).1 (h _).1.2.2.2.1, fun o => (h _).1.2.2.2.2 ((key _ (E i).2 _).2 o)⟩, fun i' g m W w w' => E.injective ?_⟩,
    fun i => (hD _ _).2.1, ?_⟩
  · have w1 : W ∈ (D (E i).1 (E i).2).P := w
    have w2 : g • W ∈ (D (E i').1 (E i').2).P := w'
    have o := (h (E i).1).2 _ g (le.1.1 m) W ((hD _ _).2.2.1 w1) ((hD _ _).2.2.1 w2)
    exact Prod.ext o ((hD _ _).2.2.2 _ g m W w1 (o ▸ w2))
  · refine (Equiv.sum_comp E fun x => μ x.1).trans ?_
    rw [Fintype.sum_prod_type, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul]
    rw [mul_comm, ← Nat.card_eq_fintype_card]
    rfl
end ProPGrothendieck.CurvesOverTowers
