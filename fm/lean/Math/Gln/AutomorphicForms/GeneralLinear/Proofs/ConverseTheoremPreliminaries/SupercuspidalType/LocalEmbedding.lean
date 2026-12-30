import Gln.AutomorphicForms.GeneralLinear.Proofs.ConverseTheoremPreliminaries.SupercuspidalType.LocalWhittakerFunction

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology Pointwise

noncomputable section
namespace GeneralLinearForms.Proofs₂.LocalWhittakerTest
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries

variable {k : Type} [Field k] [NumberField k] {m : ℕ}

theorem sup_dec (B : St_base) {T : Finset (Pl k)} {y : G k m} (hy : IsTrivialOffPlaces T y) : ∑ v ∈ T, ev v (sup 0 (gv v y)) = sup 0 y := by
  have b := B.bas k
  refine b.ext _ _ ?_ fun w => ?_
  · rw [map_sum, Finset.sum_eq_zero (fun v _ => (b.ev v _).1), ← sup_map (B.mat _ m) pinf y]
    have : GeneralLinearGroup.map pinf y = 1 := hy.1
    rw [this, sup_one (B.mat _ m)]
  · rw [map_sum, ← sup_map (B.mat _ m) (pv w) y]
    by_cases hw : w ∈ T
    · rw [Finset.sum_eq_single w (fun v _ hv => (b.ev v _).2.2 w hv.symm) (fun h => absurd hw h), (b.ev w _).2.1]; rfl
    · rw [Finset.sum_eq_zero (fun v hv => (b.ev v _).2.2 w (fun e => hw (e ▸ hv)))]
      have : GeneralLinearGroup.map (pv w) y = 1 := hy.2 w (by simpa using hw)
      rw [this, sup_one (B.mat _ m)]

theorem jFin_cont (B : St_base) (v : Pl k) : Continuous (finitePlaceEmbedding (n := m) v) := by
  have hc : Continuous fun x : GL (Fin m) (v.adicCompletion k) => ((finitePlaceEmbedding v x).val : Matrix _ _ (Ad k)) := by
    refine continuous_matrix fun a b => ?_
    have : ∀ x : GL (Fin m) (v.adicCompletion k),
        (finitePlaceEmbedding v x).val a b = (1 : Matrix _ _ (Ad k)) a b + ev v (x.val a b - (1 : Matrix _ _ _) a b) := fun x => rfl
    simp only [this]
    refine continuous_const.add ((((B.bas k).cont.2.2 v).2).comp ?_)
    exact (Units.continuous_val.matrix_elem a b).sub continuous_const
  refine Units.continuous_iff.2 ⟨hc, ?_⟩
  have : (fun x : GL (Fin m) (v.adicCompletion k) => ((finitePlaceEmbedding v x)⁻¹ : G k m).val) = fun x => (finitePlaceEmbedding v x⁻¹ : G k m).val := by
    ext1 x; rw [map_inv]
  rw [this]
  exact hc.comp continuous_inv

variable (B : St_base) (T : Finset (Pl k)) {δ ϖ : ∀ v : Pl k, (v.adicCompletion k)ˣ}
  {J : ∀ v : Pl k, Subgroup (GL (Fin m) (v.adicCompletion k))} {χ : ∀ v : Pl k, GL (Fin m) (v.adicCompletion k) → ℂ}
  {γ : ∀ v : Pl k, GL (Fin m) (v.adicCompletion k)} (hT : ∀ v, SimpleSupercuspidalTypeProps v (δ v) (ϖ v) (J v) (χ v) (γ v))
include hT

end GeneralLinearForms.Proofs₂.LocalWhittakerTest
