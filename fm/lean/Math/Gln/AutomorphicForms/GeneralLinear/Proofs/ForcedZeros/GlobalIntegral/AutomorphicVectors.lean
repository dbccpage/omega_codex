import Gln.AutomorphicForms.GeneralLinear.ForcedZeros.RankinSelbergGivenVectors
import Gln.AutomorphicForms.GeneralLinear.Proofs.RankinSelbergIntegrals.TestFunctions.Support
import Gln.AutomorphicForms.GeneralLinear.Proofs.RankinSelbergIntegrals.TestFunctions.UnequalRankLemmas

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Matrix.Norms.Operator Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.ForcedZeros_Lib_g
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.SmoothVectors₃ GeneralLinearForms.RankinSelbergIntegrals GeneralLinearForms.WhittakerRays GeneralLinearForms.ForcedZeros GeneralLinearForms.Proofs₂.TestFunctionSupport

variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {m n : ℕ} {d : GivenVectorRankinSelbergData k m n} {c : RankinSelbergChoices k m n}

theorem ht (hd : d.Ok) (i : Fin m) : d.t' (Fin.castLE d.h i) = d.X.ιu (d.t i) := by
  rw [UnequalRankTestFamily.ideleEmbedding_apply_of_id d.X.toExt hd.id]; rfl

theorem base_placesOver (hd : d.Ok) : Base d.X.c d.D (placesOver₉ k ((d.PlacesWithChosenPlace : Finset (Pl k)) : Set (Pl k))) d.t' := by
  rw [UnequalRankTestFamily.placesOver_self_unequalRankLemmas, hd.c1]; exact hd.base

theorem places_subset_enlarged_places : (d.S : Set (Pl k)) ⊆ ((d.PlacesWithChosenPlace : Finset (Pl k)) : Set (Pl k)) := fun u hu => by
  simp only [GivenVectorRankinSelbergData.PlacesWithChosenPlace, Finset.coe_insert]; exact Set.mem_insert_of_mem _ hu

theorem mle (hc : c.Ok d) (u : Pl k) : ‖pv u c.M.val‖ ≤ ‖pv u d.M₁.val‖ :=
  norm_pv_le_of_integral_mul_inv u c.M d.M₁ (by rw [Units.val_mul]; exact hc.compatibleChoice.le)

theorem hV (hd : d.Ok) (hc : c.Ok d) : ∀ w ∈ d.V, IsInvariantRationalUnipotentFromRow n w ∧ Lev (placesOver₉ k (d.S : Set (Pl k))) (d.X.ιu c.M) w := by
  intro w hw
  obtain ⟨hin, hlev, -⟩ := hd.mem w hw
  rw [UnequalRankTestFamily.placesOver_self_unequalRankLemmas, UnequalRankTestFamily.ideleEmbedding_apply_of_id d.X.toExt hd.id]
  refine ⟨hin.1.1, fun y g' hy => hlev y g' ⟨hy.1, fun u hu => hy.2.1 u fun hS => hu ?_,
    fun u => ⟨(hy.2.2 u).1, fun a b => ((hy.2.2 u).2 a b).trans (mle hc u)⟩⟩⟩
  intro he
  exact hd.nv (he ▸ hS)

theorem hLev (hd : d.Ok) (hc : c.Ok d) (x) : Lev (placesOver₉ k (d.S : Set (Pl k))) (d.X.ιu (c.M ^ c.e)) (c.T (c.vv x)) :=
  (hc.kf.2 _ (hV hd hc _ (hc.ki.mem x).1).1 (hV hd hc _ (hc.ki.mem x).1).2).1

end GeneralLinearForms.Proofs₂.ForcedZeros_Lib_g
