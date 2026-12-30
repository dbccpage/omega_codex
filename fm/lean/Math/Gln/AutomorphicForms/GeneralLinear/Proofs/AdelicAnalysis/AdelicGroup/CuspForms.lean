import Gln.AutomorphicForms.GeneralLinear.Proofs.AdelicAnalysis.AdelicGroup.UnipotentFundamentalDomain

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.AdelicCuspForms
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis

variable {k : Type} [Field k] [NumberField k]

theorem fullRank_subgroup_condition {n : ℕ} (γ : GL (Fin n) k) : IsUnipotentFromRow n γ := fun a _ h _ => absurd a.isLt (not_lt.mpr h)

theorem meq [AdeleTopologyProperties k] (n i : ℕ) : RamanujanSelberg.instMeasurableSpaceForallBlkAd (F := k) n i = MeasurableSpace.pi :=
  (@BorelSpace.measurable_eq (Blk n i → Ad k) _ MeasurableSpace.pi Pi.borelSpace).symm

theorem main : St_sa → St_mu → St_avg → St_cusp := by
  intro _ _ hav k _ _ _ n φ
  refine ⟨fun h => ⟨fun γ g _ => h.inv γ g, fun i hi hin g => ?_⟩,
    fun hc h0 descentField1 hb hne => ⟨hc, fun γ g => h0.1 γ g (fullRank_subgroup_condition γ), descentField1, hb, fun i hi hin => ?_, hne⟩⟩
  · have hc := h.cusp i hi hin
    revert hc
    rw [meq]
    intro hc
    have := (hav k (Blk n i)).haar
    exact hc (muP k _) _ (hav k _).dom g
  · rw [meq]
    intro μ _ D hD g
    refine fd_int (hav k _) _ (fun ξ x => ?_) (h0.2 i hi hin g) μ D hD
    show φ (uni (ra ξ + x) * g) = φ (uni x * g)
    rw [uni_add, mul_assoc]
    rw [show uni (ra ξ) = rat (uni ξ) from uni_rat ξ]
    exact h0.1 _ _ (fullRank_subgroup_condition _)

end GeneralLinearForms.Proofs₂.AdelicCuspForms
