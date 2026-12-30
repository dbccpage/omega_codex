import Gln.AutomorphicForms.GeneralLinear.WeakTransferTowers.UnramifiedCharacters
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanConverse.Approximation.PrimeCount

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.InductionPoleOrders
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.LabelledPrincipalSeries GeneralLinearForms.WeakTransferTowers

theorem ind_map_mul_resC (hup : GeneralLinearForms.NumberFieldPlaces.St_up) (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    (b : Pl E → Multiset ℂ) (c : Pl F → ℂ) (v : Pl F) :
    GeneralLinearForms.WhittakerExponentBound.ind E (fun w => (b w).map (· * characterBaseChange E c w)) v = (GeneralLinearForms.WhittakerExponentBound.ind E b v : Multiset ℂ).map (· * c v) := by
  have h := GeneralLinearForms.Proofs₂.ApproximationPrimeCount.main hup F E (fun v => {c v}) b v
  simp only [ten, Multiset.singleton_bind, Multiset.map_singleton, GeneralLinearForms.GodementJacquet.ind] at h
  have e1 : (fun x : ℂ => x * c v) = fun x => c v * x := funext fun x => mul_comm _ _
  have e2 : ∀ w : Pl E, (fun x : ℂ => x * characterBaseChange E c w) = fun x => c (w.under (𝓞 F)) ^ w.asIdeal.inertiaDeg (𝓞 F) * x :=
    fun w => funext fun x => mul_comm _ _
  simp only [GeneralLinearForms.WhittakerExponentBound.ind, e1, e2]
  exact h.symm

theorem mv (hsph : GeneralLinearForms.SphericalZetaIntegral.UnramifiedEigenformOrderedSatake) (hmul : GeneralLinearForms.WhittakerRays.St_mul) (k : Type) [Field k] [NumberField k] [TrivialFieldCondition k] [AdeleTopologyProperties k] (v : Pl k)
    (c d g : Form k) (χ : Pl k → ℂ) (o O : ℂ → ℤ) (hd : ∀ u, Sat u d.φ {χ u}) (hc : Eigen c)
    (hg : ∀ v a e, Sat v c.φ a → Sat v d.φ {e} → Sat v g.φ (a.map (· * e)))
    (ho : HasRationalZetaIntegral v c o) (hO : HasRationalZetaIntegral v g O) (y : ℂ) (hy : y ≠ 0) : O y = o (y / χ v) := by
  obtain ⟨α, hα, hα'⟩ := hsph k v d {χ v} (Eventually.of_forall fun u => ⟨_, hd u⟩) (hd v)
  have hα1 : α = [χ v] := by
    have : (α : Multiset ℂ) = (([χ v] : List ℂ) : Multiset ℂ) := by rw [hα']; rfl
    exact List.perm_singleton.mp (Multiset.coe_eq_coe.mp this)
  subst hα1
  have hW : IsWeakProduct c d ⟨1, fun _ => g, fun _ => 0⟩ := by
    refine hc.mono fun u hu => ?_
    obtain ⟨a, ha⟩ := hu
    refine ⟨a, {χ u}, ha, hd u, fun _ => a.map (· * χ u), fun _ => hg u _ _ ha (hd u), ?_⟩
    simp [ten, Multiset.bind_singleton]
  have h := hmul k v c d ⟨1, fun _ => g, fun _ => 0⟩ [χ v] o (fun _ => O) hW hα ho (fun _ => hO) y hy
  simpa using h

end GeneralLinearForms.Proofs₂.InductionPoleOrders
