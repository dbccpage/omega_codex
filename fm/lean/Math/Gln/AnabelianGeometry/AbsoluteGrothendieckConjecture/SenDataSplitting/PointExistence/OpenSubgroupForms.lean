import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.PointExistence.RestrictionToInertia
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.HodgeTate.AbelianizationFactoring

namespace AbsoluteGrothendieck.W71.Ex
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0
noncomputable section
variable (p : ℕ) [Fact p.Prime]

variable {p} {X : Ctx p} (A : Arith X)

def weightOneFormSet (M : Mod X) : Set (Fin M.h → ℂ_[p]) :=
  {c' | M.FormHasWeight 1 c' ∧ ∃ U : Subgroup (padicAbsGaloisGroup p), IsOpen (U : Set (padicAbsGaloisGroup p)) ∧
    ∀ u : A.G1, (u : padicAbsGaloisGroup p) ∈ U → ∀ v ∈ M.V, A.ρ1 u v ∈ M.V ∧
      form c' (M.ab (A.ρ1 u v)) = chi p u * (u : padicAbsGaloisGroup p) • form c' (M.ab v)}

theorem form_single_one {h : ℕ} (c : Fin h → ℂ_[p]) (j : Fin h) :
    form c (Pi.single j (1 : ℤ_[p])) = c j := by
  rw [form, Finset.sum_eq_single j (fun k _ hk => by rw [Pi.single_eq_of_ne hk, map_zero, zero_mul])
    (by simp)]
  simp

theorem form_sum_smul₂ {h m : ℕ} (a : Fin m → ℂ_[p]) (c : Fin m → Fin h → ℂ_[p]) (x : Fin h → ℤ_[p]) :
    form (∑ i, a i • c i) x = ∑ i, a i * form (c i) x := by
  simp only [form, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem eq_of_form_ab_eq (M : Mod X) {c c' : Fin M.h → ℂ_[p]}
    (h : ∀ v : M.V, form c (M.ab v) = form c' (M.ab v)) : c = c' := by
  obtain ⟨-, -, act, -, -, -, hP, -⟩ := M.ex
  funext j
  obtain ⟨v, hv, hab⟩ := hP.2.2.2.1 (Pi.single j 1)
  have := h ⟨v, hv⟩
  change form c (M.ab v) = form c' (M.ab v) at this
  rwa [hab, form_single_one, form_single_one] at this

theorem exists_eq_form_of_weight_one (M : Mod X) (hF : M.IsFull) {ψ : M.V → ℂ_[p]} (hψh : isContinuousHomToCp p M.V ψ)
    (hψ : ψ ∈ HomsOfWeight₂ p X.ρ M.V 1) : ∃ c' : Fin M.h → ℂ_[p], ∀ v : M.V, ψ v = form c' (M.ab v) := by
  obtain ⟨hV, -, act, -, -, -, hP, -⟩ := M.ex
  obtain ⟨l, hl⟩ := HodgeTateAction.ht_factor hV hP.2.2.1 hP.2.2.2.1 hψh fun v hv => (hF v).1 hv ψ hψ
  exact ⟨l, fun v => by rw [hl v, form]; exact Finset.sum_congr rfl fun k _ => mul_comm _ _⟩

theorem exists_mem_weightOneFormSet (M : Mod X) (hF : M.IsFull) {ψ : M.V → ℂ_[p]} (hψh : isContinuousHomToCp p M.V ψ)
    {H : Subgroup (padicAbsGaloisGroup p)} (hH : IsOpen (H : Set (padicAbsGaloisGroup p))) (hψ : eigenConditionOn A M.V ψ 1 H) :
    ∃ c' ∈ weightOneFormSet A M, ∀ v : M.V, ψ v = form c' (M.ab v) := by
  have hw := mem_Hw_of_eigenConditionOn A hH hψh hψ
  obtain ⟨c', hc'⟩ := exists_eq_form_of_weight_one M hF hψh hw
  have he : ψ = fun v : M.V => form c' (M.ab v) := funext hc'
  refine ⟨c', ⟨show (fun v : M.V => form c' (M.ab v)) ∈ HomsOfWeight₂ p X.ρ M.V 1 from he ▸ hw, H, hH, fun u hu v hv => ?_⟩, hc'⟩
  obtain ⟨hu', he'⟩ := hψ u hu ⟨v, hv⟩
  refine ⟨hu', ?_⟩
  rw [hc', hc', zpow_one] at he'
  exact he'

end
end AbsoluteGrothendieck.W71.Ex
