import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.InnerNilpotentPart.AdjointOperator.GoodPairs

namespace AbsoluteGrothendieck.InnerNilpotentPart.AdjointOperator
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.MagnusFoxCusps AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenOperatorOnFunctions AbsoluteGrothendieck.FirstOrderJetsCompleteCurves
noncomputable section
variable {p : ℕ} [Fact p.Prime]

def conjFunctionLinear {F : Type} [Group F] {V : Subgroup F} (hV : V.Normal) (q : F) : (V → ℂ_[p]) →ₗ[ℂ_[p]] (V → ℂ_[p]) where
  toFun := cj p hV q
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem conjFunction_conjFunction {F : Type} [Group F] {V : Subgroup F} (hV : V.Normal) (q q' : F) (φ : V → ℂ_[p]) :
    cj p hV q (cj p hV q' φ) = cj p hV (q * q') φ := by
  funext v; simp [cj, mul_assoc]

theorem conjFunction_one {F : Type} [Group F] {V : Subgroup F} (hV : V.Normal) (φ : V → ℂ_[p]) : cj p hV 1 φ = φ := by
  funext v; simp [cj]

theorem conjugationStableSpace_of_basicProperties (hBAS : BasicProperties₂ p) (hTW : ConjugationShiftsByInnerDerivation p) : StabilityStep p := by
  intro B c T hT V hV g α β hS hg ⟨l, K0, h0⟩
  have hB := hBAS B c T hT V hV
  have fd := (hB.sub 1).1
  have mv : ∀ K, Gd p c.ρ T V l K → ∀ q : c.F, Gd p c.ρ T V l (K.map (conjFunctionLinear hV.1 q)) := by
    intro K h q
    obtain ⟨w, a, ha⟩ := hTW B c T hT V hV q⁻¹
    refine ad_agree hB hS hg h (l' := l.comp (conjFunctionLinear hV.1 q⁻¹) - a) ⟨?_, ?_, fun n φ κ f hφ hκ hf kf v => ?_⟩
    · rintro _ ⟨κ, hκ, rfl⟩
      exact (hTW B c T hT V hV q).1 1 κ (h.1 hκ)
    · have inj : Function.Injective (conjFunctionLinear (p := p) hV.1 q) := fun x y e => by
        have := congrArg (cj p hV.1 q⁻¹) e
        change cj p hV.1 q⁻¹ (cj p hV.1 q x) = cj p hV.1 q⁻¹ (cj p hV.1 q y) at this
        rwa [conjFunction_conjFunction, conjFunction_conjFunction, inv_mul_cancel, conjFunction_one, conjFunction_one] at this
      rw [← (Submodule.equivMapOfInjective _ inj K).finrank_eq]
      exact h.2.1
    · choose κ' hκ' e using hκ
      have e' : ∀ i, cj p hV.1 q⁻¹ (κ i) = κ' i := fun i => by
        rw [← e i]
        change cj p hV.1 q⁻¹ (cj p hV.1 q _) = _
        rw [conjFunction_conjFunction, inv_mul_cancel, conjFunction_one]
      obtain ⟨b1, k1, x⟩ := ha n φ κ f hφ (fun i => by
        rw [← e i]; exact (hTW B c T hT V hV q).1 1 _ (h.1 (hκ' i))) hf kf
      let u : V := ⟨q⁻¹ * v * q, by simpa using hV.1.conj_mem v v.2 q⁻¹⟩
      have y := h.2.2 n _ _ _ (fun i => w 0 _ (hφ i)) (fun i => by rw [e' i]; exact hκ' i) b1 k1 u
      have hu : q⁻¹⁻¹ * (u : c.F) * q⁻¹ = v := by simp [u, mul_assoc]
      have hk : ∀ i, cj p hV.1 q⁻¹ (κ i) u = κ i v := fun i => congrArg (κ i) (Subtype.ext hu)
      rw [x u, hu] at y
      simp only [hk] at y
      simp only [LinearMap.sub_apply, LinearMap.comp_apply, sub_mul, Finset.sum_sub_distrib]
      exact eq_sub_of_add_eq y
  have bd : ∀ K, Gd p c.ρ T V l K → Module.finrank ℂ_[p] K ≤ g := fun K h =>
    (Submodule.finrank_mono h.1).trans (hS.iso 1 (Or.inr rfl)).2.le
  obtain ⟨K, h, hmax⟩ : ∃ K, Gd p c.ρ T V l K ∧ ∀ K', Gd p c.ρ T V l K' →
      Module.finrank ℂ_[p] K' ≤ Module.finrank ℂ_[p] K := by
    classical
    let P : ℕ → Prop := fun d => ∃ K, Gd p c.ρ T V l K ∧ Module.finrank ℂ_[p] K = d
    obtain ⟨K, h, e⟩ := Nat.findGreatest_spec (P := P) (bd K0 h0) ⟨K0, h0, rfl⟩
    exact ⟨K, h, fun K' h' => e ▸ Nat.le_findGreatest (bd K' h') ⟨K', h', rfl⟩⟩
  refine ⟨l, K, h, fun q κ hκ => ?_⟩
  have hs := ad_sup hB hS hg h (mv K h q)
  have : FiniteDimensional ℂ_[p] (K ⊔ K.map (conjFunctionLinear hV.1 q) : Submodule ℂ_[p] (V → ℂ_[p])) :=
    Submodule.finiteDimensional_of_le hs.1
  have e := Submodule.eq_of_le_of_finrank_le (le_sup_left : K ≤ K ⊔ K.map (conjFunctionLinear hV.1 q)) (hmax _ hs)
  rw [e]
  exact Submodule.mem_sup_right ⟨κ, hκ, rfl⟩
end
end AbsoluteGrothendieck.InnerNilpotentPart.AdjointOperator
