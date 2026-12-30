import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FixedPlaceCount.GeometricActionStatement

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

open B CurveTraceFormula GeometricTowerFields

theorem towerSetupConsequences_holds : TowerSetupConsequences := by
  intro l p _ hp hlp ka K _ _ _ _ _ hFF pi hpi E _ _ _ _ _ j W hG hDg s hs1 hs2 hs3 f ch et hf3 hH hGal
    L' _ SL O _ ι ρ act Ψ U Γ _ _ lift σΓ ph0 hS m hm
  obtain ⟨hkL, -, -, -, -, -, -, -, -, -, -, -, -, hact, -, -, -, -, -, -, hUfix, -,
    -, hlbar, -, -, hmul, -, hFr⟩ := hS
  have pres : ∀ n, 1 ≤ n → ∀ γ, ∀ a ∈ L', (lift γ * ph0 ^ n) a ∈ L' := by
    intro n hn γ a ha
    obtain ⟨y, hy⟩ := (hFr n hn γ).2.1 ⟨a, ha⟩
    have e := congrArg (fun t : twT (kk p K) L' (HE.Cl K) l SL => (t : HE.Cl K)) hy
    rw [hact] at e
    have e2 : (lift γ * ph0 ^ n) a = (y : HE.Cl K) := e
    rw [e2]; exact y.2
  have presI : ∀ n, 1 ≤ n → ∀ γ, ∀ a ∈ L', (lift γ * ph0 ^ n)⁻¹ a ∈ L' := by
    intro n hn γ a ha
    obtain ⟨y, hy⟩ := (hFr n hn γ).2.2.1 ⟨a, ha⟩
    have e := congrArg (fun t : twT (kk p K) L' (HE.Cl K) l SL => (t : HE.Cl K)) hy
    have e1 : (act (lift γ * ph0 ^ n)).symm (algebraMap L' (twT (kk p K) L' (HE.Cl K) l SL) ⟨a, ha⟩) =
        act (lift γ * ph0 ^ n)⁻¹ (algebraMap L' (twT (kk p K) L' (HE.Cl K) l SL) ⟨a, ha⟩) := by
      rw [map_inv]; rfl
    rw [e1, hact] at e
    have e2 : (lift γ * ph0 ^ n)⁻¹ a = (y : HE.Cl K) := e
    rw [e2]; exact y.2
  have hl1U : lift 1 ∈ U := by
    have := hmul 1 1
    rw [one_mul, inv_mul_cancel_left] at this
    exact this
  have hl1 : ∀ a ∈ L', lift 1 a = a := fun a ha => hUfix _ hl1U ⟨a, ha⟩
  have hl1i : ∀ a ∈ L', (lift 1)⁻¹ a = a := fun a ha => hUfix _ (U.inv_mem hl1U) ⟨a, ha⟩
  have hph : ∀ a ∈ L', ph0 a ∈ L' := by
    intro a ha
    have e : ph0 = (lift 1 * ph0 ^ 1)⁻¹ * (lift 1 * ph0 ^ 2) := by group
    rw [e, AlgEquiv.mul_apply]
    exact presI 1 le_rfl 1 _ (pres 2 (by norm_num) 1 a ha)
  have hphi : ∀ a ∈ L', ph0⁻¹ a ∈ L' := by
    intro a ha
    have e : ph0⁻¹ = (lift 1 * ph0 ^ 2)⁻¹ * (lift 1 * ph0 ^ 1) := by group
    rw [e, AlgEquiv.mul_apply]
    exact presI 2 (by norm_num) 1 _ (pres 1 le_rfl 1 a ha)
  have hphn : ∀ n : ℕ, ∀ a ∈ L', (ph0 ^ n) a ∈ L' := by
    intro n
    induction n with
    | zero => intro a ha; simpa using ha
    | succ n ih => intro a ha; rw [pow_succ, AlgEquiv.mul_apply]; exact ih _ (hph a ha)
  have hphni : ∀ n : ℕ, ∀ a ∈ L', (ph0⁻¹ ^ n) a ∈ L' := by
    intro n
    induction n with
    | zero => intro a ha; simpa using ha
    | succ n ih => intro a ha; rw [pow_succ, AlgEquiv.mul_apply]; exact ih _ (hphi a ha)
  refine ⟨⟨fun γ a ha => ?_, fun γ δ a ha => ?_, hl1, hlbar⟩, fun a ha => hphn m a ha,
    fun a ha => ⟨(ph0⁻¹ ^ m) a, hphni m a ha, ?_⟩, fun c => ?_, fun γ a ha => pres m hm γ a ha⟩
  · have e : lift γ = (lift γ * ph0 ^ 1) * ph0⁻¹ := by group
    rw [e, AlgEquiv.mul_apply]
    exact pres 1 le_rfl γ _ (hphi a ha)
  · have hu := hUfix _ (hmul γ δ) ⟨a, ha⟩
    have e : lift γ * lift δ = lift (γ * δ) * ((lift (γ * δ))⁻¹ * (lift γ * lift δ)) := by group
    rw [← AlgEquiv.mul_apply, e, AlgEquiv.mul_apply]
    exact congrArg (lift (γ * δ)) hu |>.symm
  · rw [← AlgEquiv.mul_apply, inv_pow, mul_inv_cancel, AlgEquiv.one_apply]
  · let tc : twT (kk p K) L' (HE.Cl K) l SL := algebraMap L' _ (algebraMap (kk p K) L' c)
    have htc : (tc : HE.Cl K) = c := hkL c
    have e := congrArg (fun t : twT (kk p K) L' (HE.Cl K) l SL => (t : HE.Cl K))
      ((hFr 1 le_rfl 1).2.2.2.1 c)
    rw [hact] at e
    have e2 : (lift 1 * ph0 ^ 1) (c : HE.Cl K) = (c : HE.Cl K) ^ (Nat.card ka ^ 1) := by
      rw [← htc]; push_cast at e ⊢; exact e
    rw [pow_one, pow_one, AlgEquiv.mul_apply] at e2
    have hmemc : ph0 (c : HE.Cl K) ∈ L' := by
      rw [← htc]; exact hph _ (algebraMap (kk p K) L' c).2
    have := hl1 _ hmemc
    rw [this] at e2
    exact e2

end FunctionFieldLFunctionRoots
end G
end PadicSections
