import Gln.ArtinConjecture.AllFieldsProofs.Statements.KatzMeasureConstruction.LocalTateIntegrals
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
open NumberField IsDedekindDomain Filter
open scoped Classical

namespace ArtinAllFieldsLemmas.TateLocalInsideS
open ArtinAllFieldsProofs.Z ArtinAllFieldsProofs.Z.X

variable {K : Type} [Field K] [NumberField K] {w : FinitePlaceType K}

theorem mean_zero' : mean w (fun _ => (0 : ℂ)) = 0 := by
  unfold mean
  have h := Classical.epsilon_spec (p := fun c : ℂ => ∀ Λ : AddSubgroup (w.adicCompletion K), IsOpen (Λ : Set (w.adicCompletion K)) →
    Λ ≤ (w.adicCompletionIntegers K).toAddSubgroup → (∀ x, ∀ y ∈ Λ, (fun _ : w.adicCompletion K => (0:ℂ)) (x + y) = (fun _ : w.adicCompletion K => (0:ℂ)) x) →
    (Λ.relIndex (w.adicCompletionIntegers K).toAddSubgroup : ℂ) * c = ∑ᶠ x : w.adicCompletion K ⧸ Λ, (fun _ : w.adicCompletion K => (0:ℂ)) x.out)
    ⟨0, fun Λ _ _ _ => by simp⟩
  have h1 := h (w.adicCompletionIntegers K).toAddSubgroup (Valued.isOpen_valuationSubring _) le_rfl (fun _ _ _ => rfl)
  simpa using h1

theorem main (c : (w.adicCompletion K)ˣ →* ℂˣ) (U : Subgroup (w.adicCompletion K)ˣ) (hU : ArtinAllFieldsProofs.Z.X.IsOpenUnits U) (s : ℂ) :
    zeta w (fun x => unitSubgroupIndicator U x * (quasiCharacterFun c x)⁻¹) (quasiCharacterFun c) s = mean w (unitSubgroupIndicator U) := by
  have hv : ∀ x, unitSubgroupIndicator U x ≠ 0 → Valued.v x = 1 ∧ x ≠ 0 := by
    intro x hx
    obtain ⟨u, hu, rfl⟩ := Set.mem_of_indicator_ne_zero hx
    exact ⟨hU.2 u hu, u.ne_zero⟩
  have hp : ∀ x, unitSubgroupIndicator U x * (quasiCharacterFun c x)⁻¹ * quasiCharacterFun c x = unitSubgroupIndicator U x := by
    intro x
    by_cases hx : unitSubgroupIndicator U x = 0
    · simp [hx]
    · have : quasiCharacterFun c x ≠ 0 := by simp [quasiCharacterFun, (hv x hx).2]
      rw [inv_mul_cancel_right₀ this]
  unfold zeta
  rw [tsum_eq_single (0 : ℤ)]
  · have : (shell w 0).indicator (fun x => unitSubgroupIndicator U x * (quasiCharacterFun c x)⁻¹ * quasiCharacterFun c x) = unitSubgroupIndicator U := by
      funext x
      by_cases hx : unitSubgroupIndicator U x = 0
      · simp [Set.indicator_apply, hp, hx]
      · simp [Set.indicator_apply, hp, shell, (hv x hx).1]
    simp [this]
  · intro n hn
    have : (shell w n).indicator (fun x => unitSubgroupIndicator U x * (quasiCharacterFun c x)⁻¹ * quasiCharacterFun c x) = fun _ => 0 := by
      funext x
      by_cases hx : unitSubgroupIndicator U x = 0
      · simp [Set.indicator_apply, hp, hx]
      · apply Set.indicator_of_notMem
        intro h
        have h' : Valued.v x = ((Multiplicative.ofAdd (-n) : Multiplicative ℤ) : WithZero (Multiplicative ℤ)) := h
        rw [(hv x hx).1, ← WithZero.coe_one, WithZero.coe_inj] at h'
        have := congrArg Multiplicative.toAdd h'
        simp at this
        omega
    simp [this, mean_zero']

end ArtinAllFieldsLemmas.TateLocalInsideS

theorem ArtinAllFieldsProofs.Z.X.headTateMid_holds : ArtinAllFieldsProofs.Z.X.HeadTateMid := by
  unfold ArtinAllFieldsProofs.Z.X.HeadTateMid
  intro K _ _ w c U hU s
  exact ArtinAllFieldsLemmas.TateLocalInsideS.main c U hU s
