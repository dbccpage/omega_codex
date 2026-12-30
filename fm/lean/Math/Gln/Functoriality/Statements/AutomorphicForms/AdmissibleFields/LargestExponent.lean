import Gln.Functoriality.Statements.Statements.AdmissibleFields.Temperedness
import Gln.Functoriality.SmallRank.AutomorphicForms.Ramanujan.Statement
section
open NumberField Filter
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace AdmissibleField.LargestExponentGoodPlaces
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct
open BaseChangeAndInduction.UnitarityOfLifts (uu yy U unitaryNormalisation_unitary one_lt_residueCard₁₁)
open CyclicBaseChange (Bd)
open CyclicBaseChange.TwistShiftChains (bn exists_of_mem_isobaricTensor uOne U_unit shift_eq_zero_of_unitary U_tw yy_twF_eq_add ne_sat top_exponent_of_logExponents_eq norm_lt)
open CyclicBaseChange.SymSquareTwistedExteriorOrders (GoodPlacesWithTensor)
variable {k : Fld} [NumberField k] {g : AutomorphicTensorProduct.Isob k → AutomorphicTensorProduct.Pl k → Prop}
theorem chainQ (I : AutomorphicTensorProduct.In) (t : GoodPlacesWithTensor g) {Bf : CF k → CF k → Isob k}
    (hB : ∀ ρ τ v, g ({U ρ} + {U τ}) v → SphI (Bf ρ τ) v ∧ satI (Bf ρ τ) v = AutomorphicTensorProduct.tens (satI {U ρ} v) (satI {U τ} v))
    (X : Isob k) (Q : ℕ → CF k → Prop)
    (h0 : ∀ σ ∈ X, Q 0 σ) (hs : ∀ j, ∀ ρ ∈ X, ∀ τ, Q j τ → ∀ σ ∈ Bf ρ τ, Q (j + 1) (twF (yy ρ + yy τ) σ)) :
    ∀ j : ℕ, ∃ P : Isob k, (∀ σ ∈ P, Q j σ) ∧ ∀ v, g X v → g P v ∧ satI P v = multisetTensorPow (satI X v) (j + 1) := fun j => by
  induction j with
  | zero => exact ⟨X, h0, fun v a => ⟨a, by simp [multisetTensorPow, CMBaseChange.tens_one]⟩⟩
  | succ j ih =>
    obtain ⟨P, hP, hv⟩ := ih
    refine ⟨bn Bf X P, fun σ m => ?_, fun v a => ?_⟩
    · obtain ⟨ρ, mρ, τ, mτ, σ₀, m₀, rfl⟩ := exists_of_mem_isobaricTensor m
      exact hs j ρ mρ τ (hP τ mτ) σ₀ m₀
    · have b := t.add a (hv v a).1
      exact ⟨t.loc b fun u c => (CyclicBaseChange.SymSquareTwistedExteriorOrders.tensor_sum_satake_key I t hB c).1, by rw [(CyclicBaseChange.SymSquareTwistedExteriorOrders.tensor_sum_satake_key I t hB b).2, (hv v a).2]; rfl⟩
theorem delAt (I : AutomorphicTensorProduct.In) (t : GoodPlacesWithTensor g) (X : Isob k) (uX : AutomorphicTensorProduct.Unit X) (h0 : X ≠ 0) :
    ∃ δ : ℝ, 0 ≤ δ ∧ δ < 1 / 2 ∧ ∀ v, g X v → CMBaseChange.Top X v δ := by
  by_cases e : ∃ v, g X v
  · obtain ⟨v₀, g₀⟩ := e
    obtain ⟨δ, d0, T⟩ := CMBaseChange.ex_top I uX h0 (t.sph g₀)
    refine ⟨δ, d0, ?_, fun v gv => top_exponent_of_logExponents_eq I uX (t.sph g₀) (t.sph gv) (CyclicBaseChange.SymSquareTwistedExteriorOrders.exE I t uX g₀ gv) T⟩
    obtain ⟨-, α, m, e⟩ := T
    obtain ⟨π, mπ, ma⟩ := Multiset.mem_bind.1 m
    have := CMBaseChange.small I π.f π.2 (uX π mπ) (t.sph g₀ π mπ) ma
    rw [e] at this
    exact (Real.rpow_lt_rpow_left_iff (one_lt_residueCard₁₁ v₀)).1 this
  · exact ⟨0, le_rfl, by norm_num, fun v gv => (e ⟨v, gv⟩).elim⟩
theorem powAt (I : AutomorphicTensorProduct.In) (t : GoodPlacesWithTensor g) (𝒞 : CF k → Prop) (η : ℝ) (π : CF k) (h0 : 0 ≤ η) (hu : ∀ ρ, 𝒞 ρ → ρ.f.Unitary) (hπ : 𝒞 π)
    (hcl : ∀ ρ B, 𝒞 ρ → IsWeakTensorProduct₂ {π} {ρ} B → ∀ σ ∈ B, 𝒞 (U σ) ∧ |yy σ| ≤ η) (v : AutomorphicTensorProduct.Pl k) (gv : g {π} v) : Bd {π} v η := by
  have uπ := hu π hπ
  choose Bf hB using fun ρ τ : CF k => t.ten {U ρ} {U τ} (uOne ρ) (uOne τ)
  have ch := chainQ I t hB {π} (fun j σ => 𝒞 (U σ) ∧ |yy σ| ≤ j * η)
    (fun σ m => by
      show 𝒞 (U σ) ∧ |yy σ| ≤ ((0 : ℕ) : ℝ) * η
      rw [Multiset.mem_singleton.1 m, U_unit uπ, shift_eq_zero_of_unitary uπ]
      simpa using hπ)
    (fun j ρ m τ hτ σ mσ => by
      show 𝒞 (U _) ∧ |yy _| ≤ ((j + 1 : ℕ) : ℝ) * η
      have e := Multiset.mem_singleton.1 m
      rw [e] at mσ ⊢
      have Wt : AutomorphicTensorProduct.IsWeakTensorProduct₂ {π} {U τ} (Bf π τ) := by
        have w : AutomorphicTensorProduct.IsWeakTensorProduct₂ {U π} {U τ} (Bf π τ) := (t.ev ({U π} + {U τ})).mono fun v a => (hB π τ v a).2
        rwa [U_unit uπ] at w
      obtain ⟨a, b⟩ := hcl (U τ) _ hτ.1 Wt σ mσ
      refine ⟨by rw [U_tw]; exact a, ?_⟩
      rw [yy_twF_eq_add, shift_eq_zero_of_unitary uπ]
      have b' := abs_le.1 b
      have c' := abs_le.1 hτ.2
      rw [abs_le]
      push_cast
      constructor <;> linarith [b'.1, b'.2, c'.1, c'.2])
  intro α mα
  by_contra cn
  push Not at cn
  have hq := one_lt_residueCard₁₁ v
  have q0 : 0 < (SymplecticTransfer.qv v : ℝ) := by linarith
  have uX : AutomorphicTensorProduct.Unit ({π} : AutomorphicTensorProduct.Isob k) := fun p m => by rw [Multiset.mem_singleton.1 m]; exact uπ
  have a0 := norm_pos_iff.2 (ne_sat I uX (t.sph gv) mα)
  obtain ⟨d, eα⟩ : ∃ d : ℝ, (SymplecticTransfer.qv v : ℝ) ^ d = ‖α‖ := ⟨_, Real.rpow_logb q0 hq.ne' a0⟩
  have dη : η < d := (Real.rpow_lt_rpow_left_iff hq).1 (by rw [eα]; exact cn)
  have bound : ∀ j : ℕ, ((j : ℝ) + 1) * d < j * η + 1 / 2 := fun j => by
    obtain ⟨P, hP, hv⟩ := ch j
    obtain ⟨gP, eP⟩ := hv v gv
    have m : α ^ (j + 1) ∈ AutomorphicTensorProduct.satI P v := by rw [eP]; exact CyclicBaseChange.TwistShiftChains.pow_mem mα _
    obtain ⟨σ, mσ, mb⟩ := Multiset.mem_bind.1 m
    have l := norm_lt I σ (t.sph gP σ mσ) mb
    rw [norm_pow, ← eα, ← Real.rpow_natCast, ← Real.rpow_mul q0.le] at l
    have l' := (Real.rpow_lt_rpow_left_iff hq).1 l
    have := abs_le.1 (hP σ mσ).2
    push_cast at l'
    linarith [this.1, this.2]
  obtain ⟨j, hj⟩ := exists_nat_gt (1 / (d - η))
  have p : 0 < d - η := by linarith
  have h1 : 1 < (j : ℝ) * (d - η) := by rwa [div_lt_iff₀ p] at hj
  have := bound j
  nlinarith
end AdmissibleField.LargestExponentGoodPlaces
end
end
section
open NumberField Filter
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace AdmissibleField
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct
open BaseChangeAndInduction.UnitarityOfLifts (uu yy U unitaryNormalisation_unitary)
open CyclicBaseChange (Bd ExponentBoundAE Cong Inv)
open CyclicBaseChange.ExponentSymmetry (u1 congruence_closed_under_weakTensor y0 y14)
open CyclicBaseChange.SymSquareTwistedExteriorOrders (GoodPlacesWithTensor)
theorem largestExponentGoodPlaces_holds (I : AutomorphicTensorProduct.In) : AdmissibleField.In.LargestExponentGoodPlaces₂ := fun _ _ _ t X uX h0 => LargestExponentGoodPlaces.delAt I t X uX h0
theorem classPowersGoodPlaces_holds (I : AutomorphicTensorProduct.In) : AdmissibleField.In.ClassPowersGoodPlaces := fun _ _ _ t 𝒞 η π h0 hu hπ hcl v gv => LargestExponentGoodPlaces.powAt I t 𝒞 η π h0 hu hπ hcl v gv
theorem congruenceClassTemperedness_holds (I : AutomorphicTensorProduct.In) (hs : CyclicBaseChange.Sym) (h : CyclicBaseChange.Sh) : AdmissibleField.In.CongruenceClassTemperedness := by
  intro k _ g tg ex iv π uπ
  obtain ⟨E, T⟩ := hs k
  have gc : ∀ᶠ v in cofinite, g {π} v := tg.ev {π}
  obtain ⟨δ, d0, d1, top⟩ := LargestExponentGoodPlaces.delAt I tg {π} (u1 uπ) (by simp)
  have bd : ExponentBoundAE {π} δ := gc.mono fun v a => (top v a).1
  have step : ∀ (D η : ℝ) (N : ℤ), (1 : ℝ) = N * D → 0 ≤ η → (∀ y : ℝ, |y| ≤ δ → ∀ M : ℤ, 2 * y = M * D → |y| ≤ η) →
      Cong D (ex π) → ∀ v, g {π} v → Bd {π} v η := by
    intro D η N hN e0 hy cπ
    refine LargestExponentGoodPlaces.powAt I tg (fun ρ => ρ.f.Unitary ∧ Cong D (ex ρ)) η π e0 (fun ρ a => a.1) ⟨uπ, cπ⟩ ?_
    intro ρ B cρ W σ m
    obtain ⟨c1, M, hM⟩ := congruence_closed_under_weakTensor E T iv D N hN π ρ uπ cρ.1 cπ cρ.2 B W σ m
    exact ⟨⟨unitaryNormalisation_unitary σ, c1⟩, hy _ (h k {π} {ρ} B δ (u1 uπ) (u1 cρ.1) W d0 bd σ m) M hM⟩
  refine ⟨fun c1 => ?_, fun c2 => ?_⟩
  · have b := step 1 0 1 (by norm_num) le_rfl (fun y a M e => y0 d1 a e) c1
    filter_upwards [gc] with v a
    refine ⟨tg.sph a, fun α m => ?_⟩
    have b1 := b v a
    have sI : satI {π} v = sat (π.f.loc v) := by simp [satI]
    rw [sI] at m
    have hv : (π.f.loc v).Sph := tg.sph a π (Multiset.mem_singleton_self _)
    have le1 : ∀ β ∈ sat (π.f.loc v), ‖β‖ ≤ 1 := fun β hβ => by
      have := b1 β (by rw [sI]; exact hβ)
      simpa using this
    have mi : α⁻¹ ∈ (sat (π.f.loc v)).map (starRingEnd ℂ) := by
      rw [BaseChangeAndInduction.UnitarityOfLifts.sat_conj I.exp π.f π.2 uπ v hv]
      exact Multiset.mem_map_of_mem (·⁻¹) m
    obtain ⟨β, hβ, e⟩ := Multiset.mem_map.1 mi
    have n1 : ‖α‖⁻¹ ≤ 1 := by
      rw [← norm_inv, ← e, RCLike.norm_conj]
      exact le1 β hβ
    have ne : α ≠ 0 := BaseChangeAndInduction.UnitarityOfLifts.sat_ne I.glob I.exp π.f π.2 uπ v hv α m
    exact le_antisymm (le1 α m) ((inv_le_one₀ (norm_pos_iff.2 ne)).1 n1)
  · have b := step (1 / 2) (1 / 4) 2 (by norm_num) (by norm_num) (fun y a M e => y14 d1 a e) c2
    exact gc.mono b
end AdmissibleField
end
end
