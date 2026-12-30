import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProcyclicMoments.OrbitBound.Orbit
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProcyclicMoments.OrbitBound.Freeness

namespace AbsoluteGrothendieck.ScaledProcyclicMoments.P1
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.SecondMomentDistributions.MM AbsoluteGrothendieck.ScaledProcyclicMoments.GrowthDescent Matrix
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem orbit_main : AbsoluteGrothendieck.ScaledProcyclicMoments.GrowthDescent.FreeCellOrbitBound p := by
  intro F _ _ _ _ _ _ Q j hV hconj V Vk h π Ω A l' i₀ k z hVk h' ρ hJ c hVo hC hΩ hT hk hz hA
    hAz hAz' hl' hVkiff hCk hc hS B hB f hf
  have hWV : Vk ≤ V := fun y hy => ((hVkiff y).1 hy).1
  have hπconj : ∀ g ∈ V, ∀ y ∈ V, (fun j => π j (g * y * g⁻¹)) = (fun j => π j y) := by
    intro g hg y hy
    funext j
    rw [(hC.1 j).2 _ (V.mul_mem hg hy) _ (V.inv_mem hg), (hC.1 j).2 _ hg _ hy,
      isHom_map_inv₃ p (hC.1 j) hg]
    ring
  have hnorm : ∀ g ∈ V, ∀ y ∈ Vk, g * y * g⁻¹ ∈ Vk := by
    intro g hg y hy
    have hyV := hWV hy
    refine (hVkiff _).2 ⟨V.mul_mem (V.mul_mem hg hyV) (V.inv_mem hg), fun i hi => ?_⟩
    rw [hπconj g hg y hyV]
    exact ((hVkiff y).1 hy).2 i hi
  have hfin : Vk.relIndex V ≠ 0 := by
    have : Finite (F ⧸ Vk) := Subgroup.quotient_finite_of_isOpen Vk hVk
    have h1 : Vk.index ≠ 0 := Subgroup.index_ne_zero_of_finite
    intro h0
    have h2 := Subgroup.relIndex_dvd_index_of_le hWV
    rw [h0, zero_dvd_iff] at h2
    exact h1 h2
  have hJhom : ∀ x ∈ Vk, ∀ y ∈ Vk, (fun y i => ρ i y) (x * y) =
      (fun y i => ρ i y) x + (fun y i => ρ i y) y := by
    intro x hx y hy
    funext i
    exact (hCk.1 i).2 x hx y hy
  have hJsurj : ∀ v : Lat p (Fin h'), ∃ y ∈ Vk, (fun y i => ρ i y) y = v := by
    intro v
    obtain ⟨x, hx, hxv⟩ := hCk.2.1 v
    exact ⟨x, hx, funext hxv⟩
  have hsJ : ∀ y ∈ Vk, sOf p c ((fun y i => ρ i y) y) = A i₀ ⬝ᵥ (fun j => π j y) := by
    intro y hy
    rw [hc y hy]
    rfl
  have hsconj : ∀ g ∈ V, ∀ y ∈ Vk, sOf p c ((fun y i => ρ i y) (g * y * g⁻¹)) =
      sOf p c ((fun y i => ρ i y) y) := by
    intro g hg y hy
    rw [hsJ _ (hnorm g hg y hy), hsJ y hy, hπconj g hg y (hWV hy)]
  have hAbU : ∀ U : Subgroup F, IsOpen (U : Set F) → U ≤ V → HasAbelianisationCoordinates p U :=
    fun U hU _ => (hV U hU).1
  have hpk : (p : ℝ) ^ (-(k : ℤ)) < 1 :=
    zpow_lt_one_of_neg₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt) (by omega)
  have hfree : ∀ g ∈ V, ∀ y ∈ Vk, (fun y i => ρ i y) y ∈ FormCongruentOneSet p (sOf p c) k →
      (∀ mu, IsHom p Vk mu → (p : ℤ_[p]) ∣ mu (g * y * g⁻¹) - mu y) → g ∈ Vk := by
    intro g hg y hy hyU hdiv
    have hx1 : ‖A i₀ ⬝ᵥ (fun j => π j y) - 1‖ < 1 := by
      rw [← hsJ y hy]
      exact lt_of_le_of_lt hyU hpk
    exact p1_free p F V Vk h π Ω A l' i₀ k z y g hVo hAbU hC hΩ hT hk hz hA hAz hAz' hl' hVkiff
      hy hx1 hg hdiv
  have hzk : z ∈ Vk := (hVkiff z).2 ⟨hz, fun i hi => by rw [hAz' i hi, map_zero]⟩
  have hzU : (fun y i => ρ i y) z ∈ FormCongruentOneSet p (sOf p c) k := by
    show ‖sOf p c ((fun y i => ρ i y) z) - 1‖ ≤ _
    rw [hsJ z hzk, hAz, sub_self, norm_zero]
    exact (zpow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) _).le
  have hf' : IsInd p f {x | x ∈ Vk ∧ (fun y i => ρ i y) x ∈ FormCongruentOneSet p (sOf p c) k} := by
    have hiff : ∀ x, (x ∈ Vk ∧ (fun y i => ρ i y) x ∈ FormCongruentOneSet p (sOf p c) k) ↔ z⁻¹ * x ∈ NN p k V := by
      intro x
      rw [← hS x]
      constructor
      · rintro ⟨hx, hxU⟩
        refine ⟨hx, ?_⟩
        rw [← hsJ x hx]
        exact hxU
      · rintro ⟨hx, hxU⟩
        refine ⟨hx, ?_⟩
        show ‖_ - 1‖ ≤ _
        rw [hsJ x hx]
        exact hxU
    intro x
    exact ⟨fun hx => (hf x).1 ((hiff x).1 hx), fun hx => (hf x).2 (fun h2 => hx ((hiff x).2 h2))⟩
  exact orbit_bound p Q hconj V Vk hWV hVk hnorm hfin (fun y i => ρ i y) hJ hJhom hJsurj
    (fun mu hmu => hCk.2.2 mu hmu) c k hsconj hfree z hzk hzU B hB f hf'

end
end AbsoluteGrothendieck.ScaledProcyclicMoments.P1
