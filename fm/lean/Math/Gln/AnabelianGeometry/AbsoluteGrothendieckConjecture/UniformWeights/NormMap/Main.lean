import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.NormMap.InvariantHomomorphisms
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.NormMap.InvariantVectors
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.NormMap.Multiplier
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.NormMap.SurfaceGroupHomomorphisms
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FiniteLevelDuality.Main

namespace AbsoluteGrothendieck.UniformWeights.NormMap₂
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.SecondMomentDistributions.MM
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem nr_main : Nrm_Cut p := by
  intro hp F _ _ _ _ _ _ V W N N' m x _ hVo hIdx hm hNW hNN' hN'V hnorm hSQ1 hSQ2 hN'W hH hxV hxW
  obtain ⟨hWV, ch, -, -, hiff⟩ := id hIdx
  have hWo := nr_idx_open p hVo hIdx
  have : CompactSpace W := nr_compact hWo
  obtain ⟨Γ, _, _, _, _, _, _, π, a, b, hQ, hS0⟩ := hSQ1
  obtain ⟨Γ₂, _, _, _, _, _, _, π₂, a₂, b₂, hQ₂, hS₂0⟩ := hSQ2
  have hp3 : 3 ≤ p := by have := (Fact.out : p.Prime).two_le; omega
  have hS : SurfSys p ⊤ (1 + p * m) a b := ⟨by nlinarith, hS0.1, hS0.2⟩
  have hS₂ : SurfSys p ⊤ (1 + m) a₂ b₂ := ⟨by omega, hS₂0.1, hS₂0.2⟩
  obtain ⟨E, hE⟩ := nr_lift_ex hQ a b
  have hEW : ∀ j, (E j : F) ∈ W := fun j => (E j).2
  have hX : nr_Ext p W N (fun j => (E j : F)) := fun l l' hl hl' he => nr_ext p hQ hS hE hl hl' he
  choose ℓ hℓ hℓE using fun i => nr_exist p hQ hNW hS hE (fun j => if j = i then (1 : ℤ_[p]) else 0)
  have hW : ∀ k : ℕ, ∀ y ∈ W, x ^ k * y * (x ^ k)⁻¹ ∈ W := fun k y hy =>
    nr_norm p ch hiff (V.pow_mem hxV k) hWV hy
  have hN : ∀ k : ℕ, ∀ y ∈ N, x ^ k * y * (x ^ k)⁻¹ ∈ N := fun k y hy =>
    hnorm _ (V.pow_mem hxV k) y hy
  have hxp : x ^ p ∈ W := pow_prime_mem_of_mem p ch hiff hxV
  have hXp : nr_X p ℓ (fun j => (E j : F)) x ^ p = 1 := nr_X_pow_p p hℓ hℓE hX hEW hW hN hxp
  have hW1 : ∀ y ∈ W, x * y * x⁻¹ ∈ W := by simpa using hW 1
  have hN1 : ∀ y ∈ N, x * y * x⁻¹ ∈ N := by simpa using hN 1
  obtain ⟨y, hy⟩ := om_conjPullback_eq_mul p hQ hS hE hW1 hN1
  have hXinv0 : ∀ u v, stdAlternatingForm p _ (nr_X p ℓ (fun j => (E j : F)) x u) (nr_X p ℓ (fun j => (E j : F)) x v) =
      y * stdAlternatingForm p _ u v := by
    intro u v
    have e := hy _ _ (nr_of_hom p hℓ u) (nr_of_hom p hℓ v)
    rw [← om_coordinates_eq_om, ← om_coordinates_eq_om, ← conjOperator_coordinates p hℓ hℓE hX hEW hW hN (nr_of_hom p hℓ u),
      ← conjOperator_coordinates p hℓ hℓE hX hEW hW hN (nr_of_hom p hℓ v)] at e
    simp only [nr_of_E p hℓE] at e
    exact e
  have hXinv := nr_unit p hp _ (stdAlternatingForm p _) y hXinv0 hXp (stdAlternatingForm_single_single p (1 + p * m) ⟨0, by omega⟩)
  have hρQ := nr_res_quo p ch hiff hWV hQ₂ hN'V hN'W
  choose μ hμ hμE using fun k => nr_exist_top p hS₂ (fun j => if j = k then (1 : ℤ_[p]) else 0)
  have hX₂ := nr_ext_top p hS₂
  have hNN2 : N ≤ N' ⊓ W := fun y hy => ⟨hNN' hy, hNW hy⟩
  have hfix : ∀ l : F → ℤ_[p], IsContinuousHomKilling p W N l → (∀ y ∈ W, l (x * y * x⁻¹) = l y) →
      ∃ m : Γ₂ → ℤ_[p], IsContinuousHomKilling p ⊤ ⊥ m ∧ ∀ w : W, l w = m (nr_res hWV π₂ w) := by
    intro l hl hinv
    obtain ⟨m, hm, hmw⟩ := nr_desc p ch hiff hWV hQ₂ hN'V hN'W hl.1
      (nr_kill p ch hiff hWV hl hNW hxV hxW hinv hH)
    exact ⟨m, ⟨hm, fun y hy => by rw [Subgroup.mem_bot] at hy; rw [hy]; exact isHom_map_one₂ p hm⟩, hmw⟩
  have hρx : ∀ w : W, ∀ h : x * w * x⁻¹ ∈ W, nr_res hWV π₂ ⟨x * w * x⁻¹, h⟩ =
      π₂ ⟨x, hxV⟩ * nr_res hWV π₂ w * (π₂ ⟨x, hxV⟩)⁻¹ := by
    intro w h
    rw [nr_res_apply, nr_res_apply, ← map_inv, ← map_mul, ← map_mul]
    rfl
  have hrange : LinearMap.range (nr_Phi p μ (nr_res hWV π₂) (fun j => (E j : F)) hEW) =
      LinearMap.ker (nr_X p ℓ (fun j => (E j : F)) x - 1) :=
    le_antisymm
      (nr_range_le p (hEW := hEW) (hℓ := hℓ) (hE := hℓE) (hX := hX) (hW := hW) (hN := hN) (hμ := hμ)
        (hρ := hρQ) (hNN := hNN2) (hN₂W := inf_le_right) (c := π₂ ⟨x, hxV⟩) (hρx := hρx))
      (nr_ker_le p (hEW := hEW) (hℓ := hℓ) (hE := hℓE) (hX := hX) (hW := hW) (hN := hN) (hμ := hμ)
        (hμE := hμE) (hX₂ := hX₂) (hfix := hfix))
  have hinj : Function.Injective (nr_Phi p μ (nr_res hWV π₂) (fun j => (E j : F)) hEW) :=
    nr_Phi_inj p (hEW := hEW) (hX := hX) (hμ := hμ) (hμE := hμE) (hX₂ := hX₂) (hρ := hρQ)
      (hNN := hNN2) (hN₂W := inf_le_right)
  have hrk : Module.finrank ℤ_[p] (LinearMap.ker (nr_X p ℓ (fun j => (E j : F)) x - 1)) = 2 + 2 * m := by
    rw [← hrange, LinearMap.finrank_range_of_inj hinj, Module.finrank_fin_fun]
    omega
  let Ψ := ((LinearEquiv.ofInjective _ hinj).trans (LinearEquiv.ofEq _ _ hrange)).symm
  have hΨ : ∀ u, ((Ψ.symm u : LinearMap.ker (nr_X p ℓ (fun j => (E j : F)) x - 1)) : Fin _ → ℤ_[p]) =
      nr_Phi p μ (nr_res hWV π₂) (fun j => (E j : F)) hEW u := fun u => rfl
  have hP : nr_res hWV π₂ (List.ofFn fun i => E (Fin.castAdd _ i) * E (Fin.natAdd _ i) *
      (E (Fin.castAdd _ i))⁻¹ * (E (Fin.natAdd _ i))⁻¹).prod = 1 := by
    rw [nr_res_apply]
    exact (hQ₂.2.2 _).mpr (hNN' (prod_commutators_lift_mem p hQ hS hE))
  obtain ⟨δ, hδ⟩ := om_pullback_eq_mul p (nr_res hWV π₂) hS₂ E hP
  have hrel : ∀ s t : LinearMap.ker (nr_X p ℓ (fun j => (E j : F)) x - 1),
      stdAlternatingForm p (1 + p * m) (s : Fin ((1 + p * m) + (1 + p * m)) → ℤ_[p]) (t : Fin ((1 + p * m) + (1 + p * m)) → ℤ_[p]) = δ * ((stdAlternatingForm p (1 + m)).compl₁₂ Ψ.toLinearMap Ψ.toLinearMap) s t := by
    intro s t
    rw [LinearMap.compl₁₂_apply]
    simp only [LinearEquiv.coe_coe]
    obtain ⟨u, rfl⟩ := Ψ.symm.surjective s
    obtain ⟨u', rfl⟩ := Ψ.symm.surjective t
    rw [Ψ.apply_symm_apply, Ψ.apply_symm_apply, hΨ, hΨ, nr_Phi_up, nr_Phi_up, om_coordinates_eq_om,
      hδ _ _ (nr_of_hom p hμ _).1 (nr_of_hom p hμ _).1, om_eq_stdAlternatingForm]
    simp only [nr_of_E p hμE]
  have hEnd := AbsoluteGrothendieck.DualityKoszulLatticeNorm.automorphism_norm_maps_lattice_to_prime_smul p ((1 + p * m) + (1 + p * m)) (2 * m) (nr_X p ℓ (fun j => (E j : F)) x)
    (stdAlternatingForm p _) δ ((stdAlternatingForm p (1 + m)).compl₁₂ Ψ.toLinearMap Ψ.toLinearMap) hXp (by ring) hrk
    (stdAlternatingForm_bijective p _) hXinv (stdAlternatingForm_self p _) (nr_bij_compl p _ (stdAlternatingForm_bijective p _) Ψ) hrel
  refine ⟨fun l hl z hz => ?_, ?_⟩
  · obtain ⟨bb, hbb⟩ := hEnd (fun j => l (E j))
    rw [LinearMap.sum_apply] at hbb
    have e1 : ∀ i ∈ Finset.range p, l (x ^ i * z * (x ^ i)⁻¹) =
        nr_of p ℓ ((nr_X p ℓ (fun j => (E j : F)) x ^ i) (fun j => l (E j))) z := by
      intro i _
      rw [conjOperator_pow_coordinates p hℓ hℓE hX hEW hW hN i hl]
      exact nr_rep p hℓ hℓE hX (isContinuousHomKilling_conjPullback p (hW i) (hN i) hl) z hz
    rw [Finset.sum_congr rfl e1, nr_of_sum, hbb, nr_of_smul]
    exact dvd_mul_right _ _
  · by_contra hcon
    push Not at hcon
    have hX1 : nr_X p ℓ (fun j => (E j : F)) x - 1 = 0 := by
      apply LinearMap.ext
      intro v
      rw [LinearMap.sub_apply, Module.End.one_apply, LinearMap.zero_apply, sub_eq_zero]
      have hl := nr_of_hom p hℓ v
      have hcv : (fun j => nr_of p ℓ v (E j)) = v := funext fun j => nr_of_E p hℓE v j
      have h2 := conjOperator_coordinates p hℓ hℓE hX hEW hW hN hl
      rw [hcv] at h2
      rw [h2]
      funext j
      rw [← congrFun hcv j]
      exact hcon _ hl _ (hEW j)
    rw [hX1, LinearMap.ker_zero, finrank_top, Module.finrank_fin_fun] at hrk
    nlinarith

end
end AbsoluteGrothendieck.UniformWeights.NormMap₂
