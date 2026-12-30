import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HomologyCharacter.AxSenTate.AlgebraicApproximation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HomologyCharacter.AxSenTate.ApproximateEigenvector
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.InertiaProjectivity.FixedFieldValuation.Discreteness
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.InertiaProjectivity.FixedFieldValuation.ResidueRootsOfUnity

namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.Adm
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
noncomputable section
variable {p : ℕ} [hp : Fact p.Prime]

theorem adm_res (σ : padicInertiaSubgroup p) (z : PadicAlgCl p) (hz : ‖z‖ = 1) : ‖(σ : padicAbsGaloisGroup p) z - z‖ < 1 := by
  obtain ⟨u, hu, hzu⟩ := AbsoluteGrothendieck.InertiaProjectiveLifting.Disc.exists_primeToPRootOfUnity_norm_sub_lt_one p z hz
  have h1 : (σ : padicAbsGaloisGroup p) u = u := padicInertiaSubgroup_fix_K0 σ u (IntermediateField.subset_adjoin _ _ hu)
  have e : (σ : padicAbsGaloisGroup p) z - z = (σ : padicAbsGaloisGroup p) (z - u) - (z - u) := by
    rw [map_sub, h1]; ring
  rw [e]
  exact adm_sub_lt (by rwa [isom_bar]) hzu

theorem adm_disc (S : Subgroup (padicInertiaSubgroup p)) (hS : IsOpen (S : Set (padicInertiaSubgroup p))) :
    ∃ r : ℝ, r < 1 ∧ ∀ y ∈ AbsoluteGrothendieck.InertiaProjectiveLifting.InertiaFixedElements₂ p S, ‖y‖ < 1 → ‖y‖ ≤ r := by
  obtain ⟨π, -, h0, h1, h⟩ := AbsoluteGrothendieck.InertiaProjectiveLifting.Disc.existsUniformizerFixedField_holds p S hS
  refine ⟨‖π‖, h1, fun y hy hy1 => ?_⟩
  rcases eq_or_ne y 0 with rfl | hy0
  · simp
  obtain ⟨n, hn⟩ := h y hy hy0
  rw [hn] at hy1 ⊢
  have hn0 : 0 < n := (zpow_lt_one_iff_right_of_lt_one₀ h0 h1).1 hy1
  have h2 := zpow_le_zpow_right_of_le_one₀ h0 h1.le (show (1 : ℤ) ≤ n from hn0)
  rwa [zpow_one] at h2

theorem adm_small {a : ℤ_[p]} (h : (p : ℤ_[p]) ^ 3 ∣ a) : ‖a‖ * (p : ℝ) ^ 2 < 1 := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  have h1 := adm_norm_of_dvd h
  rw [norm_pow, PadicInt.norm_p] at h1
  refine (mul_le_mul_of_nonneg_right h1 (by positivity)).trans_lt ?_
  have e : (p : ℝ)⁻¹ ^ 3 * (p : ℝ) ^ 2 = (p : ℝ)⁻¹ := by field_simp
  rw [e]
  exact inv_lt_one_of_one_lt₀ hp1

theorem adm_act {G : Subgroup (padicInertiaSubgroup p)} (σ : G) (x : PadicAlgCl p) :
    σ • x = ((σ : padicInertiaSubgroup p) : padicAbsGaloisGroup p) x := rfl

theorem adm_top {G : Subgroup (padicInertiaSubgroup p)} {η : G →* ℤ_[p]} {c : ℂ_[p]}
    (hG : IsOpen (G : Set (padicInertiaSubgroup p))) (hc0 : c ≠ 0)
    (hc : ∀ σ : G, galoisExtendCompletion ((σ : padicInertiaSubgroup p) : padicAbsGaloisGroup p) c = padicIntToPadicComplex₃ (η σ) * c) (γ : G)
    (hγ : (p : ℤ_[p]) ^ 3 ∣ η γ - 1) : η γ = 1 := by
  by_contra hne
  have h3 : ∀ n : ℕ, (p : ℤ_[p]) ^ 3 ∣ η γ ^ p ^ n - 1 := fun n =>
    hγ.trans (sub_one_dvd_pow_sub_one _ _)
  have h23 : (p : ℤ_[p]) ^ 2 ∣ (p : ℤ_[p]) ^ 3 := pow_dvd_pow _ (by norm_num)
  have h0 := adm_pow_ne (h23.trans hγ) (sub_ne_zero.2 hne)
  have hnorm : ∀ n : ℕ, ‖padicIntToPadicAlgCl₂ (η γ) ^ n - 1‖ = ‖η γ ^ n - 1‖ := fun n => by
    rw [← norm_padicIntToPadicAlgCl, map_sub, map_pow, map_one]
  obtain ⟨r, hr, hd⟩ := adm_disc _ (adm_open hG hc0 hc (h0 0))
  have hiso : ∀ (σ : G) (x : PadicAlgCl p), ‖σ • x‖ = ‖x‖ := fun σ x => by
    rw [adm_act, isom_bar]
  have hres : ∀ (σ : G) (z : PadicAlgCl p), ‖z‖ = 1 → ‖σ • z - z‖ < 1 := fun σ z hz => by
    rw [adm_act]; exact adm_res σ.1 z hz
  have hN : ∀ n : ℕ, γ ^ p ^ n ∈ adm_B η (η γ ^ p ^ n - 1) := fun n => by rw [adm_B_mem, map_pow]
  have hcos : ∀ n : ℕ, adm_Cos (γ ^ p ^ n) (adm_B η (η γ ^ p ^ n - 1))
      (adm_B η (η γ ^ p ^ (n + 1) - 1)) := fun n => by
    have h := adm_B_cos η (δ := γ ^ p ^ n) (by rw [map_pow]; exact h23.trans (h3 n))
    rwa [map_pow, ← pow_mul, ← pow_succ] at h
  have hd0 : ∀ y ∈ adm_F (PadicAlgCl p) (adm_B η (η γ ^ p ^ 0 - 1)), ‖y‖ < 1 → ‖y‖ ≤ r := by
    intro y hy
    refine hd y ?_
    rintro _ ⟨σ, hσ, rfl⟩
    exact (adm_act σ y).symm.trans (adm_mem.1 hy σ hσ)
  have hu : ∀ σ : G, σ • padicIntToPadicAlgCl₂ (η γ) = padicIntToPadicAlgCl₂ (η γ) := fun σ => by rw [adm_act, galois_apply_padicIntToPadicAlgCl]
  have hu1 : ‖padicIntToPadicAlgCl₂ (η γ)‖ ≤ 1 := (norm_padicIntToPadicAlgCl _).trans_le (PadicInt.norm_le_one _)
  have hA : (0 : ℝ) < (p : ℝ) ^ 2 := pow_pos (by exact_mod_cast hp.out.pos) 2
  have huA : ‖padicIntToPadicAlgCl₂ (η γ) - 1‖ * (p : ℝ) ^ 2 < 1 := by
    have h := hnorm 1
    rw [pow_one, pow_one] at h
    rw [h]
    exact adm_small hγ
  have hne1 : ∀ n : ℕ, padicIntToPadicAlgCl₂ (η γ) ^ p ^ n - 1 ≠ 0 := fun n => by
    rw [← norm_ne_zero_iff, hnorm, norm_ne_zero_iff]
    exact h0 n
  refine adm_core (G := fun n => adm_B η (η γ ^ p ^ n - 1)) hp.out adm_norm_p hiso hres
    (fun n => adm_B_normal _ _) hN hcos hr hd0 hu hu1 hA huA hne1 (fun n => ?_)
  rw [hnorm]
  exact adm_eig hc0 hc (h0 n) (adm_small (h3 n)) γ

end
end AbsoluteGrothendieck.CharacterOnH2FromWeights.Adm
