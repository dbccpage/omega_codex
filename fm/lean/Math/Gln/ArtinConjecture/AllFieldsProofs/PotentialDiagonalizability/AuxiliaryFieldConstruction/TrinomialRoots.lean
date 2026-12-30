import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.AuxiliaryFieldConstruction.Defs
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.TrinomialRootField
open Polynomial PadicHodge PadicHodge.G
variable {p : ℕ} [Fact p.Prime]

theorem root_norm_le {N : ℕ} (hN : 0 < N) {α w : PadicAlgCl p} (hα : ‖α‖ ≤ 1)
    (hw : w ^ p ^ N = (p : PadicAlgCl p) * w + α) : ‖w‖ ≤ 1 := by
  have hp : p.Prime := Fact.out
  have h1 : 1 < p ^ N := Nat.one_lt_pow hN.ne' hp.one_lt
  have hp1 : ‖(p : PadicAlgCl p)‖ ≤ 1 := IsUltrametricDist.norm_natCast_le_one _ _
  by_contra! h
  have := IsUltrametricDist.norm_add_le_max ((p : PadicAlgCl p) * w) α
  rw [← hw, norm_pow, norm_mul] at this
  have h2 : ‖w‖ < ‖w‖ ^ p ^ N := by simpa using pow_lt_pow_right₀ h h1
  exact (h2.trans_le this).not_ge (max_le (mul_le_of_le_one_left (norm_nonneg _) hp1) (hα.trans h.le))

theorem exIntN (κ : ℕ) (α : PadicAlgCl p) (hα : ‖α‖ ≤ 1) : ∃ N₀ : ℕ, ∀ N, N₀ ≤ N → ∀ w : PadicAlgCl p,
    w ^ p ^ N = (p : PadicAlgCl p) * w + α →
      ∃ (r : PadicHodge.Ainf p) (d : PadicHodge.BdRPlus p), PadicHodge.G.fD p (w ^ p ^ N) = PadicHodge.aD p r + PadicHodge.G.xiBdRPlus p ^ κ * d := by
  have hp : p.Prime := Fact.out
  obtain ⟨u, hu⟩ := isUnit_p_bdRPlus (p := p)
  have hs : (p : BdRPlus p) * (u⁻¹ : _ˣ) = 1 := by rw [← hu, Units.mul_inv]
  rcases κ with _ | κ
  · exact ⟨0, fun N _ w _ => ⟨0, fD p (w ^ p ^ N), by simp⟩⟩
  obtain ⟨c, r, d, e⟩ := D_bdd (fD p α) (κ + 1)
  refine ⟨(κ + 1) * (c + 2) + 1, fun N hN w hw => ?_⟩
  have hw1 : ‖w‖ ≤ 1 := root_norm_le (by omega) hα hw
  obtain ⟨x, hx⟩ := θ_surj (p := p) ⟨w, (mem_padicComplexInt_iff_norm_le_one₃ _).2 (by rwa [PadicComplex.norm_extends])⟩
  have h2 : ∀ n, ((p : BdRPlus p) * (u⁻¹ : _ˣ)) ^ n = 1 := fun n => by rw [hs, one_pow]
  obtain ⟨z, d', e'⟩ := as_step (aD p) (xi p) _ hs (fun _ => xi_dvd_of_xi_dvd_ainfToBdRPlus) (fun z => (A_unit _).2 (by
    rw [map_sub, map_mul, c0_p, map_one, zero_mul, sub_zero]; exact isUnit_one))
    x r (fD p w) ((u⁻¹ : _ˣ) ^ c * d) c (κ + 1) N (by omega) (by
      have := congrArg (fD p) hw
      simp only [map_add, map_mul, map_pow, map_natCast] at this
      linear_combination this + ((u⁻¹ : _ˣ) : BdRPlus p) ^ c * e - fD p α * h2 c)
    ((thetaBdR_eq_zero_iff_xi_dvd _).1 (by rw [map_sub, thetaBdR_algClosureToBdRPlus, thetaBdR_ainfToBdRPlus, hx, sub_self])) κ (by omega)
  have h3 : (κ + 1) * (c + 1 + 1) ≤ N := by
    have : (κ + 1) * (c + 1 + 1) = (κ + 1) * (c + 2) := rfl
    omega
  obtain ⟨r', d'', e''⟩ := pow_int (aD p) (xi p) _ hs x z (c + 1) (κ + 1) N h3
  obtain ⟨t, ht⟩ : xiBdRPlus p ^ (κ + 1) ∣ fD p w ^ p ^ N - (aD p x + (u⁻¹ : _ˣ) ^ (c + 1) * aD p (xi p * z)) ^ p ^ N :=
    Dvd.dvd.trans ⟨d', by linear_combination e'⟩ (sub_dvd_pow_sub_pow _ _ _)
  exact ⟨r', d'' + t, by rw [map_pow]; linear_combination ht + e''⟩

end ArtinAllFieldsProofs.TrinomialRootField
