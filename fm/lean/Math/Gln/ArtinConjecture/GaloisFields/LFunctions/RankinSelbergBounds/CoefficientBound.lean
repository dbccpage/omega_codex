import Gln.ArtinConjecture.GaloisFields.LFunctions.RankinSelbergBounds.EulerProductDecay
set_option autoImplicit false
open NumberField Complex
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.a4b
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.PW

theorem theta_le (c : Consts) (e : ℝ) (he : 0 < e) (hA : 1 / e ≤ c.A) : c.ϑ ≤ e := by
  unfold Consts.ϑ Consts.R
  have hR : (1 / e : ℝ) ≤ ((2 * c.A + 1 : ℕ) : ℝ) ^ 2 + 1 := by
    push_cast; nlinarith
  rw [one_div_le (by positivity) he]
  exact hR

theorem theta_pos (c : Consts) : 0 < c.ϑ := by unfold Consts.ϑ; positivity

theorem rank_le_theta (c : Consts) (r : ℕ) (hr : r ≤ c.R) : c.ϑ ≤ 1 / ((r : ℝ) ^ 2 + 1) := by
  unfold Consts.ϑ
  have : (r : ℝ) ≤ c.R := by exact_mod_cast hr
  exact one_div_le_one_div_of_le (by positivity) (by nlinarith [(Nat.cast_nonneg r : (0 : ℝ) ≤ r)])

theorem one_le_primePowerNorm_places {k : Fld} [NumberField k] [IsCMField k] (p : (places k).P) : (1 : ℝ) ≤ nm p := by
  have := two_le_nm' p; exact_mod_cast (by omega : 1 ≤ nm p)

end ArtinGaloisProofs.a4b

open ArtinGaloisProofs.a4b ArtinGalois.AW.Places in
theorem ArtinGalois.PW.continuationOfExponentData_holds : ArtinGalois.PW.ContinuationOfExponentData := by
  unfold ArtinGalois.PW.ContinuationOfExponentData ArtinGalois.PW.ContinuationAndSummability
  intro hMS hMSB _ _ _ _ _ hL1D _ _ _ k k' L K _ _ _ _ hS T hBase
  obtain ⟨θ, hθ, hθb⟩ := hMSB K T.B T.sph
  have hθ'b : ∀ (w : RamanujanSelberg.Pl K) (a : Multiset ℂ), RamanujanSelberg.Sat w T.B.φ a → ∀ z ∈ a,
      ‖z‖ ≤ (Ideal.absNorm w.asIdeal : ℝ) ^ (max θ 0) := fun w a ha z hz => by
    have h1 : (1 : ℝ) ≤ Ideal.absNorm w.asIdeal := by
      have := ArtinGaloisProofs.PlaceNormCount.two_le_absNorm w; exact_mod_cast (by omega : 1 ≤ Ideal.absNorm w.asIdeal)
    exact (hθb w a ha z hz).trans (Real.rpow_le_rpow_of_exponent_le h1 (le_max_left _ _))
  obtain ⟨Kφ, hKφ0, hKφ⟩ := phi_le T (max θ 0) hθ'b
  have he : 0 < 1 / 2 - max θ 0 := by
    rcases le_total θ 0 with h | h
    · rw [max_eq_right h]; norm_num
    · rw [max_eq_left h]; linarith
  refine ⟨⌈1 / (1 / 2 - max θ 0)⌉₊, fun A hA => ⟨1, le_rfl, fun C₁ Tw n gc Dt => ?_⟩⟩
  intro W c
  have hϑe : c.ϑ ≤ 1 / 2 - max θ 0 := theta_le c _ he (Nat.ceil_le.1 hA)
  have hϑ0 := theta_pos c
  obtain ⟨C, hC⟩ := hL1D k k' L K hS T gc hBase c.R
  obtain ⟨K₁, hK₁⟩ := hC Tw n 1 le_rfl
  refine ⟨⟨max (c.R : ℝ) Kφ, fun π hπ p => ?_, fun p => ?_⟩, fun π π' hπ hπ' => ?_, fun π hπ => ?_,
    fun π π' hπ hπ' z hz => ?_⟩
  ·
    have h1 := norm_formCoefficient_le_of_isNormalizedForm hMS π.out.1 π.out.2 p
    have hn : (π.out.1.n : ℝ) ≤ c.R := by exact_mod_cast hπ
    have hx : (nm p : ℝ) ^ (-(1 / ((π.out.1.n : ℝ) ^ 2 + 1))) ≤ (nm p : ℝ) ^ (-c.ϑ) :=
      Real.rpow_le_rpow_of_exponent_le (one_le_primePowerNorm_places p) (neg_le_neg (rank_le_theta c _ hπ))
    show ‖normalizedPowerSumDatum π.out.1 p‖ ≤ _
    refine h1.trans (mul_le_mul (hn.trans (le_max_left _ _)) hx (by positivity) (by positivity))
  ·
    refine (hKφ p).trans (mul_le_mul (le_max_right _ _) ?_ (by positivity) (by positivity))
    exact Real.rpow_le_rpow_of_exponent_le (one_le_primePowerNorm_places p) (neg_le_neg hϑe)
  ·
    obtain ⟨g, hg, -⟩ := hK₁ π π' hπ hπ'
    refine (continuedRankinSelberg_holomorphic_and_eq T Tw n gc Dt π π' g hg).1.mono fun z hz => ?_
    have hz' : -c.ϑ ≤ z.re := hz
    show -2 / ((max ((base T).rank π) ((base T).rank π') : ℝ) ^ 2 + 1) < z.re
    have hr : (max ((base T).rank π) ((base T).rank π') : ℝ) ≤ c.R := by exact_mod_cast max_le hπ hπ'
    have h2 : c.ϑ < 2 / ((max ((base T).rank π) ((base T).rank π') : ℝ) ^ 2 + 1) := by
      have := rank_le_theta c (max ((base T).rank π) ((base T).rank π')) (max_le hπ hπ')
      push_cast at this
      have hp : (0 : ℝ) < 1 / ((max ((base T).rank π) ((base T).rank π') : ℝ) ^ 2 + 1) := by positivity
      linarith [show 2 / ((max ((base T).rank π) ((base T).rank π') : ℝ) ^ 2 + 1) =
        2 * (1 / ((max ((base T).rank π) ((base T).rank π') : ℝ) ^ 2 + 1)) by ring]
    rw [neg_div]
    linarith
  ·
    obtain ⟨g, hg, -⟩ := hK₁ π π hπ hπ
    refine summable_norm_sh_dat_sq T Tw n gc π (π.out.1.n) (fun p => ?_) g hg
    have h1 := norm_formCoefficient_le_of_isNormalizedForm hMS π.out.1 π.out.2 p
    have hx : (nm p : ℝ) ^ (-(1 / ((π.out.1.n : ℝ) ^ 2 + 1))) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (one_le_primePowerNorm_places p) (by have : (0 : ℝ) < 1 / ((π.out.1.n : ℝ) ^ 2 + 1) := by positivity
                                                                                linarith)
    show ‖normalizedPowerSumDatum π.out.1 p‖ ≤ _
    exact h1.trans (mul_le_of_le_one_right (by positivity) hx)
  ·
    obtain ⟨g, hg, -⟩ := hK₁ π π' hπ hπ'
    exact DL_eq_of_DD_eq W π π' _ (continuedRankinSelberg_holomorphic_and_eq T Tw n gc Dt π π' g hg).2 z hz
