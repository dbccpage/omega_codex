import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.ThetaFormalGroup.NearbyVarieties.GaussManinTransports

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Two.Model.Nearby
open Matrix ProP.Family
open ProP.Count (Mat)

variable {ι : ℂ ≃+* ℂ_[2]} {g : ℕ} {Ω Ω' : Mat g ℂ} {ε : ℝ} {t : Transport ι ε Ω Ω'}

theorem recentre_near {r : Option (Fin g) → Quarter g → ℂ} {c : ℂ} {q : Quarter g → ℂ}
    (h : ∀ j, ‖ι (c * r j ⬝ᵥ null Ω - if j = none then 1 else 0)‖ < 1) (hq : ∀ j, ‖ι (c * r j ⬝ᵥ q)‖ ≤ 1) (j) :
    ‖ι (recentre Ω r j ⬝ᵥ q - c * r j ⬝ᵥ q)‖ < 1 := by
  have unit : ‖ι (c * r none ⬝ᵥ null Ω)‖ = 1 := by simpa using norm_eq_of_near (ι := ι) (y := 1) ((h none).trans_eq (by simp))
  obtain ⟨hc, hr⟩ : c ≠ 0 ∧ r none ⬝ᵥ null Ω ≠ 0 := mul_ne_zero_iff.1 fun e => by simp [e] at unit
  have small (i j) (n : ℕ) {x} (e : x = -((c * r i ⬝ᵥ null Ω - if i = none then 1 else 0) * (c * r j ⬝ᵥ q)) /
      (c * r none ⬝ᵥ null Ω) ^ n) : ‖ι x‖ < 1 := by
    rw [e, map_div₀, norm_div, map_pow, norm_pow, unit, one_pow, div_one, map_neg, norm_neg, map_mul, norm_mul]
    exact mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) (h i) (hq j)
  refine near_trans (y := (r none ⬝ᵥ null Ω)⁻¹ * r j ⬝ᵥ q) ?_ (small none j 1 (by simp; field))
  obtain _ | a := j
  · simp [recentre]
  · exact small (some a) none 2 (by simp [recentre]; field)

variable (t) in
def Matches (q q' : Quarter g → ℂ) : Prop :=
  ∀ s, SupLE ι 1 (thetaForm Ω s) → ‖ι (s ⬝ᵥ q)‖ ≤ 1 ∧ ‖ι (t.scalar * s ⬝ᵥ q' - s ⬝ᵥ q)‖ < 1

theorem Matches.norm_le {q q' s} (h : Matches t q q') (hs : SupLE ι 1 (thetaForm Ω s)) :
    ‖ι (t.scalar * s ⬝ᵥ q')‖ ≤ 1 := (norm_le_iff_of_near (h s hs).2.le).2 (h s hs).1

variable (t) in
structure KeepsFibre : Prop where
  regular : t.IsRegular
  integral_iff : ∀ s, SupLE ι 1 (thetaForm Ω' (t.scalar • s)) ↔ SupLE ι 1 (thetaForm Ω s)
  value : ∀ N, Odd N → ∀ m, Matches t (torsionPoint Ω N m) (torsionPoint Ω' N (t.label N *ᵥ m))

namespace KeepsFibre
variable (h : KeepsFibre t) (M : Model ι Ω)
include h

theorem exists_eq_smul {s'} (hs : SupLE ι 1 (thetaForm Ω' s')) : ∃ s, SupLE ι 1 (thetaForm Ω s) ∧ t.scalar • s = s' :=
  have eq := smul_inv_smul₀ h.regular.scalar_ne_zero s'
  ⟨_, (h.integral_iff _).1 (eq.symm ▸ hs), eq⟩

theorem origin (j) : ‖ι (t.scalar * M.r j ⬝ᵥ null Ω' - if j = none then 1 else 0)‖ < 1 := by
  simpa only [mulVec_zero, torsionPoint_zero, ← thetaForm_origin, M.parameters.value] using
    (h.value 1 odd_one 0 _ (M.parameters.integral j)).2

theorem recentre_congr {q q'} (k : Matches t q q') (j) : ‖ι (recentre Ω' M.r j ⬝ᵥ q' - M.r j ⬝ᵥ q)‖ < 1 :=
  near_trans (recentre_near (h.origin M) (fun j => k.norm_le (M.parameters.integral j)) j)
    (k _ (M.parameters.integral j)).2

theorem areParameters (basis : FormsAreBasis) {v v' : Fin g → Fin (g + g) → ℂ}
    (dual : ∀ a k, M.r (some a) ⬝ᵥ tangent Ω (v k) = (1 : Mat g ℂ) a k)
    (deriv : ∀ k, Matches t (tangent Ω (v k)) (tangent Ω' (v' k))) : AreParameters ι Ω' (recentre Ω' M.r) where
  value j := by
    have ne : M.r none ⬝ᵥ null Ω' ≠ 0 := fun e => by simpa [e] using h.origin M none
    rw [thetaForm_origin]
    cases j <;> simp [recentre, ne]
  even := by
    rw [recentre, map_smul]
    exact (even_of_even basis M.isPeriodMatrix t.isPeriodMatrix M.parameters.even).const_smul _
  integral j x := by
    have le (j) := (h.integral_iff _).2 (M.parameters.integral j) x
    simp only [thetaForm_toComplex, smul_dotProduct] at le ⊢
    exact (norm_le_iff_of_near (recentre_near (h.origin M) le j).le).2 (le j)
  span s' hs' _ := by
    obtain ⟨s, hs, rfl⟩ := h.exists_eq_smul hs'
    refine exists_fderiv_eq_zero (v := v') t.isPeriodMatrix (fun a k => ?_) fun k => ?_
    · exact dual a k ▸ h.recentre_congr M (deriv k) _
    · simpa only [smul_dotProduct] using! (deriv k).norm_le hs

theorem represents (congruences : CongruencesRepresent ι) {M' : Model ι Ω'} (hr : M'.r = recentre Ω' M.r)
    {l : ℕ} [hp : Fact l.Prime] (hl : l ≠ 2) :
    M.Represents M' (t.tate l) MvPowerSeries.X ∧ M'.Represents M (t.tate l)⁻¹ MvPowerSeries.X := by
  have odd (a : ℕ) : Odd (l ^ a) := (hp.out.odd_of_ne_two hl).pow
  choose c hc eq using fun a (x : Fin (g + g) → ℤ_[l]) => exists_unit_of_congr ι t.isPeriodMatrix (odd a)
    (m := t.label (l ^ a) *ᵥ fun i => (PadicInt.toZModPow a (x i)).val)
    (m' := fun i => (PadicInt.toZModPow a ((t.tate l *ᵥ x) i)).val) fun i => by
      rw [RingHom.map_mulVec, h.regular.map_tate_of_ne_two l hl]
      simp [mulVec, dotProduct]
  let R (s s') : Prop := ∀ a x,
    ‖ι (thetaForm Ω s (labelPoint a x) - c a x * thetaForm Ω' s' (labelPoint a (t.tate l *ᵥ x)))‖ < 1
  have parameters (j) : R (M.r j) (M'.r j) := fun a x => by
    rw [thetaForm_labelPoint, thetaForm_labelPoint, ← eq, near_symm, hr]
    exact h.recentre_congr M (h.value _ (odd a) _) j
  have forms {s} (hs : SupLE ι 1 (thetaForm Ω s)) : R s (t.scalar • s) := fun a x => by
    rw [thetaForm_labelPoint, thetaForm_labelPoint, ← eq, near_symm, smul_dotProduct]
    exact (h.value _ (odd a) _ s hs).2
  have symm {s s'} (k : R s s') (a x) : ‖ι (thetaForm Ω' s' (labelPoint a x) -
      (c a ((t.tate l)⁻¹ *ᵥ x))⁻¹ * thetaForm Ω s (labelPoint a ((t.tate l)⁻¹ *ᵥ x)))‖ < 1 := by
    have ne (y) : c a y ≠ 0 := fun e => by simpa [e] using hc a y
    rw [near_symm, inv_mul_eq_div, div_sub' (ne _), map_div₀, norm_div, hc, div_one]
    simpa only [mulVec_mulVec, mul_nonsing_inv _ (isUnit_det_tate h.regular hl), one_mulVec] using
      k a ((t.tate l)⁻¹ *ᵥ x)
  refine ⟨congruences g l Ω Ω' M M' _ c hl hc parameters fun s' hs' => ?_,
    congruences g l Ω' Ω M' M _ _ hl (by simp [hc]) (fun j => symm (parameters j))
      fun s hs => ⟨_, (h.integral_iff s).2 hs, symm (forms hs)⟩⟩
  obtain ⟨s, hs, rfl⟩ := h.exists_eq_smul hs'
  exact ⟨s, hs, forms hs⟩

end KeepsFibre

theorem nearbyModelsExist (near : TransportsAreNear ι) (regular : TransportsAreRegular ι) (basis : FormsAreBasis)
    (coordinates : CoordinatesExist ι) (models : ParametersGiveModels ι) (congruences : CongruencesRepresent ι) :
    NearbyModelsExist ι := by
  intro g Ω M hg
  have hΩ := M.isPeriodMatrix
  have H := coordinates g Ω hΩ M.good
  obtain ⟨C, pos, hC⟩ := exists_coeff_le basis hΩ H
  obtain ⟨δ, hδ, small⟩ := exists_pos_mul_lt one_pos C
  obtain ⟨v, dual, integral⟩ := exists_dual_vectors M
  obtain ⟨ε₁, pos₁, h₁⟩ := goodReductionIsOpenAtTwo_of_transportsAreNear_of_regular near regular g Ω hg hΩ M.good
  obtain ⟨ε₂, pos₂, h₂⟩ := exists_isNear v near regular hg hΩ hδ
  refine ⟨min ε₁ ε₂, lt_min pos₁ pos₂, fun ε le Ω' t => ?_⟩
  have good := h₁ Ω' (t.mono (le_min_iff.1 le).1)
  have h := h₂ ε (le_min_iff.1 le).2 Ω' t
  have close {s q q' : Quarter g → ℂ} (hs : SupLE ι 1 (thetaForm Ω s)) (k : ∀ β, ‖ι (t.scalar * q' β - q β)‖ ≤ δ) :
      ‖ι (t.scalar * s ⬝ᵥ q' - s ⬝ᵥ q)‖ < 1 :=
    (dotProduct_near (by positivity) (hC s 1 hs) k).trans_lt (by rwa [one_mul])
  have keeps : KeepsFibre t := ⟨h.regular, h.integral_iff hΩ H (coordinates g Ω' t.isPeriodMatrix good) hC hδ small,
    fun N hN m s hs => ⟨(supLE_iff_forall_torsionPoint hΩ H).1 hs N hN m, close hs (h.value N hN m)⟩⟩
  obtain ⟨M', hr⟩ := models g Ω' _ t.isPeriodMatrix good
    (keeps.areParameters M basis dual fun k s hs => ⟨integral s hs k, close hs (h.deriv k)⟩)
  exact ⟨M', hr, fun l _ => keeps.represents M congruences hr⟩

end MainClauses.AnabelianReciprocity.ProP.Two.Model.Nearby
