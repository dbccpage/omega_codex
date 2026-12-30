import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.HeckeTranslates.KoizumiFormula
import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.CrystallineComparison.HeatEquation

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Two.Hecke
open Matrix ProP.Family ProP.Reduction.Fock ProP.Reduction.Rosati
open ProP.Count (Mat)
open Forms.Siegel.Theta (e_eq_one_iff e_ne_zero e_congr intCast_comp_mulVec)

namespace Isogeny

variable {g D : ℕ} {Ω Ω' : Mat g ℂ} {M : Mat (g + g) ℤ} {f : (Fin (g + g) → ℝ) → ℂ}

def translate (c : ℚ) (n : Fin (g + g) → ℤ) : Module.End ℂ ((Fin (g + g) → ℝ) → ℂ) :=
  weyl (riemannForm ℚ g) (toReal (c • (Int.cast ∘ n)))

theorem translate_congr {c d : ℚ} {m n : Fin (g + g) → ℤ} (h : ∀ i, c * m i = d * n i) :
    translate c m = translate d n := congrArg (fun a => weyl _ (toReal a)) (funext h)

theorem translate_one (n : Fin (g + g) → ℤ) : translate 1 n = weyl (riemannForm ℚ g) (toReal (Int.cast ∘ n)) := by
  rw [translate, one_smul]

theorem semicharacter_eight_nsmul (n : Fin (g + g) → ℤ) : semicharacter (8 • n) = 1 := by
  rw [← semicharacter_two_nsmul (4 • n), smul_smul]
  rfl

theorem translate_eight (n : Fin (g + g) → ℤ) : translate 8 n = translate 1 (8 • n) := translate_congr (by simp)

theorem translate_eight_theta (n : Fin (g + g) → ℤ) : translate 8 n (theta Ω) = theta Ω := by
  rw [translate_eight, translate_one, weyl_intCast_theta, semicharacter_eight_nsmul, one_smul]

theorem translate_translate {c d : ℚ} (h : c * d = 2) (m n : Fin (g + g) → ℤ) : translate c m (translate d n f) =
    weyl (riemannForm ℚ g) (toReal (c • (Int.cast ∘ m) + d • (Int.cast ∘ n))) f := by
  rw [translate, translate, weyl_weyl, phase_toReal, mulVec_smul, dotProduct_smul, smul_dotProduct,
    riemannForm_intCast, smul_smul, h]
  simp

theorem translate_quarter (b n : Fin (g + g) → ℤ) :
    translate 4⁻¹ (b + 32 • n) (theta Ω) = translate 4⁻¹ b (theta Ω) := by
  conv_rhs => rw [← translate_eight_theta n, translate_translate (by norm_num)]
  exact congrArg (fun a => weyl _ (toReal a) _) (funext fun i => by simp; ring)

variable (g D) in
def latticeTrace : Module.End ℂ ((Fin (g + g) → ℝ) → ℂ) :=
  ∑ m : Fin (g + g) → Fin D, translate 8 fun i => (m i : ℕ)

theorem latticeTrace_quarter (b : Fin (g + g) → ℤ) :
    latticeTrace g D (translate 4⁻¹ b f) = translate 4⁻¹ b (latticeTrace g D f) := by
  simp only [latticeTrace, LinearMap.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [translate_translate (by norm_num), translate_translate (by norm_num), add_comm ((8 : ℚ) • _)]

theorem dvd_eight_mul (hD : Odd D) (k : ℤ) : (D : ℤ) ∣ 8 * k ↔ (D : ℤ) ∣ k :=
  ⟨(Nat.isCoprime_iff_coprime.2 (hD.coprime_two_right.pow_right 3)).dvd_of_dvd_mul_left, (·.mul_left 8)⟩

theorem latticeTrace_translate (hD : Odd D) (k : Fin (g + g) → ℤ) :
    latticeTrace g D (translate (D : ℚ)⁻¹ k (theta Ω)) =
      (if ∀ i, (D : ℤ) ∣ k i then (D : ℂ) ^ (g + g) else 0) • translate (D : ℚ)⁻¹ k (theta Ω) := by
  have : NeZero D := ⟨hD.pos.ne'⟩
  have dvd {k : Fin (g + g) → ℤ} (h : ∀ i, (D : ℤ) ∣ k i) (i) : (D : ℤ) ∣ (k ᵥ* riemannForm ℤ g) i :=
    Finset.dvd_sum (s := .univ) fun j _ => (h j).mul_right (riemannForm ℤ g j i)
  have : (∀ i, (D : ℤ) ∣ k i) ↔ ∀ i, (D : ℤ) ∣ 8 * (k ᵥ* riemannForm ℤ g) i := by
    simp only [dvd_eight_mul hD]
    exact ⟨dvd, fun h => by simpa [riemannForm_mul_riemannForm, vecMul_neg] using dvd h⟩
  rw [if_congr this rfl rfl, ← Koizumi.sum_e_orthogonality_of_characters, Finset.sum_smul, latticeTrace, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [translate_eight, translate_one, translate, weyl_intCast_weyl_theta, semicharacter_eight_nsmul, one_smul,
    smul_dotProduct, riemannForm_intCast, dotProduct_mulVec]
  congr 2
  simp [dotProduct, inv_mul_eq_div, mul_assoc, mul_left_comm _ (8 : ℂ)]

theorem latticeTrace_mem_span (hΩ : IsPeriodMatrix Ω) (hD : Odd D) (hf : f ∈ sections Ω (riemannForm ℚ g))
    (hi : ∀ n, translate 1 (D • n) f = semicharacter (D • n) • f) : latticeTrace g D f ∈ ℂ ∙ theta Ω := by
  have : NeZero D := ⟨hD.pos.ne'⟩
  have hD₀ := NeZero.ne (D : ℚ)
  simp only [translate_one] at hi
  obtain ⟨κ, a, s, c, ha, hc⟩ := exists_sum_eq hΩ hf (N := D * 2) fun n => by
    rw [← intCast_comp_nsmul, mul_smul, hi, smul_comm D, semicharacter_two_nsmul, one_smul]
  have fixed (m) : ProP.Reduction.Fock.shift (D • m) f = f := by
    rw [ProP.Reduction.Fock.shift, LinearMap.smul_apply, mulVec_smul, hi]
    exact inv_smul_smul₀ (e_ne_zero _) _
  rw [← hc, map_sum]
  refine sum_mem fun j hj => ?_
  obtain h₀ | h₀ := eq_or_ne (c j • weyl (riemannForm ℚ g) (toReal (a j)) (theta Ω)) 0
  · rw [h₀, map_zero]
    exact zero_mem _
  obtain ⟨x, hx⟩ := Function.ne_iff.1 h₀
  let u (j) := c j * weyl (riemannForm ℚ g) (toReal (a j)) (theta Ω) x
  have expand (n m) : ∑ j ∈ s, u j * character (a j) (D • m) * character (a j) n = ∑ j ∈ s, u j * character (a j) n := by
    have := congrArg (ProP.Reduction.Fock.shift n · x) (fixed m)
    simp only [← hc, map_sum, LinearMap.map_smul, shift_weyl_theta, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul] at this
    convert this using 2 <;> ring
  have order (m) : character (a j) (D • m) = 1 :=
    (mul_eq_left₀ hx).1 <| linearIndependent_iff'ₛ.1 ((linearIndependent_monoidHom _ ℂ).comp _
      (AddChar.toMonoidHomEquiv.injective.comp ha)) s (fun j => u j * character (a j) (D • m)) u
      (funext fun n => by rw [Finset.sum_apply, Finset.sum_apply]; exact expand n.toAdd m) j hj
  have integral (i) : ∃ l : ℤ, a j i * D = l := by
    have := order (Pi.single i 1)
    rw [← Pi.single_smul, character_single, e_eq_one_iff, nsmul_one] at this
    exact mod_cast this
  choose k hk using integral
  rw [show a j = (D : ℚ)⁻¹ • (Int.cast ∘ k) by ext; simp [← hk, field], ← translate, map_smul,
    latticeTrace_translate hD]
  split_ifs with h
  · choose n hn using h
    rw [translate_congr (d := 1) (n := n) (by simp [hn, hD₀]), translate_one, weyl_intCast_theta]
    repeat apply Submodule.smul_mem
    exact Submodule.mem_span_singleton_self _
  · simp

theorem sum_translate_ne_zero (hΩ : IsPeriodMatrix Ω) (hD : Odd D) {J : Type} [Fintype J]
    (k : J → Fin (g + g) → ℤ) (j₀ : J) (h₀ : k j₀ = 0) : ∑ j, translate (8 / D) (k j) (theta Ω) ≠ 0 := fun h => by
  have hD₀ := hD.pos.ne'
  have (k : Fin (g + g) → ℤ) : latticeTrace g D (translate (8 / D) k (theta Ω)) =
      (if ∀ i, (D : ℤ) ∣ k i then D ^ (g + g) else 0 : ℕ) • theta Ω := by
    rw [translate_congr (d := (D : ℚ)⁻¹) (n := (8 * k ·)) fun i => by push_cast; ring, latticeTrace_translate hD]
    simp only [dvd_eight_mul hD]
    split_ifs with h
    · choose n hn using h
      rw [translate_congr (d := 8) (n := n) fun i => by simp [hn, field], translate_eight_theta]
      norm_cast
    · simp
  obtain ⟨x, hx⟩ := ProP.Reduction.exists_theta_ne_zero hΩ
  replace h := congrArg (latticeTrace g D · x) h
  simp only [map_sum, this, ← Finset.sum_smul, map_zero, Pi.smul_apply, Pi.zero_apply, smul_eq_zero, hx, or_false,
    Finset.sum_eq_zero_iff] at h
  simpa [h₀, hD₀] using h j₀

theorem semicharacter_add_two_nsmul (m n : Fin (g + g) → ℤ) : semicharacter (m + 2 • n) = semicharacter m := by
  refine e_congr (-∑ i : Fin g, (m (i.castAdd g) * n (i.natAdd g) + n (i.castAdd g) * (m + 2 • n) (i.natAdd g))) ?_
  push_cast
  simp only [← Finset.sum_neg_distrib, Finset.sum_div, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by simp; ring

theorem exists_sum_pullback_eq (hM : IsOddSymplectic M D) (hΩ' : IsPeriodMatrix Ω') (hΩ : IsPeriodMatrix Ω)
    (hom : IsHom Ω' Ω M) : ∃ κ ≠ (0 : ℂ), ∀ b, ∑ m : Fin (g + g) → Fin D,
      pullback ((D : ℚ)⁻¹ • M.map (Int.cast : ℤ → ℚ))
        (translate (8 / D) (M *ᵥ fun i => (m i : ℕ)) (translate 4⁻¹ b (theta Ω))) = κ • translate 4⁻¹ b (theta Ω') := by
  have : NeZero D := ⟨hM.odd.pos.ne'⟩
  have hD := NeZero.ne (D : ℚ)
  obtain ⟨K, hK⟩ := hM.congr
  have hMv (n) : M *ᵥ n = D • n + 32 • K *ᵥ n := by rw [hK, add_mulVec, smul_mulVec, smul_mulVec, one_mulVec]
  have section' := pullback_mem_sections (theta_mem_sections hΩ) ((IsRationalHom.of_isHom hom).smul (D : ℚ)⁻¹)
  set R := (D : ℚ)⁻¹ • M.map (Int.cast : ℤ → ℚ) with hR
  have symp : Rᵀ * riemannForm ℚ g * R = riemannForm ℚ g := by
    have := congrArg (Int.castRingHom ℚ).mapMatrix hM.symplectic
    simp only [map_mul, map_nsmul, RingHom.mapMatrix_apply, map_riemannForm, transpose_map] at this
    simp only [hR, transpose_smul, smul_mul_assoc, mul_smul_comm]
    rw [show (Int.cast : ℤ → ℚ) = Int.castRingHom ℚ from rfl, this]
    match_scalars
    field_simp
  have pull (c n f) : translate c n (pullback R f) = pullback R (translate (c / D) (M *ᵥ n) f) := by
    conv_lhs => rw [translate, ← symp, weyl_pullback, ← toReal_mulVec, mulVec_smul]
    rw [translate, intCast_comp_mulVec, div_eq_mul_inv, mul_smul, ← smul_mulVec _ (M.map _)]
  have sum (f) : ∑ m : Fin (g + g) → Fin D, pullback R (translate (8 / D) (M *ᵥ fun i => (m i : ℕ)) f) =
      latticeTrace g D (pullback R f) := by simp only [latticeTrace, LinearMap.sum_apply, pull]
  rw [symp] at section'
  obtain ⟨κ, hκ⟩ := Submodule.mem_span_singleton.1 <| latticeTrace_mem_span hΩ' hM.odd section' fun n => by
    rw [pull, mulVec_smul, translate_congr (d := 1) (n := M *ᵥ n) (by simp [hD]), translate_one,
      weyl_intCast_theta, hMv, ← semicharacter_add_two_nsmul (D • n) (16 • K *ᵥ n), smul_smul]
    rfl
  refine ⟨κ, ?_, fun b => ?_⟩
  · rintro rfl
    refine sum_translate_ne_zero hΩ hM.odd (fun m : Fin (g + g) → Fin D => M *ᵥ fun i => (m i : ℕ)) 0
      (mulVec_zero M) (funext fun x => ?_)
    have unit : IsUnit R := .of_mul_eq_one_right (-riemannForm ℚ g * (Rᵀ * riemannForm ℚ g))
      (by rw [mul_assoc, symp, neg_mul, riemannForm_mul_riemannForm, neg_neg])
    obtain ⟨y, rfl⟩ := mulVec_surjective_iff_isUnit.2 (unit.map (Rat.castHom ℝ).mapMatrix) x
    have := congrFun ((sum _).trans hκ.symm) y
    rw [zero_smul, Finset.sum_apply] at this
    rwa [Finset.sum_apply]
  obtain ⟨w, s, h⟩ : IsCoprime (D : ℤ) 32 := Nat.isCoprime_iff_coprime.2 (hM.odd.coprime_two_right.pow_right 5)
  have hb : D • w • b = b + 32 • -s • b := by linear_combination (norm := module) h • b
  have : pullback R (translate 4⁻¹ b (theta Ω)) = translate 4⁻¹ (D • w • b) (pullback R (theta Ω)) := by
    rw [pull, mulVec_smul, translate_congr (c := 4⁻¹ / D) (d := 4⁻¹) (n := M *ᵥ w • b) fun i => by simp [field],
      hMv, translate_quarter, hb, translate_quarter]
  rw [sum, this, latticeTrace_quarter, ← hκ, map_smul, hb, translate_quarter]

theorem thetaGerm_ofReal (N : ℕ) (m : Fin (g + g) → ℤ) (β : Quarter g) (x : Fin (g + g) → ℝ) :
    thetaGerm Ω N m β (x ·) = translate (8 / N) m (translate 4⁻¹ (fun i => (β i : ℕ)) (theta Ω)) x := by
  have step {F : (Fin (g + g) → ℂ) → ℂ} {f : (Fin (g + g) → ℝ) → ℂ} (h : ∀ x : _ → ℝ, F (x ·) = f x)
      (a : Fin (g + g) → ℂ) (c : ℚ) (n : Fin (g + g) → ℤ) (ha : ∀ i, a i = c * n i) (x : _ → ℝ) :
      complexWeyl a F (x ·) = translate c n f x := by
    rw [translate, weyl_apply, ← h, complexWeyl, phase, map_riemannForm]
    refine congrArg₂ (Complex.exp · * F ·) ?_ (funext fun i => by simp [toReal_apply, ha])
    simp [ProP.Reduction.dotProduct_riemannForm_mulVec, toReal_apply, ha]
    ring
  exact step (step (F := complexTheta Ω) (fun _ => rfl) _ _ _ fun i => by push_cast; ring) _ _ _
    (fun i => by push_cast; ring) x

open Filter Topology in
theorem eq_of_ofReal {d : ℕ} {F G : (Fin d → ℂ) → ℂ} (hF : Differentiable ℂ F) (hG : Differentiable ℂ G)
    (h : ∀ x : Fin d → ℝ, F (x ·) = G (x ·)) (u : Fin d → ℂ) : F u = G u := by
  let L (t : ℂ) (i) : ℂ := (u i).re + (u i).im * t
  have hL : Differentiable ℂ L := by fun_prop
  have real : Tendsto Complex.ofReal (𝓝[≠] 0) (𝓝[≠] 0) :=
    Complex.continuous_ofReal.continuousWithinAt.tendsto_nhdsWithin fun _ => by simp
  have := AnalyticOnNhd.eq_of_frequently_eq (fun t _ => (hF.comp hL).analyticAt t)
    (fun t _ => (hG.comp hL).analyticAt t)
    (real.frequently (.of_forall fun t => by simpa using h fun i => (u i).re + (u i).im * t))
  simpa [L] using congrFun this Complex.I

end Isogeny
open Isogeny

theorem mumfordIsogenyFormula : MumfordIsogenyFormula₂ := by
  intro g D M Ω' Ω hM hΩ' hΩ hom
  obtain ⟨κ, hκ, H⟩ := exists_sum_pullback_eq hM hΩ' hΩ hom
  have entire {Ω : Mat g ℂ} (h : IsPeriodMatrix Ω) (N m β) : Differentiable ℂ (thetaGerm Ω N m β) := fun _ =>
    (Comparison.analyticAt_thetaGerm (Ω := fun _ => Ω) h (fun _ _ => analyticAt_const) analyticAt_id ..).differentiableAt
  refine ⟨κ, hκ, fun β => eq_of_ofReal
    (.fun_sum fun m _ => (entire hΩ _ _ β).comp
      (mulVecLin ((D : ℂ)⁻¹ • M.map (Int.cast : ℤ → ℂ))).toContinuousLinearMap.differentiable)
    ((entire hΩ' 1 0 β).const_mul κ) fun x => ?_⟩
  have := congrFun (H fun i => (β i : ℕ)) x
  rw [Finset.sum_apply] at this
  refine .trans (Finset.sum_congr rfl fun m _ => ?_) (this.trans (congrArg (κ * ·) ?_))
  · rw [pullback, ← thetaGerm_ofReal]
    exact congrArg _ (funext fun i => by simp [mulVec, dotProduct])
  · rw [thetaGerm_ofReal]
    simp [Isogeny.translate]

end MainClauses.AnabelianReciprocity.ProP.Two.Hecke
