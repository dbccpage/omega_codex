import Gln.AnabelianGeometry.ProPReciprocityLaw.BaseCases.SlowGrowth.Generic
import Gln.AnabelianGeometry.ProPReciprocityLaw.BaseCases.SlowGrowth.Germs
import Gln.AnabelianGeometry.ProPReciprocityLaw.BaseCases.SlowGrowth.Krull
import Gln.AnabelianGeometry.ProPReciprocityLaw.BaseCases.SlowGrowth.Rigidity
import Gln.AnabelianGeometry.ProPReciprocityLaw.BaseCases.SlowGrowth.Schur

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Seeds.Slow
open Matrix Filter MumfordTateTateForms MumfordTateTateForms.LG Comparison
open MvPowerSeries

variable {K₀ : IntermediateField ℚ ℂ} {n g p d e : ℕ} [Fact p.Prime] {Φ : Raw K₀ n g} {ι : ℂ ≃+* ℂ_[p]}
  {r : Option (Fin g) → Φ.ι → IntegersAwayFrom₂ K₀ Φ.b} {y : Fin n → ℂ} {Z : LevelRing.Lin n g}
  {𝓖 : Filter (Fin g → ℂ)} {P Q : (Fin g → ℂ) → ℂ} {M : ℝ} {F : ThetaLaw ℂ_[p] g}
  {U : Φ.ι → MvPowerSeries (Fin g) ℂ_[p]}

theorem exists_theta_quotient (G : IsGoodFibre Φ (ι : ℂ →+* ℂ_[p]) r y Z)
    (hF : IsModel Φ (ι : ℂ →+* ℂ_[p]) r y F U) {h} (hh : IsRegularSeries U h) :
    ∃ e j : ℕ, e + 1 = 2 ^ j ∧ ∃ P ∈ LevelRing.Th Φ y e, ∃ Q ∈ LevelRing.Th Φ y e, Q 0 = 1 ∧
      GaussLE Φ (ι : ℂ →+* ℂ_[p]) r y 1 (fun u => Q u / form Φ r y none u ^ e) ∧
      HasExpansion Φ (ι : ℂ →+* ℂ_[p]) r y (fun u => P u / Q u) h := by
  have key (A : MvPolynomial Φ.ι ℂ_[p]) : ∀ᶠ e in atTop, ∃ s ∈ LevelRing.Th Φ y e,
      HasExpansion Φ (ι : ℂ →+* ℂ_[p]) r y (fun u => s u / form Φ r y none u ^ e)
        (MvPolynomial.aeval U A) := by
    obtain ⟨A, rfl⟩ := MvPolynomial.map_surjective (ι : ℂ →+* ℂ_[p]) ι.surjective A
    filter_upwards [eventually_exists_theta G A] with e ⟨s, hs, E⟩
    exact ⟨s, hs, (G.hasExpansion_eval (hF.hasExpansion_ratio G) A).congr
      (G.eventually_form_ne_zero.mono E)⟩
  obtain ⟨A, B, hB, h1, hAB⟩ := hh
  obtain ⟨j, hj⟩ := eventually_atTop.1 ((key A).and (key B))
  have := Nat.lt_two_pow_self (n := j)
  obtain ⟨⟨P, hP, EP⟩, Q, hQ, EQ⟩ := hj (2 ^ j - 1) (by omega)
  have h0 : Q 0 = 1 := by simpa [G.form_zero] using EQ.constantCoeff_eq.symm.trans h1
  refine ⟨_, j, by omega, P, hP, Q, hQ, h0, ⟨_, EQ, hB⟩, ?_⟩
  have E := EP.div EQ (by simp [h0, G.form_zero])
  rw [← hAB, mul_assoc, MvPowerSeries.mul_inv_cancel _ (by rw [h1]; exact one_ne_zero), mul_one] at E
  exact E.congr (G.eventually_form_ne_zero.mono fun u hu => div_div_div_cancel_right₀ (pow_ne_zero _ hu) _ _)

theorem eventually_double_le (G : IsGoodFibre Φ (ι : ℂ →+* ℂ_[p]) r y Z)
    (hF : IsModel Φ (ι : ℂ →+* ℂ_[p]) r y F U) (h𝓖 : IsGenericFilter Φ (ι : ℂ →+* ℂ_[p]) y 𝓖)
    (hP : P ∈ LevelRing.Th Φ y e) (hQ : Q ∈ LevelRing.Th Φ y e) (h0 : Q 0 = 1) {a}
    (h1 : GaussLE Φ (ι : ℂ →+* ℂ_[p]) r y 1 fun u => Q u / form Φ r y none u ^ e)
    (H : GaussLE Φ (ι : ℂ →+* ℂ_[p]) r y M
      fun u => secondKind Φ r y a P Q (u + u) - 2 * secondKind Φ r y a P Q u) :
    ∀ᶠ u in 𝓖, ‖ι (secondKind Φ r y a P Q (u + u) - 2 * secondKind Φ r y a P Q u)‖ ≤ M := by
  have hϑ := form_mem_theta G none
  have m {d s s'} (hs : s ∈ LevelRing.Th Φ y d) (hs' : s' ∈ LevelRing.Th Φ y d) :=
    mul_mem_theta (double_mem_theta hs) hs'
  let T u := form Φ r y none (u + u) * form Φ r y none u * (Q (u + u) * Q u)
  let E := 4 * 1 + 1 + (4 * e + e)
  have hT : T ∈ LevelRing.Th Φ y E := mul_mem_theta (m hϑ hϑ) (m hQ hQ)
  have T0 : T 0 = 1 := by simp [T, h0, G.form_zero]
  have Tne : ∀ᶠ u in nhds 0, T u ≠ 0 := (hT.1 0).continuousAt.eventually_ne (by simp [T0])
  obtain ⟨N, hN, eq⟩ : ∃ N ∈ LevelRing.Th Φ y E, ∀ u, T u ≠ 0 →
      T u * (secondKind Φ r y a P Q (u + u) - 2 * secondKind Φ r y a P Q u) = N u := by
    refine ⟨_, sub_mem_theta
      (const_mul_mem_theta 2⁻¹ (mul_mem_theta (wronskian_mem_theta (double_mem_theta hϑ) hϑ a) (m hQ hQ)))
      (mul_mem_theta (m hϑ hϑ) (sub_mem_theta (m hP hQ) (const_mul_mem_theta 2 (m hQ hP)))),
      fun u hu => ?_⟩
    simp only [T, mul_ne_zero_iff] at hu
    obtain ⟨⟨_, _⟩, _, _⟩ := hu
    simp only [T, secondKind, fderiv_double hϑ.1]
    push_cast
    field_simp
    ring
  have T1 : GaussLE Φ (ι : ℂ →+* ℂ_[p]) r y 1 fun u => T u / form Φ r y none u ^ E := by
    refine ((((GaussLE.form_double G hF).pow (e + 1)).mul (h1.double G hF)).mul h1).congr
      (Tne.mono fun u hu => ?_)
    simp only [T, mul_ne_zero_iff] at hu
    obtain ⟨⟨_, _⟩, -⟩ := hu
    simp only [T, E, div_pow]
    field_simp
    ring
  have N1 : GaussLE Φ (ι : ℂ →+* ℂ_[p]) r y M fun u => N u / form Φ r y none u ^ E :=
    (T1.mul H).congr (Tne.mono fun u hu => by rw [div_mul_eq_mul_div, eq u hu])
  filter_upwards [(T1.eventually (gaussNormBound p) G hF h𝓖 hT).2 rfl T0,
    (N1.eventually (gaussNormBound p) G hF h𝓖 hN).1] with u h1 h2
  rwa [← eq u fun h => by simp [h] at h1, ← div_mul_eq_mul_div, map_mul, norm_mul, h1, one_mul] at h2

end Slow

open Slow MumfordTateTateForms Comparison MvPowerSeries in
theorem integralsIndependent (p : ℕ) [Fact p.Prime] : IntegralsIndependent p := by
  intro K₀ n g Φ ι r y Z G F U hF
  refine ⟨1, fun c h M hh hd hδ => ?_⟩
  obtain ⟨c, rfl⟩ := ι.surjective.comp_left c
  obtain ⟨𝓖, h𝓖⟩ := genericFilterExists p _ _ _ Φ ι r y Z G
  obtain ⟨e, j, he, P, hP, Q, hQ, h0, h1, Eh⟩ := exists_theta_quotient G hF hh
  have hM : 0 ≤ M := (norm_nonneg _).trans (hδ 0)
  simp only [Fin.sum_univ_add, ThetaLaw.quasiLog, Fin.append_left, Fin.append_right,
    Function.comp_apply] at hd hδ
  have E := ((G.hasExpansion_sum .univ fun k => (hF.hasExpansion_log G k).const_mul (c (.castAdd g k))).add
    (G.hasExpansion_sum .univ fun k => (hF.hasExpansion_zeta G k).const_mul (c (.natAdd g k)))).sub Eh
  have B := boundedBy_diagonal hδ
  rw [subst_coboundary hF] at B
  have R := rigidity (schurRelation p) _ _ _ Φ ι r y Z G 𝓖 e j (fun k => c (.natAdd g k)) M h𝓖 he P hP
    Q hQ h0 ?unit (eventually_double_le G hF h𝓖 hP hQ h0 h1
      ⟨_, (((hasExpansion_double G hF E).sub E).sub E).congr (.of_forall fun u => ?double), B⟩)
  case unit =>
    filter_upwards [(h1.eventually (gaussNormBound p) G hF h𝓖 hQ).2 rfl h0, eventually_norm_form G h𝓖]
      with u h1 h2
    rw [← h2]
    exact eq_of_div_eq_one (by simpa using h1)
  case double =>
    simp only [secondKind, fderiv_eq_sum, Finset.sum_div, mul_div_assoc, Pi.add_apply, mul_add,
      Finset.sum_add_distrib]
    ring
  rw [one_mul, pi_norm_le_iff_of_nonneg hM]
  refine Fin.addCases (fun k => ?_) fun k => (R k).1
  have N := Series.isBound_norm ℂ_[p] ℂ_[p]
  have hζ (a) : ‖ι (c (.natAdd g a)) * constantCoeff (pderiv k (F.zeta a))‖ ≤ M := by
    have := N.mul (R a).1 (hF.isOver_top.pderiv_mem (.natAdd g a) k 0).2
    rwa [ThetaLaw.quasiLog, Fin.append_right, mul_one] at this
  have := N.sub (N.add (hd k 0) (R k).2) (N.sum (s := .univ) hM fun a _ => hζ a)
  simpa [constantCoeff_pderiv_log hF, constantCoeff_pderiv_eq G hF Eh] using this

end MainClauses.AnabelianReciprocity.ProP.Seeds
