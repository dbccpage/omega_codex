import Gln.GaussianModel.FiniteCovers.CostFunction.Markings.InductionInvariants
import Gln.GaussianModel.FiniteCovers.CostFunction.Locality.Main

noncomputable section
namespace FiniteCoverTheory.Cost.Marks
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Motives Set Plane.Band Entropy Filter

variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} [Linear Z] {P : Plane L Z} [P.HasInfinity] (G : Gauss P.c.C) [Fact (G.sites ⊆ P.sitesᶜ)]
  (T : Target P) (a : ℕ)

theorem transfer : ∃ C > 0, ∀ᶠ n : ℕ in atTop, ∀ {Ω S I : Type} [Fintype S] [Nonempty S] [Fintype I] {N : Model G (Ω × S)} {l : Lens Ω (I → DigitLevel a n)}
    {Y c b} {φ : S → I → Z → ℝ} {k : Z → S → I → ℤ} (fine : Fine 2 (n ^ 2 : ℕ) k), NearlyFixedByThinTranslations T (N.restrict .fst) l Y → T.FunctionalBoundedBy c Y → ‖Y‖ ≤ b → 1 ≤ b →
      Fintype.card (S × I) ≤ 2 ^ n ^ 2 → (∀ s i, T.IsPolynomial a (2 ^ n) (φ s i)) →
      (∀ z, T.B.ψ z ≠ 0 → ∀ s i, Below (-160 * n) (2 ^ (-200 * n : ℤ) * k z s i - φ s i z)) →
        T.FunctionalBoundedBy (c + C * b) (shift N (adds l) (fine.1.comp fun k s i => Pi.single origin (k s i)) • Y) := by
  obtain ⟨C, p, main⟩ := T.bounded_gate_smul_of_dist_le a
  obtain ⟨B, hB⟩ := pow_unbounded_of_one_lt C one_lt_two
  refine ⟨C, p, ?_⟩
  filter_upwards [eventually_ge_atTop (B + 2 * a + dim a + 200), (isLittleO_pow_const_const_pow_of_one_lt (R := ℝ) 8 one_lt_two).bound one_pos]
    with n big pow
  intro Ω S I _ _ _ N l Y c b φ k fine firm cheap norm one card poly near
  have sq : 200 * n ≤ n ^ 2 := by nlinarith
  refine main c b (n ^ 2 : ℕ) (2 ^ n) _ Y (S × I) (fun j => φ j.1 j.2) (fun A => N.gate (controlledGate fun s => adds l fun i => (exists_amount n (A (s, i))).choose))
    cheap norm one (Nat.one_le_cast.2 (by omega)) (fine.comp fun k => N.gate (controlledGate fun s => adds l fun i => Pi.single origin (k s i)))
    (by rw [Real.rpow_natCast]; exact_mod_cast card) (one_le_pow₀ one_le_two) (by rw [Real.rpow_natCast]; exact pow_le_pow_right₀ one_le_two (by omega))
    (fun _ => poly ..) (fun _ => N.model_gate_mem_gate _) fun A h step e close => ?_
  have hq := step.map₂ fine.1 fun A k s i => (exists_amount n (A (s, i))).choose - Pi.single origin (k s i)
  rw [show h = shift N (adds l) (step.comp fun A s i => (exists_amount n (A (s, i))).choose) from gate_ext e,
    shift_mul (α := adds l) (β := adds l) N _ (fine.1.comp fun k s i => Pi.single origin (k s i)) hq fun z s => by
      rw [← AddChar.map_add_eq_mul]; congr 1; ext1; simp, mul_smul, dist_gate_smul]
  refine (firm rfl hq fun z o i => prob_not_le_of_forall (by positivity) fun s => ?_).trans ?_
  swap; · rw [zpow_neg, inv_pow]; exact inv_anti₀ (pow_pos (Nat.cast_pos.2 (by omega)) _) (by simpa [← pow_mul] using pow)
  obtain ⟨size, sum⟩ := close z o (s, i)
  have err := (exists_amount n (A z (s, i))).choose_spec
  have size : Below (B + n) (A z (s, i)) := ⟨((pi_norm_le_iff_of_nonempty _).2 size).trans (by grw [hB, two_add]; simp)⟩
  have sum : Below (-(n ^ 2 : ℕ)) (form (T.χ z) (A z (s, i)) - φ s i z) := ⟨by
    rw [Real.rpow_natCast, inv_pow] at sum
    rw [zpow_neg, zpow_natCast, form_apply, sigma_eq_re]; exact (Complex.abs_re_le_norm _).trans sum⟩
  have bound : Below n (φ s i z) := ⟨mod_cast (poly s i).bound z ((mem_target o).2.trans (by simp))⟩
  have tame : Below (2 * a : ℕ) (monom (T.χ z)⁻¹ : Arr a) := ⟨(norm_monom_le (R := 2) (by
    rw [norm_inv]; refine inv_le_of_inv_le₀ two_pos (le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) ?_)
    rw [T.norm (mem_target o).1, Flow.exp]; linarith [Real.add_one_le_exp (Z.pos z), (targetProfileOn_ne_zero.1 o).2.1]) one_le_two).trans_eq (zpow_natCast ..).symm⟩
  have near := near z o s i
  have single : Below (n + 1 + 1) (amount n (Pi.single (origin : Coord a) (k z s i))) := below_of_coord fun c => by
    by_cases h : c = origin
    · exact (near.add bound).congr (by simp [amount_apply, h])
    · simp [amount_apply, h]
  rw [mem_ofPred, map_sub]
  refine ⟨((size.sub err).sub single).congr (by ring), ((sum.sub (tame.mul err).sigma).sub near).congr ?_⟩
  rw [← form_apply, map_sub, map_sub, amount_apply (Pi.single _ _), map_smul, form_single, smul_eq_mul]; ring

end FiniteCoverTheory.Cost.Marks
