import Gln.GaussianModel.FormsAsCovers.FibrePowers.Bands.Units
import Gln.GaussianModel.FormsAsCovers.FibrePowers.Bands.PositivePart
import Gln.GaussianModel.Foundations.Zeros.Main
import Gln.GaussianModel.Foundations.Motives.GaloisCurves.ArithmeticCurve
import Gln.GaussianModel.MaassForms.TwoLegs.Reciprocity.Fibres.Hypotheses
import Gln.GaussianModel.MaassForms.TwoLegs.FixedLeg.ConstantOnOrbits
noncomputable section
namespace FormsAsCovers.Powers.Bands
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Rules Filter Topology MeasureTheory Grand
variable {L L' : Lin} [World L] [Arith L] [World L'] [Sheaves L'] [Places L'] {Z : GaussianFoundations.Flow} {N : Integers.Cover (thetaCode L) Z} (R : Realisation N L')
  {θ θ' : Z → ℝ} {δ ε : ℝ}

local notation "𝔽" => CoverField.of N

variable (N) in
theorem exists_realisation_rich : ∃ (L' : Lin) (_ : World L') (_ : Sheaves L') (_ : Places L') (R : Realisation N L'), (consts R.curve).Rich := by
  obtain ⟨L', _, _, _, R, s⟩ := Maass.Legs.ReciprocityClassField.Fibres.exists_swaps N
  exact ⟨L', _, _, _, R, R.curve.C.ample.packing, s.mono le_rfl fun _ _ _ => R.curve.alg_of_const⟩

theorem exists_spectrum : ∃ S : Zeros.Spectrum Z, S.Gives R.curve.square.energy := by
  obtain ⟨⟨C, box⟩, primes⟩ := Motives.GaloisCurveConstruction.arithmetic R
  obtain ⟨κ, k⟩ := Cross.exists_crosses R.curve.square
  exact (Cross.exists_solved k ⟨|C| + 1, primes.mono fun p h prime => let ⟨v, ℓ, n, l, e⟩ := h prime; ⟨ℓ, n, e, fun j q => by
    simpa using (Cross.orbits_point (R.curve.place v) l).le_atom k (fun _ => l) l.pos q (Cross.weight_of_quadratic (C := R.curve.square) box _)⟩⟩).imp fun _ h => h.gives

abbrev profiles : Submodule ℝ (Z → ℝ) := balanced R.curve.square

theorem dense_profiles {ψ : Z → ℝ} (c : Continuous ψ) (k : HasCompactSupport ψ) (p : 0 < ε) : ∃ θ ∈ profiles R, ∀ z, |θ z - ψ z| ≤ ε * Real.exp (-Z.pos z / 2) :=
  exists_balanced (exists_spectrum R).choose_spec c k p

theorem exists_below {ψ : Z → ℝ} (c : Continuous ψ) (k : HasCompactSupport ψ) (p : 0 < ε) :
    ∃ θ θ', IsTheta R.curve.square θ ∧ IsTheta R.curve.square θ' ∧ ∀ z, θ z - θ' z ∈ Set.Icc (ψ z - ε * Real.exp (-Z.pos z / 2)) (ψ z) :=
  exists_theta_below (exists_spectrum R).choose_spec c k p

theorem HasDiv.le_ht {D} {A : L'.Sub (Unit ⊕ Unit)} (h : HasDiv D A δ) (n : NearIso A ε) (l : 3 * ε ≤ 1) : ((∫ v, |D v|) - δ) / 2 * (1 - 3 * ε) ≤ ht A + δ := by
  obtain ⟨b, i, J, J', j, j', e, h⟩ := h
  have d : ddeg |wide j - wide j'| = ∫ v, |J v - J' v| :=
    integral_congr_ae ((Motives.GaloisCurveConstruction.names_self_value (L := L') (show (Wide L').Div from |wide j - wide j'|)).unique (.self fun v => |J v - J' v|))
  have z : ddeg (wide j - wide j') = 0 := by simp [ddeg_wide_eq_integral, e]
  have t := twist_eq j j' A
  generalize wide j - wide j' = E at *
  rw [← posPart_add_negPart, map_add] at d
  rw [← posPart_sub_negPart E] at z t
  rw [map_sub, sub_eq_zero] at z
  have k : ddeg E⁺ * (rk (A.map .fst) + rk (A.map .snd) - rk A) ≤ ht A + twist J J' A :=
    (Theta.le_ht_of_disjoint (L := Wide L') (posPart_nonneg E) (negPart_nonneg E) z (posPart_inf_negPart_eq_zero E) b).trans_eq (congrArg _ t.symm)
  have ii := j.regular.integrable.sub j'.regular.integrable
  have a := HasDiv.integral_abs_le (f := D) (i.sub ii) ii (by simp)
  simp only [Pi.sub_apply] at a
  have p : 0 ≤ ∫ v, |D v - (J v - J' v)| := by positivity
  have q : 0 ≤ ∫ v, |J v - J' v| := by positivity
  exact (mul_le_mul (by linarith [twist_nonneg j j' e b]) (by linarith [n.1, n.2.1, n.2.2, rk_map_fst_add (R := A), rk_map_snd_add (R := A)])
    (by linarith) (by linarith)).trans (k.trans (by linarith))

variable {R}

theorem Eqn.Cuts.change {e : Eqn R.curve} (h : e.Cuts θ δ) (i : Integrable θ) (i' : Integrable θ') (l : δ + ∫ z, |(θ' - θ) z| ≤ ε) : e.Cuts θ' ε := fun z z' => by
  filter_upwards [h z z', Curve.fine] with y h f
  refine ⟨h.1.mono (le_trans (le_add_of_nonneg_right (by positivity)) l), (h.2.graph f (integrable_carry i ..) (integrable_carry i' ..)).mono ?_⟩
  have e : ∫ σ, |carry z z' θ' σ - carry z z' θ σ| = Z.exp z * ∫ z, |(θ' - θ) z| :=
    .trans (by simp [mass, carry_apply, ← mul_sub, abs_of_pos (Z.exp_pos z)]) (mass_carry (θ := fun z => |(θ' - θ) z|) z z')
  rw [e, ← mul_add]; exact mul_le_mul_of_nonneg_left l (Z.exp_pos z).le

theorem Eqn.IsFor.change {e : Eqn R.curve} (h : e.IsFor θ δ) (i : Integrable θ (both Z)) (i' : Integrable θ' (both Z)) (l : δ + size (θ' - θ) ≤ ε) : e.IsFor θ' ε :=
  have a := integrable_of_both i; have b := integrable_of_both i'; have s := le_size (i'.sub i)
  ⟨h.1.change a.1 b.1 (by linarith [s.1]), h.2.change a.2.2 b.2.2 (by rw [← adj_sub]; linarith [s.2])⟩

theorem Eqn.IsFor.mono {e : Eqn R.curve} (h : e.IsFor θ δ) (l : δ ≤ ε) : e.IsFor θ ε := ⟨h.1.mono l, h.2.mono l⟩

theorem exists_eqns (rich : (consts R.curve).Rich) : ∃ e : ℕ × ℕ → Eqn R.curve, ∀ θ ∈ profiles R, ∃ s, ∀ n : ℕ, ∃ j,
    (e j).IsFor θ (1 / (n + 1)) ∧ max (e j).degree (e j).swap.degree ≤ s := by
  obtain ⟨a, b, m, dense⟩ := exists_dense_matched R.curve.square
  choose e c c' d d' using fun j : ℕ × ℕ => (m j.1).1.null.exists_eqn (m j.1).2.1.null rich (m j.1).2.2.1 (m j.1).2.2.2 (ε := 1 / (j.2 + 1) / 3) (by positivity)
  refine ⟨e, ?_⟩
  rintro _ ⟨θ, θ', h, rfl⟩
  refine ⟨max (mass θ + 4) (comass θ + 4), fun n => ?_⟩
  obtain ⟨j, l, l'⟩ := dense h (1 / (n + 1) / 3) (by positivity)
  have i := h.1.integrable; have i' := h.2.1.integrable; have k := (m j).1.integrable; have k' := (m j).2.1.integrable
  have one : 1 / (n + 1 : ℝ) ≤ 1 := div_le_one_of_le₀ (by simp) (by positivity)
  have near := mass_le_add_size i k
  refine ⟨(j, n), Eqn.IsFor.change ⟨c _, c' _⟩ (k.sub k') (i.sub i') ?_, max_le_max ((d _).trans (by linarith)) ((d' _).trans (by linarith))⟩
  have s := size_add_le (i.sub k) (i'.sub k').neg
  rw [show size (-(θ' - b j)) = size (θ' - b j) by simp only [size, Pi.neg_apply, abs_neg], show θ - a j + -(θ' - b j) = θ - θ' - (a j - b j) by abel] at s
  linarith

theorem exists_units (rich : (consts R.curve).Rich) : ∃ e : profiles R → ℕ → Eqn R.curve, (∀ θ n, (e θ n).IsFor θ (1 / (n + 1))) ∧ ∀ᶠ p in R.ext.copies,
    Volume.IsUnits (𝔽).sqScaling (𝔽).sqSizes (hyperfilter ℕ) (fun θ n => (e θ n).matrix p) ∧ ∀ h ∈ (𝔽).sqSizes, ∀ θ,
      h.matrixSizes.Agree ((hyperfilter ℕ).toFilter ×ˢ (hyperfilter ℕ).toFilter) (fun n => (e θ n.1).matrix p) fun n => (e θ n.2).matrix p := by
  obtain ⟨e, h⟩ := exists_eqns rich
  choose s j near bound using fun θ : profiles R => h θ θ.2
  exact ⟨fun θ n => e (j θ n), near, (obeys rich e).mono fun p o => Obeys.isUnits o (profiles R).subtype.toAddMonoidHom (j := j)
    (fun θ δ q => Nat.hyperfilter_le_atTop ((tendsto_one_div_add_atTop_nhds_zero_nat.eventually_le_const q).mono fun n => (near θ n).mono))
    fun θ => ⟨_, .of_forall (bound θ)⟩⟩

instance instNeBotCopyCopiesExt : R.ext.copies.NeBot := R.ext.neBot_copies R.keeps R.swaps
end FormsAsCovers.Powers.Bands
