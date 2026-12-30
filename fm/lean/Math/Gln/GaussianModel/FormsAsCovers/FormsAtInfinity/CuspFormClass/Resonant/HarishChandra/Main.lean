import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.CuspFormClass.Resonant.HarishChandra.ConvolutionBound
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.CuspFormClass.Resonant.HarishChandra.CuspidalDerivatives
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Smoothing.CartanBound
import Gln.GaussianModel.QuaternionForms.Complements.Fields.Examples.SmithForm

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Infinity.True.ResonantSeries

open NumberField MeasureTheory Filter Topology Finset GaussianFoundations.Ideles RamanujanBound.Statement RamanujanBound.Cusp RamanujanBound.Change
open Capelli (Mat mat Weights IsOrbit Takes leftDer envelope)
open Newton (invertibles times)
open Tail (xi shiftW)
open scoped Classical MatrixGroups ComplexConjugate

noncomputable section

variable {n k N : ℕ} {E : Type} [Field E] [NumberField E] (ι : GL (Fin n) ℂ ≃ₜ* GL (Fin n) (mixedEmbedding.mixedSpace E))

structure IsSingular (g : Mat n) (a : ℕ → ℝ) : Prop where
  pos (i) : 0 < a i
  anti : Antitone a
  prod : ∏ i ∈ range n, a i = 1
  eq : ∃ z ≠ (0 : ℂ), ∃ U ∈ Matrix.unitaryGroup (Fin n) ℂ, ∃ V ∈ Matrix.unitaryGroup (Fin n) ℂ, Matrix.of g = z • (U * Matrix.diagonal (fun i : Fin n => (a i : ℂ)) * V)

structure IsVector (w : GA n E → ℂ) : Prop where
  measurable : Measurable w
  left (γ y) : w (global γ * y) = w y
  le (y) : ‖w y‖ ≤ (Real.exp |detPos y|)⁻¹

def HasBound (φ : GA n E → ℂ) : Prop := ∃ (c : ℕ → ℝ) (K : ℕ), (∀ i, 0 ≤ c i ∧ c i ≤ 2) ∧ ∑ i ∈ range (n - 1), c i < 2⁻¹ ∧
  ∀ D ∈ envelope n, ∀ ψ, Takes ι D φ ψ → ∀ b, IsKernel K b → ∃ C, ∀ w, IsVector w → ∀ g a, IsSingular g a →
    ‖∫ y, ψ (y * (lift ι g)⁻¹) * (∫ m, b m * w (y * lift ι m)) ∂vol n E‖ ≤ C * ∏ i ∈ range (n - 1), (∏ j ∈ range (i + 1), a j) ^ (c i - 2)

theorem exists_cartan (δ : SL(k + 1, ℂ)) : ∃ a : ℕ → ℝ, (∀ i, 0 < a i) ∧ Antitone a ∧ ∏ i ∈ range (k + 1), a i = 1 ∧
    ∃ U ∈ Matrix.unitaryGroup _ ℂ, ∃ V ∈ Matrix.unitaryGroup _ ℂ, δ.1 = U * Matrix.diagonal (fun i : Fin (k + 1) => (a i : ℂ)) * V := by
  obtain ⟨s, p, U, V, eq⟩ : ∃ s : Fin (k + 1) → ℝ, (∀ i, 0 ≤ s i) ∧ ∃ U V : Matrix.unitaryGroup (Fin (k + 1)) ℂ, U.1 * δ.1 * V.1 = .diagonal fun j => (s j : ℂ) :=
    ⟨QuaternionForms.Text.Examples.singular δ.1, fun _ => Real.sqrt_nonneg _, QuaternionForms.Text.Examples.exists_singular _⟩
  have one : ∏ i, s i = 1 := by
    have this (U : Matrix.unitaryGroup (Fin (k + 1)) ℂ) : ‖U.1.det‖ = 1 := CStarRing.norm_of_mem_unitary (Matrix.det_of_mem_unitary U.2)
    simpa [this, abs_of_nonneg (p _)] using congrArg (fun A : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ => ‖A.det‖) eq.symm
  obtain ⟨σ, mono⟩ : ∃ σ : Equiv.Perm (Fin (k + 1)), Monotone ((-s) ∘ σ) := ⟨_, Tuple.monotone_sort _⟩
  have same (i : Fin (k + 1)) : Fin.clamp i k = i := Fin.ext (min_eq_left i.is_le)
  refine ⟨fun i => s (σ (.clamp i k)), fun _ => (p _).lt_of_ne' (prod_ne_zero_iff.1 (one.trans_ne one_ne_zero) _ (mem_univ _)),
    fun _ _ l => neg_le_neg_iff.1 (mono (min_le_min_right k l)), by simp only [prod_range, same, Equiv.prod_comp σ s, one],
    (star U.1).submatrix id σ, ?_, (star V.1).submatrix σ id, ?_, ?_⟩
  · rw [Matrix.mem_unitaryGroup_iff]; simpa [Matrix.star_eq_conjTranspose] using U.2.1
  · rw [Matrix.mem_unitaryGroup_iff']; simpa [Matrix.star_eq_conjTranspose] using V.2.2
  simp only [same]
  erw [← Matrix.submatrix_diagonal_equiv (fun j => (s j : ℂ)) σ, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, ← eq]
  simp [mul_assoc, ← mul_assoc (star U.1) U.1]

theorem exists_singular_le {c : ℕ → ℝ} (h : ∀ i, 0 ≤ c i ∧ c i ≤ 2) {S} (compact : IsCompact S) (sub : S ⊆ invertibles (k + 2)) : ∃ C, ∀ g ∈ S, ∀ δ : SL(k + 2, ℂ),
    ∃ a, IsSingular (times g (δ · ·)) a ∧ ∏ i ∈ range (k + 1), (∏ j ∈ range (i + 1), a j) ^ (c i - 2) ≤ C * xi (∑ i ∈ range (k + 1), c i) ((δ · ·), 0, 0) := by
  obtain ⟨⟨A, cartan⟩, N, nonneg, B, grow⟩ := And.intro (Tail.cartan_le_xi k c h) (Tail.xi_moderate (n := k + 2) (sum_nonneg (s := range (k + 1)) fun i _ => (h i).1))
  obtain ⟨R, top⟩ := compact.exists_bound_of_continuousOn continuousOn_id
  obtain ⟨D, low⟩ := compact.exists_bound_of_continuousOn ((Continuous.matrix_det (A := Matrix.of) continuous_id).continuousOn.inv₀ sub)
  refine ⟨|A| * (|B| * (1 + max 1 D * R + 1) ^ N), fun g m δ => ?_⟩
  obtain ⟨z, root⟩ := IsAlgClosed.exists_pow_nat_eq (Matrix.of g).det⁻¹ (show 0 < k + 2 by simp)
  have det : (Matrix.of (z • g)).det = 1 := (Matrix.det_smul (.of g) z).trans (by rw [Fintype.card_fin, root, inv_mul_cancel₀ (sub m)])
  have ne : z ≠ 0 := ne_zero_pow (by simp) (root.trans_ne (inv_ne_zero (sub m)))
  obtain ⟨a, pos, anti, prod, U, u, V, v, eq⟩ := exists_cartan (⟨_, det⟩ * δ)
  refine ⟨a, ⟨pos, anti, prod, _, inv_ne_zero ne, U, u, V, v, (eq_inv_smul_iff₀ ne).2 ((Matrix.smul_mul z (.of g) δ.1).symm.trans eq)⟩, ?_⟩
  have : ‖z • g‖ ≤ max 1 D * R := (norm_smul ..).trans_le (mul_le_mul (le_max_iff.2 ((le_total _ _).imp_right fun l =>
    (le_self_pow₀ l (n := k + 2) (by simp)).trans (by rw [← norm_pow, root]; exact low g m))) (top g m) (norm_nonneg _) (by positivity))
  rw [mul_assoc]
  refine (cartan a pos anti prod U u V v (times (z • g) (δ · ·), 0, 0) eq).trans (mul_le_mul (le_abs_self A)
    ((grow _ (det.trans_ne one_ne_zero) _ (δ.2.trans_ne one_ne_zero)).trans (mul_le_mul_of_nonneg_right ?_ (nonneg _))) (nonneg _) (abs_nonneg _))
  rw [det, norm_one, inv_one]; gcongr; exact le_abs_self B

variable {ι} {K : ℕ∞} {b : Mat n → ℂ} {u : GA n E → ℂ}

theorem exists_vector [NeZero n] (h : IsCuspFormOfLevel N u) (k : IsKernel K b) : ∃ w, IsVector w ∧
    ∫⁻ y, .ofReal (‖smear ι b u y‖ / Real.exp |detPos y|) ∂vol n E = .ofReal ‖∫ y, u y * (∫ m, b m * w (y * lift ι m)) ∂vol n E‖ := by
  obtain ⟨⟨B, top⟩, C, le⟩ := And.intro h.bounded (h.smear ι k).bounded
  have := h.continuous; have := (h.smear ι k).continuous; have := k.smooth.continuous; have := (norm_nonneg _).trans (top 1)
  let w (y) : ℂ := conj (smear ι b u y) / ‖smear ι b u y‖ * (Real.exp |detPos y|)⁻¹
  have vec : IsVector w := ⟨by fun_prop, by simp [w, (h.smear ι k).left], fun y =>
    (norm_mul_le_of_le (r₁ := 1) (by simp [div_self_le_one]) (Complex.norm_of_nonneg (by positivity)).le).trans_eq (one_mul _)⟩
  have eq (y) : smear ι b u y * w y = (‖smear ι b u y‖ / Real.exp |detPos y| : ℝ) := by
    simp only [w, ← mul_assoc, ← mul_div_assoc, Complex.mul_conj', sq, mul_self_div_self]; simp [div_eq_mul_inv]
  clear_value w
  have int : Integrable (fun y => (Real.exp |detPos y|)⁻¹) (vol n E) := Grand.Cusp.integrable_detPos (χ := fun t => (Real.exp |t|)⁻¹) <|
    (integrable_inv_one_add_sq.const_mul 2).mono' (by fun_prop) <| .of_forall fun t => by
      rw [Real.norm_of_nonneg (by positivity)]; field_simp; linarith [Real.quadratic_le_exp_of_nonneg (abs_nonneg t), abs_nonneg t, sq_abs t]
  obtain ⟨T, slab⟩ := exists_subset_slab_of_isCompact₂ (k.compact.image_of_continuousOn ((continuousOn_lift ι).mono k.inside))
  have := vec.measurable
  have swap : ∫ y, u y * (∫ m, b m * w (y * lift ι m)) ∂vol n E = ∫ y, smear ι b u y * w y ∂vol n E := by
    simp only [smear, ← integral_mul_const]; simp only [← integral_const_mul]
    refine (integral_integral_swap ?_).trans (.trans (congrArg _ (funext fun m => ?_)) (integral_integral_swap ?_).symm)
    · refine ((int.mul_prod k.self.norm).mul_const (B * T.exp)).mono' (Measurable.aestronglyMeasurable (by fun_prop)) (.of_forall fun ⟨y, m⟩ => ?_)
      obtain z | z := eq_or_ne (b m) 0; · simp [z]
      have : |detPos y| - T ≤ |detPos (y * lift ι m)| := by have := mem_boundedDeterminantSet_iff.1 (slab ⟨m, subset_tsupport b z, rfl⟩); rw [detPos_mul]; clear * - this; grind
      dsimp only [Function.uncurry]; grw [norm_mul, norm_mul, top, vec.le, ← this, Real.exp_sub]; exact le_of_eq (by field_simp)
    · refine .trans (by simp [mul_left_comm, mul_assoc]) (integral_vol_mul (by simp [mul_assoc, h.left, vec.left]) (lift ι m))
    refine ((int.mul_prod k.self.norm).mul_const B).mono' (Measurable.aestronglyMeasurable (by fun_prop)) (.of_forall fun ⟨y, m⟩ => ?_)
    dsimp only [Function.uncurry]; grw [norm_mul, norm_mul, top, vec.le]; linarith
  refine ⟨w, vec, ?_⟩
  simp only [swap, eq]
  rw [integral_complex_ofReal, Complex.norm_of_nonneg (by positivity)]
  exact (ofReal_integral_eq_lintegral_ofReal (int.bdd_mul (f := fun y => ‖smear ι b u y‖) (c := C) (by fun_prop) (by simp [le])) (.of_forall fun _ => by dsimp; positivity)).symm

variable (ι) in
def iteratedConvolution (L : List {b : Mat n → ℂ // IsKernel K b}) (u : GA n E → ℂ) : GA n E → ℂ := L.foldl (fun u b => smear ι b.1 u) u

def convs (L : List {b : Mat n → ℂ // IsKernel K b}) (f : Weights n) : Weights n := L.foldr (·.2.conv) f

theorem iteratedConvolution_integral (L : List {b : Mat n → ℂ // IsKernel K b}) (i : Integrable b) {Φ : Mat n → GA n E → ℂ} {B} (m : Measurable Φ.uncurry) (le : ∀ m y, ‖Φ m y‖ ≤ B) :
    iteratedConvolution ι L (fun y => ∫ m, b m * Φ m y) = fun y => ∫ m, b m * iteratedConvolution ι L (Φ m) y := by
  induction L generalizing Φ B with
  | nil => rfl
  | cons a L ih =>
    have := a.2.smooth.continuous
    refine .trans (congrArg (iteratedConvolution ι L) (funext fun y => ?_)) (ih (Φ := fun m => smear ι a.1 (Φ m)) (StronglyMeasurable.measurable (.integral_prod_right
      (f := fun (z : Mat n × GA n E) m => a.1 m * Φ z.1 (z.2 * (lift ι m)⁻¹)) (Measurable.stronglyMeasurable (by fun_prop))))
      fun _ _ => norm_integral_le_of_norm_le (a.2.self.norm.mul_const B) (.of_forall fun _ => norm_mul_le_of_le le_rfl (le ..)))
    simp only [smear, ← integral_const_mul, ← mul_assoc, mul_comm (b _) (a.1 _)]
    have int : Integrable (fun z : Mat n × Mat n => a.1 z.1 * b z.2 * Φ z.2 (y * (lift ι z.1)⁻¹)) (.prod volume volume) :=
      (a.2.self.mul_prod i).mul_bdd (Measurable.aestronglyMeasurable (by fun_prop)) (.of_forall fun z => le z.2 (y * (lift ι z.1)⁻¹))
    exact integral_integral_swap (f := fun m h => a.1 m * b h * Φ h (y * (lift ι m)⁻¹)) int

theorem convs_apply (h : IsCuspFormOfLevel N u) {f : Weights n} {c y} (eq : ∀ g ∈ invertibles n, f g = c * u (y * (lift ι g)⁻¹)) (L : List {b : Mat n → ℂ // IsKernel K b}) :
    ∀ g ∈ invertibles n, convs L f g = c * iteratedConvolution ι L (fun y => u (y * (lift ι g)⁻¹)) y := by
  induction L with
  | nil => exact eq
  | cons a L ih =>
    intro g m
    obtain ⟨B, le⟩ := h.bounded
    have := h.continuous
    refine (a.2.conv_apply m _).trans (.trans ?_ (congrArg (c * · y) (iteratedConvolution_integral (ι := ι) L a.2.self (Φ := fun m y => u (y * (lift ι m)⁻¹ * (lift ι g)⁻¹)) (by fun_prop)
      fun _ _ => le _)).symm)
    refine .trans (congrArg _ (funext fun h => ?_)) (integral_const_mul ..)
    rw [mul_left_comm]; revert h
    exact a.2.congr fun h i => (ih _ (times_mem m i)).trans (by simp [lift_times ι m i, mul_assoc])

variable [IsTotallyComplex E] (e : ∀ w g a b, (ι g a b).2 w = g a b)
include e

theorem detPos_lift (γ : SL(n, ℂ)) : detPos (lift ι (γ · ·)) = 0 := by
  have := Thom.isEmpty_real (E := E)
  have det : (ι γ).1.det = 1 := Prod.ext (Subsingleton.elim ..) <| funext fun w =>
    (RingHom.map_det (R := mixedEmbedding.mixedSpace E) (S := ℂ) ((Pi.evalRingHom _ w).comp (RingHom.snd _ _)) (ι γ).1).trans ((congrArg _ (Matrix.ext (e w γ))).trans γ.2)
  rw [show lift ι (γ · ·) = Spectrum.archGL (ι γ) from congrArg (Spectrum.archGL <| ι ·) (toGL_mat γ.toGL), detPos, show Matrix.GeneralLinearGroup.det _ = 1 from Units.ext ?_]
  · simp
  apply Adele.ext
  · exact (arch.map_det _).trans ((congrArg (·.1.det) (Spectrum.compArch_archGL (ι γ))).trans (by simpa))
  · exact fun v => ((ev v).map_det _).trans ((congrArg (·.1.det) (Spectrum.comp_archGL (v := v) (ι γ))).trans (by simp))

variable (two : 2 ≤ n) (ne : N ≠ 0)
include two ne

theorem exists_iteratedConvolution (one : 1 ≤ K) (a : ℝ) : ∃ r, ∀ L : List {b : Mat n → ℂ // IsKernel K b}, L.length = r → ∃ C ≥ 0, ∀ {u : GA n E → ℂ} {A}, 0 ≤ A → IsCuspFormOfLevel N u →
    ∫⁻ y, .ofReal (‖u y‖ / Real.exp |detPos y|) ∂vol n E ≤ .ofReal A → ∀ y, ‖iteratedConvolution ι L u y‖ ≤ C * A * gauge a y := by
  have : NeZero n := ⟨by omega⟩
  have many (L : List {b : Mat n → ℂ // IsKernel K b}) (s) (le : s ≤ a + L.length * (n * n : ℝ)⁻¹) : ∃ C ≥ 0, ∀ {u A}, 0 ≤ A → IsCuspFormOfLevel N u →
      (∀ y, ‖u y‖ ≤ A * gauge s y) → ∀ y, ‖iteratedConvolution ι L u y‖ ≤ C * A * gauge a y := by
    induction L generalizing s with
    | nil => exact ⟨1, zero_le_one, fun _ _ h y => (h y).trans (by unfold gauge; grw [one_mul, Real.rpow_le_rpow_of_exponent_le (Grand.Cusp.one_le_height y) le]; simp)⟩
    | cons b L ih =>
      obtain ⟨⟨C, pC, gain⟩, D, pD, ih⟩ := And.intro (exists_gain (e ⟨Classical.arbitrary _, IsTotallyComplex.isComplex _⟩) two ne (b.2.mono one) s) (ih (s - (n * n : ℝ)⁻¹) (by rw [List.length_cons, Nat.cast_succ] at le; linarith))
      exact ⟨D * C, by positivity, fun pA h le => mul_assoc D C _ ▸ ih (by positivity) (h.smear ι b.2) (gain pA h le)⟩
  obtain ⟨s, sup⟩ := exists_sup ι ne
  obtain ⟨r, big⟩ := exists_nat_ge ((s - a) * (n * n))
  refine ⟨r + 1, fun L eq => ?_⟩
  obtain ⟨b, L, rfl, rfl⟩ := List.length_eq_succ_iff.1 eq
  obtain ⟨⟨C, pC, sup⟩, D, pD, many⟩ := And.intro (sup (b.2.mono one)) (many L s (by linarith [(le_mul_inv_iff₀ (by positivity)).2 big]))
  exact ⟨D * C, by positivity, fun pA h le => mul_assoc D C _ ▸ many (by positivity) (h.smear ι b.2) (sup pA h le)⟩

set_option maxHeartbeats 400000 in
theorem HasBound.isTempered {φ} (h : HasBound ι φ) (cusp : IsCuspFormOfLevel N φ) (smooth : ∀ D ∈ envelope n, ∃ ψ, Takes ι D φ ψ ∧ Grand.Cusp.Decays ψ) : IsTempered ι φ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' two
  obtain ⟨c, K, hc, half, bound⟩ := h
  choose F orbit _ using (smooth 1 (one_mem _)).choose_spec.1
  have all : Orbits ι F := fun D m => (smooth D m).imp fun _ h => ⟨fun x => let ⟨_, a, b⟩ := h.1 x; orbit_unique a (orbit x) ▸ b, by simpa using h.2 0⟩
  refine isTempered_of (t := ∑ i ∈ range (k + 1), c i) two ⟨sum_nonneg fun i _ => (hc i).1, half⟩ fun x _ => ⟨_, orbit x, fun a => ?_⟩
  obtain ⟨r, decay⟩ := exists_iteratedConvolution (K := (K + 1 : ℕ)) e two ne (by simp) (-a)
  let G (f) (γ : SL(k + 2, ℂ)) : Weights (k + 2) := (((Newton.heightOn ι x (γ · ·))⁻¹ ^ a : ℝ) : ℂ)⁻¹ • shiftW γ f
  suffices ∀ L : List {b : Mat _ → ℂ // IsKernel (K + 1 : ℕ) b}, L.length = r + 1 → (fun γ => convs L (G (F x) γ)) ∈ coefficients _ _ (∑ i ∈ range (k + 1), c i) by
    generalize r + 1 = j at this
    induction j with
    | zero => exact this [] rfl
    | succ j ih => exact ih fun L eq => ConvolutionsMem.mem coefficients_der fun k => this (⟨_, k⟩ :: L) (congrArg (· + 1) eq)
  have unit (γ : SL(k + 2, ℂ)) : (γ · ·) ∈ invertibles _ := γ.2.trans_ne one_ne_zero
  have left (o p q γ f) : leftDer o p q (shiftW γ f) = shiftW γ (leftDer (n := k + 2) o p q f) := by
    have this (f) : shiftW γ f = Capelli.translate 1 γ.toGL f := Weights.ext fun g m => (shiftW_apply m ..).trans (congrArg f (congrArg (times · _) (one_times g).symm))
    rw [this, this]; simp only [← Module.End.mul_apply, (Capelli.envelope_translate (left_envelope o p q) _).eq]
  refine fun L len => ⟨0, .base (bdd_of_left (fun H => ∃ D ∈ envelope _, (IsCuspFormOfLevel N fun x => D (F x) one) ∧ H = fun i => shiftW i.2 (convs L (G (D (F x)) i.1))) ?_ ?_
    ⟨1, one_mem _, by simpa [orbit_one (orbit _)], rfl⟩)⟩ <;> rintro _ ⟨D, mem, level, rfl⟩
  · refine fun o p q => ⟨_, mul_mem (left_envelope o p q) mem, (all.op mem).levelled level ne o p q, funext fun i => (left ..).trans (congrArg _ ?_)⟩
    clear len
    induction L with
    | nil => exact (map_smul ..).trans (congrArg _ (left ..))
    | cons b L ih => exact (b.2.left_conv ..).trans (congrArg _ ih)
  intro S compact sub
  obtain ⟨b, L, rfl, rest⟩ := List.length_eq_succ_iff.1 len
  obtain ⟨⟨A, bound⟩, ⟨B, singular⟩, C, pC, decay⟩ := And.intro (bound D mem _ (fun x => ⟨_, orbit x, (all.op mem).orbit x⟩) _ (b.2.mono (by simp)))
    (And.intro (exists_singular_le hc compact sub) (decay L rest))
  refine ⟨C * (|A| * |B|) * Real.exp |detPos x|, by positivity, fun ⟨γ, δ⟩ g m => ?_⟩
  obtain ⟨⟨s, sing, le⟩, v, vec, eq⟩ := And.intro (singular g m δ) (exists_vector (ι := ι) (level.translate ι (times g (δ · ·))) b.2)
  replace decay := decay (by positivity) ((level.translate ι _).smear ι b.2) (eq.trans_le (ENNReal.ofReal_le_ofReal ((bound v vec _ s sing).trans
    (mul_le_mul (le_abs_self A) (le.trans (le_abs_self _)) (prod_nonneg fun _ _ => Real.rpow_nonneg (prod_nonneg fun _ _ => (sing.pos _).le) _) (abs_nonneg _)))))
    (x * (lift ι (γ · ·))⁻¹)
  have height : Newton.heightOn ι x (γ · ·) = Grand.Cusp.height (x * (lift ι (γ · ·))⁻¹) := by simp [Newton.heightOn, lift, toGL, unit γ]
  have flat : detPos (x * (lift ι (γ · ·))⁻¹) = detPos x := by
    simpa [detPos_lift e γ] using (detPos_mul (x * (lift ι (γ · ·))⁻¹) (lift ι (γ · ·))).symm
  have := Grand.Cusp.height_pos (x * (lift ι (γ · ·))⁻¹)
  have start (g) (m : g ∈ invertibles _) : shiftW γ (D (F x)) g = D (F (x * (lift ι (γ · ·))⁻¹ * (lift ι g)⁻¹)) one := by
    rw [shiftW_apply m, orbit_apply ((all.op mem).orbit x) (times_mem m (unit γ)), lift_times ι m (unit γ), mul_inv_rev, mul_assoc]
  dsimp only
  rw [shiftW_apply (sub m), convs_apply (ι := ι) (f := G (D (F x)) γ) level (fun g m => (Weights.smul_apply ..).trans (congrArg _ (start g m))) _ _ (times_mem (sub m) (unit δ))]
  refine (norm_mul_le_of_le le_rfl decay).trans_eq ?_
  rw [gauge, flat, height, norm_inv, Complex.norm_of_nonneg (by positivity), Real.rpow_neg this.le, Real.rpow_natCast, abs_mul, inv_pow]; field_simp

end

end FormsAsCovers.Infinity.True.ResonantSeries
