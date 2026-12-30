import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Polarisation.ConvexDivisors
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Units.Main
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

noncomputable section

namespace FormsAsCovers.Infinity.Polar

open Grand.Limit hiding Tame
open Filter Topology Set
open scoped ContDiff

variable {n : ℕ} {x y : Point n} {ε R B : ℝ}

theorem len_mul (c : ℂ) (p : Vec n) : len (c • p) = ‖c‖ * len p := by
  simp [len, mul_pow, ← Finset.mul_sum]

theorem len_sq' (p : Vec n) : len p ^ 2 = ∑ i, ‖p i‖ ^ 2 := Real.sq_sqrt (by positivity)

theorem norm_le_len' (p : Vec n) : ‖p‖ ≤ len p := (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i =>
  Real.le_sqrt_of_sq_le (Finset.single_le_sum (f := fun i => ‖p i‖ ^ 2) (by simp) (Finset.mem_univ i))

theorem len_le' (p : Vec n) : len p ≤ n * ‖p‖ := Real.sqrt_le_iff.2 ⟨by positivity,
  (Finset.sum_sq_le_sq_sum_of_nonneg (by simp)).trans (by gcongr; simpa using Pi.sum_norm_apply_le_norm p)⟩

theorem len_pos' {p : Vec n} (h : p ≠ 0) : 0 < len p := (norm_pos_iff.2 h).trans_le (norm_le_len' p)

theorem weight_zero {h : Point n → ℝ} (p : IsUnitScalingInvariant h) : HasWeight 0 h := fun c d e x _ => by simp [p c d e]

theorem phase_invariant_logAtom (t : Atom n) : IsUnitScalingInvariant (logAtom t) := fun c d e x => by
  rw [norm_mul] at e
  simp only [logAtom, alphaAt, rescale, smul_dotProduct, norm_smul, len_mul]; congr 1
  linear_combination ‖x.2.2 ⬝ᵥ atomVec t‖ * len x.2.1 * e

theorem weight_polar (K : ℝ) : HasWeight K (polar (n := n) K) := fun c d e x p => by
  simp only [polar, phase_invariant_logAtom _ c d e]
  rw [show (rescale c d x).2.1 = c • x.2.1 from rfl, len_mul, Real.log_mul (fun z => by simp_all) (len_pos' p).ne']; ring

theorem weight_comb {f h : Point n → ℝ} {w w'} (a : HasWeight w f) (b : HasWeight w' h) (r s : ℝ) :
    HasWeight (r * w + s * w') fun x => r * f x + s * h x := fun c d e x p => by simp only [a c d e x p, b c d e x p]; ring

theorem inside_patch {ρ} (b : BoundedLabel R x) (l : ‖x.2.2‖ * len x.2.1 ≤ ρ) : Inside (leafPatch n R ρ) x := fun c d e t =>
  ⟨t, b, le_of_eq_of_le (by rw [norm_mul] at e; simp only [rescale, norm_smul, len_mul]; linear_combination ‖x.2.2‖ * len x.2.1 * e) l⟩

theorem rho_le [NeZero n] (x : Point n) : ‖x.2.2‖ * len x.2.1 ≤ n * √‖(invar x).2‖ := by
  obtain ⟨i, a⟩ := exists_norm_eq x.2.1
  obtain ⟨j, b⟩ := exists_norm_eq x.2.2
  grw [len_le', ← norm_le_pi_norm (invar x).2 (i, j), ← norm_le_pi_norm ((invar x).2 (i, j)) (i, j), ← Complex.re_le_norm, invar_self,
    Real.sqrt_sq (norm_nonneg _), outerProductEntry, norm_mul, a, b]
  linarith

variable (n) in
theorem exists_close [NeZero n] {ρ : ℝ} (p : 0 < ρ) : ∃ ε > 0, ∀ x : Point n, Close ε x → Inside (leafPatch n 2 ρ) x := by
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast NeZero.one_le
  refine ⟨min (2⁻¹ / n) ((ρ / n) ^ 2), by positivity, fun x c => ?_⟩
  have g (i) : ‖x.1 i - Pi.single i 1‖ ≤ 2⁻¹ / n := (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j =>
    le_of_eq_of_le (by simp [invar, Matrix.one_apply, Pi.single_apply, eq_comm])
      ((((norm_le_pi_norm _ (i, j)).trans (norm_fst_le _)).trans c).trans (min_le_left ..))
  have u : ‖(invar x).2‖ ≤ (ρ / n) ^ 2 := le_of_eq_of_le (by congr 1; ext; simp [invar, outerProductEntry]) (((norm_snd_le _).trans c).trans (min_le_right ..))
  refine inside_patch ⟨(pi_norm_le_iff_of_nonneg two_pos.le).2 fun i => ?_, fun v => ?_⟩ (by
    grw [rho_le, u, Real.sqrt_sq (by positivity)]; exact le_of_eq (by field_simp))
  · grw [norm_le_insert' _ (Pi.single i 1), g, Pi.norm_single, ← n1]; norm_num
  have : ‖(Matrix.of x.1).mulVec v - v‖ ≤ 2⁻¹ * ‖v‖ := (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i =>
    le_of_eq_of_le (by simp [Matrix.mulVec]) ((norm_dot_le (x.1 i - Pi.single i 1) v).trans (by grw [g]; exact le_of_eq (by field_simp)))
  linarith [norm_le_insert ((Matrix.of x.1).mulVec v) v]

def ofCoords (c : (Fin n → Fin n → ℂ) × (Fin n → Fin n → ℂ) × (Fin n → Fin n → ℂ)) : Invariants n :=
  (fun a => c.1 a.1 a.2, fun a b => c.2.1 a.1 b.1 * c.2.2 a.2 b.2)

theorem ofCoords_coords (p : x.2.1 ≠ 0) : ofCoords (coords x) = invar x := Prod.ext rfl <| funext₂ fun a b => by
  have : (len x.2.1 : ℂ) ≠ 0 := by exact_mod_cast (len_pos' p).ne'
  simp [ofCoords, coords, invar, outerProductEntry]; field_simp

theorem contDiff_ofCoords {k} : ContDiff ℝ k (ofCoords (n := n)) := by unfold ofCoords; fun_prop

theorem dominates_congr {M S} {H f h : Point n → ℝ} (d : LeafDominates M S H f) (e : ∀ x ∈ S, f x = h x) : LeafDominates M S H h :=
  d.imp (.imp fun _ u => ⟨u.1, fun x => ⟨by simp only [(u.2 x).1, e _ x.2], fun y m => by simpa only [e _ m] using (u.2 x).2 y m⟩⟩)
    (.imp fun _ u => ⟨u.1, fun x => ⟨by simp only [(u.2 x).1, e _ x.2], fun y m => by simpa only [e _ m] using (u.2 x).2 y m⟩⟩)

namespace Labels

variable {P : Type} [Divisors P] (L : Labels n P) {M M' : ℕ} {κ : L.Cell} {p : P} {H H' : P → ℝ}

def HasLabelModulo (M : ℕ) (κ : L.Cell) (p : P) (x : Point n) : Prop := ∃ κ', L.At κ' p x ∧ L.key M κ' = L.key M κ

variable {L} in
theorem HasLabelModulo.mono (h : L.HasLabelModulo M' κ p x) (d : M ∣ M') (z : M' ≠ 0) : L.HasLabelModulo M κ p x := h.imp fun _ => .imp_right (L.key_dvd d z)

variable {L} in
theorem HasLabelModulo.pos : L.HasLabelModulo M κ p x → 0 < L.z p | ⟨_, a, _⟩ => (L.tame a).1

variable {L} in
theorem HasLabelModulo.ne : L.HasLabelModulo M κ p x → x.2.1 ≠ 0 | ⟨_, a, _⟩ => (L.tame a).2.p_ne

theorem exists_divisor {S w w'} {H f : Point n → ℝ} (z : M ≠ 0) (d : LeafDominates M S H f) (a : HasWeight w H) (b : HasWeight w' f) :
    ∃ C : ℕ, ∀ R ≥ 2, ∀ (F : Frame n) κ, F.EntriesBoundedBy₄ R → ∃ v, DominatedSizeLE v (R ^ C) ∧
      ∀ p x, L.HasLabelModulo (M * F.d) κ p x → Inside S (F.map x) → v p = L.z p * f (F.map x) := by
  obtain ⟨C₁, h₁⟩ := L.convex z d.1 (by simpa using weight_comb a b 1 1)
  obtain ⟨C₂, h₂⟩ := L.convex z d.2 (by simpa [sub_eq_add_neg] using weight_comb a b 1 (-1))
  obtain ⟨C, c⟩ := pol fun R => 2⁻¹ * (R ^ C₁ + R ^ C₂)
  refine ⟨C, fun R R2 F κ le => ?_⟩
  obtain ⟨u, cu, su, eu⟩ := h₁ R R2 F (L.key (M * F.d) κ) le
  obtain ⟨v, cv, sv, ev⟩ := h₂ R R2 F (L.key (M * F.d) κ) le
  exact ⟨_, (((cu.dominatedSizeLE_of_sizeLE su).sub (cv.dominatedSizeLE_of_sizeLE sv)).const_mul 2⁻¹).mono (by simpa using c R R2), fun p x ⟨_, o, k⟩ i => by
    simp only [eu _ _ _ o k i, ev _ _ _ o k i]; ring⟩

theorem exists_domLE_z : ∃ C : ℕ, ∀ R ≥ (2 : ℝ), DominatedSizeLE L.z (R ^ C) :=
  let ⟨S, s⟩ := L.convex_z.exists_size; (pol fun _ => S).imp fun _ h R b => (L.convex_z.dominatedSizeLE_of_sizeLE s).mono (h R b)

variable [NeZero n]

theorem exists_cutoff : ∃ ε δ : ℝ, 0 < δ ∧ δ ≤ ε ∧ ∃ M₀ ≠ 0, ∀ f : Invariants n → ℝ, ContDiff ℝ 2 f → HasCompactSupport f →
    (∀ x, f (invar x) ≠ 0 → Close δ x) → ∃ C : ℕ, ∀ R ≥ 2, ∀ (F : Frame n) (M : ℕ) κ, F.EntriesBoundedBy₄ R → M ≠ 0 → M ≤ R → M₀ * F.d ∣ M →
    ∃ u, DominatedSizeLE u (R ^ C) ∧ (∀ p x, L.HasLabelModulo M κ p x → Close ε (F.map x) → u p = L.z p * f (invar (F.map x))) ∧
      ∀ p, (¬∃ x, L.HasLabelModulo M κ p x ∧ Close ε (F.map x)) → u p = 0 := by
  obtain ⟨ρ, K, M₀, h⟩ := exists_polarises n 2
  obtain ⟨ε, ε0, close⟩ := exists_close n h.pos
  obtain ⟨δ, δ0, C₁, tent⟩ := L.tent ε ε0
  refine ⟨ε, min δ ε, by positivity, by simp, M₀ + 1, by simp, fun f s k supp => ?_⟩
  obtain ⟨A, -, d⟩ := h.smooth _ (s.comp contDiff_ofCoords)
  obtain ⟨C₂, div⟩ := L.exists_divisor (f := fun x => f (invar x)) M₀.succ_ne_zero
    (dominates_congr (d _ M₀.le_succ) fun x m => congrArg f (ofCoords_coords m.1.p_ne)) (by simpa using weight_comb (weight_polar (n := n) K) (weight_polar K) A 0)
    (weight_zero fun c d e x => congrArg f (phase_invariant_invar c d e x))
  obtain ⟨B, b⟩ := s.continuous.bounded_above_of_compact_support k
  have B0 := (norm_nonneg _).trans (b 0)
  obtain ⟨C, c⟩ := pol fun R => 5 * (5 * (|B| * R ^ C₁ + R ^ C₂))
  refine ⟨C, fun R R2 F M κ le M0 MR dvd => ?_⟩
  obtain ⟨D, dD, D0, low, far⟩ := tent R R2 F M (L.key M κ) le M0 MR
  obtain ⟨v, dv, ev⟩ := div R R2 F κ le
  refine ⟨_, (domLE_truncation ((dD.const_mul B).mono (le_add_of_nonneg_right (by positivity))) (dv.mono (le_add_of_nonneg_left (by positivity)))).mono (c R R2),
    fun p x o cl => ?_, fun p no => ?_⟩
  · rw [ev p x (o.mono dvd M0) (close _ cl)]
    refine clamp_eq_self_of_abs_le ?_
    by_cases z : f (invar (F.map x)) = 0
    · simpa [z] using mul_nonneg B0 (D0 p)
    rw [abs_mul, abs_of_pos o.pos, mul_comm]
    obtain ⟨_, o, k⟩ := o
    exact mul_le_mul (b _) (low _ _ _ o k ((supp _ z).trans (min_le_left ..))) (L.z_nonneg p) B0
  have : D p = 0 := le_antisymm (not_lt.1 fun l => let ⟨_, x, a, b, c⟩ := far p l; no ⟨x, ⟨_, a, b⟩, c⟩) (D0 p)
  simp [this]

structure Chart (H : P → ℝ) (B : ℝ) (M : ℕ) (κ : L.Cell) (v : Invariants n) (F : P → ℝ × Invariants n) : Prop where
  le (q : P) : ‖F q‖ ≤ B
  dom (A : ℝ × Invariants n →L[ℝ] ℝ) : ‖A‖ ≤ 1 → (Dominates H fun p => L.z p * A (F p)) ∧ Dominates H fun p => L.z p * A (F p) ^ 2
  near : ∀ {p x}, L.HasLabelModulo M κ p x → ‖invar x - v‖ ≤ B⁻¹ → F p = (1, invar x)
  far : ∀ p, F p = 0 ∨ ∃ x, L.HasLabelModulo M κ p x ∧ ∃ r : ℝ, F p = r • (1, invar x)

omit [NeZero n] in
variable {L} in
theorem Chart.mono {v F} (h : L.Chart H B M κ v F) (l : IsConvex fun p => H' p - H p) : L.Chart H' B M κ v F :=
  ⟨h.1, fun A a => (h.2 A a).imp (·.mono l) (·.mono l), h.3, h.4⟩

theorem exists_chart_frame : ∃ δ > 0, ∃ M₀ ≠ 0, ∃ C : ℕ, ∀ R ≥ 2, ∀ (F : Frame n) (M : ℕ) κ, F.EntriesBoundedBy₄ R → M ≠ 0 → M ≤ R → M₀ * F.d ∣ M →
    ∃ H G, IsConvex H ∧ SizeLE H (R ^ C) ∧ ∀ x v, Close δ (F.map x) → ‖v - invar x‖ ≤ (R ^ C)⁻¹ → L.Chart H (R ^ C) M κ v G := by
  classical
  obtain ⟨ε, δ, δ0, δε, M₀, M0, cut⟩ := L.exists_cutoff
  let χ : ContDiffBump (invar (((1 : Matrix (Fin n) (Fin n) ℂ), 0, 0) : Point n)) := ⟨δ / 2, δ, half_pos δ0, half_lt_self δ0⟩
  let g (v) : ℝ × Invariants n := χ v • (1, v)
  have sg : ContDiff ℝ 2 g := χ.contDiff.smul (by fun_prop)
  have kg : HasCompactSupport g := χ.hasCompactSupport.smul_right
  let b := Module.finBasis ℝ (ℝ × Invariants n)
  let e (i) := (b.coord i).toContinuousLinearMap
  let f (i : _ × Option _) (w : ℝ × Invariants n) := e i.1 w * i.2.elim 1 (e · w)
  choose C₁ h using fun i => cut (f i ∘ g) (.comp ((e _).contDiff.mul (by cases i.2; exacts [contDiff_const, (e _).contDiff])) sg)
    (kg.comp_left (by simp only [f, map_zero, zero_mul])) fun x z => not_lt.1 fun l => z (by
      simp only [Function.comp, f, g, χ.zero_of_le_dist (dist_eq_norm (invar x) _ ▸ l.le), zero_smul, map_zero, zero_mul])
  obtain ⟨B, hB⟩ := sg.continuous.bounded_above_of_compact_support kg
  obtain ⟨β, β1, hβ⟩ : ∃ β ≥ 1, ∀ i, ‖b i‖ ≤ β := ((eventually_ge_atTop 1).and (eventually_all.2 fun i => eventually_ge_atTop _)).exists
  obtain ⟨C₂, hA⟩ := pol fun R => (n * R) ^ 2 + (n * R) ^ 4
  obtain ⟨C, c⟩ := pol fun R => (R ^ C₂ * β) ^ 2 * (Fintype.card (Fin (Module.finrank ℝ (ℝ × Invariants n)) × Option (Fin (Module.finrank ℝ (ℝ × Invariants n)))) *
    R ^ Finset.univ.sup C₁) + R ^ C₂ * |B| + R ^ C₂ * (8 / δ)
  refine ⟨δ / 4, by positivity, M₀, M0, C, fun R R2 F M κ le z MR dvd => ?_⟩
  have R1 : 1 ≤ R := by linarith
  have c₁ := (le_add_of_nonneg_right (by positivity)).trans ((le_add_of_nonneg_right (by positivity)).trans (c R R2))
  have c₂ := (le_add_of_nonneg_left (by positivity)).trans ((le_add_of_nonneg_right (by positivity)).trans (c R R2))
  have c₃ := (le_add_of_nonneg_left (by positivity)).trans (c R R2)
  choose u du eu zu using fun i => h i R R2 F M κ le z MR dvd
  choose H sH dH using fun i => (du i).2
  obtain ⟨A, nA, eA⟩ := exists_linear le.h' le.inv
  obtain ⟨A', nA', eA'⟩ := exists_linear le.h le.γ
  let T : ℝ × Invariants n →L[ℝ] ℝ × Invariants n := .prodMap (.id ℝ ℝ) A
  have nT (w) : ‖T w‖ ≤ R ^ C₂ * ‖w‖ := max_le ((norm_fst_le w).trans (le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ R1)))
    (A.le_of_opNorm_le_of_le (nA.trans (hA R R2)) (norm_snd_le w))
  have eT (x) : T (g (invar (F.map x))) = χ (invar (F.map x)) • (1, invar x) := by
    rw [map_smul]; congr 1; exact Prod.ext rfl ((eA _).trans (congrArg invar (F.back_map x)))
  let G (p) := if h : ∃ x, L.HasLabelModulo M κ p x ∧ Close ε (F.map x) then g (invar (F.map h.choose)) else 0
  have eG (i p) : u i p = L.z p * f i (G p) := by
    simp only [G]; split_ifs with h; exacts [eu i p _ h.choose_spec.1 h.choose_spec.2, by simp [zu i p h, f]]
  refine ⟨fun p => ∑ i, (R ^ C₂ * β) ^ 2 * H i p, fun p => T (G p), convex_sum fun i _ => (dH i).convex.const_mul (sq_nonneg _),
    (SizeLE.sum fun i m => ((sH i).mono (pow_le_pow_right₀ R1 (Finset.le_sup m))).const_mul (sq_nonneg _)).mono
      (le_of_eq_of_le (by rw [Finset.sum_const, nsmul_eq_mul, mul_left_comm, Finset.card_univ]) c₁),
    fun x v cl near => ⟨fun p => ?_, fun Λ l => ?_, fun {p y} o l => ?_, fun p => ?_⟩⟩
  · grw [nT, ← c₂]; gcongr; simp only [G]; split_ifs; exacts [(hB _).trans (le_abs_self _), by simp]
  · have le (i) : |Λ (T (b i))| ≤ R ^ C₂ * β := (Λ.le_of_opNorm_le_of_le l (nT _)).trans (by grw [hβ, one_mul])
    have sum (w) : Λ (T w) = ∑ i, Λ (T (b i)) * e i w := by
      conv_lhs => rw [← b.sum_repr w]
      simp only [map_sum, map_smul]; exact Finset.sum_congr rfl fun _ _ => mul_comm ..
    have key (a : _ → ℝ) (l : ∀ i, |a i| ≤ (R ^ C₂ * β) ^ 2) := Dominates.sum (s := .univ) fun i _ => (dH i).mul (l i)
    refine ⟨(key (fun i => i.2.elim (Λ (T (b i.1))) 0) ?_).congr (fun _ => rfl) fun p => ?_,
      (key (fun i => i.2.elim 0 fun j => Λ (T (b i.1)) * Λ (T (b j))) ?_).congr (fun _ => rfl) fun p => ?_⟩
    · rintro ⟨i, _ | j⟩
      exacts [(le i).trans (le_self_pow₀ (one_le_mul_of_one_le_of_one_le (one_le_pow₀ R1) β1) two_ne_zero), abs_zero.trans_le (sq_nonneg _)]
    · rw [sum (G p)]; simp only [eG, f, Fintype.sum_prod_type, Fintype.sum_option, Option.elim, Pi.zero_apply, zero_mul, Finset.sum_const_zero, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    · rintro ⟨i, _ | j⟩
      exacts [abs_zero.trans_le (sq_nonneg _), (abs_mul _ _).trans_le (by grw [le i, le j, sq])]
    rw [sum (G p), sq, Finset.sum_mul_sum]; simp only [eG, f, Fintype.sum_prod_type, Fintype.sum_option, Option.elim, zero_mul, zero_add, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  · have half : Close (δ / 2) (F.map y) := by
      have : ‖invar (F.map y) - invar (F.map x)‖ ≤ δ / 4 := by
        simp only [Frame.map, ← eA', ← map_sub]
        grw [A'.le_of_opNorm_le (nA'.trans (hA R R2)), norm_sub_le_norm_sub_add_norm_sub _ v, l, near, ← c₃]; exact le_of_eq (by field_simp; norm_num)
      exact (norm_sub_le_norm_sub_add_norm_sub ..).trans ((add_le_add this cl).trans_eq (by ring))
    rw [show G p = g (invar (F.map y)) from b.ext_elem fun i => mul_right_cancel₀ one_ne_zero (mul_left_cancel₀ o.pos.ne'
      ((eG (i, none) p).symm.trans (eu _ p y o (half.trans (by linarith))))), eT, χ.one_of_mem_closedBall (mem_closedBall_iff_norm.2 half), one_smul]
  simp only [G]; split_ifs with h; exacts [.inr ⟨_, h.choose_spec.1, _, eT _⟩, .inl (map_zero T)]

omit [NeZero n] in
theorem exists_cells : ∃ C : ℕ, ∀ R ≥ (2 : ℝ), ∀ S ≥ 0, ∀ (M : ℕ) (Q : (P → Point n → Prop) → (P → ℝ) → Prop), M ≠ 0 → M ≤ R →
    (∀ κ, ∃ H, IsConvex H ∧ SizeLE H S ∧ Q (L.HasLabelModulo M κ) H) →
    ∃ H : P → ℝ, IsConvex H ∧ SizeLE H (R ^ C * S) ∧ ∀ κ, ∃ H', (IsConvex fun p => H p - H' p) ∧ Q (L.HasLabelModulo M κ) H' := by
  obtain ⟨C, h⟩ := exists_combine (P := P) ℝ
  obtain ⟨D, lt⟩ := L.key_lt
  refine ⟨(D + 1) * C, fun R R2 S S0 M Q z MR each => ?_⟩
  have R2' : 2 ≤ R ^ (D + 1) := R2.trans (le_self_pow₀ (by linarith) (by simp))
  rw [pow_mul]
  refine h _ R2' S S0 (fun κ => (L.key M κ : ℝ)) _ (fun κ => ?_) fun κ => (each κ).imp fun H a => ⟨a.1, a.2.1, fun κ' l => ?_⟩
  · grw [Real.norm_natCast, (lt M z κ).le, Nat.cast_pow, MR]; gcongr <;> linarith
  rw [show L.HasLabelModulo M κ' = L.HasLabelModulo M κ by unfold HasLabelModulo; rw [nat_eq_of_near R2' l]]; exact a.2.2

theorem exists_charts : ∃ y₀ > 0, ∃ C : ℕ, ∀ R ≥ 2, ∃ H, IsConvex H ∧ SizeLE H (R ^ C) ∧ ∃ B ≥ R, B ≤ R ^ C ∧ ∀ (x : Point n) (M : ℕ), Within R x →
    ‖yAt x‖ ≤ y₀ → M ≠ 0 → M ≤ R → ∃ M' ≠ 0, M ∣ M' ∧ ∀ κ, ∃ F, L.Chart H B M' κ (invar x) F := by
  obtain ⟨δ, δ0, M₀, M0, C₁, chart⟩ := L.exists_chart_frame
  obtain ⟨y₀, y0, C₂, frame⟩ := exists_frame n δ0
  obtain ⟨C₃, cells⟩ := L.exists_cells
  obtain ⟨C₄, comb⟩ := exists_combine (P := P) (Invariants n × ℝ)
  obtain ⟨a, ha⟩ := pol fun R => R + R ^ C₂ + R * (M₀ * R ^ C₂)
  obtain ⟨b, hb⟩ := pol fun R => R + (R ^ a) ^ C₁ + R * R * (R * R)
  obtain ⟨C, c⟩ := pol fun R => R ^ b + (R ^ b) ^ C₄ * ((R ^ a) ^ C₃ * (R ^ a) ^ C₁)
  refine ⟨y₀, y0, C, fun R R2 => ?_⟩
  have three {u v w S : ℝ} (h : u + v + w ≤ S) (a : 0 ≤ u) (b : 0 ≤ v) (c : 0 ≤ w) : u ≤ S ∧ v ≤ S ∧ w ≤ S := ⟨by linarith, by linarith, by linarith⟩
  obtain ⟨a₁, a₂, a₃⟩ := three (ha R R2) (by positivity) (by positivity) (by positivity)
  obtain ⟨b₁, b₂, b₃⟩ := three (hb R R2) (by positivity) (by positivity) (by positivity)
  obtain ⟨H, cH, sH, all⟩ := comb (R ^ b) (R2.trans b₁) ((R ^ a) ^ C₃ * (R ^ a) ^ C₁) (by positivity)
    (fun i : {i : Point n × ℕ // Within R i.1 ∧ ‖yAt i.1‖ ≤ y₀ ∧ i.2 ≠ 0 ∧ i.2 ≤ R} => (invar i.1.1, (i.1.2 : ℝ)))
    (fun i H => ∃ M' ≠ 0, i.1.2 ∣ M' ∧ ∀ κ, ∃ F, L.Chart H (R ^ b) M' κ (invar i.1.1) F)
    (fun ⟨(x, M), w, _, _, l⟩ => by
      obtain ⟨g, p, α⟩ := norm_point x
      have u (a) : ‖outerProductEntry x a‖ ≤ R * R := norm_mul_le_of_le ((norm_le_pi_norm ..).trans (p.trans w.le)) ((norm_le_pi_norm ..).trans (α.trans w.le))
      exact max_le (max_le ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun a => (norm_le_pi_norm (x.1 a.1) _).trans
        ((norm_le_pi_norm ..).trans (g.trans (w.le.trans b₁)))) ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun a =>
        (pi_norm_le_iff_of_nonneg (by positivity)).2 fun b => (norm_mul_le_of_le (u a) ((Complex.norm_conj _).trans_le (u b))).trans b₃))
        (by simpa using l.trans b₁))
    fun ⟨(x, M), w, small, z, l⟩ => by
      obtain ⟨F, le, cl⟩ := frame R R2 x w small
      have z' : M * (M₀ * F.d) ≠ 0 := mul_ne_zero z (mul_ne_zero M0 F.ne)
      have l' : (M * (M₀ * F.d) : ℕ) ≤ R ^ a := le_trans (by push_cast; gcongr; exact le.d) a₃
      obtain ⟨H, cH, sH, all⟩ := cells _ (R2.trans a₁) ((R ^ a) ^ C₁) (by positivity) _ (fun O H => ∃ κ G, O = L.HasLabelModulo (M * (M₀ * F.d)) κ ∧
        ∀ v, ‖v - invar x‖ ≤ ((R ^ a) ^ C₁)⁻¹ → L.Chart H ((R ^ a) ^ C₁) (M * (M₀ * F.d)) κ v G) z' l' fun κ =>
        let ⟨H, G, c, s, h⟩ := chart _ (R2.trans a₁) F _ κ (le.mono a₂) z' l' (dvd_mul_left ..); ⟨H, c, s, κ, G, rfl, (h x · cl)⟩
      refine ⟨H, cH, sH, fun i near => ⟨_, z', nat_eq_of_near (R2.trans b₁) ((norm_snd_le _).trans near) ▸ dvd_mul_right .., fun κ => ?_⟩⟩
      obtain ⟨H', above, κ', G, e, h⟩ := all κ
      have inv := inv_anti₀ (by positivity) b₂
      have h := (h _ ((norm_fst_le _).trans (near.trans inv))).mono above
      exact ⟨G, fun p => (h.1 p).trans b₂, h.2, fun o l => h.3 (e ▸ o) (l.trans inv), e ▸ h.4⟩
  refine ⟨H, cH, sH.mono ((le_add_of_nonneg_left (by positivity)).trans (c R R2)), R ^ b, b₁, (le_add_of_nonneg_right (by positivity)).trans (c R R2),
    fun x M w small z l => ?_⟩
  obtain ⟨H', above, M', z, d, h⟩ := all ⟨(x, M), w, small, z, l⟩
  exact ⟨M', z, d, fun κ => (h κ).imp fun _ h => h.mono above⟩

end Labels

end FormsAsCovers.Infinity.Polar
