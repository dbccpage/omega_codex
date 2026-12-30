import Gln.GaussianModel.FiniteCovers.GenericPrime.Descent.Phase
import Gln.GaussianModel.FiniteCovers.IsolatedValues.Lemmas
import Gln.GaussianModel.FiniteCovers.Entropy.BlindStepIndependence
import Gln.GaussianModel.FiniteCovers.Entropy.DisjointFactors

noncomputable section
namespace FiniteCoverTheory.Generic.Descent
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Motives Isolation Entropy Function MeasureTheory
open Set hiding pair_comm
open scoped BigOperators

section
variable {α : Type*} [Lattice α] [BoundedOrder α] [RankLattice α] {b : ℝ} (y z : GaussianFoundations.Flag α)

def clip (b : ℝ) (y : GaussianFoundations.Flag α) : GaussianFoundations.Flag α := y.comp (fun x => max (min x b) (-b)) ((Score.max _).comp (.min b))

variable {y} in
theorem in_truncation {P : α → Prop} (h : y.In P) (l : IsLat P) (b : ℝ) : (clip b y).In P := h.comp l ((Score.max _).comp (.min b))

theorem l2Dist_truncation_le : d2 (clip b y) (clip b z) ≤ d2 y z := by
  rw [d2, d2, clip, clip, integral_joint_comp _ _ _ _ fun p => (p.1 - p.2) ^ 2]
  exact Real.sqrt_le_sqrt (integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _) (memLp_sub y z).integrable_sq
    (.of_forall fun _ => sq_le_sq.2 (by grind)))

theorem norm_clip_le_norm (p : 0 ≤ b) : ‖clip b y‖ ≤ ‖y‖ := by
  simpa [show clip b (0 : GaussianFoundations.Flag α) = 0 by rw [clip, ← Flag.const_zero, Flag.const_comp]; simp [p]] using l2Dist_truncation_le (b := b) y 0

theorem smul_clip {c : ℝ} (p : 0 ≤ c) : c • clip b y = clip (c * b) (c • y) := by
  simp only [clip, smul_eq _ p, comp_comp, mul_max_of_nonneg _ _ p, mul_min_of_nonneg _ _ p, mul_neg]

theorem d2_bar_clip_le_tol (r : rk (⊤ : α) = 1) {b : ℕ} (p : 0 < b) : d2 (bar b y) (clip b y) ≤ toleranceBound b := by
  have t := tolerance_pos₂ p
  rw [d2, bar, clip, integral_joint_comp_self _ _ _ (fun p => (p.1 - p.2) ^ 2), Real.sqrt_le_left t.le]
  refine (integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _) (integrable_const (toleranceBound b ^ 2)) (.of_forall fun x => sq_le_sq.2 ?_)).trans (by simp [r])
  have m := (barFun_score b).mono
  obtain ⟨_, _⟩ := barFun_mem b x
  have := abs_barFun_sub_le p x
  obtain h | h := le_total (b : ℝ) x
  · have := m h; have := abs_barFun_sub_le p b; grind
  obtain k | k := le_total x (-b)
  · have := m k; have := abs_barFun_sub_le p (-b); grind
  · grind

variable {y z} in
theorem clip_add_eq_of_add_eq [CompleteSpace α] {R : GaussianFoundations.Flag α} (p : 0 ≤ b) (e : y + R = z + R) : clip b y + R = clip b z + R := by
  suffices h : ∀ {y z}, y + R = z + R → clip b y + R ≤ clip b z + R from (h e).antisymm (h e.symm)
  refine fun {y z} e => add_le_iff.2 fun a r => le_glb fun s => ?_
  obtain l | l := le_total a s
  · exact le_sup_of_le_right (inf_le_of_right_le (R.antitone (by linarith)))
  obtain h | h := lt_or_ge b a
  · simp [clip, comp_apply_bot _ _ (t := a) (φ := fun x => max (min x b) (-b)) (by grind)]
  obtain k | k := le_or_gt (s : ℝ) (-b)
  · simp [clip, comp_apply_top _ _ (t := s) (φ := fun x => max (min x b) (-b)) (by grind)]
  rw [clip, clip, comp_apply _ _ (a := a) (by grind), comp_apply _ _ (a := s) (by grind)]
  exact (inf_le_add y R le_rfl).trans (e ▸ add_le_sup z R (by simp))
end

variable {L : Lin} [World L] {C : Constants L} {G : Gauss C} {Ω A H : Type} {α β : Type*} (M : Model G Ω) (b t : ℕ) (x : Ω → UnitAddCircle) {ε δ : ℝ}

def mark : L.SubspaceFlag := clip b ((√t)⁻¹ • M.lead (2 ^ t) x)

theorem clip_aut_smul (b : ℝ) (τ : Aut L) (y : L.SubspaceFlag) : clip b (τ • y) = τ • clip b y := (aut_comp ..).symm

theorem clip_mark_eq_self : clip b (mark M b t x) = mark M b t x := by
  rw [mark, clip, clip, comp_comp]; congr 1; ext; grind

theorem mark_restrict (l : Lens Ω A) (x) : mark (M.restrict l) b t x = mark M b t fun ω => x (l.get ω) := by rw [mark, M.lead_restrict, mark]

variable {M} in
theorem on_mark {τ U} (h : M.LiesOn τ U) (b t x) : (τ • mark M b t x).In (On U ·) := by
  rw [mark, ← clip_aut_smul, aut_smul]; exact ((h.lead _ x).smul (isLat_class _) _).comp (isLat_class _) _

theorem norm_mark_le : ‖mark M b t x‖ ≤ 1 := by
  refine (norm_clip_le_norm _ b.cast_nonneg).trans ?_
  rw [Flag.norm_smul _ (by positivity)]
  exact inv_mul_le_one_of_le₀ (by simpa [Real.logb_pow] using M.norm_lead_le (2 ^ t) x) (by positivity)

theorem d2_mark_bar (p : 0 < b) : d2 (mark M b t x) (bar b ((√t)⁻¹ • M.flag fun ω => Digit.lead (2 ^ t) (x ω))) ≤ 2 / √t + toleranceBound b := by
  refine (d2_triangle _ (clip b _) _).trans (add_le_add ((l2Dist_truncation_le ..).trans ?_) ((d2_comm ..).trans_le (d2_bar_clip_le_tol _ (by simp) p)))
  rw [d2_smul _ _ (by positivity), inv_mul_eq_div]
  gcongr; exact M.d2_lead_flag_le ..

theorem inv_sqrt_le_one : (√t)⁻¹ ≤ (1 : ℝ) := by rw [← Real.sqrt_inv]; exact Real.sqrt_le_one.2 (Nat.cast_inv_le_one t)

variable {t x} [Fintype Ω]

theorem d2_mark_le {x' : Ω → UnitAddCircle} (p : 0 ≤ ε) (h : 𝔼 ω, dist (x ω) (x' ω) ≤ δ) (l : 2 ^ t * δ ≤ ε ^ 3) :
    d2 (mark M b t x) (mark M b t x') ≤ 10 * ε := by
  refine (l2Dist_truncation_le ..).trans ?_
  rw [d2_smul _ _ (by positivity)]
  refine (mul_le_of_le_one_left (d2_nonneg ..) (inv_sqrt_le_one t)).trans ((M.d2_lead_le ..).trans ?_)
  gcongr
  rw [Real.rpow_inv_le_iff_of_pos (mul_nonneg (by positivity) (Finset.expect_nonneg fun _ _ => dist_nonneg)) p three_pos]
  grw [h]; exact_mod_cast l

theorem d2_mark_add [Fintype A] [Fintype H] [Nonempty A] [Nonempty H] (M : Model G (A × H)) {x : A × H → UnitAddCircle} {x₀ : A → ℝ} {g : H → ℝ}
    (n : NearPhase δ x₀) (h : 𝔼 ω, dist (x ω) (x₀ ω.1 + g ω.2) ≤ δ) (p : 0 ≤ ε) (l : 2 ^ t * (3 * δ) ≤ ε ^ 3) :
    d2 (mark M b t x + (√t)⁻¹ • M.flag Prod.snd) (mark (M.restrict .fst) b t (x₀ ·) + (√t)⁻¹ • M.flag Prod.snd) ≤ 20 * ε := by
  obtain ⟨y, near, k⟩ := n
  choose s γ d e using fun h => k (g h)
  have eq := clip_add_eq_of_add_eq b.cast_nonneg (R := (√t)⁻¹ • M.flag Prod.snd) (y := (√t)⁻¹ • M.lead (2 ^ t) fun ω => y ω.1 + s ω.2)
    (z := (√t)⁻¹ • M.lead (2 ^ t) fun ω => y ω.1) (by
      simp only [← Flag.smul_add _ _ (by positivity : 0 ≤ (√t)⁻¹)]
      refine congrArg _ ?_
      have := M.lead_add (2 ^ t) .snd (x := fun ω => y ω.1) (fun _ _ e => congrArg y (Lens.rest_snd_eq_iff.1 e)) (γ := .prodCongrLeft γ) (g := s)
        (fun ω => ⟨rfl, e ..⟩) le_rfl
      rwa [Flag.one_smul, show (Lens.snd : Lens (A × H) H).get = Prod.snd from rfl] at this)
  rw [← mark, ← mark] at eq
  have a := d2_mark_le M b (x := x) (x' := fun ω => y ω.1 + s ω.2) p ((Finset.expect_le_expect fun ω _ =>
    (dist_triangle _ _ _).trans (add_le_add le_rfl (dist_add_add_le_of_le (near _) (d _)))).trans (by
      rw [Finset.expect_add_distrib, Fintype.expect_const]; linarith)) l
  have c := d2_mark_le M b (x := fun ω => y ω.1) (x' := fun ω => x₀ ω.1) p (Finset.expect_le Finset.univ_nonempty fun ω _ => by
    rw [dist_comm]; linarith [near ω.1, dist_nonneg.trans (near ω.1)]) l
  replace a := (d2_add_le _ _ ((√t)⁻¹ • M.flag Prod.snd)).trans a
  replace c := (d2_add_le _ _ ((√t)⁻¹ • M.flag Prod.snd)).trans c
  rw [eq] at a
  simp only [mark_restrict, Lens.fst_get]
  exact ((d2_triangle _ _ _).trans (add_le_add a c)).trans (by linarith)

theorem le_pair_neg [Nonempty Ω] (w : Ω → α) (c : Ω → β) (e : α → β → UnitAddCircle) {E : Ω → Prop} {r : ℝ} (rare : pr E ≤ r)
    (near : ∀ ω, ¬E ω → dist (x ω) (e (w ω) (c ω)) ≤ δ) (pδ : 0 ≤ δ) (p : 0 ≤ ε) (l : 2 ^ t * δ ≤ ε ^ 3) :
    -(√(ent c + (3 * √r + r * Real.logb 2 (Fintype.card Ω))) + 10 * ε * ‖M.neg w‖) ≤ pair (M.neg w) (mark M b t x) := by
  classical
  let y ω := if E ω then x ω else e (w ω) (c ω)
  have a := d2_mark_le M b (x := x) (x' := y) p (Finset.expect_le Finset.univ_nonempty fun ω _ => by by_cases h : E ω <;> simp [y, *]) l
  have z : pair (mark M b t y) (M.neg fun ω => (y ω, w ω)) = 0 := by
    rw [mark, clip, smul_def, comp_comp]; exact M.pair_comp_lead_neg (2 ^ t) (x := y) (k := fun ω => (y ω, w ω)) (fun _ _ e => congrArg Prod.fst e) _
  have g : given (fun ω => (y ω, w ω)) w ≤ ent c + (3 * √r + r * Real.logb 2 (Fintype.card Ω)) := by
    refine (given_triangle _ (fun ω => (c ω, w ω)) _).trans ((add_comm ..).trans_le (add_le_add (given_le_of_carry c (by grind)) ?_))
    exact given_le_of_rare E (mod_cast Fintype.card_pos) rare (by grind) fun _ =>
      ⟨Finset.univ.image fun ω => (y ω, w ω), mod_cast Finset.card_image_le, fun _ _ => Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  have h := (abs_le.1 (abs_pair_sub_le (M.neg w) (M.neg fun ω => (y ω, w ω)) (mark M b t y))).1
  have k := (abs_le.1 (abs_pair_sub_le (mark M b t x) (mark M b t y) (M.neg w))).1
  rw [M.d2_neg, M.d2_flag_of_factors (k := w) (k' := fun ω => (y ω, w ω)) fun _ _ e => congrArg Prod.snd e] at h
  simp only [pair_comm (M.neg _)] at h ⊢
  linarith [mul_le_mul_of_nonneg_right a (M.neg w).norm_nonneg,
    (mul_le_of_le_one_right (Real.sqrt_nonneg _) (norm_mark_le M b t y)).trans (Real.sqrt_le_sqrt g)]

end FiniteCoverTheory.Generic.Descent
