import Gln.ArtinConjecture.GaloisFields.LFunctions.MeanSquareBound.VerticalShift
set_option autoImplicit false
set_option maxHeartbeats 400000
open MeasureTheory Complex Filter
open scoped Classical ComplexConjugate ENNReal Topology
noncomputable section
namespace ArtinGaloisProofs.MeanSquareLineBound
open ArtinGalois ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6

variable {B : Base} {W : TowerWithFamilies B} {c : Consts} {i : W.Fam}

def ys : Kind B → List ℝ
  | .inl _ => [0]
  | .inr (_, _, z) => [0, z.im]

lemma pt_im (M : Set B.Form) (κ : Kind B) (t : ℝ) : (pt W i M κ t).2.im = t := by
  simp [pt]

lemma rng_sub (κ : Kind B) : rng W c i κ ⊆ Set.Icc (-3 * W.H c i) (3 * W.H c i) := by
  rcases κ with π | ⟨π, π', z⟩
  · exact subset_refl _
  · intro t ht; obtain ⟨h1, -⟩ := ht
    exact ⟨by linarith [(abs_le.1 h1).1], (abs_le.1 h1).2⟩

lemma rng_meas (κ : Kind B) : MeasurableSet (rng W c i κ) := by
  rcases κ with π | ⟨π, π', z⟩
  · exact measurableSet_Icc
  · exact (measurableSet_le (by fun_prop : Measurable fun t : ℝ => |t|) measurable_const).inter
      (measurableSet_le (by fun_prop : Measurable fun t : ℝ => |t - z.im|) measurable_const)

lemma admissible_half_and_im_eq (hA : W.Ax c) (h1 : 1 ≤ W.𝓛 i) {M : Set B.Form} {κ : Kind B} (hκ : IsAdmissibleKind W c i M κ) (hρ : 0 < rho W κ)
    {t : ℝ} (ht : t ∈ rng W c i κ) {half : KindPoint B → List (Ptc B)} (hh : half = kindPointMembers ∨ half = hmL) :
    IsBoundedShortList W c i (half (pt W i M κ t)) ∧ ∀ e ∈ half (pt W i M κ t), ∃ y ∈ ys κ, e.2.im = t - y ∨ e.2.im = -(t - y) := by
  have hb : ∀ k : ℝ, 1 ≤ k → W.𝓛 i ^ (-k) ≤ W.ι i := fun k hk => by
    rw [TowerWithFamilies.ι, one_div, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le h1 (by linarith)
  have h4 := hb 4 (by norm_num)
  have h5 := hb 5 (by norm_num)
  have h0 : 0 ≤ W.𝓛 i ^ (-4 : ℝ) := Real.rpow_nonneg (by linarith) _
  have hι : 0 ≤ W.ι i := by rw [TowerWithFamilies.ι]; positivity
  have hm : IsBoundedShortList W c i (kindPointMembers (pt W i M κ t)) ∧ ∀ e ∈ kindPointMembers (pt W i M κ t), ∃ y ∈ ys κ, e.2.im = t - y := by
    rcases κ with π | ⟨π, π', z⟩
    · refine ⟨⟨by simp [kindPointMembers, pt], ?_⟩, ?_⟩
      · simp only [kindPointMembers, pt, List.mem_singleton, forall_eq]
        refine ⟨hκ.1, hκ.2, ?_, ?_⟩
        · simp only [add_re, ofReal_re, mul_re, I_re, I_im, ofReal_im, mul_zero, zero_mul, sub_zero, add_zero]
          split_ifs <;> rw [abs_le] <;> constructor <;> linarith
        · simpa using abs_le.2 ⟨by linarith [(rng_sub _ ht).1], (rng_sub _ ht).2⟩
      · simp [kindPointMembers, pt, ys]
    · obtain ⟨⟨-, p1, p2, -, hz, -⟩, -⟩ := hκ
      simp only [rho] at hρ
      obtain ⟨t1, t2⟩ := ht
      refine ⟨⟨by simp [kindPointMembers, pt], ?_⟩, ?_⟩
      · simp only [kindPointMembers, pt, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
        refine ⟨⟨p1.1, p1.2, ?_, ?_⟩, p2.1, p2.2, ?_, ?_⟩
        · simp only [sub_re, add_re, ofReal_re, mul_re, I_re, I_im, ofReal_im, mul_zero, zero_mul, sub_zero, add_zero]
          rw [abs_le]; constructor <;> linarith
        · simpa using t1
        · simp only [sub_re, add_re, ofReal_re, mul_re, I_re, I_im, ofReal_im, mul_zero, zero_mul, sub_zero, add_zero]
          rw [abs_le]; constructor <;> linarith
        · simpa using t2
      · simp [kindPointMembers, pt, ys]
  rcases hh with rfl | rfl
  · exact ⟨hm.1, fun e he => by obtain ⟨y, hy, h⟩ := hm.2 e he; exact ⟨y, hy, Or.inl h⟩⟩
  · refine ⟨⟨by simpa [hmL] using hm.1.1, fun a ha => ?_⟩, fun e he => ?_⟩
    · simp only [hmL, List.mem_map] at ha
      obtain ⟨b, hb, rfl⟩ := ha
      obtain ⟨r1, r2, r3, r4⟩ := hm.1.2 b hb
      obtain ⟨-, s1, s2, -⟩ := hA.a4.star b.1
      exact ⟨s1 ▸ r1, s2 ▸ r2, by simpa using r3, by simpa using r4⟩
    · simp only [hmL, List.mem_map] at he
      obtain ⟨b, hb, rfl⟩ := he
      obtain ⟨y, hy, h⟩ := hm.2 b hb
      exact ⟨y, hy, Or.inr (by rw [← h]; simp)⟩

lemma continuous_halfDatum_point (hp : B.toPlaces.HasBoundedNormMultiplicity) (M : Set B.Form) (κ : Kind B) {half : KindPoint B → List (Ptc B)}
    (hh : half = kindPointMembers ∨ half = hmL) (p : B.P) : Continuous fun t : ℝ => hv W (half (pt W i M κ t)) p := by
  have hn : (nm p : ℂ) ≠ 0 := by exact_mod_cast (placeNorm_pos_kernel hp p).ne'
  have hc : ∀ u : ℝ → ℂ, Continuous u → Continuous fun t => (nm p : ℂ) ^ (u t) := fun u hu => hu.const_cpow (Or.inl hn)
  rcases hh with rfl | rfl <;> rcases κ with π | ⟨π, π', z⟩ <;>
  · simp only [hv, kindPointMembers, hmL, pt, sh, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Pi.add_apply, Pi.zero_apply, add_zero]
    first
      | exact continuous_const.mul (hc _ (by fun_prop))
      | exact (continuous_const.mul (hc _ (by fun_prop))).add (continuous_const.mul (hc _ (by fun_prop)))

lemma pair_mono {s : ℂ} (hs : s = 1 ∨ s = -1) (w : ℝ) (l l₁ : List (Ptc B)) (μ : B.P →₀ ℕ) :
    (w : ℂ) * (mono (s • hv W l) μ / (Real.sqrt (fact μ) : ℂ)) * conj (mono (s • hv W l₁) μ / (Real.sqrt (fact μ) : ℂ)) =
      (w : ℂ) * mono (pl2 W l l₁) μ / fact μ := by
  have hf : ((Real.sqrt (fact μ) : ℂ)) * (Real.sqrt (fact μ) : ℂ) = (fact μ : ℂ) := by
    rw [← ofReal_mul, Real.mul_self_sqrt (by positivity)]; simp
  have hss : s * conj s = 1 := by rcases hs with rfl | rfl <;> simp
  have hm : mono (s • hv W l) μ * conj (mono (s • hv W l₁) μ) = mono (pl2 W l l₁) μ := by
    simp only [mono, Finsupp.prod, map_prod, map_pow, ← Finset.prod_mul_distrib, ← mul_pow]
    refine Finset.prod_congr rfl fun p _ => ?_
    simp only [pl2, Pi.smul_apply, smul_eq_mul, map_mul]
    rw [show s * hv W l p * (conj s * conj (hv W l₁ p)) = s * conj s * (hv W l p * conj (hv W l₁ p)) by ring, hss, one_mul]
  rw [← hm, map_div₀, Complex.conj_ofReal, ← hf]
  ring

lemma lint_list (cs : List ℝ) : ∫⁻ t : ℝ, ENNReal.ofReal ((cs.map fun y => f (t - y)).sum) =
    ENNReal.ofReal (cs.length * Real.pi) := by
  induction cs with
  | nil => simp
  | cons a l ih =>
    have h0 : ∀ t, 0 ≤ (l.map fun y => f (t - y)).sum := fun t => List.sum_nonneg fun x hx => by
      simp only [List.mem_map] at hx; obtain ⟨y, -, rfl⟩ := hx; exact (f_pos _).le
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have hg : Measurable fun t : ℝ => ENNReal.ofReal (f (t - a)) :=
      (continuous_of_polynomialGrowth.comp' (f := fun t : ℝ => t - a) (by fun_prop)).measurable.ennreal_ofReal
    rw [show (fun t : ℝ => ENNReal.ofReal (f (t - a) + (l.map fun y => f (t - y)).sum)) =
      fun t => ENNReal.ofReal (f (t - a)) + ENNReal.ofReal ((l.map fun y => f (t - y)).sum) from
      funext fun t => ENNReal.ofReal_add (f_pos _).le (h0 t),
      lintegral_add_left hg, lint_shift, ih,
      ← ENNReal.ofReal_add Real.pi_pos.le (by positivity)]
    push_cast
    ring_nf

lemma flat_len {α β : Type} (n : ℕ) (F : α → List β) (l : List α) (h : ∀ a ∈ l, (F a).length ≤ n) :
    (l.flatMap F).length ≤ l.length * n := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    have := h a (by simp)
    have := ih fun b hb => h b (by simp [hb])
    nlinarith

end ArtinGaloisProofs.MeanSquareLineBound
