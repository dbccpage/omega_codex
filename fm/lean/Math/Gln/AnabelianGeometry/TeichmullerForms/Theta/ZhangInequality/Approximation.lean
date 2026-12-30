import Gln.AnabelianGeometry.TeichmullerForms.Theta.TheoremOfTheCube.Curvature
import Gln.AnabelianGeometry.TeichmullerForms.Theta.ZhangInequality.Inequality

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Theta.Zhang
open Filter MeasureTheory Module Nil Theta.Cube Submodule Siegel Topology Asymptotics ComplexConjugate

variable {U : Type} [NormedAddCommGroup U] {σ : Embedding} {S R : Set (U → Qbar)} {z f : U → Qbar} {g g' : U → ℂ}
  {ε ε' : ℝ}

theorem Approx.mono (h : Approx σ S z g ε) (hg : ∀ y, g y = g' y) (hε : ε ≤ ε') : Approx σ S z g' ε' :=
  let ⟨R, h₁, h₂, e, he, h⟩ := h; ⟨R, h₁, h₂, e, he.of_le hε, funext hg ▸ h⟩

theorem Approx.add (h : Approx σ S z g ε) (h' : Approx σ S z g' ε') : Approx σ S z (g + g') (ε + ε') := by
  obtain ⟨R, h₁, h₂, e, he, h⟩ := h
  obtain ⟨R', k₁, k₂, e', he', k⟩ := h'
  obtain ⟨h0, s, hs, h⟩ := h.mono (R' := R ∪ R') Set.subset_union_left
  obtain ⟨k0, s', hs', k⟩ := k.mono (R' := R ∪ R') Set.subset_union_right
  exact ⟨_, Set.union_subset h₁ k₁, h₂.union k₂, _, he.add he', fun y => add_nonneg (h0 y) (k0 y), _, add_mem hs hs',
    fun y B a b c => by simpa [add_sub_add_comm, add_mul] using norm_add_le_of_le (h y B a b c) (k y B a b c)⟩

theorem Approx.smul (h : Approx σ S z g ε) (c : ℂ) : Approx σ S z (c • g) (‖c‖ * ε) :=
  let ⟨R, h₁, h₂, _, he, h0, _, hs, h⟩ := h
  ⟨R, h₁, h₂, _, he.const_mul (norm_nonneg c), fun y => mul_nonneg (norm_nonneg c) (h0 y), _, smul_mem _ c hs,
    fun y B a b d => by simpa [← mul_sub, mul_assoc] using norm_mul_le_of_le (le_refl ‖c‖) (h y B a b d)⟩

theorem Approx.comp (h : Approx σ ∅ z g ε) (φ : U →+ U) (hφ : Function.Surjective φ) : Approx σ S (z ∘ φ) (g ∘ φ) ε :=
  let ⟨_, h₁, _, _, he, h⟩ := h
  ⟨∅, by simp, by simp, _, he.comp φ hφ, ((h.mono h₁).comp φ).mono (by simp)⟩

theorem approx_of_mostly (hS : R ⊆ S) (hR : R.Finite) {s} (hs : s ∈ span ℂ (σ.hom.compLeft U '' R)) {K : ℝ}
    (hK : 0 < K) (hε : 0 < ε) {P : U → Prop} (hP : Mostly P (ε / K))
    (h : ∀ y, ∀ B ≥ 1, ‖σ (z y)‖ ≤ B → (∀ r ∈ R, ‖σ (r y)‖ ≤ B) → ‖g y - s y‖ ≤ K * B ∧ (P y → ‖g y - s y‖ ≤ ε * B)) :
    Approx σ S z g (ε + ε) := by
  obtain ⟨e, he, h0, hP⟩ := hP
  refine ⟨R, hS, hR, _, (meanLE_const ε).add ((he.const_mul hK.le).of_le (mul_div_cancel₀ _ hK.ne').le),
    fun y => by have := h0 y; positivity, s, hs, fun y B a b c => ?_⟩
  obtain hy | hy := lt_or_ge (e y) 1
  · exact ((h y B a b c).2 (hP y hy)).trans (by gcongr; nlinarith [h0 y])
  · exact (h y B a b c).1.trans (by gcongr; nlinarith)

theorem eventually_approx_of_mem_span {I : Type} {l : Filter I} {S : I → Set (U → Qbar)} {z : I → U → Qbar}
    {φ : I → U → U} {T : Set (U → ℂ)} (h : ∀ g ∈ T, ∀ ε > 0, ∀ᶠ i in l, Approx σ (S i) (z i) (g ∘ φ i) ε)
    (hg : g ∈ span ℂ T) (hε : 0 < ε) : ∀ᶠ i in l, Approx σ (S i) (z i) (g ∘ φ i) ε := by
  induction hg using span_induction generalizing ε with
  | mem g hg => exact h g hg ε hε
  | zero => exact .of_forall fun _ => ⟨∅, by simp, by simp, _, (meanLE_const 0).of_le hε.le, by simp, 0, by simp⟩
  | add _ _ _ _ h h' =>
    exact ((h (half_pos hε)).and (h' (half_pos hε))).mono fun _ h => (h.1.add h.2).mono (fun _ => rfl) (by simp)
  | smul c _ _ h =>
    obtain ⟨η, hη, hc⟩ := exists_pos_mul_lt hε ‖c‖
    exact (h hη).mono fun _ h => (h.smul c).mono (fun _ => rfl) hc.le

variable {p : ℕ} [Fact p.Prime] [NormedSpace ℚ_[p] U]

def IsAlmostFixed (σ : Embedding) (ω : Curvature p U) (n : ℕ → U × Dual ℚ (Dual ℚ_[p] U)) (f : U → Qbar) : Prop :=
  (fun z => weyl ω (n z.1) (fun y => σ (f y)) z.2) ~[inDensity U atTop] fun z => σ (f z.2)

theorem eventually_approx_character {ω : Curvature p U} {n} {ι : Type} [Fintype ι] {P d : U → Qbar}
    {α β : ι → U → Qbar} {S : U → Set (U → Qbar)} (z : ℕ → U → Qbar) (hP : IsAlmostFixed σ ω n P)
    (hβ : ∀ i, IsAlmostFixed σ 0 n (β i)) (hd : BoundedInDensity fun x => σ (d x))
    (hd' : BoundedInDensity fun x => σ (d x)⁻¹)
    (h0 : ∀ᶠ x in conull U, ∀ᶠ y in conull U, d x * (P (y + x) * ∑ i, α i y * β i x) ≠ 0)
    (hr : ∀ᶠ x' in conull U, ∀ x,
      (fun y => d x' * (P (y + x') * ∑ i, α i y * β i x') / (d x * (P (y + x) * ∑ i, α i y * β i x))) ∈ S x)
    (hq : ∀ x i, (fun y => α i y * β i x / ∑ i, α i y * β i x) ∈ S x) (hε : 0 < ε) :
    ∀ᶠ q in inDensity U atTop, Approx σ (S q.2) (z q.1) (character (contract (n q.1).2 ω)) ε := by
  obtain ⟨η, hη, hηε⟩ := ((by fun_prop : Continuous fun η : ℝ => η + (η + 1) * (Fintype.card ι * η)).tendsto 0
    |>.eventually_le_const (u := ε / 2) (by simpa)).exists_gt
  refine eventually_of_bounded hd 0 fun C hC => eventually_of_bounded hd' (fun j => (n j).1) fun C' hC' => ?_
  have hκ : 0 < ε / 2 / (1 + C * C') / 2 := by positivity
  filter_upwards [tendsto_fst_inDensity.eventually (eventually_inDensity.1 (IsLittleO.bound hP hη) _ hκ),
    eventually_all.2 fun i => IsLittleO.bound (hβ i) hη, tendsto_snd_inDensity.eventually h0,
    (tendsto_add_inDensity fun j => (n j).1).eventually (h0.and hr)] with ⟨j, x⟩ hP hβ h0 ⟨h0', hr⟩ hd' hd
  simp only [Pi.sub_apply, Pi.zero_apply, add_zero, weyl_zero] at hP hβ h0 h0' hr hd hd' ⊢
  generalize n j = m at *
  have hd0 := left_ne_zero_of_mul h0'.exists.choose_spec
  rw [← add_halves ε]
  refine approx_of_mostly (Set.insert_subset (hr x) (Set.range_subset_iff.2 (hq x))) ((Set.finite_range _).insert _)
    (smul_mem _ (stdChar p (-(contract m.2 ω x + contract m.2 ω m.1 / 2)) * (σ (d x) * σ (d (x + m.1))⁻¹))
      (subset_span ⟨_, .inl rfl, rfl⟩)) (by positivity) (half_pos hε)
    ((hP.translate x).and (mostly_of_eventually h0 hκ)) fun y B hB _ hR => ⟨?_, fun ⟨hP, h0⟩ => ?_⟩
  · exact (norm_sub_le_of_le ((norm_character _ y).trans_le hB) (norm_mul_le_of_le
      (norm_mul_le_of_le (norm_stdChar_eq_one _).le (norm_mul_le_of_le hd hd')) (hR _ (.inl rfl)))).trans_eq (by ring)
  simp only [mul_ne_zero_iff] at h0
  obtain ⟨h₁, h₂, h₃⟩ := h0
  rw [← map_ne_zero σ.hom] at h₁ h₂ h₃ hd0
  have hρ : ‖weyl ω m (fun y => σ (P y)) (y + x) / σ (P (y + x)) - 1‖ ≤ η := by
    rwa [div_sub_one h₂, norm_div, div_le_iff₀ (norm_pos_iff.2 h₂)]
  have hν : ‖σ (∑ i, α i y * β i (x + m.1)) / σ (∑ i, α i y * β i x) - 1‖ ≤ ∑ _i : ι, η * B := by
    rw [div_sub_one h₃, ← map_sub, ← Finset.sum_sub_distrib, map_sum, Finset.sum_div]
    refine norm_sum_le_of_le _ fun i _ => ?_
    grw [← hR _ (.inr ⟨i, rfl⟩)]
    simp only [← mul_sub, map_mul, map_sub, map_div₀, norm_div, norm_mul]
    grw [hβ i]
    exact le_of_eq (by ring)
  have e : stdChar p (-(contract m.2 ω x + contract m.2 ω m.1 / 2)) =
      character (contract m.2 ω) y * stdChar p (-(contract m.2 ω (y + x) + contract m.2 ω m.1 / 2)) := by
    rw [character, ← AddChar.map_add_eq_mul, LinearMap.map_add]
    exact congrArg _ (by ring)
  rw [norm_sub_rev]
  refine (congrArg norm ?_).trans_le ((norm_mul_le_of_le (norm_character (contract m.2 ω) y).le
    (norm_add_le_of_le hρ (norm_mul_le_of_le (norm_add_le_of_le hρ norm_one.le) hν))).trans ?_)
  · simp only [e, weyl, Pi.smul_apply, smul_eq_mul, RingHom.compLeft_apply, Function.comp_apply, map_div₀, map_mul,
      map_inv₀, add_assoc y]
    generalize stdChar p _ = c
    field_simp
    ring
  · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    nlinarith

variable [FiniteDimensional ℚ_[p] U] {Λ : Embedding → Submodule ℚ (Dual ℚ_[p] U)} {ω : Embedding → Curvature p U}

theorem ae_isAlmostFixed_of_isSection (hf : IsSection Λ ω f) :
    ∀ᵐ σ, ∀ n, Tendsto n atTop (bohr (Λ σ)) → IsAlmostFixed σ (ω σ) n f := by
  filter_upwards [hf.limit, hf.1.inv.ae_boundedInDensity] with σ ⟨G, _, hG, hl⟩ hb n hn
  have ha := tendsto_add_inDensity (l := atTop) fun j => (n j).1
  refine IsLittleO.of_bound fun c hc => ?_
  obtain h | h := hf.1.eq_zero_or_ne_zero
  · filter_upwards [ha.eventually h, tendsto_snd_inDensity.eventually h] with z h h' using by simp [h, h']
  refine eventually_of_bounded hb 0 fun C hC => ?_
  have hη : 0 < c * C⁻¹ / 3 := by positivity
  have hl := (Tendsto.norm hl).eventually_le_const (norm_zero.trans_lt hη)
  filter_upwards [ha.eventually hl, tendsto_snd_inDensity.eventually (hl.and h),
    tendsto_fst_inDensity.eventually (hn.eventually (hasBase_iff.1 (hG 0) _ hη))] with z h₁ ⟨h₂, h0⟩ h₃ h
  have := norm_sub_le_of_le (norm_add_le_of_le
    ((norm_weyl (ω σ) (fun y => σ (f y) - G y) (n z.1) z.2).trans_le h₁) (h₃ z.2)) h₂
  refine le_trans (b := c * C⁻¹) (by simpa [weyl_sub, add_thirds] using this) ?_
  gcongr
  exact inv_le_of_inv_le₀ (by simpa) (by simpa using h)

theorem ae_isAlmostFixed (hf : HasCurvature Λ ω f) :
    ∀ᵐ σ, ∀ n, Tendsto n atTop (bohr (Λ σ)) → IsAlmostFixed σ (ω σ) n f := by
  obtain ⟨η, D, h0, h₁, h₂⟩ := hf.2
  filter_upwards [ae_isAlmostFixed_of_isSection h₁, ae_isAlmostFixed_of_isSection h₂] with σ h₁ h₂ n hn
  refine ((IsEquivalent.div (h₂ n hn) (h₁ n hn)).congr_left ?_).congr_right
    ((tendsto_snd_inDensity.eventually h0).mono fun z h => by simp [h])
  filter_upwards [(tendsto_add_inDensity fun j => (n j).1).eventually h0] with z h
  have : weyl (η σ) (n z.1) (fun y => σ (D y)) z.2 ≠ 0 := by
    rwa [← norm_ne_zero_iff, norm_weyl, norm_ne_zero_iff, map_ne_zero]
  simp [weyl_mul, this]

theorem ae_exists_trigonometric (hf : HasCurvature Λ 0 f) : ∀ᵐ σ : Embedding, ∀ ε > 0,
    ∃ g ∈ span ℂ (character '' (Λ σ : Set (Dual ℚ_[p] U))), Approx σ ∅ f (fun y => σ (f y) - g y) ε := by
  obtain ⟨D, hD, h0, h⟩ := hf.ae_exists_ratio
  filter_upwards [h, hD.inv.ae_boundedInDensity] with σ ⟨η, F, G, hF, hG, hl, h⟩ hb ε hε
  have hκ : 0 < ε / 4 / 1 / 2 := by positivity
  obtain ⟨C, hC, hb⟩ := exists_mostly_le hb hκ
  have hC' : 0 < C⁻¹ / 2 := by positivity
  let φ (t : ℂ) : ℂ := ((max ‖t‖ (C⁻¹ / 2 * (C⁻¹ / 2)))⁻¹ : ℝ)
  have hφ : Continuous φ := Complex.continuous_ofReal.comp (.inv₀ (by fun_prop) fun _ => by positivity)
  let P (f : U → ℂ) := Bounded f ∧ HasBase (Λ σ) 0 f
  have mul (f g) (hf : P f) (hg : P g) : P fun y => f y * g y := ⟨hf.1.mul hg.1, by simpa using hf.2.mul hg.2 hf.1 hg.1⟩
  have hP {F} (hF : IsNilsequence η F ∧ HasBase (Λ σ) η F) : P fun y => F y * conj (G y) :=
    ⟨hF.1.bounded.mul hG.1.bounded.star, by simpa using hF.2.mul hG.2.star hF.1.bounded hG.1.bounded.star⟩
  have h₁ : P fun y => φ (G y * conj (G y)) := ⟨(hP hG).1.map hφ, (((hP hG).1.isUniformLimit_map (P := P) (hP hG)
    (by simpa [mul_comm] using hP hG) (fun c => ⟨bounded_const c, hasBase_const _ c⟩)
    (fun _ _ h h' => ⟨h.1.add h'.1, h.2.add h'.2⟩) mul hφ).mono fun _ h => h.2).hasBase⟩
  have h₂ := mul _ _ (hP hF) h₁
  obtain ⟨g, hg, hd⟩ := h₂.2.isUniformLimit h₂.1 _ hκ
  obtain ⟨K, hK, hgK⟩ := (h₂.1.sub ⟨_, hd⟩).exists_pos
  let θ (y) := ‖G y‖ * ‖G y‖ / max (‖G y‖ * ‖G y‖) (C⁻¹ / 2 * (C⁻¹ / 2))
  have hθ (y) : 0 ≤ θ y ∧ θ y ≤ 1 := ⟨by positivity, div_le_one_of_le₀ (le_max_left ..) (by positivity)⟩
  have k₁ : Approx σ ∅ f (fun y => (1 - θ y : ℝ) * σ (f y)) (ε / 4 + ε / 4) := by
    refine approx_of_mostly le_rfl Set.finite_empty (zero_mem _) one_pos (by positivity) (hb.and (mostly_of_eventually
      (h0.and ((Tendsto.norm hl).eventually_le_const (norm_zero.trans_lt hC'))) hκ)) fun y B hB hz _ => ?_
    rw [Pi.zero_apply, sub_zero]
    refine ⟨norm_mul_le_of_le ?_ hz, fun ⟨a, b, c⟩ => norm_mul_le_of_le ?_ hz⟩ <;>
      rw [Complex.norm_of_nonneg (sub_nonneg.2 (hθ y).2)]
    · linarith [hθ y]
    have : C⁻¹ ≤ ‖σ (D y)‖ := inv_le_of_inv_le₀ (by simpa) (by simpa using a)
    have := mul_self_le_mul_self (b := ‖G y‖) hC'.le (by linarith [norm_sub_norm_le (σ (D y)) (G y)])
    linarith [show θ y = 1 from (div_eq_one_iff_eq (by positivity)).2 (max_eq_left this).symm]
  have k₂ : Approx σ ∅ f (fun y => θ y * σ (f y) - g y) (ε / 4 + ε / 4) := by
    refine approx_of_mostly (K := 1 + K) le_rfl Set.finite_empty (zero_mem _) (by positivity) (by positivity)
      (mostly_of_eventually (((hG.1.bounded.star.mul h₁.1).mul_tendsto h).norm.eventually_le_const
        (norm_zero.trans_lt hκ)) (by positivity)) fun y B hB hz _ => ?_
    rw [Pi.zero_apply, sub_zero]
    refine ⟨(norm_sub_le_of_le (r₂ := K) (norm_mul_le_of_le ((Complex.norm_of_nonneg (hθ y).1).trans_le (hθ y).2) hz)
      (by simpa using hgK y)).trans (by nlinarith),
      fun h => (congrArg norm ?_).trans_le ((norm_add_le_of_le h (hd y)).trans (by nlinarith))⟩
    rw [show (θ y : ℂ) = G y * conj (G y) * φ (G y * conj (G y)) by simp [θ, φ, Complex.mul_conj', sq, div_eq_mul_inv]]
    ring
  exact ⟨g, hg, (k₁.add k₂).mono (fun y => by simp; ring) (by linarith)⟩

end MainClauses.AnabelianReciprocity.Forms.Theta.Zhang
