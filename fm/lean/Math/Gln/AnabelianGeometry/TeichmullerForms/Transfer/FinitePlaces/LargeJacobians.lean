import Gln.AnabelianGeometry.TeichmullerForms.Transfer.FinitePlaces.Restriction
import Gln.AnabelianGeometry.TeichmullerForms.Transfer.FinitePlaces.SeparatingFunctions

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Transfer.Nonarch.Level
open Matrix
open scoped Pointwise

variable {F : Type} [Field F] [Algebra Qbar F] {d : ℕ} {v : AbsoluteValue Qbar ℝ}

theorem abs_det_le (hv : IsNonarchimedean v) {A : Matrix (Fin d) (Fin d) Qbar} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ i j, v (A i j) ≤ c) : v A.det ≤ c ^ d := by
  rw [det_apply]
  refine abs_sum_le hv (by positivity) fun σ _ => ?_
  rw [v.map_units_int_smul, map_prod]
  calc ∏ i, v (A (σ i) i) ≤ ∏ _i : Fin d, c := by gcongr; exact h _ _
    _ = c ^ d := by simp

theorem exists_large_det (hv : IsNonarchimedean v) {ι : Type} [Finite ι] (y : ι → Fin d → Qbar) {L : ℝ}
    (hL : 0 ≤ L) (h : ∀ ξ M, 0 ≤ M → (∀ i, v (y i ⬝ᵥ ξ) ≤ M) → ∀ j, v (ξ j) ≤ L * M) :
    ∃ I : Fin d → ι, 1 ≤ L ^ d * v (of (y ∘ I)).det := by
  classical
  have := Fintype.ofFinite ι
  have hspan : Submodule.span Qbar (Set.range y) = ⊤ := by
    by_contra hne
    obtain ⟨φ, hφ, hle⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hne)
    have e (a) : φ a = a ⬝ᵥ fun i => φ fun j => if i = j then 1 else 0 := φ.pi_apply_eq_sum_univ a
    have := h _ 0 le_rfl fun i => by rw [← e, LinearMap.mem_ker.1 (hle (Submodule.subset_span ⟨i, rfl⟩)), map_zero]
    refine hφ (LinearMap.ext fun a => ?_)
    simp only [mul_zero, v.nonpos_iff] at this
    simp [e a, this]
  obtain ⟨I₀, hI₀⟩ : ∃ I : Fin d → ι, (of (y ∘ I)).det ≠ 0 := by
    by_contra! h₀
    choose c hc using fun j => (Submodule.mem_span_range_iff_exists_fun Qbar).1
      (hspan ▸ Submodule.mem_top : (1 : Matrix (Fin d) (Fin d) Qbar) j ∈ Submodule.span Qbar (Set.range y))
    have := (detRowAlternating (n := Fin d) (R := Qbar)).toMultilinearMap.map_sum fun j i => c j i • y i
    simp only [hc, MultilinearMap.map_smul_univ] at this
    exact one_ne_zero (det_one.symm.trans (this.trans (Finset.sum_eq_zero fun I _ => smul_eq_zero_of_right _ (h₀ I))))
  have : Nonempty (Fin d → ι) := ⟨I₀⟩
  obtain ⟨I, hI⟩ := Finite.exists_max fun I : Fin d → ι => v (of (y ∘ I)).det
  have hpos := (v.pos hI₀).trans_le (hI I₀)
  refine ⟨I, ?_⟩
  set A := of (y ∘ I)
  have hadj (j k) : v (A.adjugate j k) ≤ L * v A.det := by
    refine h (fun j => A.adjugate j k) _ hpos.le (fun i => (le_of_eq ?_).trans (hI (Function.update I k i))) j
    rw [Function.comp_update]
    refine congrArg v (Eq.trans ?_ (cramer_transpose_apply A (y i) k))
    rw [cramer_eq_adjugate_mulVec, ← adjugate_transpose, dotProduct_comm]
    rfl
  have e : v A.det * v A.adjugate.det = v A.det ^ d := by
    rw [← map_mul, ← det_mul, mul_adjugate]
    simp
  refine le_of_mul_le_mul_right ?_ (pow_pos hpos d)
  calc 1 * v A.det ^ d = v A.det * v A.adjugate.det := by rw [e, one_mul]
    _ ≤ v A.det * (L * v A.det) ^ d := by gcongr; exact abs_det_le hv (by positivity) hadj
    _ = _ := by ring

structure JetLE (v : AbsoluteValue Qbar ℝ) (z : Point F) (D : Derivation Qbar F F) (M α : ℝ) (f : F) : Prop where
  mem : f ∈ z.ring
  deriv_mem : D f ∈ z.ring
  le : v (z f) ≤ α
  deriv_le : v (z (D f)) ≤ α * M

namespace JetLE
variable {z : Point F} {D : Derivation Qbar F F} {M α β : ℝ} {f g : F}

theorem mul (hf : JetLE v z D M α f) (hv : IsNonarchimedean v) (hg : JetLE v z D M β g) :
    JetLE v z D M (α * β) (f * g) := by
  have e : D (f * g) = f * D g + g * D f := D.leibniz f g
  have h₁ := mul_mem hf.mem hg.deriv_mem
  have h₂ := mul_mem hg.mem hf.deriv_mem
  have hα := (v.nonneg _).trans hf.le
  have hβ := (v.nonneg _).trans hg.le
  refine ⟨mul_mem hf.mem hg.mem, e ▸ add_mem h₁ h₂, ?_, ?_⟩
  · rw [z.value_mul hf.mem hg.mem, map_mul]
    exact mul_le_mul hf.le hg.le (v.nonneg _) hα
  rw [e, z.value_add h₁ h₂, z.value_mul hf.mem hg.deriv_mem, z.value_mul hg.mem hf.deriv_mem]
  refine (hv _ _).trans (max_le ?_ ?_) <;> rw [map_mul]
  · exact (mul_le_mul hf.le hg.deriv_le (v.nonneg _) hα).trans_eq (by ring)
  · exact (mul_le_mul hg.le hf.deriv_le (v.nonneg _) hβ).trans_eq (by ring)

theorem mul_pow (hf : JetLE v z D M α f) (hv : IsNonarchimedean v) (hg : JetLE v z D M β g) (n : ℕ) :
    JetLE v z D M (α * β ^ n) (f * g ^ n) := by
  induction n with
  | zero => simpa
  | succ n ih => simpa only [pow_succ, mul_assoc] using ih.mul hv hg

theorem inv (hf : JetLE v z D M α f) (hm : f⁻¹ ∈ z.ring) (hβ : v (z f⁻¹) ≤ β) :
    JetLE v z D M (β ^ 2 * α) f⁻¹ := by
  have e : D f⁻¹ = -f⁻¹ ^ 2 * D f := D.leibniz_inv f
  have h₁ := neg_mem (pow_mem hm 2)
  refine ⟨hm, e ▸ mul_mem h₁ hf.deriv_mem, ?_, ?_⟩
  · calc v (z f⁻¹) = v (z f⁻¹) ^ 2 * v (z f) := by
          rw [z.value_inv, map_inv₀]
          by_cases h : v (z f) = 0
          · simp [h]
          · field_simp
      _ ≤ _ := by gcongr; exact hf.le
  · rw [e, z.value_mul h₁ hf.deriv_mem, map_mul, z.value_neg, v.map_neg, z.value_pow, map_pow, mul_assoc]
    gcongr
    exact hf.deriv_le

end JetLE

variable {p : ℕ} [Fact p.Prime] {A : PeriodMap p F}

theorem derivation_mem_stalk (hA : A.IsEtaleOn A.tower Set.univ) {z : Point F} {s f : F} (hs : z.InChart A.t s)
    {D : Derivation Qbar F F} (hD : ∀ s' ∈ A.t, D (s' / s) ∈ z.stalk A.X A.t) (hf : f ∈ z.stalk A.tower A.t) :
    D f ∈ z.stalk A.tower A.t := by
  obtain ⟨d, C₀, -⟩ := A.isSmoothLevel.exists_coordinates
  obtain ⟨C, hC, hx⟩ := A.exists_isEtaleAt C₀ hs
  have hC := Point.IsUnramified.isEtaleAt (hA z trivial) A.isLinearSystem A.le_tower hC
  rw [C.derivation_apply D, ← Point.mem_localRing (A.isLinearSystem.mono A.le_tower)]
  refine sum_mem fun i _ => mul_mem (Point.stalk_mono A.le_tower ?_) (hC.D_mem i f hf)
  simpa [A.isLinearSystem.ne_zero hs.1] using hD _ (hx i)

theorem exists_stretching (hA : A.IsEtaleOn A.tower Set.univ) (h : A.LargeDerivatives) :
    ∃ (a N : ℕ) (c : ℝ), 1 ≤ c ∧ ∀ (n : ℕ) v, IsAbove v p → ∃ f : Fin N → F,
      (∀ i, ∀ s ∈ A.t, f i / s ^ a ∈ chart (A.level n) A.t s) ∧ (∀ i, Dominated v (A.t ^ a) c (f i)) ∧
      ∀ (z : Point F) s R, z.InChart A.t s → (∀ s' ∈ A.t, v (z (s' / s)) ≤ R) →
        (∀ i, v (z (f i / s ^ a)) ≤ c * R ^ a) ∧
        ∀ D : Derivation Qbar F F, (∀ g ∈ z.stalk A.X A.t, D g ∈ z.stalk A.X A.t) → ∀ M,
          (∀ i, v (z (D (f i / s ^ a))) ≤ M) → (∀ s' ∈ A.t, v (z (D (s' / s))) ≤ M) →
            ∀ s' ∈ A.t, v (z (D (s' / s))) ≤ c ^ 2 * R ^ (2 * a + 2) * M / p ^ n := by
  obtain ⟨a, N, c₀, h⟩ := h
  obtain ⟨c, hc₀, hc⟩ := exists_ge_ge c₀ 1
  refine ⟨a, N, c, hc, fun n v hv => ?_⟩
  have ht := A.isLinearSystem
  have hna := hv.isNonarchimedean
  have hp : (0 : ℝ) < p := mod_cast hv.prime.pos
  obtain ⟨f, hf, h⟩ := h n v hna hv.apply_eq
  have hch (i) := (mem_sections_pow (ht.mono (A.le_level n))).1 ((hf i).2.mem_sections (hf i).1)
  refine ⟨f, hch, fun i => (hf i).2.mono hc₀, fun z s R hs hR => ?_⟩
  obtain ⟨s₁, hs₁, h₁⟩ := ht.exists_inChart_le_one v z
  have hs₀ := ht.ne_zero hs.1
  have hs₁₀ := ht.ne_zero hs₁.1
  have hR₁ : 1 ≤ R := by simpa [hs₀] using hR s hs.1
  have hle (i) : v (z (f i / s ^ a)) ≤ c * R ^ a := by
    obtain ⟨hm, hb⟩ := (dominated_pow_iff ht).1 ((hf i).2.mono hc₀) z s₁ hs₁ h₁
    rw [show f i / s ^ a = f i / s₁ ^ a * (s₁ / s) ^ a by rw [div_pow]; field_simp,
      z.value_mul hm (pow_mem (hs.2 _ hs₁.1) _), map_mul, z.value_pow, map_pow]
    gcongr
    exact hR _ hs₁.1
  refine ⟨hle, fun D hD M hMf hMt => ?_⟩
  have hM : 0 ≤ M := (v.nonneg _).trans (hMt s hs.1)
  have hDt {s} (hs : z.InChart A.t s) (s') (hs' : s' ∈ A.t) := hD _ (hs.mem_stalk (div_mem_chart ht hs.1 hs'))
  have hinv := JetLE.inv (v := v) (D := D) (M := M) (β := 1) ⟨hs.2 _ hs₁.1,
    Point.mem_ring_of_mem_stalk (hDt hs _ hs₁.1), hR _ hs₁.1, (hMt _ hs₁.1).trans (le_mul_of_one_le_left hM hR₁)⟩
    (by simpa using hs₁.2 _ hs.1) (by rw [inv_div]; exact h₁ _ hs.1)
  have hjet (i) : JetLE v z D M (c * R ^ a * R ^ a) (f i / s₁ ^ a) := by
    have := JetLE.mul_pow ⟨hs.chart_le (hch i s hs.1), Point.mem_ring_of_mem_stalk (derivation_mem_stalk hA hs
      (hDt hs) (hs.mem_stalk (chart_mono (A.level_le_tower n) (hch i s hs.1)))), hle i,
      (hMf i).trans (le_mul_of_one_le_left hM (one_le_mul_of_one_le_of_one_le hc (one_le_pow₀ hR₁)))⟩ hna hinv a
    rwa [one_pow, one_mul, inv_div, div_pow, div_mul_div_cancel₀ (pow_ne_zero _ hs₀)] at this
  obtain ⟨b, hb, hzb, hbD⟩ := hs₁.exists_denominator ht (ht.finite.image fun s' => D (s' / s₁))
    (Set.image_subset_iff.2 (hDt hs₁))
  have hbz : b ∈ z.ring := hs₁.chart_le hb
  have hlift (g) (hg : g ∈ chart A.tower A.t s₁) : (b • D) g ∈ chart A.tower A.t s₁ := by
    have (z' : Point F) (hz' : z'.InChart A.t s₁) := derivation_mem_stalk (D := b • D) hA hz'
      (fun s' hs' => hz'.mem_stalk (hbD _ ⟨s', hs', rfl⟩)) (hz'.mem_stalk hg)
    exact (mem_chart_iff ht.finite hs₁.1).2
      ⟨Point.mem_of_mem_stalk (this z hs₁), fun z' hz' => Point.mem_ring_of_mem_stalk (this z' hz')⟩
  have hjet₁ (s') (hs' : s' ∈ A.t) : JetLE v z D (c * (c * R ^ a * R ^ a * M) / p ^ n) 1 (s' / s₁) := by
    have hm := Point.mem_ring_of_mem_stalk (hDt hs₁ _ hs')
    refine ⟨hs₁.2 _ hs', hm, h₁ _ hs', ?_⟩
    obtain ⟨i, hi⟩ := h z s₁ hs₁ h₁ _ hlift s' hs'
    simp only [Derivation.smul_apply, smul_eq_mul] at hi
    rw [z.value_mul hbz hm, z.value_mul hbz (hjet i).deriv_mem, map_mul, map_mul, mul_left_comm,
      mul_left_comm c₀] at hi
    rw [one_mul, le_div_iff₀' (by positivity)]
    exact (le_of_mul_le_mul_left hi (v.pos hzb)).trans
      (mul_le_mul hc₀ (hjet i).deriv_le (v.nonneg _) (by positivity))
  intro s' hs'
  have := ((hjet₁ s' hs').mul hna ((hjet₁ s hs.1).inv (β := R) (by simpa using hs.2 _ hs₁.1)
    (by rw [inv_div]; exact hR _ hs₁.1))).deriv_le
  rw [inv_div, div_mul_div_cancel₀ hs₁₀] at this
  exact this.trans_eq (by ring)

end MainClauses.AnabelianReciprocity.Forms.Transfer.Nonarch.Level
