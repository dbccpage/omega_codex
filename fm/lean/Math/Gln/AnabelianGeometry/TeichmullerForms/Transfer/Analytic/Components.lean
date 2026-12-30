import Gln.AnabelianGeometry.TeichmullerForms.Transfer.Analytic.Affine

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Transfer.Analytic
open Filter Topology Set MeasureTheory

variable {F : Type} [Field F] [Algebra Qbar F] {d : ℕ} {C : Coordinates F d} {ι : Qbar →+* ℂ}
  {R : AffineModel C} {z : Point F} {l : Filter (Point F)} {g : F} {n : ℕ}

theorem isNontrivial_place (ι : Qbar →+* ℂ) : (NumberField.place ι).IsNontrivial := ⟨2, by simp [map_ofNat ι]⟩

variable (ι) in
def IsIndependent (c : Fin n → ℂ) : Prop := ∀ a : Fin n → Qbar, ∑ j, c j * ι (a j) = 0 → ∀ j, a j = 0

theorem exists_independent_sum {V : Submodule Qbar F} (hV : V ≤ R.ring.toSubmodule) {h : R.domain ι → ℂ}
    (hh : h ∈ Submodule.span ℂ (value '' (V : Set F))) : ∃ (n : ℕ) (c : Fin n → ℂ) (f : Fin n → F),
      IsIndependent ι c ∧ (∀ j, f j ∈ V) ∧ ∀ p, h p = ∑ j, c j * value (f j) p := by
  let := ι.toAlgebra
  obtain ⟨m, a, G, rfl⟩ := Submodule.mem_span_set'.1 hh
  choose g hg he using fun k => (G k).2
  have := Module.Finite.span_of_finite Qbar (finite_range a)
  let B := Module.finBasis Qbar (Submodule.span Qbar (range a))
  have hs (x : Qbar) (y : ℂ) : x • y = y * ι x := mul_comm (ι x) y
  have (k : Fin m) : ∃ b : Fin _ → Qbar, ∑ j, (B j).1 * ι (b j) = a k :=
    ⟨_, by simpa only [Submodule.coe_sum, Submodule.coe_smul, hs] using
      congrArg Subtype.val (B.sum_repr ⟨a k, Submodule.subset_span ⟨k, rfl⟩⟩)⟩
  choose b hb using this
  refine ⟨_, fun j => B j, fun j => ∑ k, b k j • g k, fun x hx => Fintype.linearIndependent_iff.1 B.linearIndependent x
    (Subtype.ext (by simpa [hs] using hx)), fun j => V.sum_mem fun k _ => V.smul_mem _ (hg k), fun p => ?_⟩
  simp only [AffineModel.value_sum p _ fun k => hV (V.smul_mem _ (hg k)), AffineModel.value_smul p _ (hV (hg _)),
    Finset.mul_sum, he]
  rw [Finset.sum_comm]
  simp [← mul_assoc, ← Finset.sum_mul, hb]

theorem mem_span_of_eq_sum {J : Type*} [Fintype J] {V : Set F} {h : R.domain ι → ℂ} {c : J → ℂ} {f : J → F}
    (hh : ∀ p, h p = ∑ j, c j * value (f j) p) (hf : ∀ j, f j ∈ V) : h ∈ Submodule.span ℂ (value '' V) := by
  rw [show h = ∑ j, c j • value (f j) by ext; simp [hh]]
  exact sum_mem fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, hf j, rfl⟩)

variable (ι) in
structure Approaches (l : Filter (Point F)) (z : Point F) : Prop where
  neBot : l.NeBot
  mem : ∀ f, ∀ᶠ y : Point F in l, f ∈ y.ring
  tendsto : ∀ f ∈ z.ring, Tendsto (fun y : Point F => ι (y f)) l (𝓝 (ι (z f)))

theorem exists_approaches (ι : Qbar →+* ℂ) (z : Point F) : ∃ l, Approaches ι l z := by
  choose y h1 h2 using fun k : Finset F × ℕ => z.exists_near (isNontrivial_place ι)
    (k.1.finite_toSet.inter_of_left z.ring) k.1.finite_toSet inter_subset_right (Nat.one_div_pos_of_nat (n := k.2))
  have hm (f : F) : ∀ᶠ k : Finset F × ℕ in atTop ×ˢ atTop, f ∈ k.1 :=
    ((eventually_ge_atTop ({f} : Finset F)).prod_inl _).mono fun _ h => h (by simp)
  refine ⟨map y (atTop ×ˢ atTop), inferInstance, fun f => (hm f).mono fun k h => (h1 k f h).1, fun f hf => ?_⟩
  rw [tendsto_map'_iff, ← tendsto_sub_nhds_zero_iff]
  exact squeeze_zero_norm' ((hm f).mono fun k h => by simpa using (h2 k f ⟨h, hf⟩).2.le)
    (tendsto_one_div_add_atTop_nhds_zero_nat.comp tendsto_snd)

namespace Approaches
variable (h : Approaches ι l z)
include h

theorem ne_zero (hg : g ≠ 0) : ∀ᶠ y : Point F in l, y g ≠ 0 :=
  ((h.mem g).and (h.mem g⁻¹)).mono fun y hy => y.value_ne_zero_iff.2 ⟨hg, hy⟩

theorem tendsto_div {f : F} (hg : g ≠ 0) (hf : f / g ∈ z.ring) :
    Tendsto (fun y : Point F => ι (y f) / ι (y g)) l (𝓝 (ι (z (f / g)))) :=
  (h.tendsto _ hf).congr' (((h.mem f).and (h.ne_zero hg)).mono fun y hy => by simp [y.value_div hy.1 hy.2])

theorem ring_le (R : AffineModel C) : ∀ᶠ y : Point F in l, R.ring ≤ y.subalgebra := by
  obtain ⟨G, hG⟩ := R.fg
  exact (G.eventually_all.2 fun f _ => h.mem f).mono fun y hy => hG ▸ Algebra.adjoin_le hy

theorem eventually_point (hz : R.ring ≤ z.subalgebra) {P : R.domain ι → Prop} (hP : ∀ᶠ p in 𝓝 (point ι z hz), P p) :
    ∀ᶠ y in l, ∃ hy, P (point ι y hy) := by
  have : Tendsto (fun y : {y : Point F // R.ring ≤ y.subalgebra} => point ι y.1 y.2) (comap Subtype.val l)
      (𝓝 (point ι z hz)) := AffineModel.tendsto_of_value fun f hf => by
    simp only [value_point _ _ hf]
    exact (h.tendsto f (hz hf)).comp tendsto_comap
  filter_upwards [h.ring_le R, eventually_comap.1 (this.eventually hP)] with y hy h
  exact ⟨hy, h ⟨y, hy⟩ rfl⟩

theorem div_mem {c : Fin n → ℂ} (hc : IsIndependent ι c) {f : Fin n → F} (hg : g ≠ 0) (K : ℝ)
    (hb : ∀ᶠ y : Point F in l, ‖∑ j, c j * ι (y (f j))‖ ≤ K * ‖ι (y g)‖) (j : Fin n) : f j / g ∈ z.ring := by
  have := h.neBot
  have : Nonempty (Fin n) := ⟨j⟩
  obtain ⟨k, hk⟩ := Finite.exists_max fun j => z.ring.valuation (f j)
  have hm {a b : F} (h : z.ring.valuation a ≤ z.ring.valuation b) : a / b ∈ z.ring :=
    z.ring.mem_of_valuation_le_one _ (by rw [map_div₀]; exact div_le_one_of_le₀ h zero_le)
  refine hm ((hk j).trans (not_lt.1 fun hlt => ?_))
  have h0 : f k ≠ 0 := fun h => by simp [h] at hlt
  have hz : z (g / f k) = 0 := (z.value_eq_zero_iff (hm hlt.le)).2 (z.ring.mem_nonunits_iff.2 (by
    rwa [map_div₀, div_lt_one₀ (zero_le.trans_lt hlt)]))
  have := le_of_tendsto_of_tendsto (tendsto_finsetSum .univ fun j _ => (h.tendsto_div h0 (hm (hk j))).const_mul (c j)).norm
    ((h.tendsto_div h0 (hm hlt.le)).norm.const_mul K) (hb.mono fun y hy => by
      simp only [← mul_div_assoc, ← Finset.sum_div, norm_div]
      gcongr)
  simpa [h0] using hc (fun j => z (f j / f k)) (by simpa [hz] using this) k

end Approaches

theorem mem_span_of_value_mul {V : Submodule Qbar F} (hV : V ≤ R.ring.toSubmodule) {h : R.domain ι → ℂ}
    (hc : Continuous h) (hg : g ∈ R.ring) (h0 : g ≠ 0)
    (hh : (fun p => value g p * h p) ∈ Submodule.span ℂ (value '' (V : Set F))) :
    h ∈ Submodule.span ℂ (value '' {f | f ∈ R.ring ∧ g * f ∈ V}) := by
  obtain ⟨n, c, f, hi, hf, he⟩ := exists_independent_sum hV hh
  obtain ⟨G, hG⟩ := R.fg
  have hm j : f j / g ∈ R.ring := R.div_mem_of_isIntegral (hV (hf j)) hg <| by
    rw [← hG]
    refine (Point.isIntegral_iff G.finite_toSet).2 fun z hz => ?_
    have hz : R.ring ≤ z.subalgebra := hG ▸ Algebra.adjoin_le hz
    obtain ⟨l, hl⟩ := exists_approaches ι z
    refine hl.div_mem hi h0 (‖h (point ι z hz)‖ + 1) ?_ j
    filter_upwards [hl.eventually_point hz ((hc.norm.tendsto _).eventually_le_const (lt_add_one _))] with y ⟨hy, hb⟩
    simp only [← value_point y hy (hV (hf _)), ← value_point y hy hg, ← he]
    grw [norm_mul, hb, mul_comm]
  refine mem_span_of_eq_sum (c := c) (f := fun j => f j / g) (congrFun ((hc.ae_eq_iff_eq volume (by fun_prop)).1 ?_))
    fun j => ⟨hm j, by rw [mul_div_cancel₀ _ h0]; exact hf j⟩
  filter_upwards [ae_value_ne_zero hg h0] with p hp
  refine mul_left_cancel₀ hp ((he p).trans ?_)
  simp only [Finset.mul_sum, mul_left_comm (value g p), ← value_mul p hg (hm _), mul_div_cancel₀ _ h0]

end MainClauses.AnabelianReciprocity.Forms.Transfer.Analytic
