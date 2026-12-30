import Gln.AnabelianGeometry.TeichmullerForms.Siegel.Sections
import Gln.AnabelianGeometry.TeichmullerForms.Siegel.Expansion
import Gln.AnabelianGeometry.TeichmullerForms.Siegel.NoetherNormalization

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Siegel
open Filter Transfer
open scoped Pointwise

variable {p : ℕ} [hp : Fact p.Prime] {F : Type} [Field F] [Algebra Qbar F] (A : PeriodMap p F) {s : F}

namespace Sections

structure IsTangentVector (s : F) (v : AbsoluteValue Qbar ℝ) (z : Point F) (D : Derivation Qbar F F) :
    Prop where
  isNonarchimedean : IsNonarchimedean v
  above : v p = (p : ℝ)⁻¹
  inChart : z.InChart A.t s
  le_one : ∀ s' ∈ A.t, v (z (s' / s)) ≤ 1
  mem_chart : ∀ h ∈ chart A.tower A.t s, D h ∈ chart A.tower A.t s

theorem expansion_order (hs : s ∈ A.t) (y) :
    ∃ C : ℝ, ∀ᶠ k : ℕ in atTop, ∀ v z D, IsTangentVector A s v z D →
      ∃ w, ‖w‖ ≤ p ^ k ∧ p ^ (2 * k) * v (z (D (A.θ y / s))) ≤ C * v (z (D (A.θ w / s))) := by
  have := countable A
  let R := chart A.tower A.t s
  let _ : Algebra ℚ R := Algebra.compHom _ (algebraMap ℚ Qbar)
  choose B hB using fun f : R => exists_bound_chart A hs f.2
  obtain ⟨w, hw⟩ := A.subset_range hs
  obtain ⟨C, hC⟩ := (isThetaFamily_tower A hs).expansion
    ⟨w, Subtype.ext ((div_eq_one_iff_eq (A.isLinearSystem.ne_zero hs)).2 hw)⟩ B y
  refine ⟨C, hC.mono fun k hk v z D h => ?_⟩
  let x := z.eval R h.inChart.chart_le
  let v' : MulRingSeminorm R :=
    { toFun f := v (x f)
      map_zero' := by simp only [map_zero]
      map_one' := by simp only [map_one]
      map_mul' f g := by simp only [map_mul]
      neg' f := by simp only [map_neg, v.map_neg]
      add_le' f g := by simpa only [map_add] using v.add_le _ _ }
  let D' : Derivation ℚ R R := .mk'
    (AddMonoidHom.mk' (fun f : R => (⟨D f, h.mem_chart f f.2⟩ : R))
      fun f g => Subtype.ext (map_add D f.1 g.1)).toRatLinearMap fun f g => Subtype.ext (D.leibniz f.1 g.1)
  exact hk v' (fun f g => (congrArg v (map_add x f g)).trans_le (h.isNonarchimedean _ _))
    ((congrArg v (map_natCast x p)).trans h.above)
    (fun f => hB f v h.isNonarchimedean h.above z h.inChart h.le_one) D'

theorem expansion_level (hs : s ∈ A.t) {s' : F} (hs' : s' ∈ A.t) :
    ∀ᶠ c : ℝ in atTop, ∀ (n : ℕ) v z D, IsTangentVector A s v z D →
      ∃ f ∈ (A.t ∪ A.θ '' {w | ‖w‖ ≤ p ^ n}) ∩ A.level n,
        p ^ n * v (z (D (s' / s))) ≤ c * v (z (D (f / s))) := by
  have h1 : (1 : ℝ) ≤ p := Nat.one_le_cast.2 hp.out.one_le
  obtain ⟨y, rfl⟩ := A.subset_range hs'
  obtain ⟨C, hC⟩ := expansion_order A hs y
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.1 hC
  filter_upwards [eventually_ge_atTop (p ^ (2 * k₀ + 2) : ℝ), eventually_ge_atTop (p ^ 3 * C)]
    with c hc hc' n v z D h
  rcases le_total n (2 * k₀ + 2) with hn | hn
  · exact ⟨_, ⟨.inl hs', le_level A n (A.isLinearSystem.subset hs')⟩,
      mul_le_mul_of_nonneg_right ((pow_le_pow_right₀ h1 hn).trans hc) (v.nonneg _)⟩
  obtain ⟨w, hw, hle⟩ := hk₀ (n / 2 - 1) (by omega) v z D h
  refine ⟨A.θ w, ⟨.inr ⟨w, hw.trans (pow_le_pow_right₀ h1 (by omega)), rfl⟩, θ_mem_level A hw (by omega)⟩, ?_⟩
  calc _ ≤ p ^ (3 + 2 * (n / 2 - 1)) * v (z (D (A.θ y / s))) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h1 (by omega)) (v.nonneg _)
    _ ≤ p ^ 3 * C * v (z (D (A.θ w / s))) := by
        rw [pow_add, mul_assoc, mul_assoc]
        exact mul_le_mul_of_nonneg_left hle (by positivity)
    _ ≤ _ := by gcongr

theorem exists_sections_dominating_derivatives : ∃ N : ℕ, ∀ (n : ℕ) (v : AbsoluteValue Qbar ℝ) (c : ℝ) (S : Set F),
    IsNonarchimedean v → 0 ≤ c → S.Finite → (∀ f ∈ S, f ∈ A.level n ∧ Dominated v A.t c f) → ∀ s : F,
      ∃ f : Fin N → F, (∀ i, f i ∈ A.level n ∧ Dominated v A.t c (f i)) ∧
        ∀ z D, IsTangentVector A s v z D → ∀ g ∈ S, ∃ i, v (z (D (g / s))) ≤ v (z (D (f i / s))) := by
  have := A.isAlgebraic
  obtain ⟨N, hN⟩ := Noether.exists_relation_derivation Qbar A.isLinearSystem.finite
  refine ⟨N + 1, fun n v c S hv hc hS hSM s => ?_⟩
  let M := {f | f ∈ A.level n ∧ Dominated v A.t c f}
  have hreg {z D} (h : IsTangentVector A s v z D) {f} (hf : f ∈ M) : D (f / s) ∈ z.ring :=
    h.inChart.chart_le (h.mem_chart _
      ((mem_sections_iff A).1 (hf.2.mem_sections (level_le_tower A n hf.1)) s h.inChart.1))
  refine (Noether.exists_dominating_family hv (M := M) (n := N)
    (Z := {ξ | ∃ z D, IsTangentVector A s v z D ∧ ξ = fun f => z (D (f / s))})
    ⟨0, zero_mem _, .zero A.isLinearSystem.nonempty hc⟩ ?_ ?_ ?_ hS hSM).imp
      fun f hf => ⟨hf.1, fun z D h => hf.2 _ ⟨z, D, h, rfl⟩⟩
  · refine fun f hf g hg a ha => ⟨sub_mem hf.1 ((A.level n).smul_mem hg.1), ?_⟩
    rw [sub_eq_add_neg]
    exact hf.2.add_of_isNonarchimedean hv ((hg.2.smul a).mono (mul_le_of_le_one_left hc ha)).neg
  · rintro _ ⟨z, D, h, rfl⟩ f hf g hg a
    simp only [sub_div, smul_div_assoc, map_sub, D.map_smul]
    rw [z.value_sub (hreg h hf) (z.smul_mem a (hreg h hg)), z.value_smul]
  · intro f hf
    obtain ⟨P, hP, hzero⟩ := hN fun i => f i / s
    refine ⟨P, hP, ?_⟩
    rintro _ ⟨z, D, h, rfl⟩ a
    have := z.value_aeval (x := fun i => (a • D) (f i / s)) (fun i => z.smul_mem a (hreg h (hf i))) P
    rw [hzero] at this
    simp only [Derivation.smul_apply, z.value_smul, z.value_zero] at this
    exact this.symm

end Sections

open Sections in
theorem largeDerivatives : A.LargeDerivatives := by
  have ht := A.isLinearSystem.finite
  have := ht.fintype
  obtain ⟨c₀, hdom⟩ := exists_dominated_θ_above A
  obtain ⟨c, hc, hc₀, hexp⟩ := ((eventually_ge_atTop 0).and <| (eventually_ge_atTop c₀).and <|
    ht.eventually_all.2 fun s hs => ht.eventually_all.2 fun s' hs' => expansion_level A hs hs').exists
  obtain ⟨N, hN⟩ := exists_sections_dominating_derivatives A
  let E := (Fintype.equivFin (A.t × Fin N)).symm
  refine ⟨1, Fintype.card (A.t × Fin N), c, fun n v hv hvp => ?_⟩
  choose f hf hmax using hN n v c _ hv hc ((ht.union (finite_image_θ A (p ^ n))).inter_of_left (A.level n))
    fun f hf => ⟨hf.2, by
      obtain ⟨y, rfl⟩ := Set.union_subset A.subset_range (Set.image_subset_range _ _) hf.1
      exact (hdom v hv hvp y).mono hc₀⟩
  simp only [pow_one]
  refine ⟨fun i => f (E i).1 (E i).2, fun i => hf _ _, fun z s hs hle D hD s' hs' => ?_⟩
  have h : IsTangentVector A s v z D := ⟨hv, hvp, hs, hle, hD⟩
  obtain ⟨g, hg, hlarge⟩ := hexp s hs.1 s' hs' n v z D h
  obtain ⟨i, hi⟩ := hmax s z D h g hg
  refine ⟨E.symm (⟨s, hs.1⟩, i), hlarge.trans (mul_le_mul_of_nonneg_left ?_ hc)⟩
  simpa only [E.apply_symm_apply] using hi

end MainClauses.AnabelianReciprocity.Forms.Siegel
