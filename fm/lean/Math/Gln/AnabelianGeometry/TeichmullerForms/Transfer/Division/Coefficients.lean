import Gln.AnabelianGeometry.TeichmullerForms.Transfer.Division.Kernel
import Gln.AnabelianGeometry.TeichmullerForms.Transfer.Division.PeakSections
import Gln.AnabelianGeometry.TeichmullerForms.Transfer.Places

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Transfer.Division
open Submodule Filter MeasureTheory
open scoped Pointwise

variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra Qbar F] (A : PeriodMap p F)
  {e : Set F} {s f G G' : F} {d j w w' : ℕ} {C : Coordinates F d} {Λ : F →ₗ[Qbar] Qbar}

abbrev centreSetoid : Setoid (Point F) :=
  ⟨Point.SameCentre A.tower A.t, .refl A.isLinearSystem, .symm, fun h => h.trans (A.isLinearSystem.mono A.le_tower)⟩

def Centre : Type := Quotient (centreSetoid A)

namespace Centre
variable {A} (a : Centre A)

def point : Point F := Quotient.out a

def frame : F := (A.isLinearSystem.exists_inChart a.point).choose

theorem inChart : a.point.InChart A.t a.frame := (A.isLinearSystem.exists_inChart a.point).choose_spec

def value (w : ℕ) (G : F) : Qbar := a.point (G / a.frame ^ w)

theorem value_mul (hG : G ∈ sections A.tower (A.t ^ w)) (hG' : G' ∈ sections A.tower (A.t ^ w')) :
    a.value (w + w') (G * G') = a.value w G * a.value w' G' := by
  rw [value, pow_add, mul_div_mul_comm]
  exact a.point.value_mul ((a.inChart.pow w).div_mem hG) ((a.inChart.pow w').div_mem hG')

theorem exists_value_eq {z : Point F} (hs : z.InChart A.t s) (w : ℕ) :
    ∃ (a : Centre A) (c : Qbar), ∀ G ∈ sections A.tower (A.t ^ w), z (G / s ^ w) = c * a.value w G := by
  have ht := A.isLinearSystem.mono A.le_tower
  obtain ⟨a, ha⟩ : ∃ a : Centre A, Point.SameCentre A.tower A.t a.point z :=
    ⟨Quotient.mk _ z, Quotient.mk_out (s := centreSetoid A) z⟩
  obtain ⟨hz, hval⟩ := (a.inChart.sameCentre_iff ht).1 ha
  refine ⟨a, z (a.frame ^ w / s ^ w), fun G hG => ?_⟩
  rw [value, hval _ ((mem_sections_pow ht).1 hG _ hz.1),
    ← z.value_mul ((hs.pow w).2 _ (hz.pow w).1) ((hz.pow w).div_mem hG),
    div_mul_div_cancel₀' (pow_ne_zero w (ht.ne_zero hz.1))]

end Centre

def evaluate (w : ℕ) (G : F) : (Centre A →₀ Qbar) →ₗ[Qbar] Qbar := Finsupp.linearCombination Qbar (·.value w G)

def SpannedInWeight (w : ℕ) : Prop := ∀ Λ : sections A.tower (A.t ^ w) →ₗ[Qbar] Qbar,
  FiniteHeight (A.t ^ w) Λ → ∃ c, ∀ G, Λ G = evaluate A w G c

variable {A}

theorem frequently_spannedInWeight (h : A.EvaluationsSpan) :
    ∃ᶠ w in atTop, SpannedInWeight A w ∧ SpannedInWeight A (w + w) := by
  obtain ⟨k, hk, h⟩ := h
  obtain ⟨j, hj⟩ := eventually_atTop.1 h
  have key : ∀ i ≥ j, SpannedInWeight A (k * i) := fun i hi Λ hΛ => by
    obtain ⟨n, z, s, c, hs, hc⟩ := hj i hi Λ hΛ
    choose a m hm using fun l => Centre.exists_value_eq (hs l) (k * i)
    refine ⟨∑ l, .single (a l) (c l * m l), fun G => ?_⟩
    simp only [hc, map_sum, evaluate, Finsupp.linearCombination_single, smul_eq_mul, hm _ _ G.2, mul_assoc]
  exact frequently_atTop.2 fun n => ⟨k * (n + j), by nlinarith, key _ (by omega), mul_add k _ _ ▸ key _ (by omega)⟩

theorem evaluate_eq {c : Centre A →₀ Qbar} {a : Centre A} (h : ∀ b ∈ c.support, b ≠ a → b.value w G = 0) :
    evaluate A w G c = c a * a.value w G :=
  Finsupp.sum_eq_single (g := fun b m => m * b.value w G) a
    (fun b hb hba => by rw [h b (Finsupp.mem_support_iff.2 hb) hba, mul_zero]) fun _ => zero_mul _

namespace HasPeaks
variable (h : HasPeaks A w)
include h

theorem exists_bound (a : Centre A) (v : Place) (hv : v.1 = some ⟨p, Fact.out⟩) : ∃ B, ∀ S : Finset (Centre A),
    ∃ G ∈ sections A.tower (A.t ^ w), Dominated v.abs (A.t ^ w) B G ∧ a.value w G = 1 ∧
      ∀ b ∈ S, b ≠ a → b.value w G = 0 := by
  obtain ⟨B, hB⟩ := h _ _ a.inChart v.abs (Place.isNonarchimedean (by simp [hv])) (Place.abs_prime hv)
  refine ⟨B, fun S => ?_⟩
  obtain ⟨G, hG, hdom, h₁, h₀⟩ := hB _ (S.finite_toSet.image Centre.point)
  exact ⟨G, hdom.mem_sections hG, hdom, h₁, fun b hb hba =>
    h₀ _ ⟨b, hb, rfl⟩ (fun h => hba (Quotient.out_equiv_out.1 h.symm)) _ b.inChart⟩

theorem exists_peak (a : Centre A) (S : Finset (Centre A)) :
    ∃ G ∈ sections A.tower (A.t ^ w), a.value w G = 1 ∧ ∀ b ∈ S, b ≠ a → b.value w G = 0 := by
  obtain ⟨B, hB⟩ := h.exists_bound a (some ⟨p, Fact.out⟩, 1) rfl
  exact (hB S).imp fun _ h => ⟨h.1, h.2.2⟩

theorem eq_of_evaluate_eq {c c' : Centre A →₀ Qbar}
    (hc : ∀ G ∈ sections A.tower (A.t ^ w), evaluate A w G c = evaluate A w G c') : c = c' := by
  ext a
  obtain ⟨G, hG, h₁, h₀⟩ := h.exists_peak a (c - c').support
  simpa [hc G hG, h₁, sub_eq_zero] using (evaluate_eq h₀).symm

end HasPeaks

def FiniteHeightOn (M : Submodule Qbar F) (Λ : F →ₗ[Qbar] Qbar) : Prop :=
  ∀ u : Set F, u.Finite → u ⊆ M → FiniteHeight u (Λ ∘ₗ M.subtype)

theorem FiniteHeightOn.exists_bound (hΛ : FiniteHeightOn (C.topForms (e * A.t ^ (j + w))) Λ) {u : Set F}
    (hu : u.Finite) (hue : u ⊆ C.topForms (e * A.t ^ j)) : ∃ h : Place → ℝ, Integrable h ∧ ∀ᵐ v : Place,
      ∀ G f B c, Dominated v.abs (A.t ^ w) B G → Dominated v.abs u c f →
        v.abs (Λ (G * f)) ≤ Real.exp (h v) * (B * c) := by
  have hle : A.t ^ w * u ⊆ C.topForms (e * A.t ^ (j + w)) := Set.mul_subset_iff.2 fun τ hτ f hf =>
    (sections_mul_forms_le w j (mul_mem_mul (subset_sections_top _ hτ) ⟨hue hf, trivial⟩)).1
  obtain ⟨h, hh, hv⟩ := hΛ _ ((A.isLinearSystem.pow w).finite.mul hu) hle
  exact ⟨h, hh, hv.mono fun v hv G f B c hG hf =>
    hv ⟨G * f, C.sections_le_topForms (K := ⊤) hle ((hG.mul hf).mem_sections trivial)⟩ _ (hG.mul hf)⟩

theorem SpannedInWeight.exists_eq (h : SpannedInWeight A w) (hΛ : FiniteHeightOn (C.topForms (e * A.t ^ (j + w))) Λ)
    (hf : f ∈ C.topForms (e * A.t ^ j)) : ∃ c, ∀ G ∈ sections A.tower (A.t ^ w), Λ (G * f) = evaluate A w G c := by
  obtain ⟨k, hk, hv⟩ := hΛ.exists_bound (Set.finite_singleton f) (Set.singleton_subset_iff.2 hf)
  obtain ⟨c, hc⟩ := h (Λ ∘ₗ LinearMap.mulRight Qbar f ∘ₗ Submodule.subtype _)
    ⟨k, hk, hv.mono fun v hv G B hG => by simpa using hv G f B 1 hG (.of_mem rfl)⟩
  exact ⟨c, fun G hG => hc ⟨G, hG⟩⟩

def IsExpansion (M : Submodule Qbar F) (w : ℕ) (Λ : F →ₗ[Qbar] Qbar) (c : F →ₗ[Qbar] Centre A →₀ Qbar) : Prop :=
  ∀ f ∈ M, ∀ G ∈ sections A.tower (A.t ^ w), Λ (G * f) = evaluate A w G (c f)

theorem exists_isExpansion (h : SpannedInWeight A w) (hp : HasPeaks A w)
    (hΛ : FiniteHeightOn (C.topForms (e * A.t ^ (j + w))) Λ) :
    ∃ c, IsExpansion (A := A) (C.topForms (e * A.t ^ j)) w Λ c := by
  choose c hc using fun f : C.topForms (e * A.t ^ j) => h.exists_eq hΛ f.2
  obtain ⟨c', hc'⟩ := LinearMap.exists_extend (K := Qbar) (p := C.topForms (e * A.t ^ j))
    { toFun := c
      map_add' := fun f g => hp.eq_of_evaluate_eq fun G hG => by simp [← hc _ G hG, mul_add]
      map_smul' := fun m f => hp.eq_of_evaluate_eq fun G hG => by simp [← hc _ G hG] }
  exact ⟨c', fun f hf G hG => (hc ⟨f, hf⟩ G hG).trans (congrArg _ (LinearMap.congr_fun hc' ⟨f, hf⟩).symm)⟩

namespace IsExpansion
variable {c : F →ₗ[Qbar] Centre A →₀ Qbar}

theorem exists_bound (hc : IsExpansion (C.topForms (e * A.t ^ j)) w Λ c) (hp : HasPeaks A w)
    (hΛ : FiniteHeightOn (C.topForms (e * A.t ^ (j + w))) Λ) (a : Centre A) {u : Set F} (hu : u.Finite)
    (hue : u ⊆ C.topForms (e * A.t ^ j)) : ∃ (v : AbsoluteValue Qbar ℝ) (B : ℝ), IsNonarchimedean v ∧
      v p = (p : ℝ)⁻¹ ∧ ∀ f ε, Dominated v u ε f → v (c f a) ≤ B * ε := by
  obtain ⟨k, -, hk⟩ := hΛ.exists_bound hu hue
  obtain ⟨v, hv, hk⟩ := Place.exists_of_ae hk (some ⟨p, Fact.out⟩)
  obtain ⟨B, hB⟩ := hp.exists_bound a v hv
  refine ⟨v.abs, Real.exp (k v) * B, Place.isNonarchimedean (by simp [hv]), Place.abs_prime hv, fun f ε hf => ?_⟩
  obtain ⟨G, hG, hdom, h₁, h₀⟩ := hB (c f).support
  have := hk G f B ε hdom hf
  rwa [hc f (C.sections_le_topForms (K := ⊤) hue (hf.mem_sections trivial)) G hG, evaluate_eq h₀, h₁, mul_one,
    ← mul_assoc] at this

theorem eq_zero_of_mem_mul (hc : IsExpansion (C.topForms (e * A.t ^ (j + w))) w Λ c) (hp : HasPeaks A w)
    (h : SpannedInWeight A (w + w)) (hΛ : FiniteHeightOn (C.topForms (e * A.t ^ (j + w + w))) Λ) {a : Centre A}
    (hf : f ∈ vanishingSections A a.point a.frame w * C.topForms (e * A.t ^ j)) : c f a = 0 := by
  classical
  refine Submodule.mul_induction_on hf (fun G hG f hf => ?_) fun f g hf hg => by simp [hf, hg]
  obtain ⟨hG, -, hGa : a.value w G = 0⟩ := mem_vanishingSections.1 hG
  rw [add_assoc] at hΛ
  obtain ⟨c', hc'⟩ := h.exists_eq hΛ hf
  obtain ⟨G', hG', h₁, h₀⟩ := hp.exists_peak a ((c (G * f)).support ∪ c'.support)
  rw [Finset.forall_mem_union] at h₀
  have := hc (G * f) (by simpa only [mul_comm G, pow_add, mul_assoc] using C.mul_mem_topForms hf hG) G' hG'
  rw [evaluate_eq h₀.1, h₁, mul_one, ← mul_assoc, hc' _ (pow_add A.t w w ▸ mul_mem_sections hG' hG)] at this
  rw [← this, evaluate_eq (a := a) fun b hb hba => by rw [b.value_mul hG' hG, h₀.2 b hb hba, zero_mul],
    a.value_mul hG' hG, hGa, mul_zero, mul_zero]

theorem exists_eq_sum (hc : IsExpansion (C.topForms (e * A.t ^ j)) w Λ c)
    (hf : f ∈ sections A.tower (A.t ^ w) * C.topForms (e * A.t ^ j)) : ∃ g : Centre A → F,
      (∀ a, g a ∈ C.topForms (e * A.t ^ j)) ∧
      (∀ a, f / a.frame ^ (j + w) - g a / a.frame ^ j ∈ kernelForms A C e a.point a.frame) ∧
      ∀ᶠ S in atTop, Λ f = ∑ a ∈ S, c (g a) a := by
  have ht := A.isLinearSystem.mono A.le_tower
  refine Submodule.mul_induction_on hf (fun G hG f hf => ?_) ?_
  · refine ⟨fun a => a.value w G • f, fun a => smul_mem _ _ hf, fun a => ?_, ?_⟩
    · rw [kernelForms]
      convert mul_mem_mul (sub_mem_pointIdeal a.inChart ((mem_sections_pow ht).1 hG _ a.inChart.1))
        (div_mem_chartForms (ht.mono le_top) a.inChart.1 ⟨hf, trivial⟩) using 1
      simp only [Algebra.smul_def, Centre.value]
      ring
    · filter_upwards [eventually_ge_atTop (c f).support] with S hS
      rw [hc f hf G hG, evaluate, Finsupp.linearCombination_apply, Finsupp.sum_of_support_subset _ hS _ (by simp)]
      simp [mul_comm]
  · rintro f f' ⟨g, hg, hfg, hS⟩ ⟨g', hg', hfg', hS'⟩
    refine ⟨fun a => g a + g' a, fun a => add_mem (hg a) (hg' a), fun a => ?_, ?_⟩
    · simpa only [add_div, add_sub_add_comm] using add_mem (hfg a) (hfg' a)
    · filter_upwards [hS, hS'] with S hS hS'
      simp [hS, hS', Finset.sum_add_distrib]

end IsExpansion
end MainClauses.AnabelianReciprocity.Forms.Transfer.Division
