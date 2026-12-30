import Gln.AnabelianGeometry.TeichmullerForms.Theta.TheoremOfTheCube.Field
import Gln.AnabelianGeometry.TeichmullerForms.Theta.TheoremOfTheCube.SeparationOfVariables
import Gln.AnabelianGeometry.TeichmullerForms.Theta.ZhangInequality.Density
import Gln.AnabelianGeometry.TeichmullerForms.Theta.ZhangInequality.InterpolationDeterminant
import Gln.AnabelianGeometry.TeichmullerForms.Theta.ZhangInequality.HilbertFunctions

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Theta.Zhang
open Filter MeasureTheory Nil Theta.Cube Submodule Pointwise
open Real (exp)
open MomentField (mk mk_eq_mk)

variable {p : ℕ} [Fact p.Prime] {U : Type} [NormedAddCommGroup U] [NormedSpace ℚ_[p] U] [FiniteDimensional ℚ_[p] U]
  {L : IntermediateField Qbar (MomentField p U)} {t : ℕ}

theorem measure_close_le (hL : Algebra.trdeg Qbar L ≤ t) {R : Set (fractions p U)} (hR : R.Finite) (h1 : 1 ∈ R)
    (hRL : mk '' R ⊆ L) {z : fractions p U} (hz : Transcendental L (mk z)) {C B : ℝ} (hB : 0 < B) (hCB : C ≤ B)
    (hC : ∀ᶠ y in conull U, HeightLE (insert 2 (insert (z.1 y) ((·.1 y) '' R))) C) :
    volume.real {σ | ∃ e, MeanLE e (exp ((24 * B + 2) * 2 ^ (t + 2)))⁻¹ ∧
      Close σ (Subtype.val '' R) z.1 (σ.hom ∘ z.1) e} ≤ 1 / 4 := by
  classical
  by_contra! hμ
  obtain ⟨N, hN, ι, _, w, b', hι, hcard, hsum, hw, hb, hspan, hi⟩ :=
    exists_rows hL (hR.image mk) hRL ⟨1, h1, map_one _⟩ hz
  simp only [← Set.image_pow] at hb hspan
  choose b hb hb' using hb
  obtain rfl := funext hb'
  have := FiniteDimensional.proper ℚ_[p] U
  let T := (24 * B + 2) * 2 ^ (t + 2)
  let ev (y : ι → U) : fractions p U →ₐ[Qbar] ι → Qbar :=
    (AlgHom.pi fun j => Pi.evalAlgHom Qbar _ (y j)).comp (fractions p U).val
  have all {P : U → Prop} (h : ∀ᶠ y in conull U, P y) : ∀ᶠ y in conull (ι → U), ∀ j, P (y j) :=
    eventually_all.2 fun j => (tendsto_conull (fun y : ι → U => y j) (Function.surjective_eval j)).eventually h
  have per (f) : ∀ᶠ a in nhds 0, ∀ y, ev (y + a) f = ev y f :=
    (eventually_all.2 fun j : ι => (IsFraction.comp (V := ι → U) f.2 (.proj j)).periodic).mono
      fun _ h y => funext fun j => h j y
  refine frequently_lt_measure hμ (P := fun σ y => ∃ e, Close σ (ev y '' R) (ev y z) (σ.hom ∘ ev y z) e ∧
    exp T * ∑ j, e j ≤ 2 * Fintype.card ι) ?_ ?_ ?_
  · filter_upwards [per z, hR.eventually_all.2 fun f _ => per f] with a hz hR σ y h
    rwa [hz, Set.image_congr fun f hf => hR f hf y]
  · rintro σ ⟨e, he, h⟩
    refine ⟨_, ((MeanLE.sum (fun j : ι => he.comp (Pi.evalAddMonoidHom (fun _ => U) j) (Function.surjective_eval j))
      .univ).const_mul (d := exp T / (2 * Fintype.card ι)) (by positivity)).of_le (le_of_eq ?_),
      fun y => mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => h.1 _),
      fun y hy => ⟨_, (h.comp y).mono (Set.image_image ..).le, ?_⟩⟩
    · simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, T]
      field_simp
    · rw [div_mul_eq_mul_div, div_lt_one (by positivity)] at hy
      exact hy.le
  have hdet : ∀ᶠ y in conull _, (Matrix.of fun i => ev y z ^ w i * ev y (b i)).det ≠ 0 := not_frequently.1 fun h => by
    obtain ⟨q, h₁, h₂⟩ := IsFraction.exists_relation_of_det (p := p) (fun i => (z ^ w i * b i).2) h
    have : mk (∑ i, q i • (z ^ w i * b i)) = MomentField.mk 0 := mk_eq_mk.2 (by simpa using h₂)
    exact h₁ (funext (Fintype.linearIndependent_iff.1 hi q (by simpa using this)))
  have hrel (n) (hn : n ≤ N) (f) (hf : f ∈ R ^ (2 * N - n)) :
      ∀ᶠ y in conull _, ev y f ∈ span Qbar ((fun i => ev y (b i)) '' {i | w i = n}) := by
    obtain ⟨g, hg, h⟩ : mk f ∈ (span Qbar (b '' {i | w i = n})).map mk.toLinearMap := by
      rw [map_span, Set.image_image]
      exact hspan n hn ⟨f, hf, rfl⟩
    filter_upwards [all (mk_eq_mk.1 h)] with y hy
    rw [← show ev y g = ev y f from funext hy, ← Set.image_image (ev y)]
    exact apply_mem_span_image_of_mem_span (ev y).toLinearMap hg
  filter_upwards [hdet, all hC, (Set.finite_Iic N).eventually_all.2 fun n hn =>
    (finite_pow hR _).eventually_all.2 (hrel n hn)] with y hdet hC hrel
  have hH : 0 < 24 * B * (Fintype.card ι * N) := by positivity
  refine not_lt.2 (le_of_mul_le_mul_left ((mul_measure_close_le (R := ev y '' R) (C := C) ⟨1, h1, rfl⟩ hcard hw
    (fun i => Set.image_pow (ev y) R _ ▸ Set.mem_image_of_mem _ (hb i))
    (fun n hn => Set.image_pow (ev y) R _ ▸ Set.image_subset_iff.2 (hrel n hn)) hdet
    (fun j => by rw [Set.image_image]; exact hC j) hH.le ?_).trans (by grw [hCB]; linarith)) hH)
  have : (Fintype.card ι * N : ℝ) ≤ 2 ^ (t + 2) * ∑ i, (w i : ℝ) := by exact_mod_cast hsum
  simp only [T]
  nlinarith

def Approx (σ : Embedding) (S : Set (U → Qbar)) (z : U → Qbar) (g : U → ℂ) (ε : ℝ) : Prop :=
  ∃ R ⊆ S, R.Finite ∧ ∃ e, MeanLE e ε ∧ Close σ R z g e

theorem exists_isAlgebraic_of_approx (hL : Algebra.trdeg Qbar L ≤ t) (C : ℝ) :
    ∃ ε > 0, ∀ (S : Set (U → Qbar)) (z : fractions p U), 1 / 4 < volume.real {σ | Approx σ S z.1 (σ.hom ∘ z.1) ε} →
      S.Countable → S ⊆ functions L →
      (∀ R ⊆ S, R.Finite → ∀ᶠ y in conull U, HeightLE (insert (z.1 y) (insert 1 ((· y) '' R))) C) →
      IsAlgebraic L (mk z) := by
  let B := max (C + height 2) 1
  let ε := (exp ((24 * B + 2) * 2 ^ (t + 2)))⁻¹
  refine ⟨ε, by positivity, fun S z hμ hS hSL hC => ?_⟩
  have := hS.to_subtype
  let i (f : S) : fractions p U := ⟨f, (hSL f.2).1⟩
  obtain ⟨R, hR⟩ := (eventually_lt_measure (l := atTop) hμ (P := fun σ (R : Finset S) =>
    ∃ e, MeanLE e ε ∧ Close σ (Subtype.val '' insert 1 (i '' R)) z.1 (σ.hom ∘ z.1) e) fun σ ⟨R, hRS, hR, e, he, h⟩ =>
      (hR.eventually_all.2 fun f hf => (eventually_ge_atTop {(⟨f, hRS hf⟩ : S)}).mono fun (T : Finset S) hT =>
        show f ∈ Subtype.val '' insert 1 (i '' T) from ⟨_, .inr ⟨_, Finset.singleton_subset_iff.1 hT, rfl⟩, rfl⟩).mono
          fun _ hT => ⟨e, he, h.mono hT⟩).exists
  by_contra hz
  refine hR.not_ge (measure_close_le hL ((R.finite_toSet.image i).insert 1) (.inl rfl) ?_ hz (by positivity)
    (le_max_left ..) ((hC (Subtype.val '' (R : Set S)) (by simp) (R.finite_toSet.image _)).mono fun y h =>
      .insert ?_ (.inr ⟨1, .inl rfl, rfl⟩) le_rfl))
  · rintro _ ⟨_, rfl | ⟨f, -, rfl⟩, rfl⟩
    exacts [by simp, IsGerm.mem ⟨MomentField.coe_mk (i f)⟩ (hSL f.2)]
  · rw [Set.image_insert_eq]
    rwa [Set.image_image] at h ⊢

end MainClauses.AnabelianReciprocity.Forms.Theta.Zhang
