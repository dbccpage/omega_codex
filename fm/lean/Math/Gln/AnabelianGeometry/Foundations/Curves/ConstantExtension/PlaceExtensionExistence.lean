import Mathlib
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.MainTheorem.FunctionFieldStatement
import Gln.AnabelianGeometry.Foundations.Curves.ConstantExtension.ValuationOfSum

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B

variable {k1 KK F1 F : Type} [Field k1] [Field KK] [Field F1] [Field F]
  [Algebra k1 KK] [Algebra k1 F1] [Algebra KK F] [Algebra F1 F] [Algebra k1 F]
  [IsScalarTower k1 KK F] [IsScalarTower k1 F1 F]

theorem one_not_mem_span_maximalIdeal_image
    (hDj : ∀ (ι : Type) (b : ι → F1), LinearIndependent k1 b →
      LinearIndependent KK (fun i => algebraMap F1 F (b i)))
    (x : HPlace k1 F1) :
    (1 : F) ∉ Submodule.span KK (algebraMap F1 F '' {h | x.1.valuation h < 1}) := by
  classical
  set U : Submodule k1 F1 := x.max with hU
  let bU := Module.Basis.ofVectorSpace k1 U
  let v : Module.Basis.ofVectorSpaceIndex k1 U → F1 := fun i => (bU i : F1)
  have hv : LinearIndependent k1 v := bU.linearIndependent.map' U.subtype (Submodule.ker_subtype U)
  have hmem : ∀ h ∈ U, h ∈ Submodule.span k1 (Set.range v) := fun h hh => by
    have := Submodule.apply_mem_span_image_of_mem_span U.subtype (bU.mem_span ⟨h, hh⟩)
    rwa [← Set.range_comp] at this
  have h1 : (1 : F1) ∉ Submodule.span k1 (Set.range v) := by
    intro h
    have : (1 : F1) ∈ U := by
      refine (Submodule.span_le.2 ?_) h
      rintro _ ⟨i, rfl⟩; exact (bU i).2
    have h' : x.1.valuation 1 < 1 := this
    simp at h'
  have hw := hDj _ _ (linearIndependent_option'.2 ⟨hv, h1⟩)
  have hw' : LinearIndependent KK (fun o => Option.casesOn' o (algebraMap F1 F 1)
      (fun i => algebraMap F1 F (v i)) : Option _ → F) := by
    convert hw using 1; funext o; cases o <;> rfl
  have hnot := (linearIndependent_option'.1 hw').2
  intro hJ
  apply hnot
  rw [map_one]
  refine (Submodule.span_le.2 ?_) hJ
  rintro _ ⟨h, hh, rfl⟩
  have h2 := Submodule.apply_mem_span_image_of_mem_span
    (IsScalarTower.toAlgHom k1 F1 F).toLinearMap (hmem h hh)
  rw [← Set.range_comp] at h2
  exact Submodule.span_le_restrictScalars k1 KK _ h2

theorem mul_mem_span_image_maximalIdeal (x : HPlace k1 F1) {c : F}
    (hc : c ∈ Algebra.adjoin KK (algebraMap F1 F '' (x.1 : Set F1))) :
    ∀ j ∈ Submodule.span KK (algebraMap F1 F '' {h | x.1.valuation h < 1}),
      c * j ∈ Submodule.span KK (algebraMap F1 F '' {h | x.1.valuation h < 1}) := by
  induction hc using Algebra.adjoin_induction with
  | mem y hy =>
    obtain ⟨y, hy, rfl⟩ := hy
    intro j hj
    induction hj using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨h, hh, rfl⟩ := hz
      refine Submodule.subset_span ⟨y * h, ?_, by rw [map_mul]⟩
      show x.1.valuation (y * h) < 1
      rw [map_mul]
      exact (mul_le_of_le_one_left' ((x.1.valuation_le_one_iff y).2 hy)).trans_lt hh
    | zero => simp
    | add a b _ _ ha hb => rw [mul_add]; exact Submodule.add_mem _ ha hb
    | smul r a _ ha => rw [mul_smul_comm]; exact Submodule.smul_mem _ r ha
  | algebraMap r =>
    intro j hj
    rw [← Algebra.smul_def]; exact Submodule.smul_mem _ r hj
  | add a b _ _ ha hb =>
    intro j hj; rw [add_mul]; exact Submodule.add_mem _ (ha j hj) (hb j hj)
  | mul a b _ _ ha hb =>
    intro j hj; rw [mul_assoc]; exact ha _ (hb j hj)

theorem valuation_inv_lt_one_of_notMem₂ (x : HPlace k1 F1) {a : F1} (ha : a ∉ x.1) : x.1.valuation a⁻¹ < 1 := by
  have h1 : 1 < x.1.valuation a := by
    rw [← not_le, x.1.valuation_le_one_iff]; exact ha
  rw [map_inv₀]
  exact inv_lt_one_of_one_lt₀ h1

theorem exists_place_comap_eq_of_linearDisjoint
    (hDj : ∀ (ι : Type) (b : ι → F1), LinearIndependent k1 b →
      LinearIndependent KK (fun i => algebraMap F1 F (b i)))
    (x : HPlace k1 F1) : ∃ V : HPlace KK F, V.1.comap (algebraMap F1 F) = x.1 := by
  classical
  set S := Algebra.adjoin KK (algebraMap F1 F '' (x.1 : Set F1)) with hS
  set J := Submodule.span KK (algebraMap F1 F '' {h | x.1.valuation h < 1}) with hJ
  set I : Ideal S.toSubring := Ideal.span {a : S.toSubring | ∃ h : F1,
    x.1.valuation h < 1 ∧ (a : F) = algebraMap F1 F h} with hI
  have hIJ : ∀ a ∈ I, (a : F) ∈ J := by
    intro a ha
    induction ha using Submodule.span_induction with
    | mem z hz => obtain ⟨h, hh, hz⟩ := hz; rw [hz]; exact Submodule.subset_span ⟨h, hh, rfl⟩
    | zero => exact J.zero_mem
    | add a b _ _ ha hb => exact J.add_mem ha hb
    | smul r a _ ha => exact mul_mem_span_image_maximalIdeal x r.2 _ ha
  have hItop : I ≠ ⊤ := by
    intro h
    apply one_not_mem_span_maximalIdeal_image hDj x
    have := hIJ 1 (h ▸ Submodule.mem_top)
    simpa using this
  obtain ⟨B, hAB, hnon⟩ := Ideal.image_subset_nonunits_valuationSubring I hItop
  have hgen : ∀ h : F1, x.1.valuation h < 1 → algebraMap F1 F h ∈ B.nonunits := fun h hh => by
    have hA : algebraMap F1 F h ∈ S :=
      Algebra.subset_adjoin ⟨h, (x.1.valuation_le_one_iff h).1 hh.le, rfl⟩
    exact hnon ⟨⟨_, hA⟩, Ideal.subset_span ⟨h, hh, rfl⟩, rfl⟩
  have hcomap : B.comap (algebraMap F1 F) = x.1 := by
    ext a
    constructor
    · intro ha
      by_contra hax
      have h1 := hgen _ (valuation_inv_lt_one_of_notMem₂ x hax)
      rw [ValuationSubring.mem_nonunits_iff, map_inv₀] at h1
      have h2 : B.valuation (algebraMap F1 F a) ≤ 1 := (B.valuation_le_one_iff _).2 ha
      have ha0 : a ≠ 0 := fun h => hax (h ▸ x.1.zero_mem)
      have hpos : 0 < B.valuation (algebraMap F1 F a) :=
        zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 (by simpa using ha0))
      exact absurd h2 (not_le.2 ((inv_lt_one₀ hpos).1 h1))
    · intro ha
      exact hAB (Algebra.subset_adjoin ⟨a, ha, rfl⟩)
  have hne : B ≠ ⊤ := by
    intro htop
    obtain ⟨a, hax⟩ : ∃ a : F1, a ∉ x.1 := by
      by_contra h
      push Not at h
      exact x.2.2 (eq_top_iff.2 fun a _ => h a)
    have h1 := hgen _ (valuation_inv_lt_one_of_notMem₂ x hax)
    rw [ValuationSubring.mem_nonunits_iff] at h1
    have ha0 : algebraMap F1 F a⁻¹ ≠ 0 := by
      have : a ≠ 0 := fun h => hax (h ▸ x.1.zero_mem)
      simpa using this
    rw [htop, valuation_eq_one_of_mem_of_inv_mem₄ ⊤ ha0 (ValuationSubring.mem_top _) (ValuationSubring.mem_top _)] at h1
    exact lt_irrefl _ h1
  exact ⟨⟨B, fun c => hAB (S.algebraMap_mem c), hne⟩, hcomap⟩

end G
end PadicSections
