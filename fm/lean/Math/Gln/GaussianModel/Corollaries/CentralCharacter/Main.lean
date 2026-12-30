import Gln.GaussianModel.Corollaries.CentralCharacter.Character
import Gln.GaussianModel.Corollaries.CentralCharacter.Flow

namespace ModelCorollaries.Statement

open GaussianFoundations Filter LanglandsGroupTheory Matrix Central

variable {E : Type} [Field E] [NumberField E] {L : Lin} [World L] [Integers.Large L] {Θ : Integers.Theta L} {Z : Flow} {K : Integers.Cover Θ Z}

theorem Corresponds.normalised_iff {Λ : Labels K E} {π : CuspFormAnyRank E} {ρ : Rep Λ.group π.n} (h : Corresponds Λ ρ π.params) (irr : IsIrreducible fun u => (ρ u).1) :
    π.IsNormalised ↔ ∀ (u : Λ.group) (t : ℝ), u = Z.real t → ρ u = 1 := by
  obtain ⟨ω, values, normalised⟩ := exists_character π
  have det : ∀ t, (ρ (flow Λ t)).1.det = ω (Ideles.real E t) := frequency (χ := fun u => (ρ u).1.det)
    (Automorphic.isChar_one_iff.2 ⟨(continuous_subtype_val.comp ρ.2).matrix_det, fun u => CStarRing.norm_of_mem_unitary (det_of_mem_unitary (ρ u).2), by simp⟩) ω <| by
      filter_upwards [h, π.form.S.eventually_cofinite_notMem] with v h o u f
      rw [det_eq_prod_roots_charpoly, h.2 u f, values v o]; rfl
  refine normalised.trans ⟨fun one u t e => ?_, fun one t => Circle.ext (by simp [← det, one (flow Λ t) t rfl])⟩
  obtain rfl : u = flow Λ t := Subtype.ext e
  refine eq_of_pow (f := fun t => ρ (flow Λ t)) (g := 1) (by simp [flow_add]) (by simp) π.pos (fun t => Subtype.ext ?_) t
  have : NeZero π.n := ⟨π.pos.ne'⟩
  obtain ⟨c, ne⟩ := Module.End.exists_eigenvalue (ρ (flow Λ t)).1.toLin'
  have top := (irr.2 (Module.End.eigenspace (ρ (flow Λ t)).1.toLin' c) fun g x m => by
    rw [Module.End.mem_eigenspace_iff, toLin'_apply] at m ⊢
    rw [← mulVec_smul, ← m, mulVec_mulVec, mulVec_mulVec]
    exact congrArg (· *ᵥ x) (Commute.map (Subtype.ext (Z.real_comm t g) : Commute (flow Λ t) g) (mat ρ)).eq).resolve_left ne
  have scalar : (ρ (flow Λ t)).1 = c • 1 := ext_iff_mulVec.2 fun x => by
    rw [smul_mulVec, one_mulVec]; exact Module.End.mem_eigenspace_iff.1 (top.ge (Submodule.mem_top (x := x)))
  have root : c ^ π.n = 1 := by simpa [scalar, one] using det t
  simp [scalar, smul_pow, root]

theorem lemma42 (Λ : Labels K E) : Lemma42 Λ := fun _ _ h => h.normalised_iff

end ModelCorollaries.Statement
