import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.JointIndependence.DeepLatticeSpans
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.JointIndependence.RuleProjections

noncomputable section
set_option linter.unusedSectionVars false

namespace FormsAsCovers.Summit.Far.Words

open FormsAsCovers.Bound.Flat GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand.Variety Set Orders Filter Topology
open Lift.Worlds (Part ruleOf projections)

variable {Γ Ω S : Type} [AddCommGroup Γ] [DecidableEq Γ] [Module ℝ Γ] [Ring Ω] [SetLike S Ω] [AddSubgroupClass S Ω] {𝒜 : Γ → S} [GradedRing 𝒜] {r : ℕ} [NeZero r]
  {𝔸 : RamanujanBound.Axes 𝒜 r} {A : FormsAsCovers.Language.Rich 𝔸} {K Φ B J I E α : Type} [OpField K] [OpField Φ] [Consts K Φ] [Serves K Φ] [Fintype B] [DecidableEq B] {Q : Set Site}
  (π : Fin 3 ↪ B)

theorem layout_plain {Arr} : Lift.Worlds.IsPlain ((layout (K := K) (Φ := Φ) (Arr := Arr) (J := J) (I := I) (E := E) (some ∘ π)).levels (Λ := Φ)) := by
  rintro m ((⟨k, _⟩ | (_ | _ | ⟨k, _, _⟩) | ⟨k, _, _⟩ | ⟨s, _⟩) | _ | _ | k) <;> simp only [Layout.levels, layout, Function.comp_apply, Option.elim] <;> try split_ifs
  all_goals simp

variable (A) in
structure RuleTriple : Type 1 where
  (far both : B → Lift.Worlds.Family (Lift.Sym A) ⟨Lift.huge r, Lift.huge_pos.le⟩)
  null : B → Part A
  far_eq : ∀ k ≠ 2, both (π k) = far (π k)
  null_eq : ∀ k ≠ 0, both (π k) = (null (π k)).family
  below : (both (π 0)).Below (both (π 2))

end FormsAsCovers.Summit.Far.Words
