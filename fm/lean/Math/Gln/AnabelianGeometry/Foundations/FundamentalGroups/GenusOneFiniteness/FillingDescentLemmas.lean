import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.MultiplicityOneTower.WitnessLifting
import Gln.AnabelianGeometry.Foundations.TraceFormula.CurveTraceFormula.Statement
import Gln.AnabelianGeometry.Foundations.Statements.MarkedCurves.AllGenera
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.FrattiniSeries.Basic
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenusZero.Statement

noncomputable section
open Pointwise
namespace PadicSections
namespace G
namespace WitnessDescentFilling
open B HR

theorem cls_of_keeps {G E : Type} [Group G] [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    {n : ℕ} (π : E →* G) (c : Fin n → π.ker) (hK : GenusZeroNumberField.Keeps π c) (e : E) (i : Fin n) :
    ∃ f : π.ker, MulAut.conj e • ((Subgroup.zpowers (c i)).topologicalClosure.map π.ker.subtype) =
      MulAut.conj (f : E) • ((Subgroup.zpowers (c i)).topologicalClosure.map π.ker.subtype) := by
  obtain ⟨f, hf⟩ := hK e i
  refine ⟨f, ?_⟩
  have key : ∀ a : E, ((MulAut.conj a • ((Subgroup.zpowers (c i)).topologicalClosure.map π.ker.subtype) :
      Subgroup E) : Set E) = (fun x : π.ker => a * (x : E) * a⁻¹) '' (GenusZeroNumberField.KernelMarkedClosure π.ker c i : Set π.ker) := by
    intro a
    ext y
    simp only [SetLike.mem_coe, Subgroup.mem_smul_pointwise_iff_exists, Subgroup.mem_map,
      Subgroup.coe_subtype, Set.mem_image, GenusZeroNumberField.KernelMarkedClosure, MulAut.smul_def, MulAut.conj_apply]
    constructor
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩; exact ⟨z, hz, rfl⟩
    · rintro ⟨z, hz, rfl⟩; exact ⟨_, ⟨z, hz, rfl⟩, rfl⟩
  exact SetLike.coe_injective ((key e).trans (hf.trans (key f).symm))

theorem phFix_down {l : ℕ} {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
    {S₀ S₁ : Set (HPlace k L)} (ph : twT k L A l S₁ ≃+* twT k L A l S₁) (ph' : twT k L A l S₀ ≃+* twT k L A l S₀)
    (hag : ∀ x : twT k L A l S₀, ∃ y : twT k L A l S₁, (y : A) = (x : A) ∧ ((ph y : _) : A) = ((ph' x : _) : A))
    (x : HPlace k L) (hx : CurveTraceFormula.phFix ph x) : CurveTraceFormula.phFix ph' x := by
  intro a b hab
  obtain ⟨y, hy1, hy2⟩ := hag (algebraMap L _ a)
  have hy : y = algebraMap L _ a :=
    Subtype.ext (hy1.trans ((NextLevelWitnessLift.alg_coe S₀ a).trans (NextLevelWitnessLift.alg_coe S₁ a).symm))
  subst hy
  apply hx a b
  apply Subtype.ext
  rw [hy2, hab, NextLevelWitnessLift.alg_coe, NextLevelWitnessLift.alg_coe]

theorem res_eq_down {l : ℕ} {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
    {S₀ S₁ : Set (HPlace k L)}
    (hup : ∀ x : twT k L A l S₀, ∃ y : twT k L A l S₁, (y : A) = (x : A))
    (s : towerGaloisGroup₂ k L A l S₁) (t t' : towerGaloisGroup₂ k L A l S₀) (h : FrattiniFrame.IsRes l s t) (h' : FrattiniFrame.IsRes l s t') : t = t' := by
  ext x
  obtain ⟨y, hy⟩ := hup x
  exact (h x y hy).trans (h' x y hy).symm

theorem mark_down {l n : ℕ} {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
    {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] {F : Subgroup E} {c : Fin n → F}
    {S : Fin n → HPlace k L} {al : towerGaloisGroup₂ k L A l (Set.range S) ≃ₜ* F} (h : IsInertiaMarking F c l S al) (i : Fin n) :
    ∃ W : towerPlace k L A l (Set.range S), CurveTraceFormula.lies W (S i) ∧ ∃ f : F,
      (twStab W).map al.toMulEquiv.toMonoidHom = MulAut.conj f • GenusZeroNumberField.KernelMarkedClosure F c i := by
  obtain ⟨W, ⟨V, hV, hWV⟩, f, hf⟩ := h i
  rw [Set.mem_singleton_iff] at hV; subst hV
  exact ⟨W, hWV, f, hf⟩

theorem mark_up {l n : ℕ} {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
    {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] {F : Subgroup E} {c : Fin n → F}
    {S : Fin n → HPlace k L} {al : towerGaloisGroup₂ k L A l (Set.range S) ≃ₜ* F}
    (h : ∀ i, ∃ W : towerPlace k L A l (Set.range S), CurveTraceFormula.lies W (S i) ∧ ∃ f : F,
      (twStab W).map al.toMulEquiv.toMonoidHom = MulAut.conj f • GenusZeroNumberField.KernelMarkedClosure F c i) : IsInertiaMarking F c l S al := fun i => by
  obtain ⟨W, hW, f, hf⟩ := h i
  exact ⟨W, ⟨S i, Set.mem_singleton _, hW⟩, f, hf⟩

end WitnessDescentFilling
end G
end PadicSections
