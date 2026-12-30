import Mathlib
import Gln.AlgebraicGeometry.Resolution.Blowup.BlowupBasic
import Gln.AlgebraicGeometry.Resolution.Blowup.BlowupCoprod
import Gln.AlgebraicGeometry.Resolution.Blowup.BlowupLocal
import Gln.AlgebraicGeometry.Resolution.Blowup.Sequence
import Gln.AlgebraicGeometry.Resolution.Statement

universe u

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits Opposite

namespace Hironaka

private theorem isIso_restrict_comp {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (V : Z.Opens)
    (h1 : IsIso (f ∣_ (g ⁻¹ᵁ V))) (h2 : IsIso (g ∣_ V)) : IsIso ((f ≫ g) ∣_ V) := by
  have := h1
  have := h2
  have h : IsIso (f ∣_ (g ⁻¹ᵁ V) ≫ g ∣_ V) := inferInstance
  rw [morphismRestrict_comp]
  exact h

private theorem isIso_restrict_structMap_of_centersOver {X : Scheme.{u}} (s : BlowupSeq X)
    (S : Set X) (U : X.Opens) (hU : Disjoint (U : Set X) S) (hs : s.CentersOver S)
    (i : ℕ) (hi : i ≤ s.length) :
    IsIso (s.structMap i ∣_ U) := by
  revert hi
  induction i with
  | zero =>
    intro _
    show IsIso (s.structMap 0 ∣_ U)
    have h0 : (homOfLE (Nat.zero_le 0) : (0 : ℕ) ⟶ 0).op = 𝟙 (op (0 : ℕ)) := rfl
    have : IsIso (s.structMap 0) := by
      rw [BlowupSeq.structMap_def, BlowupSeq.down_def, h0, CategoryTheory.Functor.map_id,
        Category.id_comp]
      infer_instance
    infer_instance
  | succ i ih =>
    intro hi
    have hi' : i < s.length := hi
    have h2 : IsIso (s.structMap i ∣_ U) := ih (Nat.le_of_succ_le hi)
    have hcomp : s.blowupMap i ≫ s.structMap i = s.structMap (i + 1) :=
      s.structMap_down (Nat.le_succ i)
    have hb : IsBlowup (s.blowupMap i) (s.center i) := s.isBlowup_blowupMap i hi'
    have hres := hb.restrict (s.structMap i ⁻¹ᵁ U)
    have htop : (s.center i).comap (s.structMap i ⁻¹ᵁ U).ι = ⊤ := by
      apply comap_eq_top_of_notMem_support
      intro x hx
      have h1 := hs i hi' ((s.structMap i ⁻¹ᵁ U).ι.base x) hx
      have hxV : (s.structMap i ⁻¹ᵁ U).ι.base x
          ∈ ((s.structMap i ⁻¹ᵁ U : (s.obj i).Opens) : Set (s.obj i)) := by
        rw [← Scheme.Opens.range_ι]
        exact Set.mem_range_self x
      have h2' : (s.structMap i).base ((s.structMap i ⁻¹ᵁ U).ι.base x) ∈ (U : Set X) := hxV
      exact Set.disjoint_left.mp hU h2' h1
    rw [htop] at hres
    have h1 : IsIso (s.blowupMap i ∣_ (s.structMap i ⁻¹ᵁ U)) := hres.isIso_top
    have key : IsIso ((s.blowupMap i ≫ s.structMap i) ∣_ U) :=
      isIso_restrict_comp (s.blowupMap i) (s.structMap i) U h1 h2
    rw [hcomp] at key
    exact key

theorem isIso_restrict_topMap_of_centersOver {X : Scheme.{u}} (s : BlowupSeq X)
    (S : Set X) (U : X.Opens) (hU : Disjoint (U : Set X) S) (hs : s.CentersOver S) :
    IsIso (s.topMap ∣_ U) := by
  rw [BlowupSeq.topMap_eq_structMap]
  exact isIso_restrict_structMap_of_centersOver s S U hU hs s.length le_rfl

theorem isIso_restrict_topMap_smoothLocus {k : Type u} [Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFinitePresentation f] (s : BlowupSeq X)
    (hs : s.CentersOver ((singularLocus f : TopologicalSpace.Closeds X) : Set X)) :
    IsIso (s.topMap ∣_ f.smoothLocus) := by
  refine isIso_restrict_topMap_of_centersOver s _ f.smoothLocus ?_ hs
  show Disjoint (f.smoothLocus : Set X) ((f.smoothLocus : Set X)ᶜ)
  exact disjoint_compl_right

end Hironaka
