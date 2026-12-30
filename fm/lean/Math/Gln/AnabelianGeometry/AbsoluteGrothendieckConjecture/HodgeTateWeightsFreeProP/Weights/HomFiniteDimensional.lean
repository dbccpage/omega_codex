import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.Weights.Statement

namespace AbsoluteGrothendieck.FreeProPHodgeTateWeights.CrossedHomWeights

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt

noncomputable section

variable (p : ℕ) [Fact p.Prime]

def continuousHomSubmodule {F : Type} [Group F] [TopologicalSpace F] (U : Subgroup F) :
    Submodule ℂ_[p] (U → ℂ_[p]) where
  carrier := {f | isContinuousHomToCp p U f}
  add_mem' := by
    rintro f g ⟨hf1, hf2⟩ ⟨hg1, hg2⟩
    refine ⟨hf1.add hg1, fun u v => ?_⟩
    simp only [Pi.add_apply, hf2, hg2]
    ring
  zero_mem' := ⟨continuous_const, fun u v => by simp⟩
  smul_mem' := by
    rintro c f ⟨hf1, hf2⟩
    refine ⟨continuous_const.mul hf1, fun u v => ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul, hf2]
    ring

variable {p}

theorem map_one_eq_zero_of_map_mul_eq_add₂ {G : Type*} [Group G] {f : G → ℂ_[p]}
    (hf : ∀ u v, f (u * v) = f u + f v) : f 1 = 0 := by
  have h := hf 1 1
  rw [mul_one] at h
  linear_combination -h

theorem map_inv_eq_neg_of_map_mul_eq_add {G : Type*} [Group G] {f : G → ℂ_[p]}
    (hf : ∀ u v, f (u * v) = f u + f v) (u : G) : f u⁻¹ = -f u := by
  have h := hf u u⁻¹
  rw [mul_inv_cancel, map_one_eq_zero_of_map_mul_eq_add₂ hf] at h
  linear_combination -h

theorem finiteDimensional_continuousHomSubmodule {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    [CompactSpace F] (x y : F) (hD : Dense (Subgroup.closure ({x, y} : Set F) : Set F))
    (U : Subgroup F) (hU : IsOpen (U : Set F)) :
    FiniteDimensional ℂ_[p] (continuousHomSubmodule p U) := by
  classical
  set D := Subgroup.closure ({x, y} : Set F) with hD_def
  have hDfg : Group.FG D := by
    rw [Group.fg_iff_subgroup_fg]
    exact ⟨{x, y}, by simp [hD_def]⟩
  have : Finite (F ⧸ U) := Subgroup.quotient_finite_of_isOpen U hU
  have : U.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have hfg : Group.FG (U.subgroupOf D) := inferInstance
  obtain ⟨S, hS⟩ := hfg.out
  let L : continuousHomSubmodule p U →ₗ[ℂ_[p]] (S → ℂ_[p]) :=
    { toFun := fun f s => f.1 ⟨(((s : U.subgroupOf D) : D) : F),
        Subgroup.mem_subgroupOf.mp (s : U.subgroupOf D).2⟩
      map_add' := fun f g => rfl
      map_smul' := fun c f => rfl }
  have hinj : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro f hf
    have hadd : ∀ u v, f.1 (u * v) = f.1 u + f.1 v := f.2.2
    have hall : ∀ t : U.subgroupOf D,
        f.1 ⟨((t : D) : F), Subgroup.mem_subgroupOf.mp t.2⟩ = 0 := by
      intro t
      have ht : t ∈ Subgroup.closure (S : Set (U.subgroupOf D)) := hS ▸ Subgroup.mem_top t
      induction ht using Subgroup.closure_induction with
      | mem s hs => exact congrFun hf ⟨s, hs⟩
      | one => exact map_one_eq_zero_of_map_mul_eq_add₂ hadd
      | mul a b _ _ ha hb =>
        have e := hadd ⟨((a : D) : F), Subgroup.mem_subgroupOf.mp a.2⟩
          ⟨((b : D) : F), Subgroup.mem_subgroupOf.mp b.2⟩
        rw [ha, hb, add_zero] at e
        exact e
      | inv a _ ha =>
        have e := map_inv_eq_neg_of_map_mul_eq_add hadd ⟨((a : D) : F), Subgroup.mem_subgroupOf.mp a.2⟩
        rw [ha, neg_zero] at e
        exact e
    apply Subtype.ext
    have hdense : Dense ((Subtype.val : U → F) ⁻¹' (D : Set F)) :=
      hD.preimage hU.isOpenMap_subtype_val
    have e := Continuous.ext_on hdense f.2.1 (continuous_const (y := (0 : ℂ_[p])))
      (fun v hv => by
        have := hall ⟨⟨v, hv⟩, Subgroup.mem_subgroupOf.mpr v.2⟩
        simpa using this)
    exact e
  exact Module.Finite.of_injective L hinj

end

end AbsoluteGrothendieck.FreeProPHodgeTateWeights.CrossedHomWeights
