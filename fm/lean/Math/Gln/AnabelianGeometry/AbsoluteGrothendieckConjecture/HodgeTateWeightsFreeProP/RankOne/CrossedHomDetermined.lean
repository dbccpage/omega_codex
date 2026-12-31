import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.RankOne.CupProductPrimitive
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.RankOne.CoboundaryForm
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.WholeGroup.WeightOne

namespace AbsoluteGrothendieck.FreeProPHodgeTateWeights

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt

noncomputable section

variable {p : ℕ} [Fact p.Prime] {F : Type} [Group F] [TopologicalSpace F]

theorem crossedHom_top_map_one {ψ : (⊤ : Subgroup F) →* ℂ_[p]ˣ} {f : (⊤ : Subgroup F) → ℂ_[p]}
    (hf : f ∈ crossedHomSubmodule p ⊤ ψ) : f 1 = 0 := by
  have h := hf.2 1 1
  rw [mul_one, map_one, Units.val_one, one_mul] at h
  linear_combination -h

theorem exists_crossedHom_eq_one_eq_zero (x y : F)
    (hF : ∀ (P : Type) [Group P] [Finite P], IsPGroup p P → ∀ a b : P,
      ∃! f : F →* P, IsLocallyConstant f ∧ f x = a ∧ f y = b)
    (ψ : (⊤ : Subgroup F) →* ℂ_[p]ˣ) (hψ : IsPPowerOrderChar p ⊤ ψ) :
    ∃ φ : (⊤ : Subgroup F) → ℂ_[p], φ ∈ crossedHomSubmodule p ⊤ ψ ∧ φ (toTopSubgroup x) = 1 ∧
      φ (toTopSubgroup y) = 0 := by
  obtain ⟨n, hn⟩ := hψ.2
  set e : F →* (⊤ : Subgroup F) := (Subgroup.topEquiv (G := F)).symm.toMonoidHom with he
  have hec : Continuous e := continuous_id.subtype_mk _
  obtain ⟨φ, a, κ, hT, hφc, -, -, hx, hy, -, -⟩ :=
    exists_cupProduct_primitive p x y hF (rankOneBaseCp p).ι (rankOneBaseCp p).ι_cont n (ψ.comp e)
      (hψ.1.comp_continuous hec) (fun g => hn _)
  refine ⟨fun v => φ (v : F), ⟨hφc.comp continuous_subtype_val, fun v w => ?_⟩, hx, hy⟩
  exact hT.hφ (v : F) (w : F)

theorem crossedHom_eq_zero_of_vanish_at_free_pair [IsTopologicalGroup F] [CompactSpace F] [TotallyDisconnectedSpace F]
    {x y : F} (hF : isFreeProPOnPair p F x y) {ψ : (⊤ : Subgroup F) →* ℂ_[p]ˣ}
    {f : (⊤ : Subgroup F) → ℂ_[p]} (hf : f ∈ crossedHomSubmodule p ⊤ ψ) (hx : f (toTopSubgroup x) = 0)
    (hy : f (toTopSubgroup y) = 0) : f = 0 := by
  let K0 : Subgroup F :=
    { carrier := {g | f (toTopSubgroup g) = 0}
      one_mem' := crossedHom_top_map_one hf
      mul_mem' := by
        intro g h hg hh
        show f (toTopSubgroup g * toTopSubgroup h) = 0
        rw [hf.2, show f (toTopSubgroup g) = 0 from hg, show f (toTopSubgroup h) = 0 from hh, mul_zero,
          add_zero]
      inv_mem' := by
        intro g hg
        have h1 := hf.2 (toTopSubgroup g) (toTopSubgroup g⁻¹)
        rw [show toTopSubgroup g * toTopSubgroup g⁻¹ = 1 from Subtype.ext (mul_inv_cancel g),
          crossedHom_top_map_one hf, show f (toTopSubgroup g) = 0 from hg, zero_add] at h1
        exact (mul_eq_zero.mp h1.symm).resolve_left (Units.ne_zero _) }
  have hK0c : IsClosed (K0 : Set F) :=
    isClosed_eq (hf.1.comp (continuous_id.subtype_mk _)) continuous_const
  have hcl : Subgroup.closure ({x, y} : Set F) ≤ K0 := by
    rw [Subgroup.closure_le]
    intro g hg
    rcases hg with rfl | rfl
    · exact hx
    · exact hy
  have hsub : closure (Subgroup.closure ({x, y} : Set F) : Set F) ⊆ K0 :=
    hK0c.closure_subset_iff.mpr hcl
  have hd := AbsoluteGrothendieck.FreeProPHodgeTateWeights.W.dense_closure_pair_of_free_pro_p (p := p) hF
  funext v
  exact hsub (hd (v : F))

theorem det_of_free [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] {x y : F} (hF : isFreeProPOnPair p F x y) : crossedHomDeterminedOnGenerators p F x y := by
  intro ψ hψ a b
  obtain ⟨φ1, h1Z, h1x, h1y⟩ := exists_crossedHom_eq_one_eq_zero x y hF.2 ψ hψ
  have hF' : ∀ (P : Type) [Group P] [Finite P], IsPGroup p P → ∀ a b : P,
      ∃! f : F →* P, IsLocallyConstant f ∧ f y = a ∧ f x = b := by
    intro P _ _ hP a b
    obtain ⟨f, ⟨hl, hfx, hfy⟩, hu⟩ := hF.2 P hP b a
    exact ⟨f, ⟨hl, hfy, hfx⟩, fun g ⟨hl', hgy, hgx⟩ => hu g ⟨hl', hgx, hgy⟩⟩
  obtain ⟨φ2, h2Z, h2y, h2x⟩ := exists_crossedHom_eq_one_eq_zero y x hF' ψ hψ
  have hZ : a • φ1 + b • φ2 ∈ crossedHomSubmodule p ⊤ ψ :=
    (crossedHomSubmodule p ⊤ ψ).add_mem ((crossedHomSubmodule p ⊤ ψ).smul_mem a h1Z) ((crossedHomSubmodule p ⊤ ψ).smul_mem b h2Z)
  refine ⟨a • φ1 + b • φ2, ⟨hZ, ?_, ?_⟩, ?_⟩
  · simp [h1x, h2x]
  · simp [h1y, h2y]
  · rintro φ ⟨hφZ, hφx, hφy⟩
    have h0 := crossedHom_eq_zero_of_vanish_at_free_pair hF ((crossedHomSubmodule p ⊤ ψ).sub_mem hφZ hZ) (by simp [hφx, h1x, h2x])
      (by simp [hφy, h1y, h2y])
    exact sub_eq_zero.mp h0

end

end AbsoluteGrothendieck.FreeProPHodgeTateWeights
