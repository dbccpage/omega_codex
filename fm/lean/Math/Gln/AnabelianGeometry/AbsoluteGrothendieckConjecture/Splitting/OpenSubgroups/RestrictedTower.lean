import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroAndOpenSubgroups.Restriction.Main

namespace AbsoluteGrothendieck.WeightTowerSplitting.Sub
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.T0 AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.OpenSubgroupRestriction₂
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {F : Type} [Group F] [TopologicalSpace F] {V : Subgroup F}

theorem ishom_iff (X : Subgroup V) (L : F → ℤ_[p]) :
    IsHom p (X.map V.subtype) L ↔ IsHom p X (fun v : V => L v) := by
  rw [IsHom, IsHom, Subgroup.coe_map, Subgroup.coe_subtype,
    Topology.IsInducing.subtypeVal.continuousOn_image_iff]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun x hx y hy => h2 x ⟨x, hx, rfl⟩ y ⟨y, hy, rfl⟩⟩
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    exact h2 x hx y hy

variable {H0 : Subgroup (padicInertiaSubgroup p)} {ρ : H0 →* MulAut F} {H1 : Subgroup (padicInertiaSubgroup p)} {h10 : H1 ≤ H0}
  {ρ1 : H1 →* MulAut V} (hρ1 : ∀ (σ : H1) (v : V), ((ρ1 σ v : V) : F) = ρ ⟨σ, h10 σ.2⟩ v)
  (hH1 : IsOpen (H1 : Set (padicInertiaSubgroup p)))
include hρ1

theorem comp_mem_Hw_map_subtype {U : Subgroup V} {k : ℤ} {φ : U → ℂ_[p]} (hφ : φ ∈ HomsOfWeight₂ p ρ1 U k) :
    (fun w => φ (ofMapSubtype U w)) ∈ HomsOfWeight₂ p ρ (U.map V.subtype) k := by
  obtain ⟨H, hHo, hH1', hE⟩ := hφ
  exact ⟨H, hHo, hH1'.trans h10, eig_dn p ρ1 hρ1 hH1' hE⟩

include hH1 in
theorem comp_mem_Hw_of_mem_Hw_map_subtype {U : Subgroup V} {k : ℤ} {ψ : U.map V.subtype → ℂ_[p]}
    (hψ : ψ ∈ HomsOfWeight₂ p ρ (U.map V.subtype) k) : (fun u => ψ (toMapSubtype U u)) ∈ HomsOfWeight₂ p ρ1 U k := by
  obtain ⟨H, hHo, -, hE⟩ := hψ
  exact ⟨H ⊓ H1, by rw [Subgroup.coe_inf]; exact hHo.inter hH1, inf_le_right,
    eig_up p ρ1 hρ1 inf_le_left hE⟩

include hH1 in
theorem mem_Hw_iff_mem_Hw_map_subtype (U : Subgroup V) (k : ℤ) (φ : F → ℂ_[p]) :
    (fun u : U => φ ((u : V) : F)) ∈ HomsOfWeight₂ p ρ1 U k ↔
      (fun u : U.map V.subtype => φ (u : F)) ∈ HomsOfWeight₂ p ρ (U.map V.subtype) k :=
  ⟨fun h => comp_mem_Hw_map_subtype p hρ1 h, fun h => comp_mem_Hw_of_mem_Hw_map_subtype p hρ1 hH1 h⟩

include hH1 in
theorem nextFloor_map_subtype (X : Subgroup V) : (nxt p ρ1 X).map V.subtype = nxt p ρ (X.map V.subtype) := by
  classical
  unfold nxt
  rw [MonoidHom.map_closure]
  congr 1
  ext x
  constructor
  · rintro ⟨v, ⟨hvX, hv⟩, rfl⟩
    refine ⟨⟨v, hvX, rfl⟩, fun L hL hL0 => ?_⟩
    exact hv (fun w => L w) ((ishom_iff p X L).1 hL) (fun y hy =>
      hL0 (toMapSubtype X y) (fun ψ hψ => hy _ (comp_mem_Hw_of_mem_Hw_map_subtype p hρ1 hH1 hψ)))
  · rintro ⟨hx, hv⟩
    obtain ⟨v, hvX, rfl⟩ := hx
    refine ⟨v, ⟨hvX, fun l hl hl0 => ?_⟩, rfl⟩
    let L : F → ℤ_[p] := fun z => if h : z ∈ V then l ⟨z, h⟩ else 0
    have hLl : ∀ w : V, L w = l w := fun w => by simp only [L, dif_pos w.2]
    have hL : IsHom p (X.map V.subtype) L := (ishom_iff p X L).2 (by
      have e : (fun w : V => L w) = l := funext hLl
      rw [e]; exact hl)
    have h1 := hv L hL (fun y hy => by
      have e : L y = l (ofMapSubtype X y : V) := hLl (ofMapSubtype X y : V)
      rw [e]
      exact hl0 (ofMapSubtype X y) (fun φ hφ => hy _ (comp_mem_Hw_map_subtype p hρ1 hφ)))
    change (p : ℤ_[p]) ∣ L (v : F) at h1
    rwa [hLl] at h1

include hH1 in
theorem tower_restrict_map_subtype (U : Subgroup V) (i : ℕ) :
    (tow p ρ1 U i).map V.subtype = tow p ρ (U.map V.subtype) i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have ih' : ((nxt p ρ1)^[i] U).map V.subtype = (nxt p ρ)^[i] (U.map V.subtype) := ih
    show ((nxt p ρ1)^[i + 1] U).map V.subtype = (nxt p ρ)^[i + 1] (U.map V.subtype)
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', nextFloor_map_subtype p hρ1 hH1, ih']

include hH1 in
theorem NV_map_subtype (U : Subgroup V) : (TowerIntersection p ρ1 U).map V.subtype = TowerIntersection p ρ (U.map V.subtype) := by
  unfold TowerIntersection
  rw [Subgroup.map_iInf _ V.subtype_injective]
  exact iInf_congr fun i => tower_restrict_map_subtype p hρ1 hH1 U i

include hH1 in
theorem no_negative_weights_restrict_open [IsTopologicalGroup F] (hV : IsOpen (V : Set F)) (hN : NoNeg p ρ) : NoNeg p ρ1 := by
  intro V' U' hV' hU' hNU hUV k φ hk hφ hφ0
  have h1 := hN (V'.map V.subtype) (U'.map V.subtype) (isOpen_map_subtype_of_isOpen₂ hV V' hV') (isOpen_map_subtype_of_isOpen₂ hV U' hU')
    (by rw [← NV_map_subtype p hρ1 hH1]; exact Subgroup.map_mono hNU) (Subgroup.map_mono hUV) k
    (fun w => φ (ofMapSubtype U' w)) hk (comp_mem_Hw_map_subtype p hρ1 hφ) (fun u hu => by
      rw [← NV_map_subtype p hρ1 hH1] at hu
      obtain ⟨v, hv, e⟩ := hu
      apply hφ0
      have : (ofMapSubtype U' u : V) = v := Subtype.ext e.symm
      rw [this]
      exact hv)
  funext u
  exact congrFun h1 (toMapSubtype U' u)
end
end
end AbsoluteGrothendieck.WeightTowerSplitting.Sub
