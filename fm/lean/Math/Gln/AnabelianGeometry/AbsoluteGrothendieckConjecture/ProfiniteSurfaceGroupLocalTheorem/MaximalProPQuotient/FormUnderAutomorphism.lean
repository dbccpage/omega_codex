import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroupLocalTheorem.MaximalProPQuotient.SurfaceGroupQuotient
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenSubgroups.SurfaceForm.ProportionalForms

namespace AbsoluteGrothendieck.ProfiniteSurfaceLocalTheorem.MaximalProPQuotient₂
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion
open AbsoluteGrothendieck.ClosedSurfaceTowers (nil)
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal (PreAll Up Quo Up_Cut)
open AbsoluteGrothendieck.ClosedSurfaceTowers.Cv (surfSys_of_pre rel_nil_eq_prod_commutators SurfaceRelationSolutions card_surfaceRelationSolutions)
open AbsoluteGrothendieck.CurveSurfaceGroup (as_rel_map)
noncomputable section
open AbsoluteGrothendieck.SecondMomentModules (om)
variable {p : ℕ} [Fact p.Prime] {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]

theorem isHom_comp_continuous_hom {G : Type} [Group G] [TopologicalSpace G] (κ : G →* F) (hκ : Continuous κ) {l : F → ℤ_[p]}
    (hl : IsHom p ⊤ l) : IsHom p ⊤ fun z : G => l (κ z) := by
  have hc : Continuous l := by simpa using hl.1
  exact ⟨(hc.comp hκ).continuousOn, fun x _ y _ => by
    simp only [map_mul]
    exact hl.2 _ trivial _ trivial⟩

theorem continuous_conjNormal₂ {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] {N : Subgroup E} [N.Normal] (e : E) :
    Continuous fun z : N => MulAut.conjNormal e z :=
  continuous_induced_rng.2 ((continuous_const.mul continuous_subtype_val).mul continuous_const)

variable [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F]

theorem form_comp_eq_mul_of_other_surface_system {g g' : ℕ} {a b : Fin g → (⊤ : Subgroup F)} {a' b' : Fin g' → (⊤ : Subgroup F)}
    (h : SurfSys p ⊤ g a b) (h' : SurfSys p ⊤ g' a' b') (κ : F →* F) (hκ : Continuous κ) (χ : ℤ_[p])
    (H : ∀ l l' : F → ℤ_[p], IsHom p ⊤ l → IsHom p ⊤ l' →
      om p a b (fun z => l (κ z)) (fun z => l' (κ z)) = χ * om p a b l l')
    (l l' : F → ℤ_[p]) (hl : IsHom p ⊤ l) (hl' : IsHom p ⊤ l') :
    om p a' b' (fun z => l (κ z)) (fun z => l' (κ z)) = χ * om p a' b' l l' := by
  obtain ⟨y, hy⟩ := OpenSubgroupsFreeSurfaceProP.H2.surfaceForm_proportional p F ⊤ g g' a b a' b' h h'.2.1
  rw [hy _ _ (isHom_comp_continuous_hom κ hκ hl) (isHom_comp_continuous_hom κ hκ hl'), H l l' hl hl', hy l l' hl hl']
  ring

theorem form_comp_eq_mul_of_one_pair {g : ℕ} {a b : Fin g → (⊤ : Subgroup F)} (h : SurfSys p ⊤ g a b) (κ : F →* F) (χ : ℤ_[p])
    {l0 l0' : F → ℤ_[p]} (h0 : IsHom p ⊤ l0) (h0' : IsHom p ⊤ l0') (hne : om p a b l0 l0' ≠ 0)
    (H : om p a b (fun z => l0 (κ z)) (fun z => l0' (κ z)) = χ * om p a b l0 l0')
    (l l' : F → ℤ_[p]) (hl : IsHom p ⊤ l) (hl' : IsHom p ⊤ l') :
    om p a b (fun z => l (κ z)) (fun z => l' (κ z)) = χ * om p a b l l' := by
  let k : (⊤ : Subgroup F) →* (⊤ : Subgroup F) :=
    (κ.comp (⊤ : Subgroup F).subtype).codRestrict ⊤ fun _ => Subgroup.mem_top _
  obtain ⟨y, hy⟩ := OpenSubgroupsFreeSurfaceProP.H2.surfaceForm_proportional p F ⊤ g g a b (fun i => k (a i)) (fun i => k (b i)) h (by
    have e := congrArg k h.2.1
    rw [map_one, map_list_prod, List.map_ofFn] at e
    simpa only [Function.comp_def, map_mul, map_inv] using e)
  have e : y = χ := mul_right_cancel₀ hne ((hy l0 l0' h0 h0').symm.trans H)
  exact e ▸ hy l l' hl hl'

variable {U : Subgroup F} {F1 : Type} [Group F1] [TopologicalSpace F1] [IsTopologicalGroup F1] [CompactSpace F1]
  [T2Space F1] [TotallyDisconnectedSpace F1] {q : U →* F1}

theorem exists_isHom_descend_to_proPQuotient (hUp : Up_Cut) (hU : IsOpen (U : Set F)) (hq : Up p U q) {m : F → ℤ_[p]} (hm : IsHom p ⊤ m) :
    ∃ l : F1 → ℤ_[p], IsHom p ⊤ l ∧ ∀ u : U, l (q u) = m u := by
  have : CompactSpace U := isCompact_iff_compactSpace.1 (U.isClosed_of_isOpen hU).isCompact
  have hm' : IsHom p U m := ⟨hm.1.mono fun _ _ => trivial, fun x _ y _ => hm.2 x trivial y trivial⟩
  let f : U →* Multiplicative ℤ_[p] := MonoidHom.mk' (fun u => Multiplicative.ofAdd (m u)) fun x y => by
    rw [Subgroup.coe_mul, hm.2 _ trivial _ trivial]; rfl
  have hf : Continuous f := continuous_ofAdd.comp hm'.1.domRestrict
  obtain ⟨L, hL, hLq⟩ := CurveSurfaceGroup.as_lift q f hq.1 hq.2.1 hf fun u hu => by
    have : m u = 0 := PadicInt.ext_of_toZModPow.mp fun k => by
      obtain ⟨t, -, ht⟩ := ((hUp p F U hU).2 F1 q hq).2.2.1 _ (MM.homReductionModPow p hm' k)
        (IsPGroup.of_card (n := k) (by rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod])) (MM.red_lc p hm' k)
      have e := ht u
      rw [hu, map_one, MM.homReductionModPow_apply] at e
      rw [map_zero]
      exact (Multiplicative.ofAdd.injective e).symm
    change Multiplicative.ofAdd (m u) = 1
    rw [this]
    rfl
  exact ⟨fun z => (L z).toAdd, ⟨(continuous_toAdd.comp hL).continuousOn, fun x _ y _ => by
    simp only [map_mul, toAdd_mul]⟩, fun u => congrArg Multiplicative.toAdd (hLq u)⟩

end
end AbsoluteGrothendieck.ProfiniteSurfaceLocalTheorem.MaximalProPQuotient₂
