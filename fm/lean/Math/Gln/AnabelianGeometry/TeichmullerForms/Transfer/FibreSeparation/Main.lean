import Gln.AnabelianGeometry.TeichmullerForms.Transfer.Equivalence
import Gln.AnabelianGeometry.TeichmullerForms.Transfer.FinitePlaces.RootSeparationStatement
import Gln.AnabelianGeometry.TeichmullerForms.Transfer.FibreSeparation.Fibre

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Transfer
open MeasureTheory Inequivalent
open scoped Pointwise

variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra Qbar F] (T : Tower p F)
  {K : IntermediateField Qbar F} {u : Set F} {z z' : Point F}

theorem Inequivalent.ae_separatesToOrder (hK : T.IsStable K) (hu : u.Finite) {c : Place → ℝ}
    (h : ∀ Z : IntermediateField Qbar F, Z.FG → T.X ≤ Z → ∀ x ∈ T.domain u, ∀ w : Place, w.IsAway p →
      Separates w.abs u (c w) Z x {y | Point.SameCentre T.X T.t x y ∧ ¬ Point.SameCentre Z T.t x y})
    (hz : z ∈ T.domain u) (hz' : z' ∈ T.domain u) (hi : z' ∈ T.interior)
    (hne : ¬ Point.Equivalent T.X₀ K T.t z z') :
    ∀ᵐ w : Place, w.IsAway p → ∃ c, ∀ N, SeparatesToOrder w.abs u c K T.t N z {z'} := by
  have ht := T.isLinearSystem
  refine (T.ae_not hK hne (fun w x x' => w.IsAway p ∧ ¬ ∃ c, ∀ N, SeparatesToOrder w.abs u c K T.t N x {x'})
    hu (fun f hf => Point.mem_of_mem_stalk (hz hf)) ?_ fun w => ?_).mono fun w => not_and_not_right.1
  · rintro σ hσ w ⟨hw, hn⟩
    refine ⟨hw, fun ⟨c, hc⟩ => hn ⟨c, fun N => ?_⟩⟩
    have := (hc N).map ht.finite (σ := σ.toRingEquiv⁻¹) (v' := (w.comp (constants σ.toRingEquiv)).abs)
      (fun s hs => σ.symm.commutes ⟨s, T.subset₀ hs⟩) (fun f hf => σ.symm_apply_eq.2 (hσ f hf).symm)
      (fun f => (hK.map_mem σ.symm f).2) fun a => by
        rw [Place.abs_comp, map_inv, ← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply]
    simpa only [Point.map_map, inv_mul_cancel, Point.map_one] using this
  by_cases hw : w.IsAway p
  swap
  · exact ⟨∅, Set.countable_empty, fun _ _ _ _ h => (hw h.1).elim⟩
  have hv : IsNonarchimedean w.abs := hw.elim fun ℓ hℓ => Place.isNonarchimedean (by simp [hℓ.1])
  obtain ⟨d, C, -⟩ := T.isSmoothLevel.exists_coordinates
  obtain ⟨C, hC⟩ := T.isSmoothLevel.exists_isEtaleAt C z'
  choose E hE using exists_finset_exceptions ht T.fg hK.le hv ((T.isUnramified_top hi).isEtaleAt ht le_top hC)
    hz (Set.Subset.trans hz' (Point.stalk_mono le_top)) fun Z hZ hXZ x hx => h Z hZ hXZ x hx w hw
  refine ⟨⋃ N, E N, Set.countable_iUnion fun N => (E N).countable_toSet, fun x x' hx hx' hn => ?_⟩
  obtain ⟨N, hN⟩ := not_forall.1 (not_exists.1 hn.2 (c w))
  obtain ⟨y, hy, hxy⟩ := hE N x hx (by
    simpa only [SeparatesToOrder, Set.mem_singleton_iff, forall_eq, maximalIdeal_congr (ht.mono le_top) hx']
      using hN)
  exact ⟨y, Set.mem_iUnion_of_mem N hy, hxy⟩

namespace Tower

theorem inequivalentSeparation (hF : T.FibreSeparation) (hR : T.RootSeparation) (hK : T.IsStable K) :
    T.InequivalentSeparation K := by
  intro z₀ hz₀
  obtain ⟨u₁, h₁, hu₁, hz₁, -, hF⟩ := hF z₀ hz₀
  obtain ⟨u₂, h, hu₂, hz₂, hh, hR⟩ := hR z₀ hz₀
  obtain ⟨u₃, hu₃, hz₃, hi⟩ := T.exists_domain_subset hz₀
  have hdom : T.domain (u₁ ∪ (u₂ ∪ u₃)) = T.domain u₁ ∩ (T.domain u₂ ∩ T.domain u₃) := by
    ext; simp [PeriodMap.domain]
  refine ⟨u₁ ∪ (u₂ ∪ u₃), h, hu₁.union (hu₂.union hu₃), hdom ▸ ⟨hz₁, hz₂, hz₃⟩, hh, fun z hz S hS hfin hne => ?_⟩
  rw [hdom] at hz hS
  lift S to Finset (Point F) using hfin
  filter_upwards [S.eventually_all.2 fun z' hz' =>
    ae_separatesToOrder T hK hu₁ hF hz.1 (hS hz').1 (hi (hS hz').2.2) (hne z' hz')] with w hc hw
  choose! c hc using fun z' hz' => hc z' hz' hw
  have hpow (n : ℕ) : (u₁ ^ n).Finite ∧ z ∈ T.domain (u₁ ^ n) := by
    induction n with
    | zero => exact ⟨Set.finite_one, Set.one_subset.2 (z.localRing T.isLinearSystem).one_mem⟩
    | succ n ih =>
      exact ⟨ih.1.mul hu₁, Set.mul_subset_iff.2 fun f hf g hg =>
        (z.localRing T.isLinearSystem).mul_mem (ih.2 hf) (hz.1 hg)⟩
  obtain ⟨f, hf, hd, hv⟩ := hR K hK.le w hw z hz.2.1 S (fun z' hz' => (hS hz').2.1) S.finite_toSet
    (u₁ ^ S.card) (∏ z' ∈ S, c z') (hpow _).1 (hpow _).2 fun N =>
      separatesToOrder_finset (T.isLinearSystem.mono le_top)
        (fun z' hz' => Set.Subset.trans (hS hz').1 (Point.stalk_mono le_top)) fun z' hz' => hc z' hz' N
  exact ⟨f, hf, hd.mono_set fun _ h => .inr (.inl h), hv⟩

theorem inequivalentSeparation_top (hF : T.FibreSeparation) (hR : T.RootSeparation) :
    T.InequivalentSeparation ⊤ :=
  T.inequivalentSeparation hF hR T.isStable_top

theorem inequivalentSeparation_tower (hF : T.FibreSeparation) (hR : T.RootSeparation)
    (hU : Siegel.Uniqueness p (Fin T.genus)) : T.InequivalentSeparation T.tower :=
  T.inequivalentSeparation hF hR (T.isStable_tower hU)

end Tower
end MainClauses.AnabelianReciprocity.Forms.Transfer
