import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.Weights.ExtensionAveraging
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.Weights.Statement

namespace AbsoluteGrothendieck.FreeProPHodgeTateWeights.CrossedHomWeights

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt

noncomputable section

variable {p : ℕ} [Fact p.Prime]

theorem crossedHom_continuous_of_continuousAt_one {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (ψ : G →* ℂ_[p]ˣ) (φ : G → ℂ_[p]) (hφ : ∀ v w, φ (v * w) = φ v + (ψ v : ℂ_[p]) * φ w)
    (h1 : ContinuousAt φ 1) : Continuous φ := by
  rw [continuous_iff_continuousAt]
  intro v
  have e : φ = fun w => φ v + (ψ v : ℂ_[p]) * φ (v⁻¹ * w) := by
    funext w
    rw [← hφ, mul_inv_cancel_left]
  rw [e]
  apply ContinuousAt.add continuousAt_const
  apply ContinuousAt.mul continuousAt_const
  exact ContinuousAt.comp_of_eq h1 (continuous_const_mul v⁻¹).continuousAt (inv_mul_cancel v)

end

end AbsoluteGrothendieck.FreeProPHodgeTateWeights.CrossedHomWeights

namespace AbsoluteGrothendieck.FreeProPHodgeTateWeights

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights.CrossedHomWeights

noncomputable section

variable (p : ℕ) [Fact p.Prime]

theorem crossedHom_restriction_iso_psiPart : crossedHomRestrictionIso p := by
  intro F _ _ _ _ _ _ V U hUV hV hU hN ψ _ hψU
  classical
  set N : Subgroup V := U.subgroupOf V with hN_def
  have hPow_mulVec_mem_graded_sub : ∀ v : V, v ∈ N ↔ (v : F) ∈ U := fun v => Subgroup.mem_subgroupOf
  have : N.Normal := ⟨fun n hn g => (hPow_mulVec_mem_graded_sub _).2 (hN g g.2 n ((hPow_mulVec_mem_graded_sub n).1 hn))⟩
  have : CompactSpace V :=
    isCompact_iff_compactSpace.mp (Subgroup.isClosed_of_isOpen V hV).isCompact
  have hNo : IsOpen (N : Set V) := hU.preimage continuous_subtype_val
  have : Finite (V ⧸ N) := Subgroup.quotient_finite_of_isOpen N hNo
  let _ : Fintype (V ⧸ N) := Fintype.ofFinite _
  have hψN : ∀ n ∈ N, ψ n = 1 := fun n hn => hψU ⟨n, (hPow_mulVec_mem_graded_sub n).1 hn⟩
  refine ⟨fun φ hφ => ⟨fun h0 => ?_, fun hB u => ?_⟩, fun f hf hconj => ?_⟩
  · obtain ⟨c, hc⟩ := crossedHom_coboundary_of_vanish_finiteIndex N ψ φ hφ.2 (fun n hn => h0 ⟨n, (hPow_mulVec_mem_graded_sub n).1 hn⟩)
    refine Submodule.mem_span_singleton.mpr ⟨c, funext fun v => ?_⟩
    simp [hc v]
  · obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hB
    rw [← ha]
    simp [hψU u]
  · set fe : V → ℂ_[p] := fun v => if h : (v : F) ∈ U then f ⟨v, h⟩ else 0 with hfe
    have hfe_mem : ∀ (v : V) (h : (v : F) ∈ U), fe v = f ⟨v, h⟩ := fun v h => by simp [hfe, h]
    have hadd : ∀ a ∈ N, ∀ b ∈ N, fe (a * b) = fe a + fe b := by
      intro a ha b hb
      rw [hfe_mem _ ((hPow_mulVec_mem_graded_sub _).1 (N.mul_mem ha hb)), hfe_mem _ ((hPow_mulVec_mem_graded_sub _).1 ha),
        hfe_mem _ ((hPow_mulVec_mem_graded_sub _).1 hb), ← hf.2]
      rfl
    have monoidHom_eq_of_eq_conj : ∀ g, ∀ n ∈ N, fe (g * n * g⁻¹) = (ψ g : ℂ_[p]) * fe n := by
      intro g n hn
      rw [hfe_mem _ ((hPow_mulVec_mem_graded_sub _).1 (Subgroup.Normal.conj_mem inferInstance n hn g)),
        hfe_mem _ ((hPow_mulVec_mem_graded_sub _).1 hn)]
      exact hconj g ⟨n, (hPow_mulVec_mem_graded_sub n).1 hn⟩
    obtain ⟨φ, hφ, hφN⟩ := exists_crossedHom_extension_of_equivariant hψN hadd monoidHom_eq_of_eq_conj
    have hfeC : ContinuousAt fe 1 := by
      have hon : ContinuousOn fe (N : Set V) := by
        rw [continuousOn_iff_continuous_domRestrict]
        have e : (N : Set V).domRestrict fe =
            fun x : (N : Set V) => f ⟨((x : V) : F), (hPow_mulVec_mem_graded_sub _).1 x.2⟩ := by
          funext x
          exact hfe_mem _ _
        rw [e]
        exact hf.1.comp ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _)
      exact hon.continuousAt (hNo.mem_nhds N.one_mem)
    have hφC : ContinuousAt φ 1 := by
      refine hfeC.congr ?_
      filter_upwards [hNo.mem_nhds N.one_mem] with v hv
      exact (hφN v hv).symm
    refine ⟨φ, ⟨crossedHom_continuous_of_continuousAt_one ψ φ hφ hφC, hφ⟩, fun u => ?_⟩
    rw [hφN _ ((hPow_mulVec_mem_graded_sub _).2 u.2), hfe_mem _ u.2]

end

end AbsoluteGrothendieck.FreeProPHodgeTateWeights
