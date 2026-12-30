import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.FreeCover.ConstantClasses.TateBoundOverBase
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.FreeCover.ConstantClasses.StatementNotation
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.AlmostOrthogonalBases.TwistedTateBound.Representation

section

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Up.ConstantClassPlane.Tf
open AbsoluteGrothendieck.ClosedSurfaceClasses.Up.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenSplittingMarkedGroup Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p} {M : ModAtEveryPrime X} {z : PtAtEveryPrime M}

theorem base_action_one_atEveryPrime (s : SrcAtEveryPrime z) : s.act (1 : padicInertiaSubgroup p) = 1 := by
  show OpenInertiaAction.fn s.act 1 = 1
  unfold OpenInertiaAction.fn
  split_ifs with h
  · exact s.act.hom.map_one
  · rfl

theorem latticeAction_eq_one_of_res_eq_one_atEveryPrime (s : SrcAtEveryPrime z) (σ : s.Γ) (hσ : s.O.res σ = 1) : s.actB σ = 1 := by
  refine LinearEquiv.ext fun a => toV_injective₂ ?_
  rw [s.actB_eq, hσ, base_action_one_atEveryPrime]
  rfl

theorem coe_latticeAction_apply_atEveryPrime (s : SrcAtEveryPrime z) (σ : s.Γ) (a : M.B) (j : Fin M.h) :
    ((s.actB σ a j : ℤ_[p]) : ℚ_[p]) =
      s.S.act σ (toV p a ∘ Fin.cast s.O.hh) (Fin.cast s.O.hh.symm j) := by
  rw [s.O.act_eq σ (toV p a), ← s.actB_eq]
  simp [toV]

theorem continuous_latticeAction_apply_atEveryPrime (s : SrcAtEveryPrime z) (a : M.B) : Continuous fun σ : s.Γ => s.actB σ a := by
  refine continuous_pi fun j => ?_
  have hc : Continuous fun σ : s.Γ => ((s.actB σ a j : ℤ_[p]) : ℚ_[p]) := by
    simp_rw [coe_latticeAction_apply_atEveryPrime]
    exact (continuous_apply _).comp (s.S.act_cont _)
  exact Continuous.subtype_mk hc (fun σ => (s.actB σ a j).2)

theorem isOpen_map_res₂_atEveryPrime (s : SrcAtEveryPrime z) (H : Subgroup s.Γ) (hH : IsOpen (H : Set s.Γ)) :
    IsOpen ((H.map s.O.res : Subgroup (padicInertiaSubgroup p)) : Set (padicInertiaSubgroup p)) := by
  have := s.S.G_compact
  set R := s.O.res.range with hR
  set f : s.Γ →* R := s.O.res.rangeRestrict with hf
  have hfc : Continuous f := s.O.res_cont.subtype_mk _
  have hfs : Function.Surjective f := MonoidHom.rangeRestrict_surjective _
  have hHc : IsCompact (H : Set s.Γ) := (Subgroup.isClosed_of_isOpen H hH).isCompact
  have hcl : IsClosed ((H.map f : Subgroup R) : Set R) := by
    rw [Subgroup.coe_map]
    exact (hHc.image hfc).isClosed
  have : Finite (s.Γ ⧸ H) := Subgroup.quotient_finite_of_isOpen H hH
  have hne : H.index ≠ 0 := Subgroup.index_ne_zero_of_finite
  have : (H.map f).FiniteIndex :=
    ⟨fun h0 => hne (Nat.eq_zero_of_zero_dvd (h0 ▸ Subgroup.index_map_dvd H hfs))⟩
  have hop : IsOpen ((H.map f : Subgroup R) : Set R) :=
    Subgroup.isOpen_of_isClosed_of_finiteIndex _ hcl
  have hRo : IsOpen (R : Set (padicInertiaSubgroup p)) := s.O.res_open
  have himg : ((H.map s.O.res : Subgroup (padicInertiaSubgroup p)) : Set (padicInertiaSubgroup p)) =
      Subtype.val '' ((H.map f : Subgroup R) : Set R) := by
    ext x
    constructor
    · rintro ⟨σ, hσ, rfl⟩
      exact ⟨f σ, ⟨σ, hσ, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨σ, hσ, rfl⟩, rfl⟩
      exact ⟨σ, hσ, rfl⟩
  rw [himg]
  exact hRo.isOpenMap_subtype_val _ hop

theorem tate_bound_constants_atEveryPrime (hp3 : 2 ≤ p) (s : SrcAtEveryPrime z) (H : Subgroup s.Γ) (hH : IsOpen (H : Set s.Γ)) {i : ℕ}
    (hi : 1 ≤ i) : ∃ cT : ℝ, ∀ (ν : ℕ) (o : ℂ_[p]) (ε : ℝ),
      (∀ σ : H, (∀ a j, ‖(s.actB σ a - a) j‖ ≤ (p : ℝ) ^ (-(ν : ℤ))) →
        ‖(s.S.chi σ : ℤ_[p]) - 1‖ ≤ (p : ℝ) ^ (-(ν : ℤ)) →
        ‖s.ck σ ^ i * (σ : s.Γ) • s.G.io o - s.G.io o‖ ≤ ε) →
      ‖o‖ ≤ (p : ℝ) ^ ((ν : ℝ) + cT) * ε := by
  have := s.S.G_compact
  set ρ : H →* (M.B ≃ₗ[ℤ_[p]] M.B) := s.actB.comp H.subtype with hρdef
  set q : H →* H.map s.O.res := s.O.res.subgroupMap H with hqdef
  have hq : Function.Surjective q := s.O.res.subgroupMap_surjective H
  have hker : q.ker ≤ ρ.ker := by
    intro σ hσ
    rw [MonoidHom.mem_ker] at hσ ⊢
    exact latticeAction_eq_one_of_res_eq_one_atEveryPrime s σ (congrArg Subtype.val hσ)
  set ρ' := q.liftOfRightInverse (Function.surjInv hq) (Function.rightInverse_surjInv hq)
    ⟨ρ, hker⟩ with hρ'def
  have hρq : ∀ σ : H, ρ' (q σ) = ρ σ := fun σ =>
    q.liftOfRightInverse_comp_apply _ _ ⟨ρ, hker⟩ σ
  have hqc : Continuous q :=
    (s.O.res_cont.comp continuous_subtype_val).subtype_mk _
  have : CompactSpace H :=
    isCompact_iff_compactSpace.mp (Subgroup.isClosed_of_isOpen H hH).isCompact
  have hQ : Topology.IsQuotientMap q := Topology.IsQuotientMap.of_surjective_continuous hq hqc
  have hρ' : ∀ v, Continuous fun σ' : H.map s.O.res => ρ' σ' v := by
    intro v
    refine hQ.continuous_iff.mpr ?_
    have : ((fun σ' : H.map s.O.res => ρ' σ' v) ∘ q) = fun σ : H => s.actB σ v := by
      funext σ
      simp only [Function.comp_apply, hρq, hρdef, MonoidHom.comp_apply, Subgroup.coe_subtype]
    rw [this]
    exact (continuous_latticeAction_apply_atEveryPrime s v).comp continuous_subtype_val
  obtain ⟨cT, hcT⟩ := AbsoluteGrothendieck.UniformSenBounds.Core.TwistedTateBound.tateBoundTwisted_holds_atEveryPrime hp3 hi (H.map s.O.res) (isOpen_map_res₂_atEveryPrime s H hH)
    M.h ρ' hρ'
  refine ⟨cT, fun ν o ε hε => hcT ν o ε fun σ' hv hχ => ?_⟩
  obtain ⟨σ, rfl⟩ := hq σ'
  rw [hρq] at hv
  have hχ' : ‖(s.S.chi σ : ℤ_[p]) - 1‖ ≤ (p : ℝ) ^ (-(ν : ℤ)) := by
    rw [s.O.chi_eq]; exact hχ
  have h := hε σ hv hχ'
  have hres : ((q σ : H.map s.O.res) : padicInertiaSubgroup p) = s.O.res σ := rfl
  unfold SrcAtEveryPrime.ck at h
  rw [← s.io_eq, s.O.io_equiv, s.O.chi_eq, ← map_pow, ← map_mul, ← map_sub, s.O.io_norm] at h
  rw [hres]
  unfold AbsoluteGrothendieck.UniformSenBounds.Core.TwistedTateBound.cyclotomicTwistAction
  exact h

end

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Up.ConstantClassPlane.Tf

end
