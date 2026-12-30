import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CurveGroupIsomorphisms.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPCurveGroup.LocalEquivalence
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.CuspGroups.Malnormality

namespace AbsoluteGrothendieck.CurveGroupIsomorphisms.FieldIsomorphism
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.CurveSurfaceGroup
open AbsoluteGrothendieck.L0 (Qb)
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem gl_ker {M : Type} [Field M] [Algebra (Qb p) M] {F : Type} [Group F] {S : Finset (Place (Qb p) M)}
    {π : GaM M →* F} (h : KernelHasNoUnramifiedPQuotient p S π) {γ : GaM M} (hγ : π γ = 1) : FixesMaxProPUnramifiedExtension p S γ := by
  intro N hN hNo ⟨e, he⟩ hU
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have : N.FiniteIndex := ⟨by rw [he]; exact pow_ne_zero _ hp⟩
  have h1 := h (GaM M ⧸ N) ((QuotientGroup.mk' N).comp π.ker.subtype) (IsPGroup.of_card he) ?_ ?_ ⟨γ, hγ⟩
  · exact (QuotientGroup.eq_one_iff γ).1 h1
  · have : DiscreteTopology (GaM M ⧸ N) := QuotientGroup.discreteTopology hNo
    exact (IsLocallyConstant.iff_continuous _).2 (QuotientGroup.continuous_mk.comp continuous_subtype_val)
  · intro δ hδ
    exact (QuotientGroup.eq_one_iff _).2 (hδ N hN hNo hU)

theorem gl_ram : Ram_Cut p := by
  classical
  intro hp M _ _ _ _ _ F _ _ _ _ _ _ S π hC h3 V hV O hO
  obtain ⟨⟨ε, hε⟩, ⟨E, _, _, _, _, _, _, π0, hπ⟩, hν⟩ := curveGroupExists_holds p (Qb p) M (AlgebraicClosure M) S
  obtain ⟨hP, hν⟩ := hν E π0 hπ
  obtain ⟨γ, hγ⟩ := hν ε hε V O hO
  refine ⟨γ, hγ.1, fun h1 => ?_⟩
  have h2 : π0 γ = 1 := (hπ.2.2 γ).2 (gl_ker p hC h1)
  let b : Fin S.card → Place (Qb p) M := fun j => (S.equivFin.symm j : Place (Qb p) M)
  have h0 : ∀ W : Place (Qb p) M, ∃ δ : GaM M, IsCanonicalGeneratorAt₂ p ε W δ ∧ (W = V → δ = γ) := fun W => by
    by_cases hW : W = V
    · exact ⟨γ, ⟨O, hW ▸ hγ⟩, fun _ => rfl⟩
    · obtain ⟨δ, hδ⟩ := as_nu (Ω := AlgebraicClosure M) (curveGroupExists_holds p) (inertia_image_finite_pGroup_holds p) hε W
      exact ⟨δ, hδ, fun h => (hW h).elim⟩
  choose γ0 hγ0 hγ1 using h0
  have hcu : IsCuspGeneratorFamily p ε S π0 b (fun c => π0 (γ0 (b c))) := by
    refine ⟨fun c c' h => S.equivFin.symm.injective (Subtype.ext h), fun V => ⟨fun hV => ?_, ?_⟩,
      fun c => ⟨γ0 (b c), hγ0 _, IsConj.refl _⟩⟩
    · exact ⟨S.equivFin ⟨V, hV⟩, by simp [b]⟩
    · rintro ⟨c, rfl⟩
      exact (S.equivFin.symm c).2
  obtain ⟨c0, hc0⟩ := (hcu.2.1 V).1 hV
  obtain ⟨-, α, β, x, hx, -, hM⟩ := curveGroupMarkedType_holds p hp M (AlgebraicClosure M) E π0 S ε _ b _ hπ hε hcu
  have h4 := (CuspGroups₂.grp_cusp_max p hp hP (hM (Finset.card_pos.2 ⟨V, hV⟩) h3) c0).1
  have h5 := hx c0
  rw [hγ1 _ hc0, h2, isConj_one_right] at h5
  exact h4 h5

end
end AbsoluteGrothendieck.CurveGroupIsomorphisms.FieldIsomorphism
