import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UnramifiedTowers.OpenCurveQuotient.PuncturedCurveMarkedGroup
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ProPIsomorphisms.Main

namespace AbsoluteGrothendieck.UnramifiedTowerOpen.OpenCurveQuotient
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 AbsoluteGrothendieck.CurveSurfaceGroup

noncomputable section
variable {p : ℕ} [Fact p.Prime] {M : Type} [Field M] [Algebra (RatFunc (Qb p)) M]
  [FiniteDimensional (RatFunc (Qb p)) M] [Algebra (Qb p) M] [IsScalarTower (Qb p) (RatFunc (Qb p)) M]

theorem exists_marked_group_of_three_le_card_atEveryPrime (hp : 2 ≤ p) (S : Finset (Place (Qb p) M)) (h3 : 3 ≤ S.card) :
    ∃ (X : CtxAtEveryPrime p) (A : ArithAtEveryPrime X) (b : Fin X.n → Place (Qb p) M) (π : ClassGroupPTorsion.GaM M →* X.F) (ε : ℕ → Qb p)
      (s : A.G1 →* RingAut (AlgebraicClosure M)), X.g = FunctionFieldAdelesRiemannRoch.gen (Qb p) M ∧ Grp p S π ∧ Eps p ε ∧
      IsCuspGeneratorFamily p ε S π b X.x ∧ Sec p M s ∧ IsConjugationAction₂ p s π A.ρ1 := by
  let b : Fin S.card → Place (Qb p) M := fun c => S.equivFin.symm c
  have hb : Function.Injective b := Subtype.val_injective.comp S.equivFin.symm.injective
  have hS : ∀ V : Place (Qb p) M, V ∈ S ↔ ∃ c : Fin S.card, b c = V := fun V =>
    ⟨fun h => ⟨S.equivFin ⟨V, h⟩, by simp [b]⟩, fun ⟨c, h⟩ => h ▸ (S.equivFin.symm c).2⟩
  let c0 : Fin S.card := ⟨0, by omega⟩
  obtain ⟨⟨ε, hε⟩, ⟨F, _, _, _, _, _, _, π, hπ⟩, h5⟩ := curveGroupExists_holds p (Qb p) M (AlgebraicClosure M) S
  obtain ⟨-, h4⟩ := h5 F π hπ
  choose O hO using fun c : Fin S.card => (inertia_image_finite_pGroup_holds p (Qb p) M (AlgebraicClosure M) ε (b c) hε).1
  choose γ hγ using fun c : Fin S.card => h4 ε hε (b c) (O c) (hO c)
  obtain ⟨G1, s, hG1, -, hs, hf, -, -⟩ := w86_Sec p M (AlgebraicClosure M) S ∅ (b c0) (O c0) ⊤ (hO c0) isOpen_univ
  obtain ⟨H0, ρ1, ρ, -, hj⟩ := w86_Rho p M (AlgebraicClosure M) F π S G1 s hG1 hπ hs hf
  obtain ⟨a, hsa⟩ := as_restr s hs.2.1
  have hi := (algebraMap M (AlgebraicClosure M)).injective
  have hX : ProPCurveIsomorphisms.IsCurveW p ρ1 (fun c => π (γ c)) (FunctionFieldAdelesRiemannRoch.gen (Qb p) M) M b S π a ε := by
    refine ⟨rfl, hb, hS, hπ.1, hπ.2.1, fun δ => (hπ.2.2 δ).trans (fixesMaxProPUnramifiedOutside_iff₂ S δ).symm, fun z => ?_,
      fun σ => ⟨fun c => hi (by rw [← hsa, hs.1]), fun c z => hf (b c) ((hS _).2 ⟨c, rfl⟩) σ z _ (hsa σ z), s σ,
        hsa σ, hj σ⟩, hε, fun c => ⟨O c, γ c, (hγ c).1.1, (hγ c).1.2, IsConj.refl _, (hγ c).2⟩⟩
    obtain ⟨U, hU, h⟩ := hs.2.2 (algebraMap M (AlgebraicClosure M) z)
    exact ⟨U, hU, fun σ hσ => hi (by rw [← hsa, h σ hσ])⟩
  obtain ⟨G3, H3, ρ3, ρ', α, β, y, s', -, -, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, -⟩ :=
    ProPCurveIsomorphisms.cuspSectionOpenSubgroup_holds_atEveryPrime p hp G1 F ρ1 _ _ _ M b S π a ε c0 hX hG1 (by omega)
  exact ⟨_, ProPCurveIsomorphisms.ProPIsomorphismAssembly.cuspSectionArithActionAtEveryPrime (ProPCurveIsomorphisms.isomorphism_hypotheses_hold_atEveryPrime p).w.w.ex a3 a4 a7 a5 a6, b, π, ε, s', rfl, a8, a9, a10, a11, a12⟩

end

end AbsoluteGrothendieck.UnramifiedTowerOpen.OpenCurveQuotient
