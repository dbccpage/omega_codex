import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part06.Part10

noncomputable section
namespace ProPGrothendieck.ProPGrothendieckLemmas.L
open Module Function PadicSections.B PadicSections.G.SectionDatumSenTheory PadicSections.G.LocalCurveModels IntermediateField AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal ProPGrothendieck.AbsoluteGenusZero.N
open PadicSections.G.ArtinSchreierPicard (Ac OnK PicardTorsionBasis Cor)
open AbsoluteGrothendieck.L0 (Qb)
variable {p : ℕ} [Fact p.Prime] {F κ : Type} [Field F] [Algebra (Qb p) F] [IsAlgClosed F] [Field κ] {b : ConstantFieldWithResidueMap p (Qb p) κ} {i : padicAbsGaloisGroup p →* Au p} (bj : b.j = algebraMap _ _) (i1 : ∀ σ c, i σ c = σ • c) {C : IntermediateField (Qb p) F}
include bj i1
theorem eventually_exists_lift_action (hC : Cv C ∅) {k τ} (ac : Ac b.j k τ) (J : Finset F) : HoldsOnOpenSubgroup₂ fun σ => ∀ σ', i σ' = σ → ∃ γ : AbsoluteGenusZero.N.ConstantPreservingAutomorphisms (Qb p) F, γ.1.2 = σ'.toRingEquiv ∧ (∀ z ∈ J, γ.1.1 z = z) ∧ ∀ z : C, γ.1.1 z = (τ σ).σ z := by
  obtain ⟨J', h⟩ := (liftingStatement_holds p F C hC).1 J
  refine (ev_and ⟨k, fun _ o => o⟩ (ev_all J' ac.smooth₅)).imp ?_
  rintro _ o _ q σ rfl
  obtain ⟨a, e4, e5⟩ := exists_extend_aut_of_onConstants hC (τ (i σ)) (g := σ.toRingEquiv) fun c => let ⟨c', z, z'⟩ := ac.cst _ (o _ q).1 c; z.trans (congrArg _ (b.j.injective (z'.trans (bj ▸ galois_apply_algebraMap_const i1 _ c))))
  obtain ⟨z, e6⟩ := h a.1.1 fun z n => (e5 z).trans (congrArg _ ((o _ q).2 z n))
  let a' : AbsoluteGenusZero.N.ConstantPreservingAutomorphisms (Qb p) F := ⟨(z.1.toRingEquiv, 1), fun c => z.1.commutes (algebraMap _ C c)⟩
  exact ⟨a' * a, (one_mul _).trans e4, e6, fun y => (congrArg z.1 (e5 y)).trans (z.1.commutes _)⟩
end ProPGrothendieck.ProPGrothendieckLemmas.L
