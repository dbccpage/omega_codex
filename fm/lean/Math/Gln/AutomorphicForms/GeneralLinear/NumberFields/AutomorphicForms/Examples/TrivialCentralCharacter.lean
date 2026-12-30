import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.Examples.ModularitySteps
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.Examples.RankTwoLemmas

open NumberField Filter RamanujanSelberg
open GaussianFoundations LanglandsGroupTheory
open ModelCorollaries.Statement (Corresponds)

noncomputable section
namespace GeneralLinearForms.Examples₂
open GeneralLinearForms.ClassicalNewforms GeneralLinearForms.Link GeneralLinearForms.Link.ST

namespace Onto
variable {L : Lin} [World L] [Integers.Large L] {Θ : Integers.Theta L} {Z : Flow} {N : Integers.Cover Θ Z} (Λ : Labels N ℚ)

theorem form {φ b} (h : Trivial φ b) : ∃ f : FormsOfAllRanks.Statement.Eigenform 2 ℚ,
    ∀ᶠ v in cofinite, (⟨2, two_pos, f⟩ : ModelCorollaries.Statement.CuspFormAnyRank ℚ).params v = sys (fun p => two (b p) 1) v := by
  obtain ⟨E, e⟩ := (LanglandsGroupStatements.s_eig ℚ).1 ⟨2, two_pos, φ, h.1⟩ (Set.Finite.toFinset h.2) (fun v => two (b (nm v)) 1) fun v hv =>
    not_not.1 (mt (Set.Finite.mem_toFinset h.2).2 hv)
  exact ⟨toReleaseK E, (Finset.eventually_cofinite_notMem _).mono e⟩

include Λ in
theorem rep (hE : Equipped L) (a : IsAbsolute N) (R : MainTheorems₃.Result) (φ b) (h : Trivial φ b) : ∃ ρ : ClassicalNewforms.Rep Z 2, (∀ t, ρ (Z.real t) = 1) ∧
    (ModelCorollaries.Statement.IsIrreducible fun z => (ρ z).1) ∧ ∀ᶠ p : Nat.Primes in cofinite, (ρ (frob N p)).1.charpoly.roots = two (b p) 1 := by
  obtain ⟨⟨-, -, -, _, _, P⟩, -⟩ := R
  have F : ModelCorollaries.Statement.Forward ℚ := (P.covers ℚ).1
  obtain ⟨f, e⟩ := form h
  let π : ModelCorollaries.Statement.CuspFormAnyRank ℚ := ⟨2, two_pos, f⟩
  obtain ⟨ρ, cor, irr⟩ : ∃ ρ : ModelCorollaries.Statement.Rep Λ.group 2, Corresponds Λ ρ π.params ∧ Irr ρ := F.exists_rep Λ hE a π
  obtain ⟨t, σ, still, cs, -, z⟩ := st_norm Λ 2 ρ _ irr cor
  have z := z ⟨1, one_pos, e.mono fun v e => by rw [e, pow_one]; exact prod_two _ _⟩
  rw [z, show tw π.params 0 = π.params from funext fun v => by simp [tw]] at cs
  have i := (Corresponds.card_eq_one (ρ := σ) (l := {π}) F hE a (by simp only [Multiset.singleton_bind]; exact cs)).1 (Multiset.card_singleton _)
  refine ⟨σ.comp (RationalAutomorphy.into Λ), fun t => still _ t rfl, ⟨i.1, fun V s => i.2 V fun u => s u⟩, ?_⟩
  exact (RationalAutomorphy.corr Λ (σ.comp (RationalAutomorphy.into Λ)) fun p => two (b p) 1).1 ((cs.and e).mono fun v k => ⟨k.1.1, fun u f => (k.1.2 u f).trans k.2⟩)
end Onto

theorem s_onto : St_onto := fun R => by
  obtain ⟨L₀, _, _, ⟨Θ⟩, hE⟩ := LanglandsGroupTheory.Main.equipped_exists
  obtain ⟨Z, N, hA⟩ := (LanglandsGroupTheory.Main.theorem4 L₀ Θ).2
  obtain ⟨L, _, _, _, S, hE, -, nm⟩ := FiniteCoverTheory.Join.exists_stage hE hA
  have := S.ground.large
  obtain ⟨ι, j, κ, Sp, m, cq, e, je⟩ := EpsilonFactors₂.one L Z S hE
  have := NumberField.of_ringEquiv _ _ (IntermediateField.botEquiv ℚ GaussianFoundations.Motives.Qbar).symm.toRingEquiv
  obtain ⟨Λ, -⟩ := nm ℚ ⊥ (IntermediateField.botEquiv ℚ _).toRingEquiv
  refine ⟨⟨Z, _, ι, j, ⟨κ, Sp, m⟩, cq, S.T.galois, S.T.toFrobenius.5, fun p => (e p).toRatAlgHom,
    fun p g => AlgEquiv.ext fun a => (e p).injective ((je p g a).trans (QuaternionForms.Weil.Numbers.res_apply (e p).toRatAlgHom g.1 a).symm),
    RationalAutomorphy.form Λ hE S.absolute, fun E _ _ => ?_, fun E _ _ H => ?_, RationalAutomorphy.aut Λ hE S.absolute⟩, Onto.rep Λ hE S.absolute R⟩
  · obtain ⟨Λ, h⟩ := nm E E (.refl _)
    exact RationalAutomorphy.zeta _ E Λ h.1
  · have := NumberField.of_ringEquiv _ _ (IntermediateField.liftAlgEquiv (IntermediateField.fixedField H)).toRingEquiv
    obtain ⟨Λ, h⟩ := nm _ (IntermediateField.lift (IntermediateField.fixedField H)) (.refl _)
    exact RationalAutomorphy.exists_functionalEquation_induced_character _ E hE S.T.toFrobenius.5 H Λ fun z => (h.1 z).trans (RationalAutomorphy.mem_iff E H _)

end GeneralLinearForms.Examples₂
