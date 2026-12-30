import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.KummerCocycle.UniformiserRoots.Part02

namespace AbsoluteGrothendieck.MarkedGraphOfGroups
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch AbsoluteGrothendieck.SecondMomentDistributions
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.ClassGroupPTorsion (GaM)
noncomputable section
variable {p : ℕ} [Fact p.Prime] {M : Type} [Field M] [Algebra (RatFunc (Qb p)) M]
  [FiniteDimensional (RatFunc (Qb p)) M] [Algebra (Qb p) M] [IsScalarTower (Qb p) (RatFunc (Qb p)) M]
  {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
  [TotallyDisconnectedSpace F]

theorem exists_compatible_uniformiser_roots (hP : ProP p F) (π : GaM M →* F) (hc : Continuous π) (hs : Function.Surjective π)
    (V : Place (Qb p) M) {O : ValuationSubring (AlgebraicClosure M)}
    (hO : O.comap (algebraMap M (AlgebraicClosure M)) = V.1) {t : M} (ht : IsUnif V t) {γ : GaM M}
    (hγ : stabilisesValuationRing O γ) (hnt : ∀ m : ℕ, π γ ^ (p ^ m) ≠ 1) :
    ∃ r : ℕ → AlgebraicClosure M, ∀ m : ℕ, isUniformiserRootUpToUnit (p := p) π O t m (r m) ∧
      congruentToConstant O (r (m + 1) ^ p / r m) (1 : Qb p) := by
  obtain ⟨N, hNo, hNn, hγN⟩ := exists_open_normal_not_mem (hnt 0)
  obtain ⟨r0, h0⟩ := exists_normalised_uniformiser_root hP π hc hs V hO ht hγ 0 hNo hNn hγN
  choose! g hg using uniformiserRoot_succ_step hP π hc hs V hO ht hγ hnt
  let r : ℕ → AlgebraicClosure M := fun m => Nat.rec r0 (fun k x => g k x) m
  have hr : ∀ m, isUniformiserRootUpToUnit (p := p) π O t m (r m) := by
    intro m
    induction m with
    | zero => exact h0
    | succ k ih => exact (hg k (r k) ih).1
  exact ⟨r, fun m => ⟨hr m, (hg m (r m) (hr m)).2⟩⟩

end
end AbsoluteGrothendieck.MarkedGraphOfGroups
