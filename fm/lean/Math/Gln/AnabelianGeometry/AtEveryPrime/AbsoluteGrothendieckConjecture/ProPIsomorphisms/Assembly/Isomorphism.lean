import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPIsomorphisms.Assembly.Isomorphism
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ProPIsomorphisms.Assembly.GeometricIsomorphism


namespace AbsoluteGrothendieck.ProPCurveIsomorphisms.ProPIsomorphismAssembly
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 AbsoluteGrothendieck.L1 AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.ClassGroupPTorsion

noncomputable section
variable {p : ℕ} [Fact p.Prime]

section
variable {G1 : Subgroup (padicAbsGaloisGroup p)} {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
  [T2Space F] [TotallyDisconnectedSpace F] {ρ1 : G1 →* MulAut F} {g n : ℕ} {x : Fin n → F} {M : Type} [Field M]
  [Algebra (RatFunc (Qb p)) M] [FiniteDimensional (RatFunc (Qb p)) M] [Algebra (Qb p) M]
  [IsScalarTower (Qb p) (RatFunc (Qb p)) M] {b : Fin n → Place (Qb p) M} {S : Finset (Place (Qb p) M)}
  {π : GaM M →* F} {a : G1 →* RingAut M} {ε : ℕ → Qb p}

theorem cusp_generator_ne_one_atEveryPrime (h : InAtEveryPrime p) (hZ : Zen_Cut_atEveryPrime p) (hQ : CuspSectionOpenSubgroupAtEveryPrime p) (hp : 2 ≤ p) (hX : IsCurveW p ρ1 x g M b S π a ε)
    (ho : IsOpen (G1 : Set (padicAbsGaloisGroup p))) (h3 : 3 ≤ 2 * g + n) (c : Fin n) : x c ≠ 1 := by
  obtain ⟨G3, H0, ρ3, ρ, α, β, y, s, -, a2, a3, a4, -, -, a7, -⟩ := hQ hp G1 F ρ1 g n x M b S π a ε c hX ho h3
  intro e
  exact (hZ (cuspSectionMarkedGroupAtEveryPrime h.w.w.ex a3 a4 a7)).1 c (isConj_one_right.1 (e ▸ a2 c))

end

end

end AbsoluteGrothendieck.ProPCurveIsomorphisms.ProPIsomorphismAssembly
