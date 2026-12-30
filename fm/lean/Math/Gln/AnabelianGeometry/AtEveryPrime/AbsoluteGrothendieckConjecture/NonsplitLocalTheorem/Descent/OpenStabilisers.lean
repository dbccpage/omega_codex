import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.Descent.OpenStabilisers
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ProPIsomorphisms.FieldIsomorphisms.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ProPIsomorphisms.Main

namespace AbsoluteGrothendieck.CrossedProductExtension.KernelDescent₂
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ProPCurveIsomorphisms
open AbsoluteGrothendieck.ClassGroupPTorsion (GaM)
open AbsoluteGrothendieck.L0 (Qb)

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem mem_cusp_place_iff_map_mem_atEveryPrime (hp : 2 ≤ p) {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
    [T2Space F] [TotallyDisconnectedSpace F] {g n : ℕ} {α β : Fin g → F} {x : Fin n → F} (hP : ProP p F)
    (hMS : MarkSys p α β x) {M : Type} [Field M] [Algebra (RatFunc (Qb p)) M] [FiniteDimensional (RatFunc (Qb p)) M]
    [Algebra (Qb p) M] [IsScalarTower (Qb p) (RatFunc (Qb p)) M] {b : Fin n → AbsoluteGrothendieck.ResiduesAndForms.C.Res.Place (Qb p) M}
    {S : Finset (AbsoluteGrothendieck.ResiduesAndForms.C.Res.Place (Qb p) M)} {π0 : GaM M →* F} {ε : ℕ → Qb p} (hGr : CurveSurfaceGroup.Grp p S π0)
    (hEp : CurveSurfaceGroup.Eps p ε) (hCu : CurveSurfaceGroup.IsCuspGeneratorFamily p ε S π0 b x) (hx : ∀ c, x c ≠ 1) {σ : padicAbsGaloisGroup p} {ψ : M ≃+* M}
    {Ψ : AlgebraicClosure M ≃+* AlgebraicClosure M} {φ : F ≃* F} (hs : Semi p σ ψ) (hI : Ind π0 π0 ψ Ψ φ)
    (hK : ∀ c, ∃ t : F, ∀ y : F, y ∈ Cyc (x c) ↔ φ y ∈ Cyc (t * x c * t⁻¹)) (c : Fin n) (z : M) :
    z ∈ (b c).1 ↔ ψ z ∈ (b c).1 := by
  obtain ⟨c', hc'⟩ := (((field_isomorphisms_holds p) M F n x b S π0 ε M F n x b S π0 ε σ ψ hGr hEp hCu hGr hEp hCu hs).2
    Ψ φ hI hx hx).1 c
  obtain ⟨t', ht'⟩ := Fn.exists_mem_cyc_iff_map_mem_cyc_conj_atEveryPrime (isomorphism_hypotheses_hold_atEveryPrime p) hGr hEp hCu hGr hEp hCu hI hc'
  obtain ⟨t, ht⟩ := hK c
  have hxc : x c ∈ Cyc (x c) := Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers _)
  have h1 := (ht _).1 hxc
  have h2 := (ht' _).1 hxc
  rw [PlaceStabilisers.mem_cyc_conj_iff₄] at h1 h2
  have hne : t⁻¹ * φ (x c) * t ≠ 1 := by
    intro h
    apply hx c
    apply φ.injective
    rw [map_one]
    calc φ (x c) = t * (t⁻¹ * φ (x c) * t) * t⁻¹ := by group
      _ = 1 := by rw [h]; group
  have h3 : (t'⁻¹ * t) * (t⁻¹ * φ (x c) * t) * (t'⁻¹ * t)⁻¹ ∈ Cyc (x c') := by
    have : (t'⁻¹ * t) * (t⁻¹ * φ (x c) * t) * (t'⁻¹ * t)⁻¹ = t'⁻¹ * φ (x c) * t' := by group
    rw [this]
    exact h2
  have := ((cuspDifferenceLowersWeight_holds₂_atEveryPrime p hp F g n α β x hP hMS).2.2 c c' (t'⁻¹ * t) _ hne h1 h3).1
  subst this
  exact hc' z

end

end AbsoluteGrothendieck.CrossedProductExtension.KernelDescent₂
