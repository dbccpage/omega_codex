import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.TowerIsomorphisms.AlgebraicClosureIsomorphisms
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.VertexCurves.CanonicalGeneratorChange
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.InducedIsomorphisms.KummerTransport

namespace AbsoluteGrothendieck.MarkedGraphOfGroups
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch AbsoluteGrothendieck.CurveSurfaceGroup AbsoluteGrothendieck.ProPCurveIsomorphisms.ProPIsomorphismAssembly AbsoluteGrothendieck.ProPCurveIsomorphisms.PlaceStabilisers AbsoluteGrothendieck.ProPCurveIsomorphisms.Fn
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.ClassGroupPTorsion (GaM)
noncomputable section
variable {p : ℕ} [Fact p.Prime] {M : Type} [Field M] [Algebra (Qb p) M] {F : Type} [Group F]
  {M' : Type} [Field M'] [Algebra (RatFunc (Qb p)) M'] [FiniteDimensional (RatFunc (Qb p)) M']
  [Algebra (Qb p) M'] [IsScalarTower (Qb p) (RatFunc (Qb p)) M'] {F' : Type} [Group F'] [TopologicalSpace F']
  [IsTopologicalGroup F'] [CompactSpace F'] [T2Space F'] [TotallyDisconnectedSpace F']
  {π : GaM M →* F} {π' : GaM M' →* F'} {ε : ℕ → Qb p} {σ : padicAbsGaloisGroup p} {ψ : M ≃+* M'}
  {Ψ : AlgebraicClosure M ≃+* AlgebraicClosure M'} {φ : F ≃* F'}

theorem is_nu (hPow : Pow_Cut p) (hc : Continuous π') (hF : ProP p F') (hε : Eps p ε) (hs : ProPCurveIsomorphisms.Semi p σ ψ)
    (hI : ProPCurveIsomorphisms.Ind π π' ψ Ψ φ) {V : Place (Qb p) M} {V' : Place (Qb p) M'} (hV : ∀ z : M, z ∈ V.1 ↔ ψ z ∈ V'.1)
    {γ : GaM M} {γ' : GaM M'} (h : IsCanonicalGeneratorAt₂ p ε V γ) (h' : IsCanonicalGeneratorAt₂ p ε V' γ') :
    ∃ g : F', IsPadicPower₄ p (g * π' γ' * g⁻¹) (chG p σ) (φ (π γ)) := by
  obtain ⟨O, hO⟩ := h
  obtain ⟨O', hO'⟩ := h'
  obtain ⟨δ, hδ⟩ := exists_galois_conj_closureEquiv ψ Ψ hI.1 γ
  have h1 := comap_comap_symm_eq_place hI.1 hV hO.1.1
  obtain ⟨g, hg⟩ := (hPow (Qb p) M' (AlgebraicClosure M') ε V' hε).2.1 O' _ hO'.1.1 h1
  have h2 : NuO p (fun k : ℕ => σ (ε k)) V' (O.comap Ψ.symm.toRingHom) δ := by
    refine ⟨⟨h1, (stabilises_iff_stabilises_comap_symm O hδ).1 hO.1.2⟩, fun t k r ht hr => ?_⟩
    obtain ⟨r, rfl⟩ := Ψ.surjective r
    have hu : IsUnif V (ψ.symm t) := as_unif ψ.symm (fun z => by rw [hV, ψ.apply_symm_apply]) ht
    have h3 : r ^ p ^ k = algebraMap M (AlgebraicClosure M) (ψ.symm t) :=
      Ψ.injective (by rw [map_pow, hr, hI.1, ψ.apply_symm_apply])
    rw [hδ, hO.2 _ k r hu h3, map_mul, hI.1, hs]
  have h4 := nu_change hPow hc hF hε (b := chG p σ)
    (fun k => padicCyclotomicChar_bar k (ε k) (hε k).1.pow_eq_one σ) (canonicalGenerator_conj_of_mem_iff hO' hg) h2
  rw [map_mul, map_mul, map_inv, hI.2 γ δ hδ] at h4
  exact ⟨_, h4⟩

end
end AbsoluteGrothendieck.MarkedGraphOfGroups
