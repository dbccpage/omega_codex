import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.Extension.OnePlace
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.Extension.Hartogs
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.BerkovichPoints
noncomputable section
namespace ArtinSoluble.L.Multivectors
open Filter Topology Loc
variable {p : ℕ} [Fact p.Prime] {𝔈 : Curve p} {W : Basic} {R A : Type} (C : Type)
  [NontriviallyNormedField C] [NormedAlgebra (PadicAlgCl p) C] [NormedAlgebra ℂ_[p] C] [IsUltrametricDist C] [CompleteSpace C]
  [NormedCommRing A] [NormedAlgebra (PadicAlgCl p) A] [NormOneClass A] [IsUltrametricDist A] [CompleteSpace A] [NormedAlgebra C A]
  [IsAlgClosed C] [FiniteDimensional C A] [IsLocalRing A] [NormedAlgebra ℂ_[p] A] [IsScalarTower ℂ_[p] C A]
  [IsScalarTower (PadicAlgCl p) ℂ_[p] C] [IsScalarTower (PadicAlgCl p) C A]
  [NormedCommRing R] [NormedAlgebra (PadicAlgCl p) R] [NormedAlgebra ℂ_[p] R] [IsScalarTower (PadicAlgCl p) ℂ_[p] R]
  [NormOneClass R] [IsUltrametricDist R] [CompleteSpace R] [FiniteDimensional ℂ_[p] R] [IsLocalRing R] [Algebra R A] [IsScalarTower ℂ_[p] R A]
  {V : Type} [Fintype V] [DecidableEq V] {K : V → PField p} [∀ v, FiniteDimensional ℚ_[p] (K v)] [∀ v, HasQuad (K v)]
  {F : ∀ v, Model 𝔈 (K v)} {𝒱 : Weight W.N} {Fr : ∀ v, Blk.Frame (K v)} {Λ : ∀ v, Line (K v) W.N}
  {η : ∀ v, Fin W.N → (K v)ˣ →* Rˣ} {ω : ∀ v, GL (Fin W.N) (K v) → R}

set_option maxHeartbeats 800000 in
theorem exists_multi [Module.Free R A] (hp : p ≠ 2) (h𝒱 : 𝒱.IsBasic W) (vec : ∀ v, Vec.Vectors (F v) 𝒱) (hl : ∀ v, Lands (F v) 𝒱 (Fr v))
    (sph : ∀ v, (Λ v).IsSph (η v) (ω v)) (gen : ∀ v, Generic (η v)) (ν : ∀ v, (K v)ˣ →ₜ* ℂ_[p]ˣ) (hν : ∀ v, IsOfFinOrder (ν v))
    (pro : ∀ v (u : (K v)ˣ), ‖(u : K v)‖ = 1 → ‖(ν v u : ℂ_[p]) - 1‖ < 1)
    (β : Blocks W.N A K) (hβ : ∀ v i u, (β v i u : A) =
      algebraMap R A (η v i u) * Blk.cp p A (ν v u) * ((∏ σ : Emb p (K v), Blk.emb A σ) ^ W.top) u) :
    ∃ lam : Bool → Aˣ, ∀ (G : Type) [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] (loc : ∀ v, (K v)ˣ →ₜ* G), Blk.Full loc →
      ∀ σ : Scalar F 𝒱 G A, Equivariant Λ ω ν loc σ → ∃ z : Chars G C → ∀ δ : Blocks W.N A K, Multi δ,
        IsAnalytic β loc z ∧ HasFar β loc z Fr W.top ∧ ∀ E : Edge p G, (∀ v, Blk.IsLocal E (loc v)) → ∀ᶠ χ in E.near ℂ_[p],
          (∀ v, High W.top (χ.comp (loc v))) → ∀ t, σ (fun v => (Λ v).t (F v) 𝒱 t (ν v * χ.comp (loc v))) (fn χ) =
            lam t * (∏ v, weightFactorial₂ W t (ν v * χ.comp (loc v))) • z (up C χ) _ (ePos Fr t (blk β loc (up C χ))) := by
  have : (MultivectorExtension.retr ℂ_[p] C).NeBot := BerkovichSpaces.Pt.near_neBot (.of (.id ℂ_[p] C))
  choose P m lam h using fun v => MultivectorExtension.exists_spot h𝒱 (hl v) (sph v) (gen v)
  refine ⟨fun t => (∏ v, lam v t).map (algebraMap R A : R →* A), fun G _ _ _ loc full σ equi => ?_⟩
  have alg (a : PadicAlgCl p) : algebraMap _ A a = algebraMap ℂ_[p] A (algebraMap _ _ a) := by
    rw [IsScalarTower.algebraMap_apply _ C A, IsScalarTower.algebraMap_apply _ ℂ_[p] C, ← IsScalarTower.algebraMap_apply ℂ_[p] C A]
  have cp (x) : Blk.cp p A x = algebraMap ℂ_[p] A x :=
    UniformSpace.Completion.ext' (Blk.isHom_scalarMap p A).cont (continuous_algebraMap ℂ_[p] A) (fun a => (Blk.cp_coe_eq_algebraMap a).trans (alg a)) x
  have tw (v i ψ) : MultivectorExtension.IsTw (up C (ν v) * ψ) ((P v).β i) (Blk.twist (β v i) (.id _) ψ) := fun u => by
    show (β v i u : A) * algebraMap C A (ψ u) = _ * algebraMap C A (algebraMap ℂ_[p] C (ν v u) * ψ u)
    rw [hβ, (h v).β, MultivectorExtension.coe_norm_pow, cp, alg, map_mul, map_mul, IsScalarTower.algebraMap_apply (PadicAlgCl p) ℂ_[p] R,
      ← IsScalarTower.algebraMap_apply ℂ_[p] R A, ← IsScalarTower.algebraMap_apply ℂ_[p] C A]
    ring
  have eq (χ : Chars G ℂ_[p]) : MultivectorExtension.IsEquivariantAtAllPlaces P (fun v => ν v * χ.comp (loc v)) (MultivectorExtension.atChar σ χ) := fun t m v l => (h v).forms.2 fun c α lev s x rel => by
    have := congrArg l (equi χ t (fun v => (h v).T.1 (m v)) v c α lev s x rel)
    simp only [comb, map_finsuppSum, l.map_smul, l.map_zero] at this
    exact this
  let D : MultivectorExtension.Data W.N C A R G K fun v => EndValuedBanachSpace (F v) 𝒱 := ⟨P, ν, β, loc, σ, hp, fun v => (h v).ok, tw, eq⟩
  obtain ⟨z₀, alt, h₀⟩ := D.exists_z
  obtain ⟨z, an, e⟩ := MultivectorExtension.exists_analytic (β := D.β) (loc := D.loc) hp full alt fun r r1 χ m g => h₀.hasChart r1 m g
  have hz : D.IsMultivectorAtGoodTwists z := fun χ g => e χ g ▸ h₀ χ g
  have hw (v) := (h v).wt _ (hν v)
  refine ⟨z, an, hz.hasFar hw fun v => (h v).hasVec h𝒱 (vec v) (sph v) (hν v) (pro v) _, fun E hE => ?_⟩
  filter_upwards [eventually_all.2 fun v => eventually_wild (hE v) (ν v) (h v).pos,
    (E.tendsto_map (algebraMap ℂ_[p] C) (norm_algebraMap' C)).eventually (eventually_all.2 fun v => eventually_good C β (hE v))] with χ wild gd high t
  refine (hz.value (Fr := Fr) hw high gd _ _ fun v => (h v).crit t (MultivectorExtension.high_mul (hν v) (high v)) (wild v)).trans ?_
  rw [Finset.prod_mul_distrib, map_mul, ← Nat.cast_prod, map_natCast, nsmul_eq_mul, mul_assoc, Units.coe_map, Units.coe_prod]; rfl

end ArtinSoluble.L.Multivectors
