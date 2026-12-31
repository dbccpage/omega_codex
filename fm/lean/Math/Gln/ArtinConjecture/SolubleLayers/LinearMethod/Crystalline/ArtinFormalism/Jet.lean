import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.Construction.Swap
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.ArtinFormalism.PlacesOfLimitFields
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.Germ.Defs
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRing.Maps
namespace ArtinSoluble.L.Crys.ArtinFormalism₂
open Multivectors
open Filter Topology
open Fam hiding Generic decompositionEmbedding₂ twist
open Blk (H twist Off Conj ofChar Weil gal weil recip)
variable {p : ℕ} [Fact p.Prime] {B : Base p} {W : Basic} {L L₁ : LimitField p} [B.Over L.toSubgroup] [B.Over L₁.toSubgroup] {V : Values B W}
  {S S₁ T T₁ : Set (Place p)} [Fact (IsLevel L.toSubgroup S)] [Fact (IsLevel L₁.toSubgroup S₁)] {Λ Λ₁ C A I : Type} [Fintype I] {a : 𝔾 p}
  [CommRing Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] [PComplete p Λ] [IsAdicComplete (IsLocalRing.maximalIdeal Λ) Λ]
  [CommRing Λ₁] [IsLocalRing Λ₁] [IsNoetherianRing Λ₁] [PComplete p Λ₁] [IsAdicComplete (IsLocalRing.maximalIdeal Λ₁) Λ₁]
  [NontriviallyNormedField C] [NormedAlgebra (PadicAlgCl p) C] [NormedAlgebra ℂ_[p] C] [IsUltrametricDist C] [CompleteSpace C]
  [NormedCommRing A] [NormedAlgebra (PadicAlgCl p) A] [NormOneClass A] [IsUltrametricDist A] [CompleteSpace A] [NormedAlgebra C A]
  [IsAlgClosed C] [FiniteDimensional C A] [IsLocalRing A] [NormedAlgebra ℂ_[p] A] [IsScalarTower ℂ_[p] C A]
  [IsScalarTower (PadicAlgCl p) ℂ_[p] C] [IsScalarTower (PadicAlgCl p) C A]
  {X : Forms B W L Λ} {X₁ : Forms B W L₁ Λ₁} {𝔏 𝔏₁ : Locals p} {ι : Λ →+* A} {ι₁ : Λ₁ →+* A} {ν₁ : Ch L₁}
  {η : Blocks W.N A fun v : B.PrimesAboveP L => v.K} {η₁ : Blocks W.N A fun w : B.PrimesAboveP L₁ => w.K}

theorem base_one (v i x) : (Multivectors.base W (1 : Ch L) η v i x : A) = η v i x * algebraMap (PadicAlgCl p) A (∏ σ : Emb p v.K, σ x) ^ W.top := by
  let e : (v.Kˣ →ₜ* Aˣ) →* A := ⟨⟨(· x), rfl⟩, fun _ _ => rfl⟩
  show e (_ * _ * _) = _
  rw [map_mul, map_mul, map_pow, map_prod, map_prod]
  exact congrArg (· * _) ((congrArg (_ * ·) (Blk.cp p A).map_one).trans (mul_one _))

theorem above_of_base (hL : ∀ g ∈ L₁.toSubgroup, a * g * a⁻¹ ∈ L.toSubgroup) (h : Above a (Multivectors.base W 1 η) (Multivectors.base W 1 η₁)) : Above a η η₁ :=
  fun v w s l i => (h v w s l i).imp fun k c => ⟨c.1, fun x => Matrix.ext fun _ _ => by
    let _ := Classical.decEq (Emb p v.K)
    obtain ⟨j, hj⟩ := PlacesOfLimitFields.exists_emb hL l
    have e := congrFun₂ (c.eq x) () ()
    simp only [Blk.ofChar_apply, base_one, Blk.Pull.emb_recip hj] at e
    have f := Finset.prod_fiberwise .univ (fun τ : Emb p w.K => τ.comp j) fun τ => τ (recip x)
    erw [f] at e
    exact (((Finset.prod_ne_zero_iff.2 (by simp)).isUnit.map (algebraMap (PadicAlgCl p) A)).pow _).mul_right_cancel e⟩

end ArtinSoluble.L.Crys.ArtinFormalism₂
