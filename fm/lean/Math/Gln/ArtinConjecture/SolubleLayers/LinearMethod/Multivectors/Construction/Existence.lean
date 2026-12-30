import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.Scalars.JetLimit
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.Construction.ScalarToMultivector
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.Construction.LocalCompatibility
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.Boundary.ScalarOnVectors
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.Construction.ProductFormula
noncomputable section
namespace ArtinSoluble.L.Multivectors
open Filter Topology Loc
open Fam hiding Generic decompositionEmbedding₂ Approx twist
variable {p : ℕ} [Fact p.Prime] {𝔈 : Curve p} {B : Base p} {W : Basic} {L : LimitField p} [B.Over L.toSubgroup] {V : Values B W} {ν : Ch L}
  {S : Set (Place p)} [Fact (IsLevel L.toSubgroup S)] {Λ R C A : Type} [CommRing Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] [PComplete p Λ]
  [IsAdicComplete (IsLocalRing.maximalIdeal Λ) Λ] {X : Forms B W L Λ}
  [NontriviallyNormedField C] [NormedAlgebra (PadicAlgCl p) C] [NormedAlgebra ℂ_[p] C] [IsUltrametricDist C] [CompleteSpace C]
  [NormedCommRing A] [NormedAlgebra (PadicAlgCl p) A] [NormOneClass A] [IsUltrametricDist A] [CompleteSpace A] [NormedAlgebra C A]
  [IsAlgClosed C] [FiniteDimensional C A] [IsLocalRing A] [NormedAlgebra ℂ_[p] A] [IsScalarTower ℂ_[p] C A]
  [IsScalarTower (PadicAlgCl p) ℂ_[p] C] [IsScalarTower (PadicAlgCl p) C A]
  [NormedCommRing R] [NormedAlgebra (PadicAlgCl p) R] [NormedAlgebra ℂ_[p] R] [IsScalarTower (PadicAlgCl p) ℂ_[p] R]
  [NormOneClass R] [IsUltrametricDist R] [CompleteSpace R] [FiniteDimensional ℂ_[p] R] [IsLocalRing R] [Algebra R A] [IsScalarTower ℂ_[p] R A]

def Setup.locals (𝔖 : Setup V) : Locals p :=
  ⟨fun K _ _ => (exists_local B.seven_le 𝔖.basic (𝔖.vec K)).choose, fun K _ _ => (exists_local B.seven_le 𝔖.basic (𝔖.vec K)).choose_spec.choose⟩

variable (C) in
theorem Jet.multivector_of_scalar [IsIso B] [Module.Free R A] (𝔖 : Setup V) (J : Jet X R A) (hμ : Deep.HasMu L.toSubgroup) (hν : IsFix ν) (hT : J.Takes V ν)
    (c : Bool → Aˣ) (y : Bool → L.toSubgroup) (h : ∀ S [Fact (IsLevel L.toSubgroup S)], Wide B X.S₀ ν S →
      ∃ σ : Scalar (fun v : B.PrimesAboveP L => 𝔖.F v.K) 𝔖.𝒱 (Cl L.toSubgroup S) A, J.IsJetEquivariant ν σ ∧
        ∀ t, J.Interp V ν σ t (c t) (y t) fun χ => IsCrit B W t (tw ν χ)) : Nonempty (Multivector C V 𝔖.locals X ν J.ι J.chars) := by
  have loc (v : B.PrimesAboveP L) : Lands (𝔖.F v.K) 𝔖.𝒱 (𝔖.locals.Fr v.K) ∧ Balanced W (𝔖.F v.K) _ (𝔖.vec v.K).u (𝔖.locals.Bd v.K) :=
    (exists_local B.seven_le 𝔖.basic (𝔖.vec v.K)).choose_spec.choose_spec
  obtain ⟨lam, hz⟩ := exists_multi C (by have := B.seven_le; omega) 𝔖.basic (fun v : B.PrimesAboveP L => 𝔖.vec v.K) (fun v => (loc v).1) J.isSph J.generic
    (fun v => B.comp v.emb ν) (fun v => (MonoidHom.mk' (fun χ : Ch L => B.comp v.emb χ) fun _ _ => rfl).isOfFinOrder hν.fin)
    (fun v u m => hν.inertia.elim fun e h =>
      Fam.Scal.root_near (show (B.comp v.emb ν u : ℂ_[p]) ^ p ^ e = 1 from congrArg Units.val (h _ _ (Fam.Scal.loc_artin_mem_inertia B v.emb m))))
    (base W ν J.chars) fun _ _ _ => rfl
  refine J.multivector_of_exp 𝔖 hν (fun v => (loc v).2) hT hμ (fun t => (lam t)⁻¹ * c t) y fun S _ wide => ?_
  obtain ⟨σ, equi, val⟩ := h S wide
  obtain ⟨z, an, far, e⟩ := hz _ (localToClassGroup B L S) wide.full σ equi
  refine ⟨z, an, far, fun t => (Edge.Far.and ((val t).high C 𝔖 hν ((hT S wide.sub wide.unr).2 t).1 equi)
    (far_of_near (e _ isLocal_edge_locs))).mono ?_⟩
  rintro n δ - ⟨a, b⟩ ζ _ rfl high
  rw [Units.val_mul (lam t)⁻¹, mul_assoc, Units.eq_inv_mul_iff_mul_eq]
  exact (b ζ high t).symm.trans (a ζ _ rfl high)

variable (C) in
theorem Jet.nonempty_multivector [IsIso B] [Module.Free R A] (𝔖 : Setup V) (J : Jet X R A) (hμ : Deep.HasMu L.toSubgroup) (hν : IsFix ν) (hT : J.Takes V ν)
    (h : J.HasScalars V (fun v => 𝔖.F v.K) 𝔖.𝒱) : Nonempty (Multivector C V 𝔖.locals X ν J.ι J.chars) := by
  obtain ⟨c, y, h⟩ := h.exists_scalar C hT hμ
  exact J.multivector_of_scalar C 𝔖 hμ hν hT c y fun S _ w => h S w.sub w.unr w.tame

end ArtinSoluble.L.Multivectors
