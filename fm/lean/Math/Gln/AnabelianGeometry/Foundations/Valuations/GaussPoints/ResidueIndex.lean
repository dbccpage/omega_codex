import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ChartChange.CoordinateRegularity
import Gln.AnabelianGeometry.Foundations.Curves.SpecialFibre.Main
import Gln.AnabelianGeometry.Foundations.Statements.Models.OrdersOnModels
noncomputable section
open Classical IntermediateField
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open PadicSections.G.ArtinSchreierPicard (Val)

namespace GaussResidueIndex
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ}

theorem fr0 {k L : Type} [Field k] [Field L] [Algebra k L] (hL : IsFunField k L) {x : L} (hx : IsAlgebraic k x) :
    Module.finrank k⟮x⟯ L = 0 := by
  by_contra h
  have : Module.Finite k⟮x⟯ L := Module.finite_of_finrank_pos (Nat.pos_of_ne_zero h)
  have : FiniteDimensional k k⟮x⟯ := IntermediateField.adjoin.finiteDimensional hx.isIntegral
  have : FiniteDimensional k L := Module.Finite.trans k⟮x⟯ L
  obtain ⟨y, hy, -⟩ := hL.2.1
  exact hy (Algebra.IsAlgebraic.isAlgebraic y)

theorem gs_of_transcendental_red (M : GaussModel b F) (i : Fin M.n) {u : F} (h : Transcendental κ (M.red i u)) : LiesOverGaussPoint₂ b u (M.V i) := by
  have hu : u ∈ M.V i := by
    by_contra hu; apply h; simp only [GaussModel.red, hu, dite_false]; exact isAlgebraic_zero
  refine ⟨(IntegralClosureSubalgebra.gs M i).1, fun c hc => ?_⟩
  have hcV := IntegralClosureSubalgebra.alg_mem (M := M) i ⟨c, hc⟩
  apply ReductionValueUniqueness.val_one M (sub_mem hu hcV)
  rw [IntegralClosureSubalgebra.red_sub hu hcV, ZeroSetFiniteness.red_alg M i ⟨c, hc⟩, sub_ne_zero]
  intro he; apply h; rw [he]; exact isAlgebraic_algebraMap _

theorem ker_max {V : ValuationSubring F} {K : Type} [Field K] (R : V →+* K) [IsLocalHom R] :
    RingHom.ker R = IsLocalRing.maximalIdeal V := by
  ext z
  rw [RingHom.mem_ker, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  constructor
  · intro hz hu; have := hu.map R; rw [hz] at this; exact not_isUnit_zero this
  · intro hz; by_contra h; exact hz (isUnit_of_map_unit R z (isUnit_iff_ne_zero.2 h))

theorem res_fr {K K' : Type} [Field K] [Field K'] [Algebra κ K] [Algebra κ K'] {V : ValuationSubring F}
    (R : V →+* K) (R' : V →+* K') (hR : Function.Surjective R) (hR' : Function.Surjective R')
    [IsLocalHom R] [IsLocalHom R']
    (hk : ∀ k : κ, ∃ v : V, R v = algebraMap κ K k ∧ R' v = algebraMap κ K' k) (v : V) :
    Module.finrank κ⟮R v⟯ K = Module.finrank κ⟮R' v⟯ K' := by
  have hker : RingHom.ker R = RingHom.ker R' := by rw [ker_max R, ker_max R']
  let e : K ≃+* K' := ((RingHom.quotientKerEquivOfSurjective hR).symm.trans (Ideal.quotEquivOfEq hker)).trans
    (RingHom.quotientKerEquivOfSurjective hR')
  have he : ∀ z, e (R z) = R' z := by
    intro z
    have h1 : (RingHom.quotientKerEquivOfSurjective hR).symm (R z) = Ideal.Quotient.mk _ z := by
      rw [RingEquiv.symm_apply_eq]; rfl
    show (RingHom.quotientKerEquivOfSurjective hR') (Ideal.quotEquivOfEq hker
      ((RingHom.quotientKerEquivOfSurjective hR).symm (R z))) = R' z
    rw [h1, Ideal.quotEquivOfEq_mk]; rfl
  let e' : K ≃ₐ[κ] K' := AlgEquiv.ofRingEquiv (f := e) (fun k => by
    obtain ⟨z, h1, h2⟩ := hk k; rw [← h1, he, h2])
  have hmap : κ⟮R v⟯.map (e' : K →ₐ[κ] K') = κ⟮R' v⟯ := by
    rw [IntermediateField.adjoin_map, Set.image_singleton]
    congr 2
    exact he v
  let i : κ⟮R v⟯ ≃+* κ⟮R' v⟯ :=
    ((IntermediateField.equivMap κ⟮R v⟯ (e' : K →ₐ[κ] K')).trans (IntermediateField.equivOfEq hmap)).toRingEquiv
  exact Algebra.finrank_eq_of_equiv_equiv i e (RingHom.ext fun z => rfl)

end GaussResidueIndex
end PadicSections.G.LocalCurveModels
