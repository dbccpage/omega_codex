import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.SpecialFibre.Specialization
noncomputable section
open Classical IntermediateField Polynomial
namespace PadicSections.G.LocalCurveModels
open PadicSections.B
open PadicSections.G.ArtinSchreierPicard (Val)
namespace ValuationChartEvaluation
open ZeroSetFiniteness
section M
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ} (M : GaussModel b F)
theorem u_tr {u : F} (hu : u = M.t ∨ u = M.t⁻¹) : Transcendental Ω u := by
  rcases hu with rfl | rfl
  · exact M.ff.2.1
  · exact fun h => M.ff.2.1 (IsAlgebraic.inv_iff.mp h)
abbrev Rg (b : ConstantFieldWithResidueMap l Ω κ) (u : F) : Subring F := Subring.closure (insert u (algebraMap Ω F '' (b.O : Set Ω)))
theorem up_mem (u : F) (c : b.O) : ArtinSchreierPicard.up b.O c ∈ Rg b u :=
  Subring.subset_closure (Set.mem_insert_of_mem _ ⟨c.1, c.2, rfl⟩)
theorem ev_mem (u : F) (p : Polynomial b.O) : p.eval₂ (ArtinSchreierPicard.up b.O) u ∈ Rg b u := by
  rw [eval₂_eq_sum_range]
  exact Subring.sum_mem _ (fun i _ => Subring.mul_mem _ (up_mem u _)
    (Subring.pow_mem _ (Subring.subset_closure (Set.mem_insert _ _)) _))
def evR (u : F) : Polynomial b.O →+* Rg b u :=
  (Polynomial.eval₂RingHom (ArtinSchreierPicard.up b.O) u).codRestrict (Rg b u) (ev_mem u)
theorem chartEval_val (u : F) (p : Polynomial b.O) : (evR u p).1 = p.eval₂ (ArtinSchreierPicard.up b.O) u := rfl
theorem chartEval_bijective {u : F} (hu : u = M.t ∨ u = M.t⁻¹) : Function.Bijective (evR (b := b) u) := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro p hp
    have h0 : p.eval₂ (ArtinSchreierPicard.up b.O) u = 0 := by rw [← chartEval_val]; exact congrArg Subtype.val hp
    have hd0 : p.map b.O.subtype = 0 := by
      by_contra hne
      apply u_tr M hu
      refine ⟨p.map b.O.subtype, hne, ?_⟩
      rw [Polynomial.aeval_def, Polynomial.eval₂_map]; exact h0
    exact Polynomial.map_injective _ Subtype.val_injective (by rw [hd0, Polynomial.map_zero])
  · intro y
    have hle : Rg b u ≤ (Polynomial.eval₂RingHom (ArtinSchreierPicard.up b.O) u).range := by
      refine Subring.closure_le.2 ?_
      intro z hz
      rcases hz with rfl | ⟨c, hc, rfl⟩
      · exact ⟨X, by simp⟩
      · exact ⟨C ⟨c, hc⟩, by simp [ArtinSchreierPicard.up]⟩
    obtain ⟨p, hp⟩ := hle y.2
    exact ⟨p, Subtype.ext hp⟩
def eR {u : F} (hu : u = M.t ∨ u = M.t⁻¹) : Polynomial b.O ≃+* Rg b u := RingEquiv.ofBijective _ (chartEval_bijective M hu)
theorem chartEvalEquiv_apply {u : F} (hu : u = M.t ∨ u = M.t⁻¹) (p : Polynomial b.O) : (eR M hu p).1 = p.eval₂ (ArtinSchreierPicard.up b.O) u := rfl
theorem icR {u : F} (hu : u = M.t ∨ u = M.t⁻¹) : IsIntegrallyClosed (Rg b u) :=
  IsIntegrallyClosed.of_equiv (eR M hu)
theorem gdR {u : F} (hu : u = M.t ∨ u = M.t⁻¹) : Algebra.HasGoingDown (Rg b u) (IntegralClosureSubalgebra.I b u) := by
  have := icR M hu
  have : FaithfulSMul (Rg b u) (IntegralClosureSubalgebra.I b u) :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 (by
      intro x y h
      have h' : (algebraMap (Rg b u) (IntegralClosureSubalgebra.I b u) x).1 = (algebraMap (Rg b u) (IntegralClosureSubalgebra.I b u) y).1 := congrArg Subtype.val h
      exact Subtype.ext h')
  infer_instance
end M
end ValuationChartEvaluation
end PadicSections.G.LocalCurveModels
