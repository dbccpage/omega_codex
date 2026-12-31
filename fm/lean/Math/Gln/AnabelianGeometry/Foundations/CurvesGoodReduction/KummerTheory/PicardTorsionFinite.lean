import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.HyperellipticPicardDivisibility.TorsionInjection
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.KummerTheory.Main
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.KummerTheory.PairingDuality
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.KummerTheory.SurjectivityStatements

noncomputable section

open Polynomial

namespace PadicSections
namespace V

section
variable {K F : Type} [Field K] [Field F] [Algebra K F]

theorem PiDFin_ext [Algebra (RatFunc K) F] (ψ : RatFunc K →ₐ[K] F)
    (hψ : ∀ r, algebraMap (RatFunc K) F r = ψ r) (L : IntermediateField K F)
    (hLe : L ≤ ψ.fieldRange) (a : F) (ha : IsAlgebraic L a) : IsAlgebraic (RatFunc K) a := by
  have hLe' : L.toSubalgebra ≤ ψ.range := fun l hl => by
    obtain ⟨r, hr⟩ := hLe hl
    exact ⟨r, hr⟩
  let e : RatFunc K ≃ₐ[K] ψ.range := AlgEquiv.ofInjectiveField ψ
  let φ : L →+* RatFunc K :=
    e.symm.toRingEquiv.toRingHom.comp (Subalgebra.inclusion hLe').toRingHom
  have hφ : ∀ l : L, algebraMap (RatFunc K) F (φ l) = l := fun l => by
    rw [hψ]
    have h3 : ((e (φ l) : ψ.range) : F) = ψ (φ l) := AlgEquiv.ofInjective_apply _ _ _
    rw [← h3]
    change ((e (e.symm (Subalgebra.inclusion hLe' l)) : ψ.range) : F) = l
    rw [AlgEquiv.apply_symm_apply]
    rfl
  obtain ⟨q, hq0, hq⟩ := ha
  refine ⟨q.map φ, (Polynomial.map_ne_zero_iff φ.injective).mpr hq0, ?_⟩
  rw [Polynomial.aeval_def, Polynomial.eval₂_map]
  have hc : (algebraMap (RatFunc K) F).comp φ = algebraMap L F := RingHom.ext hφ
  rw [hc, ← Polynomial.aeval_def]
  exact hq

theorem PiDFin_tors [CharZero K] [IsAlgClosed K] (hF : B.IsFunField K F) (n : ℕ) (hn : 1 ≤ n) :
    {x : B.PicardZero K F | n • x = 0}.Finite := by
  obtain ⟨⟨s, hs⟩, ⟨x, hx, halg⟩, -⟩ := hF
  have hinj : Function.Injective (Polynomial.aeval x : K[X] →ₐ[K] F) :=
    transcendental_iff_injective.mp hx
  have hnz := nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _ hinj
  let ψ : RatFunc K →ₐ[K] F := RatFunc.liftAlgHom (Polynomial.aeval x) hnz
  have hψX : ψ RatFunc.X = x := by
    have h1 := RatFunc.liftAlgHom_apply_div (Polynomial.aeval x) hnz Polynomial.X 1
    rw [map_one, div_one, map_one, div_one, Polynomial.aeval_X] at h1
    rw [← RatFunc.algebraMap_X]; exact h1
  letI : Algebra (RatFunc K) F := ψ.toRingHom.toAlgebra
  have hT : IsScalarTower K (RatFunc K) F :=
    IsScalarTower.of_algebraMap_eq (R := K) (S := RatFunc K) (A := F)
      fun c => (ψ.commutes c).symm
  have hLe : IntermediateField.adjoin K ({x} : Set F) ≤ ψ.fieldRange := by
    rw [IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]
    exact ⟨RatFunc.X, hψX⟩
  have halg2 : ∀ a : F, IsAlgebraic (RatFunc K) a := fun a =>
    PiDFin_ext ψ (fun _ => rfl) _ hLe a (halg.isAlgebraic a)
  have htop : IntermediateField.adjoin (RatFunc K) (s : Set F) = ⊤ := by
    rw [eq_top_iff]
    intro z _
    have hle : IntermediateField.adjoin K (s : Set F) ≤
        (IntermediateField.adjoin (RatFunc K) (s : Set F)).restrictScalars K := by
      rw [IntermediateField.adjoin_le_iff]
      intro w hw
      exact (IntermediateField.mem_restrictScalars K).2 (IntermediateField.subset_adjoin _ _ hw)
    have hz : z ∈ IntermediateField.adjoin K (s : Set F) := by
      rw [hs]; exact IntermediateField.mem_top
    exact (IntermediateField.mem_restrictScalars K).1 (hle hz)
  have hfd : FiniteDimensional (RatFunc K) (IntermediateField.adjoin (RatFunc K) (s : Set F)) :=
    IntermediateField.finiteDimensional_adjoin fun a _ => (halg2 a).isIntegral
  have htf : FiniteDimensional (RatFunc K) (⊤ : IntermediateField (RatFunc K) F) := htop ▸ hfd
  have : FiniteDimensional (RatFunc K) F := IntermediateField.topEquiv.toLinearEquiv.finiteDimensional
  exact PadicSections.K.picZero_nTorsion_finite_of_finite_ratFunc n hn

end

theorem piDSurj_fin : PicPrimePowTorsionFinite := by
  intro p hp k _ _ FY _ _ hF n
  have : CharZero (AlgebraicClosure k) := charZero_algebraicClosure_numberField
  have h := PiDFin_tors hF (p ^ n) (Nat.one_le_iff_ne_zero.mpr (pow_pos hp.out.pos n).ne')
  exact h.to_subtype

theorem kummerPicTorsionFinite_holds : KummerPicTorsionFinite := by
  intro p hp k _ _ FYk FY _ _ _ _ _ _ hF n
  exact piDSurj_fin p k FY hF n

end V
end PadicSections

end
