import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.KummerCover.Nonsplit
import Gln.AnabelianGeometry.Foundations.Curves.FunctionFields.FiniteExtensionForm
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TameCovers.FiniteExtension
noncomputable section
open Classical Polynomial
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.LtL_Kcd_A PadicSections.G.LtL_Kcd_B PadicSections.G.LtL_Kcd_C
open ArtinSchreierPicard (Val IsPrincipalDivisorOf)

theorem powerOfRootExponentsZero_of (h0 : M0) (h2 : M2) (h4 : M4) (h7 : M7) : PowerOfRootExponentsZero := by
  intro l _ Ω κ F _ _ _ _ b M p ze hp hpl hze f hR
  by_contra hno
  push Not at hno
  have hΩ : IsAlgClosed Ω := isAlgClosed_of_Bs b
  obtain ⟨hch, -, hmd⟩ := (h0 l Ω F).2 κ b
  obtain ⟨M3, hM3t, hM3n⟩ := hmd M.t M.ff.1 M.ff.2.1
  obtain ⟨i0, -⟩ := (M.ff.2.2.2 (M3.V ⟨0, hM3n⟩)).1 (by rw [← hM3t]; exact gs M3 _)
  have hf0 : f ≠ 0 := by
    intro h0'; obtain ⟨yy, hhf, h1, -⟩ := hR
    have := (h1 i0).2
    rw [h0', div_zero, zero_sub, Valuation.map_neg, map_one] at this; exact lt_irrefl _ this
  have hirr : Irreducible (X ^ p - C f) := X_pow_sub_C_irreducible_of_prime hp (fun x hx => by
    have hx0 : x ≠ 0 := by rintro rfl; exact hf0 (by rw [← hx, zero_pow hp.ne_zero])
    exact hno x hx0 hx.symm)
  have : Fact (Irreducible (X ^ p - C f)) := ⟨hirr⟩
  have hfin : Module.Finite F (AdjoinRoot (X ^ p - C f)) := (AdjoinRoot.powerBasis hirr.ne_zero).finite
  have hFF' : IsFunField Ω (AdjoinRoot (X ^ p - C f)) := PadicSections.G.FunctionFieldLFunctionRoots₂.isFunField_of_finiteDimensional hΩ M.ff.1
  let q : F →ₐ[Ω] AdjoinRoot (X ^ p - C f) := IsScalarTower.toAlgHom Ω F _
  have hq : ∀ a, q a = AdjoinRoot.of (X ^ p - C f) a := fun a => rfl
  have ht' : Transcendental Ω (q M.t) :=
    (transcendental_algebraMap_iff (algebraMap F (AdjoinRoot (X ^ p - C f))).injective).2 M.ff.2.1
  obtain ⟨hch', -, hmd'⟩ := (h0 l Ω (AdjoinRoot (X ^ p - C f))).2 κ b
  obtain ⟨M', hM't, hM'n⟩ := hmd' (q M.t) hFF' ht'
  set th := AdjoinRoot.root (X ^ p - C f) with hthd
  have hth : th ^ p = q f := by
    have e := AdjoinRoot.eval₂_root (X ^ p - C f)
    simp only [eval₂_sub, eval₂_X_pow, eval₂_C] at e
    rw [hq]; exact sub_eq_zero.1 e
  have hZp : (algebraMap Ω (AdjoinRoot (X ^ p - C f)) ze.1) ^ p = 1 := by
    rw [← map_pow, hze.pow_eq_one, map_one]
  let σ : AdjoinRoot (X ^ p - C f) →ₐ[Ω] AdjoinRoot (X ^ p - C f) :=
    AdjoinRoot.liftAlgHom (X ^ p - C f) q (algebraMap Ω _ ze.1 * th) (by
      simp only [eval₂_sub, eval₂_X_pow, eval₂_C]
      rw [mul_pow, hZp, one_mul, hth, AlgHom.coe_toRingHom, sub_self])
  have hσq : ∀ a, σ (q a) = q a := fun a => by rw [hq, AdjoinRoot.liftAlgHom_of, hq]
  have hσ : σ th = algebraMap Ω _ ze.1 * th := AdjoinRoot.liftAlgHom_root _ _ _ _
  have hgen : ∀ V : ValuationSubring (AdjoinRoot (X ^ p - C f)), (∀ a, q a ∈ V) → th ∈ V → V = ⊤ := by
    intro V hV hthV
    refine top_unique fun x _ => ?_
    induction x using AdjoinRoot.induction_on with
    | ih g =>
      rw [← AdjoinRoot.aeval_eq, aeval_eq_sum_range]
      exact sum_mem fun i _ => by
        rw [Algebra.smul_def]; exact mul_mem (hV _) (_root_.pow_mem hthV _)
  exact PadicSections.G.LtL_Kcd_K.core h2 h4 h7 b M M' q hM't ⟨0, hM'n⟩ p hp hpl hch ze hze f th hth σ hσq hσ hgen hR

end PadicSections.G.LocalCurveModels
