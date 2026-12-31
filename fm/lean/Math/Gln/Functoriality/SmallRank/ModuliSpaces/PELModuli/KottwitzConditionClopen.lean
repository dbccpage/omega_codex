import Gln.Functoriality.SmallRank.ModuliSpaces.PELModuli.NoetherianSpectrum
import Gln.Functoriality.SmallRank.ModuliSpaces.PELModuli.Defs02
set_option linter.unusedSectionVars false
noncomputable section
namespace MiddleDegreeVanishing
section
open Polynomial NumberField
noncomputable section
namespace SG
open _root_.UnitaryShimuraModels
namespace Adm
open _root_.UnitaryShimuraModels.Adm
export _root_.UnitaryShimuraModels.Adm (isUnit_of_ne_zero)
variable {k : Type} [Field k] [NumberField k] (D : Dat k) {R : Type} [CommRing R] (s : 𝓞 k →+* R)
  {E : Type} [Ring E] [Algebra R E] (ρ : D.O →+* E)

theorem a_rel : (D.a : D.O) * D.a - D.t₀ * D.a + D.m₀ = 0 := by
  have h1 : star (D.a : D.O) = D.t₀ - D.a := eq_sub_of_add_eq' D.a_tr
  have h2 := D.a_mul_star
  rw [h1, mul_sub, ← Int.cast_comm] at h2
  rw [← h2]; abel

theorem quad_rel : aeval (ρ D.α) (∏ j, (X - C (s (D.τ j D.α)))) = 0 := by
  have h : (∏ j, (X - C (s (D.τ j D.α)))) = D.pol.map (Int.castRingHom R) := by
    rw [show Int.castRingHom R = s.comp (Int.castRingHom (𝓞 k)) from RingHom.ext_int _ _, ← Polynomial.map_map,
      D.pol_map, Polynomial.map_prod]
    simp
  rw [h, ← algebraMap_int_eq, aeval_map_algebraMap]
  exact (Polynomial.aeval_algHom_apply ρ.toIntAlgHom D.α D.pol).trans (by rw [D.pol_α, map_zero])

theorem z_rel [Algebra ℚ R] (j : D.I) : ∃ Q : R[X],
    (ρ D.α - algebraMap R E (s (D.τ j D.α))) * aeval (ρ D.α) Q = 0 ∧ IsUnit (Q.eval (s (D.τ j D.α))) := by
  refine ⟨∏ j' ∈ Finset.univ.erase j, (X - C (s (D.τ j' D.α))), ?_, ?_⟩
  · have h := _root_.MiddleDegreeVanishing.SG.Adm.quad_rel D s ρ
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j), map_mul, map_sub, aeval_X, aeval_C] at h
    exact h
  · have h : eval (s (D.τ j D.α)) (∏ j' ∈ Finset.univ.erase j, (X - C (s (D.τ j' D.α)))) =
        s (∏ j' ∈ Finset.univ.erase j, (D.τ j D.α - D.τ j' D.α)) := by
      simp [eval_prod, map_prod]
    rw [h]
    exact isUnit_of_ne_zero s _ (Finset.prod_ne_zero_iff.mpr fun j' hj' =>
      sub_ne_zero.mpr fun h => (Finset.ne_of_mem_erase hj') (D.sep h).symm)

end Adm
end SG

end
end
section
open CategoryTheory AlgebraicGeometry TensorProduct Module NumberField IsLocalRing
noncomputable section
namespace SG
open _root_.UnitaryShimuraModels
export _root_.UnitaryShimuraModels (AbS LieAlgebraBaseChange ExistsUniqueLieDifferential LieEx)
open AbS
namespace Adm
open _root_.UnitaryShimuraModels.Adm
export _root_.UnitaryShimuraModels.Adm (LieDifferentialRingHom Dv_eq_conj_baseChange isD_Dv eq_Dv_of_isD baseChangeConj baseChangeConj_algebraMap conj_zero_iff finrank_conj isClopen_iInter isClopen_rank ker_eq_range quadE zE)
variable {k : Type} [Field k] [NumberField k]

namespace LagrangeEigenspaceKernel
open Polynomial
variable {R : Type} [CommRing R] {M : Type} [AddCommGroup M] [Module R M]

theorem aeval_eigen (A : Module.End R M) (x : R) (v : M) (h : A v = x • v) (q : R[X]) :
    aeval A q v = q.eval x • v := by
  have hp : ∀ n : ℕ, (A ^ n) v = x ^ n • v := fun n => by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, Module.End.mul_apply, h, map_smul, ih, smul_smul, ← pow_succ']
  induction q using Polynomial.induction_on' with
  | add p q hp' hq' => rw [map_add, LinearMap.add_apply, hp', hq', eval_add, add_smul]
  | monomial n a => rw [aeval_monomial, Module.End.mul_apply, Module.algebraMap_end_apply, hp, eval_monomial, smul_smul]

theorem ker_lagrange (A : Module.End R M) (x : R) (q : R[X]) (h0 : aeval A ((X - C x) * q) = 0) (h1 : q.eval x = 1) :
    IsIdempotentElem (aeval A q) ∧ LinearMap.ker (A - x • (1 : Module.End R M)) = LinearMap.range (aeval A q) := by
  have hw : ∀ w, A (aeval A q w) = x • aeval A q w := fun w => by
    have := LinearMap.congr_fun h0 w
    rw [map_mul, map_sub, aeval_X, aeval_C, Module.End.mul_apply, LinearMap.sub_apply, Module.algebraMap_end_apply,
      LinearMap.zero_apply, sub_eq_zero] at this
    exact this
  have hfix : ∀ v, A v = x • v → aeval A q v = v := fun v hv => by rw [aeval_eigen A x v hv, h1, one_smul]
  refine ⟨LinearMap.ext fun w => hfix _ (hw w), ?_⟩
  ext v
  simp only [LinearMap.mem_ker, LinearMap.mem_range, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply,
    sub_eq_zero]
  exact ⟨fun hv => ⟨v, hfix v hv⟩, fun ⟨w, hw'⟩ => hw' ▸ hw w⟩

theorem baseChangeConj_aeval₂ {T : Type} [CommRing T] {V : Type} [AddCommGroup V] [Module T V] {Ω : Type} [Field Ω] [Algebra T Ω]
    {W : Type} [AddCommGroup W] [Module Ω W] (e : Ω ⊗[T] V ≃ₗ[Ω] W) (A : Module.End T V) (q : T[X]) :
    baseChangeConj e (aeval A q) = aeval (baseChangeConj e A) (q.map (algebraMap T Ω)) := by
  rw [aeval_def, aeval_def, eval₂_map, Polynomial.hom_eval₂]
  congr 1
  exact RingHom.ext fun t => baseChangeConj_algebraMap e t

theorem lagrange_poly {k : Type} [Field k] [NumberField k] (D : Dat k) {T V : Type} [CommRing T] [AddCommGroup V]
    [Module T V] (s : 𝓞 k →+* T) (ρ : D.O →+* Module.End T V) (hs : IsUnit (s D.dis)) (j : D.I) :
    ∃ q : T[X], aeval (ρ D.α) ((X - C (s (D.τ j D.α))) * q) = 0 ∧ q.eval (s (D.τ j D.α)) = 1 := by
  have h1 := isUnit_of_mul_isUnit_right (by simpa only [Dat.dis, map_mul] using hs)
  rw [map_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j)] at h1
  have h2 := isUnit_of_mul_isUnit_left h1
  simp only [map_prod, map_sub] at h2
  obtain ⟨c, hc⟩ := h2
  refine ⟨C (↑c⁻¹ : T) * ∏ j' ∈ Finset.univ.erase j, (X - C (s (D.τ j' D.α))), ?_, ?_⟩
  · rw [mul_left_comm, Finset.mul_prod_erase _ (fun j' => X - C (s (D.τ j' D.α))) (Finset.mem_univ j), map_mul,
      _root_.MiddleDegreeVanishing.SG.Adm.quad_rel D s ρ, mul_zero]
  · rw [eval_mul, eval_C, eval_prod]
    simp only [eval_sub, eval_X, eval_C]
    rw [← hc, Units.inv_mul]

end LagrangeEigenspaceKernel

theorem kottwitzCondition_clopen₂ (hEx : LieEx) (hD : ExistsUniqueLieDifferential) (hBC : LieAlgebraBaseChange) (D : Dat k) (T : Type) [CommRing T]
    [IsNoetherianRing T] [Algebra ℚ T] (s : 𝓞 k →+* T) (hs : IsUnit (s D.dis)) (X : AbS T D.g)
    (ι : D.O →+* End X) :
    ∃ C : Set (PrimeSpectrum T), IsClopen C ∧ ∀ (Ω : Type) [Field Ω] (φ : T →+* Ω) (X' : AbS Ω D.g)
      (ι' : D.O →+* End X') (gA : X'.A ⟶ X.A), IsBC φ X X' gA →
      (∀ b, Hom.m (End.h (ι' b)) ≫ gA = gA ≫ Hom.m (End.h (ι b))) →
      (KottwitzCondition₃ D (φ.comp s) X' ι' ↔ PrimeSpectrum.comap φ (closedPoint Ω) ∈ C) := by
  obtain ⟨d⟩ := (hEx T D.g X).1
  set ρ := (LieDifferentialRingHom d hD).comp ι
  choose q hq0 hq1 using LagrangeEigenspaceKernel.lagrange_poly D s ρ hs
  have hE : ∀ j, IsIdempotentElem (Polynomial.aeval (ρ D.α) (q j)) := fun j =>
    (LagrangeEigenspaceKernel.ker_lagrange _ _ _ (hq0 j) (hq1 j)).1
  refine ⟨⋂ j, {x | rankAtStalk (LinearMap.range (Polynomial.aeval (ρ D.α) (q j))) x = 2},
    isClopen_iInter T _ fun j => isClopen_rank _ (hE j) 2, ?_⟩
  intro Ω _ φ X' ι' gA hX hι
  letI := φ.toAlgebra
  have core : ∀ (d' : X'.Lie) (Dv' : D.O →+* Module.End Ω d'.V), (∀ b, Dv' b = LieDifferentialRingHom d' hD (ι' b)) →
      ((∀ (j : D.I) (𝔭 : PrimeSpectrum Ω), rankAtStalk
        (LinearMap.ker (Dv' D.α - (φ.comp s) (D.τ j D.α) • (1 : Module.End Ω d'.V))) 𝔭 = 2) ↔
      PrimeSpectrum.comap φ (closedPoint Ω) ∈
        ⋂ j, {x | rankAtStalk (LinearMap.range (Polynomial.aeval (ρ D.α) (q j))) x = 2}) := by
    intro d' Dv' hDv'
    obtain ⟨e, he⟩ := hBC T Ω D.g X X' gA hX d d'
    have hΦ : ∀ b, Dv' b = baseChangeConj e (ρ b) := fun b =>
      (hDv' b).trans (Dv_eq_conj_baseChange hD X X' gA hX d d' e he (ι b) (ι' b) (hι b))
    have hker : ∀ j, LinearMap.ker (Dv' D.α - (φ.comp s) (D.τ j D.α) • (1 : Module.End Ω d'.V)) =
        LinearMap.range (baseChangeConj e (Polynomial.aeval (ρ D.α) (q j))) := fun j => by
      have hx : (φ.comp s) (D.τ j D.α) = algebraMap T Ω (s (D.τ j D.α)) := rfl
      rw [LagrangeEigenspaceKernel.baseChangeConj_aeval₂, hΦ]
      refine (LagrangeEigenspaceKernel.ker_lagrange _ _ _ ?_ ?_).2
      · rw [hx, ← Polynomial.map_X (algebraMap T Ω), ← Polynomial.map_C, ← Polynomial.map_sub,
          ← Polynomial.map_mul, ← LagrangeEigenspaceKernel.baseChangeConj_aeval₂, hq0, map_zero]
      · rw [hx, Polynomial.eval_map, Polynomial.eval₂_at_apply, hq1, map_one]
    have hrk : ∀ j (𝔭 : PrimeSpectrum Ω), rankAtStalk
        (LinearMap.ker (Dv' D.α - (φ.comp s) (D.τ j D.α) • (1 : Module.End Ω d'.V))) 𝔭 =
        rankAtStalk (LinearMap.range (Polynomial.aeval (ρ D.α) (q j))) (PrimeSpectrum.comap φ (closedPoint Ω)) :=
      fun j 𝔭 => by
        rw [hker, rankAtStalk_eq_finrank_of_free]
        exact finrank_conj e _ (hE j) (closedPoint Ω)
    simp only [Set.mem_iInter, Set.mem_setOf_eq]
    exact ⟨fun h j => (hrk j (closedPoint Ω)).symm.trans (h j _), fun h j 𝔭 => (hrk j 𝔭).trans (h j)⟩
  constructor
  · rintro ⟨d'', Dv'', hIsD, hr⟩
    exact (core d'' Dv'' (fun b => eq_Dv_of_isD d'' hD (ι' b) _ (hIsD b))).mp hr
  · intro hx
    obtain ⟨d'⟩ := (hEx Ω D.g X').1
    exact ⟨d', (LieDifferentialRingHom d' hD).comp ι', fun b => isD_Dv d' hD (ι' b), (core d' ((LieDifferentialRingHom d' hD).comp ι') (fun b => rfl)).mpr hx⟩

end Adm
end SG

end
end
end MiddleDegreeVanishing
