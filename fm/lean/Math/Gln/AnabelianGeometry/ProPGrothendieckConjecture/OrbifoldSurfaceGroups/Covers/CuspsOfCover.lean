import Gln.AnabelianGeometry.ProPGrothendieckConjecture.OrbifoldSurfaceGroups.Covers.CanonicalGenerator
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.OrbifoldSurfaceGroups.StatementsCurveGroup
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Assembly.AddedCuspUniqueness
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.SurfaceGroups.Part02

noncomputable section
namespace ProPGrothendieck.OrbifoldSurfaceGroup
open Multiplicative ProPGrothendieck.MeasureValuedCocycles ProPGrothendieck.CuspidalExtension AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch AbsoluteGrothendieck.CurveSurfaceGroup
variable {p : ℕ} [Fact p.Prime] {P : Type} [Group P] [TopologicalSpace P] [Pf P] {C : FunctionFieldGaloisData} {g n : ℕ} (T : CuspidalExtension.ProPSurfaceGroup p g n P)
  {S : Finset (Place C.k C.M)} {b : Fin n → Place C.k C.M} {ε : ℕ → C.k} {π : C.H →* P} (hε : Eps p ε) (hπ : Grp p S π) (hb : IsCuspGeneratorFamily p ε S π b fun c => T.c c (ofAdd 1))
include hε hπ hb
theorem cuspExponent_cyclotomicCharacter (hn : 2 < 2 * g + n) (n0 : 0 < n) (hg : gen C.k C.M = g) {E : Type} [Group E] {j : P →* E} (ji : Function.Injective j) {i : C.G →* E}
    (hi : ∀ δ, i (geometricGaloisInclusion₃ C δ) = j (π δ)) (h1 : ∀ δ, cy p C.L C.Ω (geometricGaloisInclusion₃ C δ) = 1) (γ : C.G) (σ : P → P) (h : ∀ q, j (σ q) = i γ * j q * (i γ)⁻¹) :
    T.HasCuspExponent σ (cy p C.L C.Ω γ) := by
  obtain ⟨B, _, _, _, r, rs, rk⟩ := exists_profinite_quotient_ker_eq (geometricGaloisInclusion₃ C).range ⟨by
    rintro _ ⟨δ, rfl⟩ γ
    obtain ⟨c, -, hc⟩ := exists_conj_geometricGaloisInclusion γ
    exact ⟨_, hc δ⟩⟩ (isCompact_range (continuous_puncturedCurve_res C)).isClosed
  have e := fun γ => r.toMonoidHom.liftOfRightInverse_comp_apply _ (Function.rightInverse_surjInv rs) ⟨cy p C.L C.Ω, rk.le.trans (by rintro _ ⟨δ, rfl⟩; exact h1 δ)⟩ γ
  obtain ⟨E', _, _, _, N, i', rfl, -, n1, n2, -⟩ := exists_markedExtension_puncturedCurve (.inr ⟨n0, surfaceGroups_EO_holds⟩) _ r.toMonoidHom r.continuous rs (SetLike.ext_iff.1 rk) e hg S b ε π T hε hπ hb fun γ V V' h hV => by
    by_contra hV'
    obtain ⟨a, rfl⟩ := (hb.2.1 _).1 hV
    obtain ⟨ν, ⟨O', h1⟩, h2⟩ := hb.2.2 a
    obtain ⟨c, -, hc⟩ := exists_conj_geometricGaloisInclusion γ
    obtain ⟨O'', h3⟩ := exists_inertia_conj_of_carriesPlace h1.1 h (hc ν)
    have h4 := hi (c ν)
    rw [(hπ.2.2 _).2 (inG_of_inertia_of_not_mem p hV' h3), hc, map_mul, map_mul, map_inv, hi, map_one, conj_eq_one_iff, map_eq_one_iff _ ji] at h4
    rw [h4, isConj_one_right] at h2
    exact one_ne_zero (α := ℤ_[p]) (((unitriangular_CU_holds p g n P T hn).2.2 a).1 (a₁ := ofAdd 1) (a₂ := 1) (h2.trans (map_one _).symm))
  replace n2 : ∀ δ, i' (geometricGaloisInclusion₃ C δ) = N.j (π δ) := n2
  obtain ⟨c, -, hc⟩ := exists_conj_geometricGaloisInclusion γ
  have := N.mark (i' γ) σ (hπ.2.1.forall.2 fun δ => by
    rw [show σ (π δ) = π (c δ) from ji (by rw [h, ← hi, ← hi, hc, map_mul, map_mul, map_inv]), ← n2, ← n2, hc, map_mul, map_mul, map_inv])
  rwa [n1, e] at this
variable [Algebra C.k C.Ω] [IsScalarTower C.k C.M C.Ω] {Z : Type} [Field Z] [Algebra (RatFunc C.k) Z] [FiniteDimensional (RatFunc C.k) Z] [Algebra C.k Z]
  [IsScalarTower C.k (RatFunc C.k) Z] [Algebra Z C.Ω] [IsAlgClosure Z C.Ω] [IsScalarTower C.k Z C.Ω] [Algebra C.M Z] [IsScalarTower C.M Z C.Ω]
  {O : Subgroup P} {ρ : (C.Ω ≃ₐ[Z] C.Ω) →* C.H} (hρ : ∀ γ z, ρ γ z = γ z) (hU : ∀ δ, π δ ∈ O ↔ ∃ γ, ρ γ = δ) (o : IsOpen (O : Set P))
include hρ hU o
theorem exists_cusps_of_cover {k : ℕ} {i : Fin k → Fin n} {q e} (h : IsOpenSubgroupCusps T O i q e) : ∃ y : Fin k → Place C.k Z, Function.Injective y ∧
    (∀ W, (∃ a, y a = W) ↔ ∃ V ∈ S, W.1.comap (algebraMap C.M Z) = V.1) ∧
    ∀ a, ∃ μ, CurveSurfaceGroup.IsCanonicalGeneratorAt₂ p ε (y a) μ ∧ π (ρ μ) = q a * T.c (i a) (ofAdd (p ^ e a)) * (q a)⁻¹ := by
  have := puncturedCurve_functionField_charZero C
  have : CharZero Z := charZero_of_injective_algebraMap (algebraMap C.k Z).injective
  have : IsAlgClosed C.Ω := IsAlgClosure.isAlgClosed (R := C.M)
  have := isGalois_of_isAlgClosure_charZero₂ Z C.Ω
  choose X ν hν e1 using cusp_eq_image_canonical_generator p hπ hb
  replace e1 : ∀ c, π (ν c) = T.c c (ofAdd 1) := e1
  have cn : ∀ c (m : ℕ), T.c c (ofAdd (m : ℤ_[p])) = π (ν c ^ m) := fun c m => by rw [map_pow, e1, ← map_pow, ← ofAdd_nsmul, nsmul_one]
  choose s hs using fun a => hπ.2.1 (q a)
  have nu := fun a => canonicalGenerator_conj_valuationSubringImage p (hν (i a)) (s a)
  choose y hy using fun a => exists_place_eq_comap (M := Z) (algebraMap_mem_and_ne_top_of_comap_eq_place (nu a).1.1).1 (algebraMap_mem_and_ne_top_of_comap_eq_place (nu a).1.1).2
  have u := fun a => (valuationSubring_comap_eq_place_comap (hy a)).symm.trans (nu a).1.1
  refine ⟨y, fun a a' w => ?_, fun W => ⟨?_, fun ⟨V, m, w⟩ => ?_⟩, fun a => ?_⟩
  · have ii : i a = i a' := hb.1 (Subtype.ext ((u a).symm.trans (w ▸ u a')))
    obtain ⟨γ, t⟩ := (inertia_image_finite_pGroup_holds p C.k Z C.Ω ε (y a) hε).2.1 _ _ (hy a) (w ▸ hy a')
    obtain ⟨m, hm⟩ := exists_conj_pow_mul_inv_pow_mem_of_Ine o T.pro hπ.1 hε (hν (i a)) (δ := (s a')⁻¹ * ρ γ * s a) ⟨(hν _).1.1, fun z => by
      have := t (s a z)
      rwa [mem_valuationSubringImage, mem_valuationSubringImage, AlgEquiv.symm_apply_apply, ← ii, ← hρ] at this⟩
    refine (h.2 (i a) (q a)).unique ⟨rfl, 1, one_mem _, 1, by simp⟩ ⟨ii.symm, _, mul_mem (inv_mem ((hU _).2 ⟨γ, rfl⟩)) (hm 1 (q a')), ofAdd m, ?_⟩
    simp [cn, hs, mul_assoc]
  · rintro ⟨a, rfl⟩
    exact ⟨_, (hb.2.1 _).2 ⟨_, rfl⟩, u a⟩
  · obtain ⟨c, rfl⟩ := (hb.2.1 _).1 m
    obtain ⟨Y, t⟩ := (inertia_image_finite_pGroup_holds p C.k Z C.Ω ε W hε).1
    obtain ⟨δ, x⟩ := (inertia_image_finite_pGroup_holds p C.k C.M C.Ω ε _ hε).2.1 _ _ (hν c).1.1 ((valuationSubring_comap_eq_place_comap t).trans w)
    obtain ⟨a, rfl, v, v1, r, v2⟩ := (h.2 c (π δ)).exists
    obtain ⟨γ, f⟩ := (hU (δ * (ν (i a) ^ (toAdd r).appr (e a))⁻¹ * (s a)⁻¹)).1 (by
      convert mul_mem v1 ((h.1 a _).2 (Ideal.mem_span_singleton.1 (PadicInt.appr_spec (e a) (toAdd r)))) using 1
      rw [map_mul, map_mul, map_inv, map_inv, ← cn, v2, hs, ofAdd_sub, map_div]
      simp [mul_assoc, div_eq_mul_inv])
    refine ⟨a, Subtype.ext ((hy a).symm.trans (.trans (SetLike.ext fun z => ?_) t))⟩
    rw [ValuationSubring.mem_comap, ValuationSubring.mem_comap, mem_valuationSubringImage, (valuationRingStabiliser _).inv_mem ((valuationRingStabiliser _).pow_mem (hν _).1.2 ((toAdd r).appr (e a))), x]
    exact iff_of_eq (congrArg (· ∈ Y) ((DFunLike.congr_fun f.symm _).trans ((hρ _ _).trans (γ.commutes z))))
  · obtain ⟨μ, m⟩ := exists_canonicalGenerator p hε (hy a)
    exact ⟨μ, ⟨_, m⟩, cover_canonical_generator_eq_prime_pow hρ hU o T.pro hπ.1 hε (nu a) ((MulAut.conj (q a)).toMonoidHom.comp (T.c (i a)).toMonoidHom)
      (by rw [map_mul, map_mul, map_inv, hs, e1]; rfl) (h.1 a) m⟩
end ProPGrothendieck.OrbifoldSurfaceGroup
