import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.TiltLegendreCurve.ResidueFrobeniusPower
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.TiltLegendreCurve.PointActionFrobenius
import Gln.AnabelianGeometry.Foundations.EllipticCurves.RationalEndomorphisms.AdditiveAgreement
import Gln.AnabelianGeometry.Foundations.EllipticCurves.QuaternionEndomorphisms.FunctionFieldGenerators
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels
open PadicSections.B

theorem exists_common_frobenius_period₂ {κ : Type} [Field κ] {l : ℕ} (hl : l.Prime) [CharP κ l] (hFb : PadicSections.V.IsAlgebraicOverFiniteField κ)
    (C : Finset κ) : ∃ N, 0 < N ∧ ∀ c ∈ C, c ^ (l ^ 2) ^ N = c := by
  choose! m hm0 hm using fun c => PadicSections.G.JacobianFrobeniusFixedField.orbit_fin hl c (hFb c)
  refine ⟨∏ c ∈ C, m c, Finset.prod_pos fun c _ => hm0 c, fun c hc => ?_⟩
  obtain ⟨r, hr⟩ := Finset.dvd_prod_of_mem m hc
  rw [← pow_mul, hr, show 2 * (m c * r) = m c * (2 * r) by ring, pow_mul]
  exact PadicSections.G.JacobianFrobeniusFixedField.pow_iter (hm c) _

theorem pointMapCommutesWithRationalMap_holds : PointMapCommutesWithRationalMap := by
  intro l _ κ B _ _ _ a ε hl2 hch hac hFb hacB hS T ht h2 h0 h1 hT I' hRe p
  have hl : l.Prime := Fact.out
  have hchB : CharP B l := charP_of_injective_algebraMap (algebraMap κ B).injective l
  have : ExpChar B l := ExpChar.prime hl
  rcases hRe with hz | ⟨q, hq, hev⟩
  · rw [hz]; rfl
  choose pre hpre using hq
  let C : Finset κ := Finset.univ.biUnion (fun i => (q i).support.image (pre i))
  obtain ⟨j, hj⟩ := exists_map_eq_frobenius_pow_on_finset hl hFb T hT C
  obtain ⟨N, hN0, hN⟩ := exists_common_frobenius_period₂ hl hFb C
  have hjk : j + (N - 1) * j = N * j := by
    obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
    simp only [Nat.add_sub_cancel]; ring
  let k := (N - 1) * j
  let T2 := T.comp (SquareFrobeniusPower l k)
  have hT2c : ∀ c ∈ C, T2 (algebraMap κ B c) = algebraMap κ B c := by
    intro c hc
    simp only [T2, RingHom.comp_apply, squareFrobeniusPower_apply]
    rw [map_pow, hj c hc, ← pow_mul, ← pow_add, hjk, pow_mul, ← map_pow, PadicSections.G.JacobianFrobeniusFixedField.pow_iter (hN c hc) j]
  have hcoef : ∀ i d, T2 ((q i).coeff d) = (q i).coeff d := by
    intro i d
    by_cases hd : d ∈ (q i).support
    · rw [← hpre i d]
      exact hT2c _ (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, Finset.mem_image_of_mem _ hd⟩)
    · rw [CompatibilityTheory.MvPolynomial.notMem_support_iff.1 hd, map_zero]
  have ht2 : T2 (algebraMap κ B a) = algebraMap κ B a := by
    simp only [T2, RingHom.comp_apply, squareFrobeniusPower_apply]
    rw [pow_eq_self_of_isSupersingularParameter hS k, ht]
  have key : ∀ P, LegendrePointMap₂ T2 ht2 h2 h0 h1 (I' P) = I' (LegendrePointMap₂ T2 ht2 h2 h0 h1 P) := by
    have hbad := hev
    rw [Filter.eventually_cofinite] at hbad
    have hinj := legendrePointMap_injective T2 ht2 h2 h0 h1
    have hE := hbad.union (hbad.preimage hinj.injOn)
    have : Infinite (PtL a B) := PadicSections.G.LtL_T2_C.pt_infinite ⟨h2, h0, h1⟩
    refine PadicSections.G.LtL_T0_A.agree (fun P => LegendrePointMap₂ T2 ht2 h2 h0 h1 (I' P))
      (fun P => I' (LegendrePointMap₂ T2 ht2 h2 h0 h1 P)) ((LegendrePointAddHom T2 ht2 h2 h0 h1).comp I') 0
      (fun P => by rw [add_zero]; rfl) (fun P Q => by simp only [map_add, legendrePointMap_add]) (hE.subset ?_)
    intro P hP
    by_contra hn
    apply hP
    simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_preimage, not_or, not_not] at hn
    obtain ⟨g1, g2⟩ := hn
    rcases PadicSections.G.LtL_TR_A.co_cases P with rfl | ⟨x, y, hxy⟩
    · rw [map_zero]; show (0 : PtL a B) = I' 0; rw [map_zero]
    · obtain ⟨-, c1⟩ := g1 x y hxy
      have cG := legendrePointMap_coordinates T2 ht2 h2 h0 h1 hxy
      obtain ⟨-, c2⟩ := g2 (T2 x) (T2 y) cG
      have cL := legendrePointMap_coordinates T2 ht2 h2 h0 h1 c1
      rw [map_div₀, map_div₀, map_eval_of_coeff_fixed T2 _ (hcoef 0), map_eval_of_coeff_fixed T2 _ (hcoef 1),
        map_eval_of_coeff_fixed T2 _ (hcoef 2)] at cL
      exact PadicSections.G.AutomorphismOnCurvePoints.co_eq cL c2
  obtain ⟨Q, rfl⟩ := exists_signed_prime_pow_smul_eq hl hS h2 h0 h1 k p
  have e1 := legendrePointMap_comp_frobenius hl hS T k ht ht2 h2 h0 h1 Q
  have e2 := legendrePointMap_comp_frobenius hl hS T k ht ht2 h2 h0 h1 (I' Q)
  rw [map_zsmul, ← e1, ← e2]
  exact (key Q).symm

end PadicSections.G.LocalCurveModels
