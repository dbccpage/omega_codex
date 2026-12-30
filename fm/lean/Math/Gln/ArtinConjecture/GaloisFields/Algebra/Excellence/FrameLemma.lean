import Gln.ArtinConjecture.GaloisFields.Algebra.Excellence.Statement
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.GaloisFields.Algebra.PowerSeries.CoefficientIndependence
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
open IsLocalRing
namespace ArtinGalois.ReciprocityTheoremAssembly

theorem r15_2bC_holds : ArtinGalois.ReciprocityTheoremAssembly.NormalCoverAxisCoefficients := by
  unfold ArtinGalois.ReciprocityTheoremAssembly.NormalCoverAxisCoefficients ForallCoverPrimesAboveP
  intro _ hBasic _ p _ O _ _ m T _ _ 𝔓 _ hCov _ Φ d ax θ hU hax hC h hh hEt N ξ ψ a hξ ha x hw
  classical
  obtain ⟨hdom, hic, hloc, hfin, hinjAT⟩ := hCov
  let A := MvPowerSeries (Fin m) O
  have : IsNoetherianRing T := isNoetherian_of_tower A (isNoetherian_of_isNoetherianRing_of_finite A T)
  have htoHat : Function.Injective (toHat 𝔓) := (hBasic T 𝔓).2.1 hdom
  have heT : Function.Injective Φ.eT := Φ.inj.comp htoHat
  have hh0 : h ≠ 0 := fun h0 => hh (by rw [h0, map_zero])
  have heTh : IsUnit (Φ.eT h) := isUnit_iff_ne_zero.2 (fun h0 => hh0 (heT (h0.trans (map_zero _).symm)))
  let eB : Localization.Away h →+* Φ.𝕂 := IsLocalization.Away.lift h heTh
  have heB : ∀ t, eB (algebraMap T (Localization.Away h) t) = Φ.eT t := IsLocalization.Away.lift_eq h heTh
  have heBinj : Function.Injective eB := by
    rw [injective_iff_map_eq_zero]
    intro b hb
    obtain ⟨⟨t, s⟩, hts⟩ := IsLocalization.surj (Submonoid.powers h) b
    have h1 : Φ.eT t = 0 := by rw [← heB, ← hts, map_mul, hb, zero_mul]
    have ht : t = 0 := heT (h1.trans (map_zero _).symm)
    have hu : IsUnit (algebraMap T (Localization.Away h) s) := IsLocalization.map_units _ s
    rw [ht, map_zero] at hts
    exact hu.mul_left_eq_zero.1 hts
  have hbase : ∀ a : A, eB (algebraMap A (Localization.Away h) a) = Φ.e (Φ.σ (toHat _ a)) := by
    intro a
    rw [IsScalarTower.algebraMap_apply A T (Localization.Away h), heB]
    exact congrArg Φ.e (Φ.hσ.2 a).symm
  have hder : ∀ i : Fin m, ∃ D' : Localization.Away h → Localization.Away h,
      (∀ x y, D' (x + y) = D' x + D' y) ∧ (∀ x y, D' (x * y) = x * D' y + y * D' x) ∧
      ∀ a, D' (algebraMap A (Localization.Away h) a) = algebraMap A (Localization.Away h) (CompatibilityTheory.MvPowerSeries.pderiv O i a) := by
    intro i
    obtain ⟨D', h1, h2, h3⟩ := ArtinGaloisProofs.LogarithmicDerivation.exists_derivation_extension_of_etale (S := A) (B := Localization.Away h) (M := Localization.Away h)
      (fun a => algebraMap A (Localization.Away h) (CompatibilityTheory.MvPowerSeries.pderiv O i a))
        (fun x y => by simp) (fun x y => by simp [Derivation.leibniz, Algebra.smul_def])
    exact ⟨D', h1, fun x y => by simpa only [smul_eq_mul] using h2 x y, h3⟩
  choose Dd hDominant_add hDmul hDd using hder
  have claim1 : ∀ (i : Fin m) (b : Localization.Away h), Φ.D i (eB b) = eB (Dd i b) := by
    intro i b
    let _ : Algebra (Localization.Away h) Φ.𝕂 := eB.toAlgebra
    have := ArtinGaloisProofs.LogarithmicDerivation.etale_uniq (S := A) (B := Localization.Away h) (M := Φ.𝕂)
      (fun b => Φ.D i (eB b) - eB (Dd i b))
      (fun x y => by simp only [map_add, hDominant_add]; ring)
      (fun x y => by
        simp only [map_mul, Derivation.leibniz, smul_eq_mul, Algebra.smul_def, RingHom.algebraMap_toAlgebra, map_add,
          hDmul]
        ring)
      (fun s => by rw [hDd, hbase, hbase, Φ.ext, sub_self]) b
    exact sub_eq_zero.1 this
  let K := FractionRing (MvPowerSeries (Fin d) O)
  let al := algebraMap (MvPowerSeries (Fin d) O) K
  have alinj : Function.Injective al := IsFractionRing.injective _ _
  have hax0 : IsUnit (al.comp ax h) := isUnit_iff_ne_zero.2 (fun h0 => hh (alinj (h0.trans (map_zero _).symm)))
  let axB : Localization.Away h →+* K := IsLocalization.Away.lift h hax0
  have haxB : ∀ t, axB (algebraMap T (Localization.Away h) t) = al (ax t) := IsLocalization.Away.lift_eq h hax0
  have : Algebra.FormallyEtale (MvPowerSeries (Fin d) O) K :=
    Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors (MvPowerSeries (Fin d) O))
  have hdK : ∀ l : Fin d, ∃ D' : K → K, (∀ x y, D' (x + y) = D' x + D' y) ∧
      (∀ x y, D' (x * y) = x * D' y + y * D' x) ∧ ∀ a, D' (al a) = al (CompatibilityTheory.MvPowerSeries.pderiv O l a) := by
    intro l
    obtain ⟨D', h1, h2, h3⟩ := ArtinGaloisProofs.LogarithmicDerivation.exists_derivation_extension_of_etale (S := MvPowerSeries (Fin d) O) (B := K) (M := K)
      (fun a => al (CompatibilityTheory.MvPowerSeries.pderiv O l a))
        (fun x y => by simp) (fun x y => by simp [Derivation.leibniz, Algebra.smul_def, al])
    exact ⟨D', h1, fun x y => by simpa only [smul_eq_mul] using h2 x y, h3⟩
  choose DK hDKadd hDKmul hDK using hdK
  let φ : A →+* MvPowerSeries (Fin d) O := ax.comp (algebraMap A T)
  have hφX : ∀ i, φ (MvPowerSeries.X i) ∈ maximalIdeal (MvPowerSeries (Fin d) O) := by
    intro i
    have : FaithfulSMul A T := (faithfulSMul_iff_algebraMap_injective A T).2 hinjAT
    have : IsLocalHom (algebraMap A T) := Algebra.IsIntegral.isLocalHom A T
    rw [mem_maximalIdeal, mem_nonunits_iff]
    intro hu
    have h1 := isUnit_of_map_unit ax _ hu
    have h2 := isUnit_of_map_unit (algebraMap A T) _ h1
    rw [MvPowerSeries.isUnit_iff_constantCoeff] at h2
    simp at h2
  have e1 : ∀ s : A, axB (algebraMap A (Localization.Away h) s) = al (φ s) := fun s => by
    rw [IsScalarTower.algebraMap_apply A T (Localization.Away h), haxB]; rfl
  have claim2 : ∀ (l : Fin d) (t : T), al (CompatibilityTheory.MvPowerSeries.pderiv O l (ax t)) =
      ∑ i, axB (Dd i (algebraMap T (Localization.Away h) t)) * al (CompatibilityTheory.MvPowerSeries.pderiv O l (φ (MvPowerSeries.X i))) := by
    intro l t
    let _ : Algebra (Localization.Away h) K := axB.toAlgebra
    have := ArtinGaloisProofs.LogarithmicDerivation.etale_uniq (S := A) (B := Localization.Away h) (M := K)
      (fun b => DK l (axB b) - ∑ i, axB (Dd i b) * al (CompatibilityTheory.MvPowerSeries.pderiv O l (φ (MvPowerSeries.X i))))
      (fun x y => by simp only [map_add, hDominant_add, hDKadd, add_mul, Finset.sum_add_distrib]; ring)
      (fun x y => by
        have hs : ∑ i, axB (Dd i (x * y)) * al (CompatibilityTheory.MvPowerSeries.pderiv O l (φ (MvPowerSeries.X i))) =
            axB x * ∑ i, axB (Dd i y) * al (CompatibilityTheory.MvPowerSeries.pderiv O l (φ (MvPowerSeries.X i))) +
            axB y * ∑ i, axB (Dd i x) * al (CompatibilityTheory.MvPowerSeries.pderiv O l (φ (MvPowerSeries.X i))) := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [hDmul, map_add, map_mul, map_mul]; ring
        simp only [Algebra.smul_def, RingHom.algebraMap_toAlgebra]
        rw [hs, map_mul, hDKmul]
        ring)
      (fun s => by
        simp only [hDd, e1, hDK]
        rw [ArtinGaloisProofs.LogarithmicDerivation.chain φ hC hφX l s, map_sum]
        simp only [map_mul, sub_self]) (algebraMap T (Localization.Away h) t)
    rw [haxB, hDK] at this
    exact sub_eq_zero.1 this
  have hinjp : Function.Injective (algebraMap ℤ_[p] O) := by
    rw [injective_iff_map_eq_zero]
    intro z hz
    by_contra hz0
    rw [PadicInt.unitCoeff_spec hz0, map_mul, map_pow, map_natCast] at hz
    have hp0 : (p : O) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
    exact mul_ne_zero ((PadicInt.unitCoeff hz0).isUnit.map _).ne_zero (pow_ne_zero _ hp0) hz
  have hpO : ¬ IsUnit (p : O) := by
    intro hu
    have : FaithfulSMul ℤ_[p] O := (faithfulSMul_iff_algebraMap_injective _ _).2 hinjp
    have : IsLocalHom (algebraMap ℤ_[p] O) := Algebra.IsIntegral.isLocalHom ℤ_[p] O
    have h1 : IsUnit (p : ℤ_[p]) := isUnit_of_map_unit (algebraMap ℤ_[p] O) _ (by rwa [map_natCast])
    rw [PadicInt.isUnit_iff, PadicInt.norm_p] at h1
    have h2 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
    exact (ne_of_gt h2) (inv_eq_one.1 h1)
  have hW := ArtinGaloisProofs.LogarithmicDerivation.W_indep hinjp hpO θ hU.1 ξ ψ hξ
  let Wv : Fin 2 × Fin N → Fin d → K := fun sk l => al (CompatibilityTheory.MvPowerSeries.pderiv O l (ax (a sk.1 sk.2)))
  have hWv : LinearIndependent K Wv := by
    have hfun : Wv = fun sk : Fin 2 × Fin N => fun l : Fin d =>
      algebraMap (ArtinGaloisProofs.LogarithmicDerivation.PS O d) (ArtinGaloisProofs.LogarithmicDerivation.PowerSeriesFractionField O d) (CompatibilityTheory.MvPowerSeries.pderiv O l
        ((∏ j, (1 - Polynomial.C (MvPowerSeries.C (ψ (sk.1, j) : O) *
          (θ (.ofAdd (ξ (sk.1, j))) : MvPowerSeries (Fin d) O)) * Polynomial.X)).coeff ((sk.2 : ℕ) + 1))) := by
      funext sk l
      show al _ = al _
      rw [ha]
    rw [hfun]; exact hW
  let Um : Matrix (Fin 2 × Fin N) (Fin m) (Localization.Away h) :=
    Matrix.of fun sk i => Dd i (algebraMap T (Localization.Away h) (a sk.1 sk.2))
  let Cst : Matrix (Fin m) (Fin d) K := Matrix.of fun i l => al (CompatibilityTheory.MvPowerSeries.pderiv O l (φ (MvPowerSeries.X i)))
  have hLIax : LinearIndependent K (Um.map axB).row := by
    apply LinearIndependent.of_comp (Matrix.vecMulLinear Cst)
    have hfun : (Matrix.vecMulLinear Cst) ∘ (Um.map axB).row = Wv := by
      funext sk l
      show (∑ i, axB (Dd i (algebraMap T (Localization.Away h) (a sk.1 sk.2))) *
        al (CompatibilityTheory.MvPowerSeries.pderiv O l (φ (MvPowerSeries.X i)))) = al (CompatibilityTheory.MvPowerSeries.pderiv O l (ax (a sk.1 sk.2)))
      rw [claim2]
    rw [hfun]; exact hWv
  obtain ⟨cc, hcc⟩ := ArtinGaloisProofs.LogarithmicDerivation.exists_det (Um.map axB) hLIax
  have hdetB : (Um.submatrix id cc).det ≠ 0 := by
    intro h0
    apply hcc
    have : ((Um.map axB).submatrix id cc).det = axB ((Um.submatrix id cc).det) := by
      rw [RingHom.map_det]; rfl
    rw [this, h0, map_zero]
  have hdetK : ((Um.map eB).submatrix id cc).det ≠ 0 := by
    have : ((Um.map eB).submatrix id cc).det = eB ((Um.submatrix id cc).det) := by
      rw [RingHom.map_det]; rfl
    rw [this]
    exact fun h0 => hdetB (heBinj (h0.trans (map_zero _).symm))
  have hLIK : LinearIndependent Φ.𝕂 (Um.map eB).row := ArtinGaloisProofs.LogarithmicDerivation.linearIndependent_row_of_det_submatrix_ne_zero _ cc hdetK
  have hrow : ∀ sk : Fin 2 × Fin N, (Um.map eB).row sk = fun i => Φ.D i (Φ.eT (a sk.1 sk.2)) := by
    intro sk
    funext i
    show eB (Dd i (algebraMap T (Localization.Away h) (a sk.1 sk.2))) = _
    rw [← claim1, heB]
  let v : Fin m → Φ.𝕂 := fun i => Φ.D i (Φ.e x)
  have hspan : ∀ s : Fin 2, v ∈ Submodule.span Φ.𝕂 ((Um.map eB).row '' {sk | sk.1 = s}) := by
    intro s
    let Qs : Matrix (Fin (N + 1)) (Fin m) Φ.𝕂 :=
      Matrix.of fun k i => Φ.D i ((Fin.cons (Φ.e x) fun k => Φ.eT (a s k) : Fin (N + 1) → Φ.𝕂) k)
    have hnot : ¬ LinearIndependent Φ.𝕂 Qs.row := by
      intro hli
      obtain ⟨c, hc⟩ := ArtinGaloisProofs.LogarithmicDerivation.exists_det Qs hli
      exact hc (hw s c)
    have hQ : Qs.row = Fin.cons v (fun k => (Um.map eB).row (s, k)) := by
      funext k i
      refine Fin.cases ?_ (fun k => ?_) k
      · rfl
      · show Φ.D i ((Fin.cons (Φ.e x) fun k => Φ.eT (a s k) : Fin (N + 1) → Φ.𝕂) k.succ) =
          (Fin.cons v (fun k => (Um.map eB).row (s, k)) : Fin (N + 1) → Fin m → Φ.𝕂) k.succ i
        rw [Fin.cons_succ, Fin.cons_succ, hrow]
    rw [hQ, linearIndependent_finCons] at hnot
    have hli2 : LinearIndependent Φ.𝕂 (fun k => (Um.map eB).row (s, k)) :=
      hLIK.comp (fun k => (s, k)) (fun k k' hk => (Prod.mk.inj hk).2)
    have hv : v ∈ Submodule.span Φ.𝕂 (Set.range fun k => (Um.map eB).row (s, k)) := by
      by_contra hv; exact hnot ⟨hli2, hv⟩
    refine Submodule.span_mono ?_ hv
    rintro _ ⟨k, rfl⟩
    exact ⟨(s, k), rfl, rfl⟩
  have hdisj := hLIK.disjoint_span_image (s := {sk : Fin 2 × Fin N | sk.1 = 0}) (t := {sk | sk.1 = 1}) (by
    rw [Set.disjoint_left]
    intro sk h0 h1
    exact absurd ((show sk.1 = 0 from h0).symm.trans h1) (by decide))
  have hv0 : v = 0 := (Submodule.disjoint_def.1 hdisj) v (hspan 0) (hspan 1)
  have hD0 : ∀ i, Φ.D i (Φ.e x) = 0 := fun i => congrFun hv0 i
  refine ⟨hD0, ?_⟩
  rintro ⟨q, hqm, hq⟩
  let ιK : A →+* Φ.𝕂 := Φ.eT.comp (algebraMap A T)
  have hιK : ∀ a, ιK a = Φ.e (Φ.σ (toHat _ a)) := fun a => congrArg Φ.e (Φ.hσ.2 a).symm
  have hιKinj : Function.Injective ιK := heT.comp hinjAT
  let _ : Algebra T Φ.𝕂 := Φ.eT.toAlgebra
  let _ : Algebra A Φ.𝕂 := ιK.toAlgebra
  have : IsScalarTower A T Φ.𝕂 := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have hyT : IsIntegral T (Φ.e x) := ⟨q, hqm, by
    show Polynomial.eval₂ Φ.eT (Φ.e x) q = 0
    rw [show Φ.eT = Φ.e.comp (toHat 𝔓) from rfl, ← Polynomial.hom_eval₂, hq, map_zero]⟩
  have hyA : IsIntegral A (Φ.e x) := isIntegral_trans (Φ.e x) hyT
  have : Module.IsTorsionFree A Φ.𝕂 := Module.isTorsionFree_iff_algebraMap_injective.mpr hιKinj
  have hμm : (minpoly A (Φ.e x)).Monic := minpoly.monic hyA
  have hμ0 : Polynomial.aeval (Φ.e x) (minpoly A (Φ.e x)) = 0 := minpoly.aeval A (Φ.e x)
  have hDι : ∀ i a, Φ.D i (ιK a) = ιK (CompatibilityTheory.MvPowerSeries.pderiv O i a) := fun i a => by rw [hιK, hιK, Φ.ext]
  have hcoef : ∀ i k, CompatibilityTheory.MvPowerSeries.pderiv O i ((minpoly A (Φ.e x)).coeff k) = 0 := by
    intro i
    set μ := minpoly A (Φ.e x) with hμdef
    have hterm : ∀ k, Φ.D i (μ.coeff k • Φ.e x ^ k) = ιK (CompatibilityTheory.MvPowerSeries.pderiv O i (μ.coeff k)) * Φ.e x ^ k := by
      intro k
      rw [Algebra.smul_def, Derivation.leibniz, Derivation.leibniz_pow, hD0,
        show algebraMap A Φ.𝕂 (μ.coeff k) = ιK (μ.coeff k) from rfl, hDι]
      simp only [smul_zero, mul_zero, smul_eq_mul, zero_add]
      exact mul_comm _ _
    let μ' : Polynomial A := ∑ k : Fin μ.natDegree, Polynomial.C (CompatibilityTheory.MvPowerSeries.pderiv O i (μ.coeff k)) * Polynomial.X ^ (k : ℕ)
    have hev : Polynomial.aeval (Φ.e x) μ' = 0 := by
      have h1 : Φ.D i (Polynomial.aeval (Φ.e x) μ) = 0 := by rw [hμ0, map_zero]
      rw [Polynomial.aeval_eq_sum_range, map_sum, Finset.sum_range_succ, hterm, hμm.coeff_natDegree,
        Derivation.map_one_eq_zero, map_zero, zero_mul, add_zero] at h1
      · rw [← h1]
        simp only [μ', map_sum, map_mul, Polynomial.aeval_C, Polynomial.aeval_X_pow]
        rw [← Finset.sum_range (fun k => algebraMap A Φ.𝕂 (CompatibilityTheory.MvPowerSeries.pderiv O i (μ.coeff k)) * Φ.e x ^ k)]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [hterm]; rfl
    have hdvd : μ ∣ μ' := minpoly.isIntegrallyClosed_dvd hyA hev
    have hdeg : μ'.degree < μ.degree := by
      rw [Polynomial.degree_eq_natDegree hμm.ne_zero]
      exact Polynomial.degree_sum_fin_lt _
    have hμ'0 : μ' = 0 := Polynomial.eq_zero_of_dvd_of_degree_lt hdvd hdeg
    intro k
    rcases lt_trichotomy k μ.natDegree with hk | hk | hk
    · have := congrArg (fun q => q.coeff k) hμ'0
      simp only [μ', Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_zero] at this
      rw [Finset.sum_eq_single ⟨k, hk⟩ (fun j _ hj => if_neg (fun h => hj (Fin.ext h.symm))) (by simp)] at this
      simpa using this
    · rw [hk, hμm.coeff_natDegree, Derivation.map_one_eq_zero]
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt hk, map_zero]
  have hconst : ∀ k, (minpoly A (Φ.e x)).coeff k =
      MvPowerSeries.C (MvPowerSeries.constantCoeff ((minpoly A (Φ.e x)).coeff k)) :=
    fun k => ArtinGaloisProofs.LogarithmicDerivation.const_of_pderiv _ (fun i => hcoef i k)
  let μ₀ : Polynomial O := (minpoly A (Φ.e x)).map (MvPowerSeries.constantCoeff : MvPowerSeries (Fin m) O →+* O)
  have hμ₀ : μ₀.map (MvPowerSeries.C : O →+* MvPowerSeries (Fin m) O) = minpoly A (Φ.e x) := by
    ext k
    rw [Polynomial.coeff_map, Polynomial.coeff_map, ← hconst]
  refine ⟨μ₀, hμm.map _, ?_⟩
  apply Φ.inj
  rw [map_zero, Polynomial.hom_eval₂]
  have hcomp : Φ.e.comp ((toHat 𝔓).comp ((algebraMap (MvPowerSeries (Fin m) O) T).comp MvPowerSeries.C)) =
      ιK.comp MvPowerSeries.C := rfl
  rw [hcomp, ← Polynomial.eval₂_map, hμ₀]
  exact hμ0

end ArtinGalois.ReciprocityTheoremAssembly
