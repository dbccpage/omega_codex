import Gln.ArtinConjecture.GaloisFields.PadicGroups.SupercuspidalTestFunctions.Periods
import Gln.ArtinConjecture.GaloisFields.PadicGroups.KirillovModel.CellSupport
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.Genericity.TwistedCharacter
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.Duality.SelfDual
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain Matrix Filter Topology
open scoped ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.WhittakerKirillovProducts
open SymplecticTransfer AdelicSymplecticBasics SymplecticTransfer.G1 WhittakerFunctionals

variable {x : LocalCorrespondence.LF} {m : ℕ}

theorem dG_eq_E (h : x.G m) : ArtinGaloisProofs.SupercuspidalFixedPlace.dG h = ArtinGaloisProofs.KirillovCellSupport.E x m h := by
  apply Units.ext
  rw [ArtinGaloisProofs.SupercuspidalFixedPlace.blockEmbedding_val₃]
  refine Matrix.ext fun i j => ?_
  rw [ArtinGaloisProofs.KirillovCellSupport.E, LocalHarmonicAnalysis.MirabolicRankinSelberg.emb_val, LocalHarmonicAnalysis.MirabolicRankinSelberg.upperLeftEmbedMatrix_apply, ArtinGalois.EllipticWhittakerLocal.QL.d1, Matrix.of_apply, Matrix.one_apply]
  split_ifs <;> first | rfl | omega

theorem cs_delta {ψ : AddChar x.K Circle} {J : Subgroup (x.G (m + 1))} (hK : J ≤ IntegralGLSubgroup x.v (Fin (m + 1)))
    {σ : LocalCorrespondence.Irr x (m + 1)} {W : x.G (m + 1) → ℂ} (hW : W ∈ σ.Wh ψ) (hD : ArtinGaloisProofs.SupercuspidalFixedPlace.Dl ψ J W) :
    LocalHarmonicAnalysis.Ja.HasCompactSupportModN (v := x.v) fun h : x.G m => W (ArtinGaloisProofs.SupercuspidalFixedPlace.dG h) := by
  refine ⟨(ArtinGaloisProofs.SupercuspidalFixedPlace.isLocallyConstant_of_mem_whittakerModel hW).continuous.comp ArtinGaloisProofs.SupercuspidalFixedPlace.continuous_blockEmbedding₃,
    (Set.finite_singleton (0 : Fin m → ℤ)).subset ?_⟩
  rintro μ ⟨k, hk, hne⟩
  obtain ⟨u, hu, hj⟩ := (hD _ (ArtinGaloisProofs.SupercuspidalFixedPlace.eA_vecMul_dG_eq_self _)).2 hne
  rw [dG_eq_E, map_mul, ArtinGaloisProofs.KirillovCellSupport.E, LocalHarmonicAnalysis.MirabolicRankinSelberg.emb_t] at hj
  have hk' := LocalHarmonicAnalysis.MirabolicRankinSelberg.emb_K m.le_succ hk
  have key : 1 * tμ (m + 1) x.v (LocalHarmonicAnalysis.MirabolicRankinSelberg.ext (m + 1) μ) * LocalHarmonicAnalysis.MirabolicRankinSelberg.emb m.le_succ k =
      u * tμ (m + 1) x.v 0 * (u⁻¹ * (tμ (m + 1) x.v (LocalHarmonicAnalysis.MirabolicRankinSelberg.ext (m + 1) μ) * LocalHarmonicAnalysis.MirabolicRankinSelberg.emb m.le_succ k)) := by
    rw [tμ_zero]; group
  have e := iwasawa_unique UniT.one hu hk' (hK hj) key
  show μ = 0
  funext i
  have := congrFun e (Fin.castSucc i)
  simpa [LocalHarmonicAnalysis.MirabolicRankinSelberg.ext] using this

theorem pt_delta {ψ : AddChar x.K Circle} {J : Subgroup (x.G (m + 1))} {σ σ' : LocalCorrespondence.Irr x (m + 1)}
    {W Y : x.G (m + 1) → ℂ} (hW : W ∈ σ.Wh ψ) (hD : ArtinGaloisProofs.SupercuspidalFixedPlace.Dl ψ J W) (hY : Y ∈ σ'.Wh ψ)
    (hJ : ∀ j ∈ J, Y j = Y 1) (h : x.G m) :
    Y (ArtinGaloisProofs.SupercuspidalFixedPlace.dG h) * conj (W (ArtinGaloisProofs.SupercuspidalFixedPlace.dG h)) =
      Y 1 * (W (ArtinGaloisProofs.SupercuspidalFixedPlace.dG h) * conj (W (ArtinGaloisProofs.SupercuspidalFixedPlace.dG h))) := by
  by_cases h0 : W (ArtinGaloisProofs.SupercuspidalFixedPlace.dG h) = 0
  · simp [h0]
  obtain ⟨u, hu, hj⟩ := (hD _ (ArtinGaloisProofs.SupercuspidalFixedPlace.eA_vecMul_dG_eq_self h)).2 h0
  have ue : ∀ u : x.G (m + 1), UniT u → eA (m + 1) _ ᵥ* u.val = eA (m + 1) _ := fun u hu => by
    funext j
    induction j using Fin.lastCases with
    | last => simp [eA, vecMul, dotProduct, Fin.sum_univ_castSucc, (Fin.is_lt _).ne, hu _ _ le_rfl]
    | cast i => simp [eA, vecMul, dotProduct, Fin.sum_univ_castSucc, (Fin.is_lt _).ne,
        hu (Fin.last m) i.castSucc (Fin.le_last _), (Fin.castSucc_lt_last i).ne']
  have he : eA (m + 1) _ ᵥ* (u⁻¹ * ArtinGaloisProofs.SupercuspidalFixedPlace.dG h).val = eA (m + 1) _ := by
    rw [Units.val_mul, ← vecMul_vecMul, ue _ hu.inv, ArtinGaloisProofs.SupercuspidalFixedPlace.eA_vecMul_dG_eq_self]
  have hW1 : W (u⁻¹ * ArtinGaloisProofs.SupercuspidalFixedPlace.dG h) = 1 := (hD _ he).1 hj
  have hWv : W (ArtinGaloisProofs.SupercuspidalFixedPlace.dG h) = (ψ (supA u.val) : ℂ) := by
    rw [← mul_inv_cancel_left u (ArtinGaloisProofs.SupercuspidalFixedPlace.dG h), ArtinGaloisProofs.SupercuspidalFixedPlace.whittaker_unitriangular_mul₂ hW hu, hW1, mul_one]
  have hYv : Y (ArtinGaloisProofs.SupercuspidalFixedPlace.dG h) = (ψ (supA u.val) : ℂ) * Y 1 := by
    rw [← mul_inv_cancel_left u (ArtinGaloisProofs.SupercuspidalFixedPlace.dG h), ArtinGaloisProofs.SupercuspidalFixedPlace.whittaker_unitriangular_mul₂ hY hu, hJ _ hj]
  rw [hYv, hWv]
  ring

theorem exists_whittaker_eq_on_principalCongruenceSubgroup {n : ℕ} {σ : LocalCorrespondence.Irr x n} {ψ : AddChar x.K Circle} {Y : x.G n → ℂ} (hY : Y ∈ σ.Wh ψ) :
    ∃ l : ℕ, ∀ j ∈ PrincipalCongruenceSubgroupGL x.v (Fin n) l, Y j = Y 1 := by
  obtain ⟨V, hV, e⟩ := ArtinGaloisProofs.SupercuspidalFixedPlace.whittaker_right_invariant_nhds_one hY
  obtain ⟨l, -, hl⟩ := (principalCongruenceSubgroupGL_basis (v := x.v) (ι := Fin n)).mem_iff.1 hV
  exact ⟨l, fun j hj => by simpa using e 1 j (hl hj)⟩

theorem kirillovProduct_zero_left (D : LocalCorrespondence.Ms x) (Y : x.G (m + 1) → ℂ) : ArtinGalois.EllipticWhittakerLocal.kirD D (fun _ => 0) Y = 0 := by
  obtain ⟨κ, -, hκ⟩ := ArtinGaloisProofs.SupercuspidalFixedPlace.kirillovForm_eq_mul_unipotentQuotientIntegral D m
  have e : (fun h : x.G m => (fun _ : x.G (m + 1) => (0 : ℂ)) (ArtinGaloisProofs.SupercuspidalFixedPlace.dG h) *
      conj (Y (ArtinGaloisProofs.SupercuspidalFixedPlace.dG h))) = fun h => (0 : ℂ) * conj (Y (ArtinGaloisProofs.SupercuspidalFixedPlace.dG h)) := by
    funext h; rfl
  rw [hκ, e, ArtinGaloisProofs.SupercuspidalFixedPlace.intN_mul]
  ring

theorem core (D : LocalCorrespondence.Ms x) {ψ : AddChar x.K Circle} (hc : Continuous ψ) (hψ : ψ ≠ 1) {σ : LocalCorrespondence.Irr x (m + 1)}
    {Z Z' : x.G (m + 1) → ℂ} (hZ : Z ∈ σ.Wh ψ) (hZ' : Z' ∈ σ.Wh ψ) :
    ∃ W ∈ σ.Wh ψ, ∃ c : ℂ, c ≠ 0 ∧ ArtinGalois.EllipticWhittakerLocal.kirD D Z W = c * Z 1 ∧ ArtinGalois.EllipticWhittakerLocal.kirD D Z' W = c * Z' 1 := by
  obtain ⟨κ, κ0, hκ⟩ := ArtinGaloisProofs.SupercuspidalFixedPlace.kirillovForm_eq_mul_unipotentQuotientIntegral D m
  by_cases hg : σ.Generic
  · obtain ⟨J, hJo, hJK, hJψ⟩ := ArtinGaloisProofs.SupercuspidalFixedPlace.exists_J hc hψ (m + 1)
    obtain ⟨l, hl⟩ := exists_whittaker_eq_on_principalCongruenceSubgroup hZ
    obtain ⟨l', hl'⟩ := exists_whittaker_eq_on_principalCongruenceSubgroup hZ'
    let J' : Subgroup (x.G (m + 1)) := J ⊓ PrincipalCongruenceSubgroupGL x.v (Fin (m + 1)) (max l l')
    have hJ'o : IsOpen (J' : Set (x.G (m + 1))) := hJo.inter (principalCongruenceSubgroupGL_open _)
    have hJ'K : J' ≤ IntegralGLSubgroup x.v (Fin (m + 1)) := fun j hj => hJK hj.1
    have hJ'ψ : ∀ u ∈ J', ψ (supA u.val) = 1 := fun u hu => hJψ u hu.1
    obtain ⟨W, hW, hD, hW1⟩ := ArtinGaloisProofs.SupercuspidalFixedPlace.delta hg hc hψ hJ'o hJ'K hJ'ψ
    have iZ : ∀ j ∈ J', Z j = Z 1 := fun j hj =>
      hl j (principalCongruenceSubgroupGL_anti (v := x.v) (ι := Fin (m + 1)) (le_max_left l l') hj.2)
    have iZ' : ∀ j ∈ J', Z' j = Z' 1 := fun j hj =>
      hl' j (principalCongruenceSubgroupGL_anti (v := x.v) (ι := Fin (m + 1)) (le_max_right l l') hj.2)
    have I0 : (AutomorphicRepresentationsGL.intN (v := x.v) fun h : x.G m =>
        W (ArtinGaloisProofs.SupercuspidalFixedPlace.dG h) * conj (W (ArtinGaloisProofs.SupercuspidalFixedPlace.dG h))) ≠ 0 :=
      LocalHarmonicAnalysis.Ja.integralModUnipotent_mul_conj_ne_zero (cs_delta hJ'K hW hD) (by
        show W (ArtinGaloisProofs.SupercuspidalFixedPlace.dG 1) ≠ 0
        rw [map_one, hW1]
        exact one_ne_zero)
    have key : ∀ Y ∈ σ.Wh ψ, (∀ j ∈ J', Y j = Y 1) → ArtinGalois.EllipticWhittakerLocal.kirD D Y W =
        κ * (AutomorphicRepresentationsGL.intN (v := x.v) fun h : x.G m =>
          W (ArtinGaloisProofs.SupercuspidalFixedPlace.dG h) * conj (W (ArtinGaloisProofs.SupercuspidalFixedPlace.dG h))) * Y 1 := fun Y hY hJ => by
      rw [hκ, funext (pt_delta hW hD hY hJ), ArtinGaloisProofs.SupercuspidalFixedPlace.intN_mul]
      ring
    exact ⟨W, hW, _, mul_ne_zero κ0 I0, key Z hZ iZ, key Z' hZ' iZ'⟩
  · have h0 : ∀ Y ∈ σ.Wh ψ, Y = fun _ => 0 := fun Y hY => by
      by_contra hne
      exact hg fun ψ' hc' hne' => by
        obtain ⟨a, ha, rfl⟩ := ArtinGalois.F3G.selfDual_holds x ψ ψ' hc hψ hc' hne'
        exact ArtinGalois.F3G.genTwist_holds x (m + 1) σ ψ a ha ⟨Y, hY, hne⟩
    refine ⟨Z, hZ, 1, one_ne_zero, ?_, ?_⟩
    · rw [h0 Z hZ, kirillovProduct_zero_left]
      simp
    · rw [h0 Z' hZ', kirillovProduct_zero_left]
      simp

end ArtinGaloisProofs.WhittakerKirillovProducts
