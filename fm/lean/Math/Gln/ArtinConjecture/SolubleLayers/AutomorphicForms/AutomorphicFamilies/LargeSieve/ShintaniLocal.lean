import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.SatakeIsomorphism.DoubleCosetSum
import Gln.Functoriality.SmallRank.HeckeAlgebras.SphericalRepresentations.CasselmanShalika
import Gln.Functoriality.SmallRank.LFunctions.GammaStability.KirillovInjectivity
noncomputable section
open NumberField IsDedekindDomain Matrix Finset MeasureTheory
open scoped Classical
open SymplecticTransfer AdelicSymplecticBasics WhittakerFunctionals LocalHarmonicAnalysis.GelfandKazhdan LocalHarmonicAnalysis.Sph ArtinGaloisProofs.a12_satake
namespace ArtinSoluble.X.Fr.LargeSieve₂.ShintaniFormula₃
variable {F : Type} [Field F] [NumberField F] {n : ℕ} {v : RamanujanSelberg.Pl F} {ψ : AddChar (Fv F v) Circle} {W : GL (Fin n) (Fv F v) → ℂ} {y : Fin n → ℂ}

variable (ψ W) in
structure IsSphericalWhittaker : Prop where
  rk : IsRightIntegralInvariant₃ W
  left : ∀ u, UniT u → ∀ g, W (u * g) = ψ (supA u.val) * W g

lemma dec (g : GL (Fin n) (Fv F v)) : ∃ u μ k, UniT u ∧ k ∈ IntegralGLSubgroup v (Fin n) ∧ g = u * tμ n v μ * k := by
  obtain ⟨u, μ, k, h⟩ := iwasawa_GL g; exact ⟨u, μ, k, by tauto⟩

lemma exists_val (hψ : Unram v ψ) (g : GL (Fin n) (Fv F v)) : ∃ (a : ℂ) (μ : Fin n → ℤ), Antitone μ ∧ ∀ W, IsSphericalWhittaker ψ W → W g = a * W (tμ n v μ) := by
  obtain ⟨u, μ, k, hu, hk, rfl⟩ := dec g
  by_cases hμ : Antitone μ
  · exact ⟨_, μ, hμ, fun W h => (h.rk _ _ hk).trans (h.left _ hu _)⟩
  refine ⟨0, 0, antitone_const, fun W h => ?_⟩
  obtain ⟨a, b, e, l⟩ := not_anti hμ
  obtain ⟨x, hx, h1⟩ := hψ.2
  have ab : a < b := by show (a : ℕ) < b; omega
  have t := h.left _ (unitriangular_transvection ab x) (tμ n v μ)
  rw [tv_mul_torus_eq_torus_mul_tv, h.rk _ _ (tv_mem_NO ab (small_c hx (by omega))).2, supA_tv_eq_ite_mul, if_pos e, one_mul] at t
  rw [h.rk _ _ hk, h.left _ hu, eq_zero_of_mul_eq_self_left (fun e => h1 (Circle.ext e)) t.symm]; simp

lemma isSphericalWhittaker_of_isCasselmanShalika (h : IsCasselmanShalika ψ y W) : IsSphericalWhittaker ψ W := by
  refine ⟨fun g a ha => ?_, fun a ha g => ?_⟩ <;> obtain ⟨u, μ, k, hu, hk, rfl⟩ := dec g
  · rw [mul_assoc, h _ _ _ (mul_mem hk ha) hu, h _ _ _ hk hu]
  rw [← mul_assoc, ← mul_assoc, h _ _ _ hk (ha.mul hu), h _ _ _ hk hu, superdiagonalSum_mul ha hu, ψ.map_add_eq_mul, Circle.coe_mul, mul_assoc]

lemma cs_val (h : IsCasselmanShalika ψ y W) (μ) : W (tμ n v μ) = δnh v μ * dominantSchur μ y := by simpa [dominantSchur] using h 1 μ 1 (one_mem _) .one

set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 800000 in
lemma cs_eig (hψ : Unram v ψ) (h0 : ∀ i, y i ≠ 0) (h : IsCasselmanShalika ψ y W) (T g) :
    ∫ k : IntegralGLSubgroup v (Fin n), W (g * (k * tμ n v (ind T))) ∂normalizedHaar _ Set.univ = HeckeFormulaConstant v T * es T.card y * W g := by
  obtain ⟨a, ν, hν, e⟩ := exists_val hψ g
  have w := isSphericalWhittaker_of_isCasselmanShalika h
  refine (e (fun g => ∫ k : IntegralGLSubgroup v (Fin n), W (g * (k * tμ n v (ind T))) ∂normalizedHaar _ Set.univ)
    ⟨fun g k m => ?_, fun u m g => by simp only [mul_assoc, w.left u m, integral_const_mul]⟩).trans ?_
  · have := UnitarySimilitudeShimura.HeckePolynomialTransfer.compactSpace_integralGL₃ (v := v) (n := n)
    have := (show (normalizedHaar (IntegralGLSubgroup v (Fin n)) Set.univ).IsHaarMeasure by first | exact haarN_univ_haar | infer_instance).2
    simpa only [Subgroup.coe_mul, mul_assoc] using integral_mul_left_eq_self (μ := normalizedHaar _ Set.univ) (fun k : IntegralGLSubgroup v (Fin n) => W (g * (k * tμ n v (ind T)))) ⟨k, m⟩
  rw [integral_eq_CT_mul_sum_powersetCard T (fun x => W (tμ n v ν * x)) (fun k hk g => by rw [← mul_assoc, w.rk _ k hk]) fun u hu S => by
    rw [show tμ n v ν * (u * tμ n v (ind S)) = tμ n v ν * u * (tμ n v ν)⁻¹ * (tμ n v ν * tμ n v (ind S)) by group,
      w.left _ (conj_mem_sphericalWhittakerSubgroup hν hu).1, addChar_supA_eq_one_of_unram hψ (conj_mem_sphericalWhittakerSubgroup hν hu)]; simp]
  have s (μ) : ((δnh v μ)⁻¹ : ℝ) * W (tμ n v ν * tμ n v μ) = δnh v ν * dominantSchur (ν + μ) y := by
    have := Complex.ofReal_ne_zero.2 (δnh_pos (v := v) μ).ne'
    rw [← tμ_add, cs_val h, δnh_add]; push_cast; field_simp
  simp only [s, ← Finset.mul_sum, ← pieri hν h0, e W w, cs_val h]; ring

lemma cs_sum (hψ : Unram v ψ) (h0 : ∀ i, y i ≠ 0) (h : IsCasselmanShalika ψ y W) {g J} (hJ : DefiniteUnitaryGroup.IsReps (IntegralGLSubgroup v (Fin n)) g J) : ∑ j ∈ J, W j = ∑ j ∈ J, iwasawaSphericalFunction y j := by
  have w := isSphericalWhittaker_of_isCasselmanShalika h
  have s1 : iwasawaSphericalFunction (v := v) y 1 = 1 := iwasawaSphericalFunction_of_integral (one_mem _)
  have w1 : W 1 = 1 := by
    simpa [δnh_zero, dominantSchur, show schur (0 : Fin n → ℤ) y = 1 from schur_zero y, show Antitone (0 : Fin n → ℤ) from antitone_const] using cs_val h 0
  obtain rfl | _ := eq_zero_or_neZero n
  · exact sum_congr rfl fun j _ => by rw [Subsingleton.elim j 1, s1, w1]
  have s := isHeckeEigenfunction_sphericalFunction (v := v) h0
  have u := ArtinGaloisProofs.a12_satake.uniq (cc_ne h0) (Φ₁ := W) ⟨w.rk, fun r le J m x => by
    have e := s.2 r le J m 1
    simp only [one_mul, s1, mul_one] at e
    rw [← e, fib' s.1 m, fib' (Φ := fun a => W (x * a)) (fun g k m => by simp only [← mul_assoc, w.rk _ k m]) m]
    simp only [ArtinGaloisProofs.a12_satake.avg, cs_eig hψ h0 h, (isPhi_iwasawaSphericalFunction y).hecke, mul_assoc]⟩ s g
  rw [s1, w1, one_mul, one_mul] at u
  rw [fib' w.rk hJ, fib' s.1 hJ, u]

theorem loc (hψ : Unram v ψ) (w : IsSphericalWhittaker ψ W) {l : Fin n → ℤ} (hl : Antitone l) {ι : Type} {s : Finset ι} {c : ι → ℂ} {g : ι → GL (Fin n) (Fv F v)} {J : ι → Finset _}
    (hJ : ∀ i, DefiniteUnitaryGroup.IsReps (IntegralGLSubgroup v (Fin n)) (g i) (J i))
    (H : ∀ t : Fin n → ℂ, (∀ b, t b ≠ 0) → ArtinGalois.AutomorphicAnalyticInputs.weylNumeratorGL l t = (∑ i ∈ s, c i * ArtinGalois.AutomorphicAnalyticInputs.sphericalHeckeEigenvalue₂ v t (g i)) * ArtinGalois.AutomorphicAnalyticInputs.weylNumeratorGL 0 t) :
    ∑ i ∈ s, c i * ∑ j ∈ J i, W j = ArtinGalois.AutomorphicAnalyticInputs.dl v (-1 / 2) l * W (tμ n v l) := by
  have d0 (μ : Fin n → ℤ) := Complex.ofReal_ne_zero.2 (δnh_pos (v := v) μ).ne'
  rw [show ArtinGalois.AutomorphicAnalyticInputs.dl v (-1 / 2) l = (δnh v l : ℂ)⁻¹ by
    rw [← ArtinGaloisProofs.a12_satake.modulusCharacter_half_eq, ArtinGalois.AutomorphicAnalyticInputs.dl, ArtinGalois.AutomorphicAnalyticInputs.dl, ← Complex.ofReal_inv, ← Real.rpow_neg (x := RamanujanSelberg.q v) (Nat.cast_nonneg _), neg_div, neg_mul]]
  obtain ⟨a, m, e⟩ : ∃ a ∈ Finsupp.supported ℂ ℂ {μ : Fin n → ℤ | Antitone μ}, ∀ W, IsSphericalWhittaker ψ W →
      Finsupp.linearCombination ℂ (fun μ => W (tμ n v μ)) a = ∑ i ∈ s, c i * ∑ j ∈ J i, W j - (δnh v l : ℂ)⁻¹ * W (tμ n v l) := by
    choose a μ hμ e using exists_val (n := n) hψ
    exact ⟨∑ i ∈ s, c i • ∑ j ∈ J i, Finsupp.single (μ j) (a j) - Finsupp.single l (δnh v l : ℂ)⁻¹,
      sub_mem (Submodule.sum_smul_mem _ _ fun i _ => sum_mem fun j _ => Finsupp.single_mem_supported _ _ (hμ j)) (Finsupp.single_mem_supported _ _ hl),
      fun W w => by simp [← e _ W w]⟩
  have z := BaseChangeAndInduction.S1.schur_ind (S := a.support) (fun μ => a μ * δnh v μ) (fun _ h => m h) fun y => by
    have h0 (i) := (y i).coe_ne_zero
    obtain ⟨W, h⟩ := exists_isCasselmanShalika hψ fun i => (y i : ℂ)
    refine Eq.trans ?_ ((e W (isSphericalWhittaker_of_isCasselmanShalika h)).trans (sub_eq_zero.2 ?_))
    · rw [Finsupp.linearCombination_apply]; exact sum_congr rfl fun μ k => by simp [cs_val h, dominantSchur, show Antitone μ from m k, mul_assoc]
    simp only [cs_sum hψ h0 h (hJ _)]; rw [cs_val h, inv_mul_cancel_left₀ (d0 l), dominantSchur, if_pos hl]
    refine by_generic h0 (f := fun y => ∑ i ∈ s, c i * ∑ j ∈ J i, iwasawaSphericalFunction y j) (g := schur l) (tendsto_finsetSum _ fun i _ => .const_mul _ (tendsto_finsetSum _ fun j _ =>
      .const_mul _ (tendsto_finset_prod _ fun b _ => ((continuous_apply b).tendsto _).zpow₀ _ (.inl (h0 b))))) (schur_cont l h0) fun y inj h0 => ?_
    obtain ⟨a, b⟩ := schur_alt inj h0
    have e (l : Fin n → ℤ) : ArtinGalois.AutomorphicAnalyticInputs.weylNumeratorGL l y = alt (fun i => l i + (n - 1 - i)) y := by
      simp only [ArtinGalois.AutomorphicAnalyticInputs.weylNumeratorGL, add_sub_assoc]; first | rfl | exact (det_transpose _).symm
    exact mul_right_cancel₀ a (by simpa only [b l hl, e, heckeEigenvalue_eq_sum_sphericalFunction _ _ _ (hJ _), Pi.zero_apply, zero_add] using (H y h0).symm)
  rw [← sub_eq_zero, ← e W w, Finsupp.linearCombination_apply]
  exact sum_eq_zero fun μ h => smul_eq_zero_of_left ((mul_eq_zero_iff_right (d0 μ)).1 (z μ h)) _
end ArtinSoluble.X.Fr.LargeSieve₂.ShintaniFormula₃
