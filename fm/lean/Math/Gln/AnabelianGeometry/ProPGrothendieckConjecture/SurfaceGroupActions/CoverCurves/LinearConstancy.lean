import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalLayerStatements
import Gln.ForMathlib.Compatibility.MemLp

noncomputable section
namespace ProPGrothendieck.NodalCurveReduction
open Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionLimitTower.J
open scoped Pointwise

theorem norm_prime_padicComplex₁₃ (p : ℕ) [Fact p.Prime] : ‖(p : ℂ_[p])‖ = (p : ℝ)⁻¹ := by
  rw [← Padic.norm_p, ← PadicComplex.norm_extends']
  simp

theorem padicComplex_uncountable (p : ℕ) [Fact p.Prime] : Uncountable ℂ_[p] :=
  Cardinal.aleph0_lt_mk_iff.1 (Cardinal.aleph0_lt_continuum.trans_le (continuum_le_cardinal_of_nontriviallyNormedField ℂ_[p]))

theorem lcs_fin (J : Type) [Fintype J] (r : ℕ) :
    {m : J ⊕ J →₀ ℕ | Finsupp.weight (Sum.elim (fun _ => ((1, 0) : ℕ × ℕ)) fun _ => (0, 1)) m = (r, r)}.Finite := by
  refine (Finsupp.finite_of_degree_le (r + r)).subset fun m hm => ?_
  simp only [Set.mem_setOf_eq] at hm ⊢
  rw [Finsupp.weight_eq_sum] at hm
  rw [Finsupp.degree_eq_sum]
  have h1 := congrArg Prod.fst hm
  have h2 := congrArg Prod.snd hm
  simp [Prod.fst_sum, Prod.snd_sum] at h1 h2
  simp [h1, h2]

theorem lcs_lp {C k I J : Type} [NormedField C] [NormedField k] [Algebra C k] [Fintype J] (U : Ultrafilter I) (l : (I → C) → k) (hl : SurfaceActionLimitTower.A.Chr U l)
    (F : I → MvPolynomial (J ⊕ J) C) (r : ℕ) (hb : ∀ i, IsSymmetricBihomogeneous r (F i)) (h1 : ∀ i e, ‖(F i).coeff e‖ ≤ 1) (h2 : ∀ i, ∃ e, ‖(F i).coeff e‖ = 1) :
    ∃ F', IsPolynomialLimit U l F F' := by
  classical
  have hf := lcs_fin J r
  have hB : ∀ m, SurfaceActionLimitTower.A.Bd U fun i => (F i).coeff m := fun m => ⟨1, Eventually.of_forall fun i => h1 i m⟩
  have hc : ∀ m, l (fun i => (F i).coeff m) = (∑ m ∈ hf.toFinset, MvPolynomial.monomial m (l fun i => (F i).coeff m)).coeff m := by
    intro m
    simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, Finset.sum_ite_eq', Set.Finite.mem_toFinset]
    split_ifs with hm
    · rfl
    · have : (fun i => (F i).coeff m) = fun _ => 0 := funext fun i => by
        by_contra hne
        exact hm ((hb i).2.1 hne)
      rw [this, hl.2.1, map_zero]
  refine ⟨_, fun h0 => ?_, fun m => ⟨hB m, hc m⟩⟩
  have : ∀ᶠ i in (U : Filter I), ∃ m ∈ {m : J ⊕ J →₀ ℕ | Finsupp.weight (Sum.elim (fun _ => ((1, 0) : ℕ × ℕ)) fun _ => (0, 1)) m = (r, r)}, ‖(F i).coeff m‖ = 1 :=
    Eventually.of_forall fun i => by
      obtain ⟨e, he⟩ := h2 i
      exact ⟨e, (hb i).2.1 (by intro h; simp [h] at he), he⟩
  obtain ⟨m, -, hm⟩ := (Ultrafilter.eventually_exists_mem_iff hf).1 this
  have ht := (hl.2.2 _ _ (hB m) (hB m)).2.2
  rw [hc, h0] at ht
  have := tendsto_nhds_unique ht (tendsto_const_nhds.congr' (hm.mono fun i h => h.symm))
  simp at this

theorem span_image_ls_eq_ls {C k E I J : Type} [NormedField C] [NormedField k] [NormedField E] (U : Ultrafilter I) (l : (I → C) → k) (χ : (I → C) → E) (e : k →+* E)
    (he : ∀ f, SurfaceActionLimitTower.A.Bd U f → e (l f) = χ f) (Φ : I → Submodule C (J → C)) :
    Submodule.span E ((e ∘ ·) '' (ls U l Φ : Set (J → k))) = ls U χ Φ := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨w, hw, rfl⟩
    induction hw using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨v, hv, hj⟩ := hw
      exact Submodule.subset_span ⟨v, hv, fun j => ⟨(hj j).1, by rw [← he _ (hj j).1, (hj j).2]; rfl⟩⟩
    | zero =>
      have : (e ∘ (0 : J → k)) = 0 := by ext; simp
      simp only [this, SetLike.mem_coe]; exact zero_mem _
    | add a b _ _ ha hb =>
      have : (e ∘ (a + b)) = e ∘ a + e ∘ b := by ext; simp
      simp only [this, SetLike.mem_coe]; exact add_mem ha hb
    | smul c a _ ha =>
      have : (e ∘ (c • a)) = e c • (e ∘ a) := by ext; simp
      simp only [this, SetLike.mem_coe]; exact Submodule.smul_mem _ _ ha
  · refine Submodule.span_mono ?_
    rintro w ⟨v, hv, hj⟩
    exact ⟨fun j => l (v · j), Submodule.subset_span ⟨v, hv, fun j => ⟨(hj j).1, rfl⟩⟩, funext fun j => by
      simp only [Function.comp]; rw [he _ (hj j).1, (hj j).2]⟩

theorem lcs_half (hST : SurfaceActionLimitTower.A.ST) (hE : SeriesGrowthTranscendence.UltrafilterLimitEmbedding) (hG : NodalCurveLimits) (p : ℕ) [Fact p.Prime] [Algebra SeriesGrowthTranscendence.Ab ℂ_[p]] (h : ℕ) (Γ E I : Type) [Group Γ] [NormedField E] [Algebra ℂ_[p] E]
    [Algebra SeriesGrowthTranscendence.Ab E] [IsScalarTower SeriesGrowthTranscendence.Ab ℂ_[p] E] (U : Ultrafilter I) (χ : (I → ℂ_[p]) → E) (hχ : SurfaceActionLimitTower.A.Chr U χ) (X : I → NodalCurve (Qb p)) (B : I → Finset (Qb p))
    (y : ∀ i, (X i).Pt → Ix h → ℂ_[p]) (Φ : I → (Ix h → SeriesGrowthTranscendence.Ab) → Submodule ℂ_[p] (Ix h → ℂ_[p])) (b : ℝ) (n : ℕ) (hD : HasTwoElementaryLayers p Γ (2 * h - 2)) (A : ∀ i, (X i).Ac Γ)
    (hX : ∀ i, (X i).IsAdmissibleNodalCurve (B i) h ∧ (X i).NodalCurveSizeCondition (B i) n ∧ Pf p (algebraMap (Qb p) ℂ_[p]) (X i) (B i) (y i) (Φ i) b ∧ Dim p (Φ i))
    (F : I → MvPolynomial (Ix h ⊕ Ix h) ℂ_[p]) (hF : ∀ i, DoubledVariablePolynomialCondition (X i) (B i) (y i) (F i)) (h1 : ∀ i e, ‖(F i).coeff e‖ ≤ 1) (h2 : ∀ i, ∃ e, ‖(F i).coeff e‖ = 1) :
    ∃ (k : Type) (_ : NormedField k) (_ : CharZero k) (_ : Algebra SeriesGrowthTranscendence.Ab k) (e : k →ₐ[SeriesGrowthTranscendence.Ab] E) (Ψ : (Ix h → SeriesGrowthTranscendence.Ab) → Submodule k (Ix h → k)) (s : ℕ) (c : Fin s → AffineCurveWithVectorField k h) (N : _)
      (F' : MvPolynomial (Ix h ⊕ Ix h) k), (∀ x, ‖e x‖ = ‖x‖) ∧ Uncountable k ∧ Sat k ∧ CurvesCarryingRows p Ψ c N ∧ IsLimitOfChowForms F' (FormZeroSet c) ∧ (∀ m, e (F'.coeff m) = χ fun i => (F i).coeff m) ∧
      ∀ ζ, Submodule.span E ((e ∘ ·) '' (Ψ ζ : Set (Ix h → k))) = ls U χ (Φ · ζ) := by
  obtain ⟨k, i1, i2, i3, i4, i5, l, hl, hs, hu⟩ := hST p ℂ_[p] (norm_prime_padicComplex₁₃ p) I U hχ.1
  obtain ⟨e, hi, he⟩ := hu E χ hχ
  obtain ⟨ν, hν⟩ := hχ.1
  haveI : CharZero k := charZero_of_injective_algebraMap (algebraMap ℂ_[p] k).injective
  letI : Algebra SeriesGrowthTranscendence.Ab k := ((algebraMap ℂ_[p] k).comp (algebraMap SeriesGrowthTranscendence.Ab ℂ_[p])).toAlgebra
  haveI : IsScalarTower SeriesGrowthTranscendence.Ab ℂ_[p] k := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hL : IsStandardPartMap U l := ⟨fun a b ha hb => (hl.2.2 a b ha hb).1, fun a b ha hb => (hl.2.2 a b ha hb).2.1, fun a ha => (hl.2.2 a a ha ha).2.2, hs⟩
  have hj : Isometry (algebraMap (Qb p) ℂ_[p]) := AddMonoidHomClass.isometry_of_norm _ (PadicComplex.norm_extends p)
  obtain ⟨s, c, N, hm, hc⟩ := hG p h ℂ_[p] Fact.out (norm_prime_padicComplex₁₃ p) I (Qb p) k Γ (algebraMap (Qb p) ℂ_[p]) U l ν X B y Φ b n hj UniformSpace.Completion.denseRange_coe hL hν
    (fun x => hl.2.1 _) hD A hX
  obtain ⟨F', hp⟩ := lcs_lp U l hl F _ (fun i => (hF i).1.1) h1 h2
  haveI := padicComplex_uncountable p
  refine ⟨k, i1, inferInstance, inferInstance, e.restrictScalars SeriesGrowthTranscendence.Ab, _, s, c, N, F', fun x => hi.norm_map_of_map_zero (map_zero e) x,
    (algebraMap ℂ_[p] k).injective.uncountable, hE I ℂ_[p] k U l ν hL hν, hm, hc F F' hF hp, fun m => ?_, fun ζ => span_image_ls_eq_ls U l χ (e : k →+* E) he _⟩
  (first | (unfold MvPolynomial.coeff at *; (rw [← (hp.2 m).2])) | ((repeat rewrite [← MvPolynomial.coeff]); (rw [← (hp.2 m).2])) | ((first | rewrite [← (hp.2 m).2] | (unfold MvPolynomial.coeff; rewrite [← (hp.2 m).2]) | ((repeat rewrite [← MvPolynomial.coeff]); rewrite [← (hp.2 m).2]) | (have hh_ := (hp.2 m).2; unfold MvPolynomial.coeff at hh_; (try unfold MvPolynomial.coeff); rewrite [← hh_]; clear hh_) | (have hh_ := @(hp.2 m).2; unfold MvPolynomial.coeff at hh_; (try unfold MvPolynomial.coeff); rewrite [← hh_]; clear hh_) | erw [← (hp.2 m).2] | simp only [← (hp.2 m).2] | skip); (try with_reducible rfl)))
  exact he _ (hp.2 m).1

theorem lcs_of_nodalCurveLimits_chowFormLinearFactors : SurfaceActionLimitTower.A.ST → SeriesGrowthTranscendence.UltrafilterLimitEmbedding → SeriesGrowthTranscendence.CurvesDeterminedBySubspaces → NodalCurveLimits → ChowFormLinearFactors → NodalLayerExists → NodalLayerDegrees → NodalLayerPeriodVectorsExist → NodalLayerPeriodChowForm → SurfaceActionLimitTower.J.ChowFormLimitsAgree := by
  intro hST hE hU hG hC h0 h2 h5 h7 p _ _ Q G _ _ _ _ _ _ _ g h r x hQ hL E I I' _ _ _ U U' χ χ' S S' F F' n hχ hχ' hS hS' hls m m'
  letI : Algebra SeriesGrowthTranscendence.Ab E := ((algebraMap ℂ_[p] E).comp (algebraMap SeriesGrowthTranscendence.Ab ℂ_[p])).toAlgebra
  haveI : IsScalarTower SeriesGrowthTranscendence.Ab ℂ_[p] E := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : CharZero E := charZero_of_injective_algebraMap (algebraMap ℂ_[p] E).injective
  have hp : ‖(p : E)‖ = (p : ℝ)⁻¹ := by rw [← map_natCast (algebraMap ℂ_[p] E), norm_algebraMap', norm_prime_padicComplex₁₃]
  have L := fun T => Classical.choice (h0 p Q G g h r x hQ hL T)
  obtain ⟨b, hb⟩ := h5 p Q G g h r x hQ hL
  choose y hy hy' using fun T => hb T (L T)
  have key := fun (I : Type) (U : Ultrafilter I) (χ : (I → ℂ_[p]) → E) (hχ : SurfaceActionLimitTower.A.Chr U χ) (S : I → NodalCurveWithGroup p Q g) (F : I → _)
      (hS : ∀ i, HasSizeAtMost (S i) n ∧ Dim p ((S i).CocycleValueSpan r.ker x) ∧ IsPulledBackChowForm (S i) r x (F i)) =>
    lcs_half hST hE hG p h G E I U χ hχ (fun i => (L (S i)).X) (fun i => (L (S i)).B) (fun i => y (S i)) (fun i => (S i).CocycleValueSpan r.ker x) b ((n + 1) * Nat.card G)
      hL.2.2.2.2 (fun i => (L (S i)).A) (fun i => ⟨(h2 p Q G g h r x hQ hL _ _).1, (h2 p Q G g h r x hQ hL _ _).2.1 n (hS i).1, hy' _, (hS i).2.1⟩) F
      (fun i => h7 p Q G g h r x hQ hL _ _ _ _ _ (hy _) (hy' _) (hS i).2.2)
      (fun i => by obtain ⟨_, _, _, _, -, -, hP⟩ := (hS i).2.2; exact hP.1) (fun i => by obtain ⟨_, _, _, _, -, -, hP⟩ := (hS i).2.2; exact hP.2.1)
  obtain ⟨k, _, _, _, e, Ψ, s, c, N, H, a1, a2, a3, a4, a5, a6, a7⟩ := key I U χ hχ S F hS
  obtain ⟨k', _, _, _, e', Ψ', s', c', N', H', b1, b2, b3, b4, b5, b6, b7⟩ := key I' U' χ' hχ' S' F' hS'
  have u1 := hU p h E Fact.out hp k k' e e' Ψ Ψ' s s' c c' N N' a1 b1 a2 b3 a4 b4 fun j ζ hζ w hw => by
    rw [a7, hls j ζ hζ, ← b7]; exact Submodule.subset_span ⟨w, hw, rfl⟩
  have u2 := hU p h E Fact.out hp k' k e' e Ψ' Ψ s' s c' c N' N b1 a1 b2 a3 b4 a4 fun j ζ hζ w hw => by
    rw [b7, ← hls j ζ hζ, ← a7]; exact Submodule.subset_span ⟨w, hw, rfl⟩
  obtain ⟨t, -, ht⟩ := hC k k' E h (e : k →+* E) (e' : k' →+* E) _ _ H H' a5 b5
    (fun f d hf hz _ ⟨z, hz1, hz2⟩ => hz2 ▸ u1 f d hf (fun v z hv => hz _ ⟨⟨v, z⟩, hv, rfl⟩) z.1 z.2 hz1)
    (fun f d hf hz _ ⟨z, hz1, hz2⟩ => hz2 ▸ u2 f d hf (fun v z hv => hz _ ⟨⟨v, z⟩, hv, rfl⟩) z.1 z.2 hz1)
  have hk : ∀ j, (χ fun i => (F i).coeff j) = t * χ' fun i => (F' i).coeff j := fun j => by
    have := congrArg (MvPolynomial.coeff j) ht
    rw [CompatibilityTheory.MvPolynomial.coeff_smul, CompatibilityTheory.MvPolynomial.coeff_map, CompatibilityTheory.MvPolynomial.coeff_map] at this
    rw [← a6, ← b6]; exact this
  rw [hk, hk]; ring
end ProPGrothendieck.NodalCurveReduction
