import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ShuffleProductCycle.ReductionToPrisms
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ShuffleProductCycle.RayFormLinear
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ShuffleProductCycle.CellDomain
set_option autoImplicit false
set_option linter.unusedSectionVars false
open NumberField Matrix MeasureTheory Complex ArtinSoluble.Z.K ArtinGalois.Z
open scoped Classical ContDiff ComplexOrder
noncomputable section
namespace ArtinGaloisProofs.z6cyc2

variable {K : Type} [Field K] [NumberField K] {N : ℕ}

theorem frac_sub (X : Setup K N) (i₀ : X.ι) (l : X.ι → ℂ) :
    {k : Matrix (Fin N) (Fin N) K | ∀ i : X.ι, l i = i.1.1 (k i.2.1 i.2.2)}.Subsingleton := by
  intro k1 h1 k2 h2
  ext a b
  have e := (h1 (i₀.1, a, b)).symm.trans (h2 (i₀.1, a, b))
  exact (i₀.1.1 : K →+* ℂ).injective e

theorem finsum_lin {M ι' : Type} [Fintype ι'] {S : Set M} (hS : S.Subsingleton) (F : M → ℂ) (G : ι' → M → ℂ)
    (z : ι' → ℂ) (hF : ∀ k, F k = ∑ j, z j * G j k) : ∑ᶠ k ∈ S, F k = ∑ j, z j * ∑ᶠ k ∈ S, G j k := by
  rcases hS.eq_empty_or_singleton with rfl | ⟨k0, rfl⟩
  · simp
  · simp [finsum_mem_singleton, hF]

theorem frac_lin (X : Setup K N) (P : ∀ σ, Matrix (Fin N) (Fin N) ℂ → Matrix (Fin (X.d σ)) (Fin (X.d σ)) ℂ)
    (φ : Setup.Test (K := K) (N := N)) (a a' : FiniteAdelicGeneralLinear₂ K N) (v' v : X.δ → ℂ) (i₀ : X.ι) :
    X.frac P φ a a' v' v = (fun l u => ∑ k, v' k * X.frac P φ a a' (Pi.single k 1) v l u) ∧
    X.frac P φ a a' v' v = (fun l u => ∑ k, v k * X.frac P φ a a' v' (Pi.single k 1) l u) := by
  constructor
  · funext l u
    exact finsum_lin (frac_sub X i₀ l) _ _ _ fun k => by
      simp only [single_dotProduct, one_mul]
      rw [dotProduct, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
  · funext l u
    exact finsum_lin (frac_sub X i₀ l) _ _ _ fun k => by
      simp only [Matrix.dotProduct_mulVec, dotProduct_single, mul_one]
      rw [dotProduct, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring


theorem isCompact_simp (n : ℕ) : IsCompact (Setup.simp n) := by
  have hsub : Setup.simp n ⊆ Set.Icc (0 : Fin n → ℝ) 1 := by
    intro t ht
    refine ⟨fun i => ht.1 i, fun i => ?_⟩
    have h1 := ht.2
    have h2 : t i ≤ ∑ j, t j := Finset.single_le_sum (fun j _ => ht.1 j) (Finset.mem_univ i)
    simp only [Pi.one_apply]; linarith
  have hcl : IsClosed (Setup.simp n) := by
    have : Setup.simp n = (⋂ i, {t : Fin n → ℝ | 0 ≤ t i}) ∩ {t | ∑ j, t j ≤ 1} := by
      ext t; simp [Setup.simp]
    rw [this]
    exact (isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
      (isClosed_le (continuous_finset_sum _ fun j _ => continuous_apply j) continuous_const)
  exact isCompact_Icc.of_isClosed_subset hcl hsub

theorem contDiffAt_straightLineCellHomotopy (X : Setup K N) {n : ℕ} (τ : Fin (n + 1) → X.H × X.H) (hτ : ∀ k, (τ k).1 ∈ X.cone ∧ (τ k).2 ∈ X.cone)
    (s : ℝ) (t : Fin n → ℝ) (ht : t ∈ Setup.simp n) :
    ContDiffAt ℝ ∞ (straightLineCellHomotopy (fun p : X.H × X.H => F0 X p.1 p.2) (List.ofFn τ)) (s, t) := by
  have hfun : straightLineCellHomotopy (fun p : X.H × X.H => F0 X p.1 p.2) (List.ofFn τ) = fun z : ℝ × (Fin n → ℝ) =>
      (1 - z.1) • F0 X (affineSimplexMap (fun k => (τ k).1) z.2) (affineSimplexMap (fun k => (τ k).2) z.2) +
        z.1 • affineSimplexMap (fun k => F0 X (τ k).1 (τ k).2) z.2 := by
    funext z
    simp only [straightLineCellHomotopy, curvedCell_ofFn, affineCell_ofFn]
  have ha := affineSimplexMap_mem (convex_cone X) (fun k => (τ k).1) (fun k => (hτ k).1) t ht
  have hb := affineSimplexMap_mem (convex_cone X) (fun k => (τ k).2) (fun k => (hτ k).2) t ht
  have hG1 := (pairFormDerivative_holds K N X _ ha _ hb).1
  rw [hfun]
  have hp : ContDiff ℝ ∞ (fun z : ℝ × (Fin n → ℝ) =>
      (affineSimplexMap (fun k => (τ k).1) z.2, affineSimplexMap (fun k => (τ k).2) z.2)) :=
    ((contDiff_affineSimplexMap _).comp contDiff_snd).prodMk ((contDiff_affineSimplexMap _).comp contDiff_snd)
  exact ((contDiffAt_const.sub contDiffAt_fst).smul (hG1.comp (s, t) hp.contDiffAt)).add
    (contDiffAt_fst.smul ((contDiff_affineSimplexMap _).comp contDiff_snd).contDiffAt)


theorem cons_cont {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ} (j : Fin (n + 1)) :
    Continuous (fun L : (ℝ × (Fin n → ℝ)) →L[ℝ] E =>
      (Fin.cons (L (1, 0)) (fun k => L (0, Pi.single k 1)) : Fin (n + 1) → E) j) := by
  induction j using Fin.cases with
  | zero =>
    show Continuous fun L : (ℝ × (Fin n → ℝ)) →L[ℝ] E => L (1, 0)
    exact (ContinuousLinearMap.apply ℝ E ((1 : ℝ), (0 : Fin n → ℝ))).continuous
  | succ k =>
    show Continuous fun L : (ℝ × (Fin n → ℝ)) →L[ℝ] E => L (0, Pi.single k 1)
    exact (ContinuousLinearMap.apply ℝ E ((0 : ℝ), (Pi.single k 1 : Fin n → ℝ))).continuous

theorem continuousOn_prismRay_integrand (h1 : T1a) (h2 : ThetaDecayAtZero) (h3 : T2) (h4 : PullbackHasSum) (X : Setup K N)
    (b : X.ι ≃ Fin X.q ⊕ Fin X.q' ⊕ Unit)
    (P : ∀ σ, Matrix (Fin N) (Fin N) ℂ → Matrix (Fin (X.d σ)) (Fin (X.d σ)) ℂ) (φ : Setup.Test (K := K) (N := N))
    (hP : X.IsPol P) (hφ : X.IsTest φ) (a a' : FiniteAdelicGeneralLinear₂ K N) (v' v : X.δ → ℂ) (α : Frac X.ι) (hα : Good α)
    {n : ℕ} (hn : X.q + X.q' = n + 1) (τ : Fin (n + 1) → X.H × X.H)
    (hτ : ∀ k, (τ k).1 ∈ X.cone ∧ (τ k).2 ∈ X.cone) (z : ℝ × (Fin n → ℝ)) (hz : z.1 ∈ Set.Icc (0 : ℝ) 1)
    (hzt : z.2 ∈ Setup.simp n) :
    ContinuousAt (fun z : ℝ × (Fin n → ℝ) =>
      fractionRayForm X b α (straightLineCellHomotopy (fun p : X.H × X.H => F0 X p.1 p.2) (List.ofFn τ) z) fun i =>
        (Fin.cons (fderiv ℝ (straightLineCellHomotopy (fun p : X.H × X.H => F0 X p.1 p.2) (List.ofFn τ)) z (1, 0)) fun k =>
          fderiv ℝ (straightLineCellHomotopy (fun p : X.H × X.H => F0 X p.1 p.2) (List.ofFn τ)) z (0, Pi.single k 1) :
            Fin (n + 1) → X.ι → X.ι → ℂ) (Fin.cast hn i)) z := by
  haveI : Nonempty X.ι := ⟨b.symm (Sum.inr (Sum.inr ()))⟩
  set hG := straightLineCellHomotopy (fun p : X.H × X.H => F0 X p.1 p.2) (List.ofFn τ) with hGdef
  have hsm : ContDiffAt ℝ ∞ hG z := contDiffAt_straightLineCellHomotopy X τ hτ z.1 z.2 hzt
  have hD : ContinuousAt (fderiv ℝ hG) z := (hsm.fderiv_right (m := 0) (by simp)).continuousAt
  have hmem : hG z ∈ Dom X.ι := by
    have := straightLineCellHomotopy_mem h4 X P φ hP hφ a a' v' v (List.ofFn τ) (by simp) (by
      intro p hp
      simp only [List.mem_ofFn, Set.mem_range] at hp
      obtain ⟨k, rfl⟩ := hp
      exact hτ k) z.1 hz z.2 hzt
    exact this
  have hA : ContinuousAt (fun z => fun i => (eb X b i).elim 0 fun m =>
      (Fin.cons (fderiv ℝ hG z (1, 0)) fun k => fderiv ℝ hG z (0, Pi.single k 1) :
        Fin (n + 1) → X.ι → X.ι → ℂ) (Fin.cast hn m)) z := by
    refine continuousAt_pi.2 fun i => ?_
    rcases eb X b i with _ | m
    · exact continuousAt_const
    · exact (cons_cont (Fin.cast hn m)).continuousAt.comp hD
  have hR : ContinuousAt (fun p : (X.ι → X.ι → ℂ) × (X.ι → X.ι → X.ι → ℂ) => ray (j0 X b) α p.1 p.2)
      (hG z, fun i => (eb X b i).elim 0 fun m =>
        (Fin.cons (fderiv ℝ hG z (1, 0)) fun k => fderiv ℝ hG z (0, Pi.single k 1) :
          Fin (n + 1) → X.ι → X.ι → ℂ) (Fin.cast hn m)) :=
    ((h3 h1 h2 X.ι α hα (j0 X b)).1.continuousOn.continuousAt
      ((ArtinGaloisProofs.ThetaSmoothness.dom_open.prod isOpen_univ).mem_nhds ⟨hmem, Set.mem_univ _⟩))
  have hin : ContinuousAt (fun z => (hG z, fun i => (eb X b i).elim 0 fun m =>
      (Fin.cons (fderiv ℝ hG z (1, 0)) fun k => fderiv ℝ hG z (0, Pi.single k 1) :
        Fin (n + 1) → X.ι → X.ι → ℂ) (Fin.cast hn m))) z := hsm.continuousAt.prodMk hA
  exact ContinuousAt.comp (f := fun z => (hG z, fun i => (eb X b i).elim 0 fun m =>
      (Fin.cons (fderiv ℝ hG z (1, 0)) fun k => fderiv ℝ hG z (0, Pi.single k 1) :
        Fin (n + 1) → X.ι → X.ι → ℂ) (Fin.cast hn m))) hR hin


theorem prismRay_linear (h1 : T1a) (h2 : ThetaDecayAtZero) (h3 : T2) (h4 : PullbackHasSum) (X : Setup K N)
    (b : X.ι ≃ Fin X.q ⊕ Fin X.q' ⊕ Unit)
    (P : ∀ σ, Matrix (Fin N) (Fin N) ℂ → Matrix (Fin (X.d σ)) (Fin (X.d σ)) ℂ) (φ : Setup.Test (K := K) (N := N))
    (hP : X.IsPol P) (hφ : X.IsTest φ) (a a' : FiniteAdelicGeneralLinear₂ K N) (v' v : X.δ → ℂ) (hpos : 0 < X.q + X.q')
    {ι' : Type} [Fintype ι'] (z : ι' → ℂ) (αs : ι' → Frac X.ι) (hα : ∀ k, Good (αs k))
    (l : List (X.H × X.H)) (hlen : l.length = X.q + X.q') (hl : ∀ p ∈ l, p.1 ∈ X.cone ∧ p.2 ∈ X.cone) :
    prR X b (fun l u => ∑ k, z k * αs k l u) hpos l = ∑ k, z k * prR X b (αs k) hpos l := by
  haveI : Nonempty X.ι := ⟨b.symm (Sum.inr (Sum.inr ()))⟩
  have hn : X.q + X.q' = X.q + X.q' - 1 + 1 := by omega
  have hlen' : l.length = X.q + X.q' - 1 + 1 := by omega
  have hτ := getD_mem l (fun p => p.1 ∈ X.cone ∧ p.2 ∈ X.cone) hl hlen'
  rw [ofFn_getD l hlen']
  set τ : Fin (X.q + X.q' - 1 + 1) → X.H × X.H := fun k => l.getD k 0 with hτdef
  set g : ι' → ℝ × (Fin (X.q + X.q' - 1) → ℝ) → ℂ := fun k z =>
    fractionRayForm X b (αs k) (straightLineCellHomotopy (fun p : X.H × X.H => F0 X p.1 p.2) (List.ofFn τ) z) fun i =>
      (Fin.cons (fderiv ℝ (straightLineCellHomotopy (fun p : X.H × X.H => F0 X p.1 p.2) (List.ofFn τ)) z (1, 0)) fun k =>
        fderiv ℝ (straightLineCellHomotopy (fun p : X.H × X.H => F0 X p.1 p.2) (List.ofFn τ)) z (0, Pi.single k 1) :
          Fin (X.q + X.q' - 1 + 1) → X.ι → X.ι → ℂ) (Fin.cast hn i) with hgdef
  have hcont : ∀ k, ContinuousOn (g k) (Set.Icc (0 : ℝ) 1 ×ˢ Setup.simp (X.q + X.q' - 1)) := fun k w hw =>
    (continuousOn_prismRay_integrand h1 h2 h3 h4 X b P φ hP hφ a a' v' v (αs k) (hα k) hn τ hτ w hw.1 hw.2).continuousWithinAt
  have hint : ∀ k, IntegrableOn (g k) (Set.Icc (0 : ℝ) 1 ×ˢ Setup.simp (X.q + X.q' - 1)) := fun k =>
    (hcont k).integrableOn_compact (isCompact_Icc.prod (isCompact_simp _))
  have hin : ∀ k, ∀ s ∈ Set.Icc (0 : ℝ) 1, IntegrableOn (fun t => g k (s, t)) (Setup.simp (X.q + X.q' - 1)) :=
    fun k s hs => ((hcont k).comp (Continuous.continuousOn (continuous_const.prodMk continuous_id))
      (fun t ht => ⟨hs, ht⟩)).integrableOn_compact (isCompact_simp _)
  have hout : ∀ k, IntervalIntegrable (fun s => ∫ t in Setup.simp (X.q + X.q' - 1), g k (s, t)) volume 0 1 := by
    intro k
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    have h5 : IntegrableOn (g k) (Set.Ioc (0 : ℝ) 1 ×ˢ Setup.simp (X.q + X.q' - 1)) :=
      (hint k).mono_set (Set.prod_mono Set.Ioc_subset_Icc_self le_rfl)
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at h5
    exact h5.integral_prod_left
  have hpt : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Setup.simp (X.q + X.q' - 1),
      fractionRayForm X b (fun l u => ∑ k, z k * αs k l u) (straightLineCellHomotopy (fun p : X.H × X.H => F0 X p.1 p.2) (List.ofFn τ) (s, t))
        (fun i => (Fin.cons (fderiv ℝ (straightLineCellHomotopy (fun p : X.H × X.H => F0 X p.1 p.2) (List.ofFn τ)) (s, t) (1, 0))
          fun k => fderiv ℝ (straightLineCellHomotopy (fun p : X.H × X.H => F0 X p.1 p.2) (List.ofFn τ)) (s, t) (0, Pi.single k 1) :
            Fin (X.q + X.q' - 1 + 1) → X.ι → X.ι → ℂ) (Fin.cast hn i)) = ∑ k, z k * g k (s, t) := by
    intro s hs t ht
    have hmem := straightLineCellHomotopy_mem h4 X P φ hP hφ a a' v' v (List.ofFn τ) (by simp) (by
      intro p hp
      simp only [List.mem_ofFn, Set.mem_range] at hp
      obtain ⟨k, rfl⟩ := hp
      exact hτ k) s hs t ht
    simp only [fractionRayForm, hgdef]
    exact ray_sum h1 h2 _ Finset.univ z αs hα _ hmem _
  unfold prR
  calc (∫ s in (0 : ℝ)..1, ∫ t in Setup.simp (X.q + X.q' - 1),
        fractionRayForm X b (fun l u => ∑ k, z k * αs k l u) (straightLineCellHomotopy (fun p : X.H × X.H => F0 X p.1 p.2) (List.ofFn τ) (s, t))
          (fun i => (Fin.cons (fderiv ℝ (straightLineCellHomotopy (fun p : X.H × X.H => F0 X p.1 p.2) (List.ofFn τ)) (s, t) (1, 0))
            fun k => fderiv ℝ (straightLineCellHomotopy (fun p : X.H × X.H => F0 X p.1 p.2) (List.ofFn τ)) (s, t) (0, Pi.single k 1) :
              Fin (X.q + X.q' - 1 + 1) → X.ι → X.ι → ℂ) (Fin.cast (by omega) i)))
      = ∫ s in (0 : ℝ)..1, ∑ k, z k * ∫ t in Setup.simp (X.q + X.q' - 1), g k (s, t) := by
        refine intervalIntegral.integral_congr fun s hs => ?_
        rw [Set.uIcc_of_le zero_le_one] at hs
        rw [setIntegral_congr_fun (measurableSet_simp _) fun t ht => hpt s hs t ht,
          integral_finset_sum _ fun k _ => (hin k s hs).const_mul (z k)]
        exact Finset.sum_congr rfl fun k _ => integral_const_mul _ _
    _ = ∑ k, z k * ∫ s in (0 : ℝ)..1, ∫ t in Setup.simp (X.q + X.q' - 1), g k (s, t) := by
        rw [intervalIntegral.integral_finset_sum fun k _ => (hout k).const_mul (z k)]
        exact Finset.sum_congr rfl fun k _ => intervalIntegral.integral_const_mul _ _


theorem prismLinear_holds : PrismLinear := by
  intro h1 h2 h3 h4 K _ _ N X b P φ hP hφ h a a' v' v l hlen hl
  obtain ⟨e1, e2⟩ := frac_lin X P φ a a' v' v (b.symm (Sum.inr (Sum.inr ())))
  have hg1 : ∀ k, Good (X.frac P φ a a' (Pi.single k 1) v) := fun k => ((h4 K N X).2 P φ a a' _ v hP hφ).1
  have hg2 : ∀ k, Good (X.frac P φ a a' v' (Pi.single k 1)) := fun k => ((h4 K N X).2 P φ a a' v' _ hP hφ).1
  constructor
  · rw [e1]
    exact prismRay_linear h1 h2 h3 h4 X b P φ hP hφ a a' v' v h v' _ hg1 l hlen hl
  · rw [e2]
    exact prismRay_linear h1 h2 h3 h4 X b P φ hP hφ a a' v' v h v _ hg2 l hlen hl

theorem cyc2P_of6 (hB : SmoothClosedRayForm) (hG : GaussRay) (he : PrismEquivariant) : ArtinGalois.Z.LinearConeReplacementOfFormLemmas :=
  cyc2P_of5 hB hG prismLinear_holds he

end ArtinGaloisProofs.z6cyc2
