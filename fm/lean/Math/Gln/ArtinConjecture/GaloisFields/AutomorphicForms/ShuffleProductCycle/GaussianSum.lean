import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ShuffleProductCycle.RecursiveShuffleSum
set_option autoImplicit false
set_option linter.unusedSectionVars false
open NumberField Matrix MeasureTheory Complex ArtinSoluble.Z.K ArtinGalois.Z
open scoped Classical ContDiff ComplexOrder
noncomputable section
namespace ArtinGaloisProofs.z6cyc2

theorem cast_apply {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {n m : ℕ} (h : n = m + 1)
    (β : E → E [⋀^Fin n]→L[ℝ] ℂ) (H : E) (w : Fin (m + 1) → E) :
    (h ▸ β) H w = β H (fun i => w (Fin.cast h i)) := by
  subst h
  rfl

theorem affineSimplexMap_mem {F : Type} [AddCommGroup F] [Module ℝ F] {S : Set F} (hS : Convex ℝ S) {n : ℕ}
    (V : Fin (n + 1) → F) (hV : ∀ k, V k ∈ S) (u : Fin n → ℝ) (hu : u ∈ Setup.simp n) : affineSimplexMap V u ∈ S := by
  have h : affineSimplexMap V u = ∑ j, (Fin.cons (1 - ∑ i, u i) u : Fin (n + 1) → ℝ) j • V j := by
    rw [Fin.sum_univ_succ]
    simp only [affineSimplexMap, Fin.cons_zero, Fin.cons_succ, smul_sub, Finset.sum_sub_distrib, sub_smul, one_smul,
      ← Finset.sum_smul]
    abel
  rw [h]
  refine hS.sum_mem (fun j _ => ?_) ?_ (fun j _ => hV j)
  · refine Fin.cases ?_ (fun i => ?_) j
    · simp only [Fin.cons_zero]; linarith [hu.2]
    · simp only [Fin.cons_succ]; exact hu.1 i
  · rw [Fin.sum_univ_succ]; simp

theorem hasFDerivAt_affineSimplexMap {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ} (V : Fin (n + 1) → F)
    (u : Fin n → ℝ) : HasFDerivAt (affineSimplexMap V)
      (∑ i : Fin n, (ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ).smulRight (V i.succ - V 0)) u := by
  unfold affineSimplexMap
  refine HasFDerivAt.const_add _ ?_
  refine HasFDerivAt.fun_sum fun i _ => ?_
  exact ((ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ).hasFDerivAt).smul_const _

theorem fderiv_affineSimplexMap {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ} (V : Fin (n + 1) → F)
    (u : Fin n → ℝ) (w : Fin n → ℝ) : fderiv ℝ (affineSimplexMap V) u w = ∑ i, w i • (V i.succ - V 0) := by
  rw [(hasFDerivAt_affineSimplexMap V u).fderiv]
  simp [ContinuousLinearMap.sum_apply]

theorem convex_dom (J : Type) [Fintype J] [DecidableEq J] : Convex ℝ (Dom J) := by
  intro x hx y hy a c ha hc hac
  show (Matrix.of (a • x + c • y) + (Matrix.of (a • x + c • y))ᴴ).PosDef
  have he : Matrix.of (a • x + c • y) + (Matrix.of (a • x + c • y))ᴴ =
      ∑ j : Fin 2, (![a, c] j) • (![Matrix.of x + (Matrix.of x)ᴴ, Matrix.of y + (Matrix.of y)ᴴ] j) := by
    ext i k
    simp [Fin.sum_univ_two, Matrix.conjTranspose_apply, Complex.real_smul, mul_add]
    ring
  rw [he]
  refine posDef_comb _ _ (fun j => ?_) (by simp [Fin.sum_univ_two, hac]) (fun j => ?_)
  · fin_cases j <;> simp [ha, hc]
  · fin_cases j
    · exact hx
    · exact hy

theorem convex_cone {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N) : Convex ℝ X.cone := by
  intro x hx y hy a c ha hc hac σ
  have he : hm ((a • x + c • y) σ) = ∑ j : Fin 2, (![a, c] j) • (![hm (x σ), hm (y σ)] j) := by
    simp [Fin.sum_univ_two, hermitianMatrix_add₃, hermitianMatrix_smul₂]
  rw [he]
  refine posDef_comb _ _ (fun j => ?_) (by simp [Fin.sum_univ_two, hac]) (fun j => ?_)
  · fin_cases j <;> simp [ha, hc]
  · fin_cases j
    · exact hx σ
    · exact hy σ

theorem fderiv_cell (hC : PairFormDerivative) {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N) {q q' : ℕ}
    (y' : Fin (q + 1) → X.H) (y : Fin (q' + 1) → X.H) (t : Fin q → ℝ) (t' : Fin q' → ℝ)
    (hx : affineSimplexMap y' t ∈ X.cone) (hx' : affineSimplexMap y t' ∈ X.cone) (w : (Fin q → ℝ) × (Fin q' → ℝ)) :
    fderiv ℝ (fun p : (Fin q → ℝ) × (Fin q' → ℝ) => F0 X (affineSimplexMap y' p.1) (affineSimplexMap y p.2)) (t, t') w =
      X.formDerivative (affineSimplexMap y' t) (affineSimplexMap y t') (∑ i, w.1 i • (y' i.succ - y' 0), ∑ j, w.2 j • (y j.succ - y 0)) := by
  obtain ⟨hsm, hd⟩ := hC K N X _ hx _ hx'
  have hG : HasFDerivAt (fun p : X.H × X.H => F0 X p.1 p.2)
      (fderiv ℝ (fun p : X.H × X.H => F0 X p.1 p.2) (affineSimplexMap y' t, affineSimplexMap y t')) (affineSimplexMap y' t, affineSimplexMap y t') :=
    (hsm.differentiableAt (by simp)).hasFDerivAt
  have hL : HasFDerivAt (fun p : (Fin q → ℝ) × (Fin q' → ℝ) => (affineSimplexMap y' p.1, affineSimplexMap y p.2))
      (((∑ i : Fin q, (ContinuousLinearMap.proj i : (Fin q → ℝ) →L[ℝ] ℝ).smulRight (y' i.succ - y' 0)).comp
        (ContinuousLinearMap.fst ℝ _ _)).prod
        ((∑ j : Fin q', (ContinuousLinearMap.proj j : (Fin q' → ℝ) →L[ℝ] ℝ).smulRight (y j.succ - y 0)).comp
        (ContinuousLinearMap.snd ℝ _ _))) (t, t') :=
    by
      have h1 := (hasFDerivAt_affineSimplexMap y' (t, t').1).comp (t, t') (hasFDerivAt_fst (𝕜 := ℝ) (p := (t, t')))
      have h2 := (hasFDerivAt_affineSimplexMap y (t, t').2).comp (t, t') (hasFDerivAt_snd (𝕜 := ℝ) (p := (t, t')))
      exact h1.prodMk h2
  have hcomp := hG.comp (t, t') hL
  rw [show (fun p : (Fin q → ℝ) × (Fin q' → ℝ) => F0 X (affineSimplexMap y' p.1) (affineSimplexMap y p.2)) =
    (fun p : X.H × X.H => F0 X p.1 p.2) ∘ (fun p : (Fin q → ℝ) × (Fin q' → ℝ) => (affineSimplexMap y' p.1, affineSimplexMap y p.2)) from rfl,
    hcomp.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd']
  rw [hd]
  simp

variable {K : Type} [Field K] [NumberField K] {N : ℕ}

theorem rayCell_eq (hC : PairFormDerivative) (h4 : PullbackHasSum) (X : Setup K N) (b : X.ι ≃ Fin X.q ⊕ Fin X.q' ⊕ Unit)
    (P : ∀ σ, Matrix (Fin N) (Fin N) ℂ → Matrix (Fin (X.d σ)) (Fin (X.d σ)) ℂ) (φ : Setup.Test (K := K) (N := N))
    (hP : X.IsPol P) (hφ : X.IsTest φ) (c' : FiniteAdelicGeneralLinear₂ K N × (Fin (X.q + 1) → X.H)) (c : FiniteAdelicGeneralLinear₂ K N × (Fin (X.q' + 1) → X.H))
    (v' v : X.δ → ℂ) (hc' : ∀ i, c'.2 i ∈ X.cone) (hc : ∀ i, c.2 i ∈ X.cone)
    (β : (X.ι → X.ι → ℂ) → (X.ι → X.ι → ℂ) [⋀^Fin (X.q + X.q')]→L[ℝ] ℂ)
    (hβ3 : ∀ H ∈ Dom X.ι, ∀ w, β H w = fractionRayForm X b (X.frac P φ c'.1 c.1 v' v) H w) :
    rayCell X b P φ c' c v' v = ∫ t in Setup.simp X.q, ∫ t' in Setup.simp X.q',
      β ((fun p : X.H × X.H => F0 X p.1 p.2) (affineSimplexMap c'.2 t, affineSimplexMap c.2 t'))
        (Fin.append (fun i => fderiv ℝ (fun p : (Fin X.q → ℝ) × (Fin X.q' → ℝ) =>
          (fun p : X.H × X.H => F0 X p.1 p.2) (affineSimplexMap c'.2 p.1, affineSimplexMap c.2 p.2)) (t, t') (Pi.single i 1, 0))
          fun i => fderiv ℝ (fun p : (Fin X.q → ℝ) × (Fin X.q' → ℝ) =>
            (fun p : X.H × X.H => F0 X p.1 p.2) (affineSimplexMap c'.2 p.1, affineSimplexMap c.2 p.2)) (t, t') (0, Pi.single i 1)) := by
  unfold rayCell
  refine setIntegral_congr_fun (measurableSet_simp _) fun t ht => ?_
  refine setIntegral_congr_fun (measurableSet_simp _) fun t' ht' => ?_
  have hx : affineSimplexMap c'.2 t ∈ X.cone := pt_mem X c'.2 hc' t ht
  have hx' : affineSimplexMap c.2 t' ∈ X.cone := pt_mem X c.2 hc t' ht'
  have hD : F0 X (affineSimplexMap c'.2 t) (affineSimplexMap c.2 t') ∈ Dom X.ι :=
    (((h4 K N X).2 P φ c'.1 c.1 v' v hP hφ).2 _ hx _ hx').1
  simp only
  rw [hβ3 _ hD]
  unfold fractionRayForm
  refine ray_congr _ _ _ _ _ (fun i hi => ?_)
  have hd := fderiv_cell hC X c'.2 c.2 t t' hx hx'
  simp only [A0]
  rcases hbi : b i with j | j | u
  · simp only [hbi, Sum.elim_inl, eb, rayFormSlotEquiv, Equiv.trans_apply, Equiv.sumAssoc_symm_apply_inl,
      Equiv.sumCongr_apply, Sum.map_inl, finSumFinEquiv_apply_left, Equiv.optionEquivSumPUnit_symm_inl,
      Option.elim_some, Fin.append_left, hd]
    simp [Pi.single_apply]
    rfl
  · simp only [hbi, Sum.elim_inr, Sum.elim_inl, eb, rayFormSlotEquiv, Equiv.trans_apply, Equiv.sumAssoc_symm_apply_inr_inl,
      Equiv.sumCongr_apply, Sum.map_inl, finSumFinEquiv_apply_right, Equiv.optionEquivSumPUnit_symm_inl,
      Option.elim_some, Fin.append_right, hd]
    simp [Pi.single_apply]
    rfl
  · exact absurd (by rw [j0, ← hbi, Equiv.symm_apply_apply]) hi

theorem getD_mem {V : Type} [Zero V] (l : List V) (pr : V → Prop) (hl : ∀ p ∈ l, pr p) {m : ℕ}
    (hlen : l.length = m + 1) (k : Fin (m + 1)) : pr (l.getD k 0) := by
  rw [List.getD_eq_getElem _ _ (by omega)]
  exact hl _ (List.getElem_mem _)

theorem straightLineCellHomotopy_mem (h4 : PullbackHasSum) (X : Setup K N) (P : ∀ σ, Matrix (Fin N) (Fin N) ℂ → Matrix (Fin (X.d σ)) (Fin (X.d σ)) ℂ)
    (φ : Setup.Test (K := K) (N := N)) (hP : X.IsPol P) (hφ : X.IsTest φ) (a a' : FiniteAdelicGeneralLinear₂ K N) (v' v : X.δ → ℂ)
    {m : ℕ} (l : List (X.H × X.H)) (hlen : l.length = m + 1) (hl : ∀ p ∈ l, p.1 ∈ X.cone ∧ p.2 ∈ X.cone)
    (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) (t : Fin m → ℝ) (ht : t ∈ Setup.simp m) :
    straightLineCellHomotopy (fun p : X.H × X.H => F0 X p.1 p.2) l (s, t) ∈ Dom X.ι := by
  have hv := getD_mem l _ hl hlen
  have hD : ∀ x ∈ X.cone, ∀ x' ∈ X.cone, F0 X x x' ∈ Dom X.ι := fun x hx x' hx' =>
    (((h4 K N X).2 P φ a a' v' v hP hφ).2 _ hx _ hx').1
  have h1 : curvedCell (fun p : X.H × X.H => F0 X p.1 p.2) l t ∈ Dom X.ι :=
    hD _ (affineSimplexMap_mem (convex_cone X) _ (fun k => (hv k).1) t ht) _ (affineSimplexMap_mem (convex_cone X) _ (fun k => (hv k).2) t ht)
  have h2 : affineCell (fun p : X.H × X.H => F0 X p.1 p.2) l t ∈ Dom X.ι :=
    affineSimplexMap_mem (convex_dom X.ι) _ (fun k => hD _ (hv k).1 _ (hv k).2) t ht
  exact convex_dom X.ι h1 h2 (by linarith [hs.2]) hs.1 (by ring)

theorem prism_eq (h4 : PullbackHasSum) (X : Setup K N) (b : X.ι ≃ Fin X.q ⊕ Fin X.q' ⊕ Unit)
    (P : ∀ σ, Matrix (Fin N) (Fin N) ℂ → Matrix (Fin (X.d σ)) (Fin (X.d σ)) ℂ) (φ : Setup.Test (K := K) (N := N))
    (hP : X.IsPol P) (hφ : X.IsTest φ) (a a' : FiniteAdelicGeneralLinear₂ K N) (v' v : X.δ → ℂ) (hpos : 0 < X.q + X.q')
    (β : (X.ι → X.ι → ℂ) → (X.ι → X.ι → ℂ) [⋀^Fin (X.q + X.q')]→L[ℝ] ℂ)
    (hβ3 : ∀ H ∈ Dom X.ι, ∀ w, β H w = fractionRayForm X b (X.frac P φ a a' v' v) H w)
    (hm : X.q + X.q' = X.q + X.q' - 1 + 1) (l : List (X.H × X.H)) (hlen : l.length = X.q + X.q')
    (hl : ∀ p ∈ l, p.1 ∈ X.cone ∧ p.2 ∈ X.cone) :
    prism (hm ▸ β) (straightLineCellHomotopy (fun p : X.H × X.H => F0 X p.1 p.2) l) = prR X b (X.frac P φ a a' v' v) hpos l := by
  unfold prism prR
  refine intervalIntegral.integral_congr fun s hs => ?_
  rw [Set.uIcc_of_le zero_le_one] at hs
  refine setIntegral_congr_fun (measurableSet_simp _) fun t ht => ?_
  rw [cast_apply, hβ3 _ (straightLineCellHomotopy_mem h4 X P φ hP hφ a a' v' v l (by omega) hl s hs t ht)]

theorem path_bounds (q q' : ℕ) (A : Finset ℕ) (hA : A ∈ Finset.powersetCard q (Finset.range (q + q'))) (k : ℕ)
    (hk : k ≤ q + q') : (A.filter (· < k)).card ≤ q ∧ k - (A.filter (· < k)).card ≤ q' := by
  rw [Finset.mem_powersetCard] at hA
  refine ⟨hA.2 ▸ Finset.card_filter_le _ _, ?_⟩
  have h1 : A.filter (· < k) = (Finset.range k).filter (· ∈ A) := by
    ext a; simp only [Finset.mem_filter, Finset.mem_range]; tauto
  have h2 := Finset.card_filter_add_card_filter_not (s := Finset.range k) (fun a => a ∈ A)
  have h3 : ((Finset.range k).filter (fun a => a ∉ A)).card ≤ (Finset.range (q + q') \ A).card := by
    apply Finset.card_le_card
    intro a ha
    simp only [Finset.mem_filter, Finset.mem_range] at ha
    simp only [Finset.mem_sdiff, Finset.mem_range]
    exact ⟨by omega, ha.2⟩
  rw [Finset.card_sdiff_of_subset hA.1, hA.2, Finset.card_range] at h3
  rw [Finset.card_range] at h2
  rw [h1]
  omega

theorem ofFn_vx_eq (X : Setup K N) {n : ℕ} (x : Fin (n + 1) → X.H) :
    (List.ofFn fun i : Fin (n + 1) => X.vx x i) = List.ofFn x := by
  congr 1
  funext i
  simp [Setup.vx, i.isLt]

theorem vertex_mem_cone (X : Setup K N) {n : ℕ} (x : Fin (n + 1) → X.H) (hx : ∀ i, x i ∈ X.cone) (j : ℕ) (hj : j ≤ n) :
    X.vx x j ∈ X.cone := by
  simp only [Setup.vx, show j < n + 1 by omega, dif_pos]
  exact hx _

theorem simplexIntegral_affineCell (X : Setup K N) (b : X.ι ≃ Fin X.q ⊕ Fin X.q' ⊕ Unit) (α : Frac X.ι)
    (β : (X.ι → X.ι → ℂ) → (X.ι → X.ι → ℂ) [⋀^Fin (X.q + X.q')]→L[ℝ] ℂ)
    (hβ3 : ∀ H ∈ Dom X.ι, ∀ w, β H w = fractionRayForm X b α H w) (g : Fin (X.q + X.q' + 1) → X.H × X.H)
    (hg : ∀ k, F0 X (g k).1 (g k).2 ∈ Dom X.ι) :
    simplexFormIntegral β (affineCell (fun p : X.H × X.H => F0 X p.1 p.2) (List.ofFn g)) =
      ∫ u in Setup.simp (X.q + X.q'), ray ((eb X b).symm none) α (affineSimplexMap (fun k => F0 X (g k).1 (g k).2) u)
        (fun i => (eb X b i).elim 0 fun m => (fun k => F0 X (g k).1 (g k).2) m.succ - (fun k => F0 X (g k).1 (g k).2) 0) := by
  have hl : affineCell (fun p : X.H × X.H => F0 X p.1 p.2) (List.ofFn g) = affineSimplexMap (fun k => F0 X (g k).1 (g k).2) := by
    funext u
    unfold affineCell
    congr 1
    funext k
    rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_ofFn]
  unfold simplexFormIntegral
  rw [hl]
  refine setIntegral_congr_fun (measurableSet_simp _) fun u hu => ?_
  rw [hβ3 _ (affineSimplexMap_mem (convex_dom X.ι) _ hg u hu), fractionRayForm, eb_symm_none]
  congr 2
  funext i
  congr 1
  funext m
  rw [fderiv_affineSimplexMap]
  simp [Pi.single_apply]

theorem gauss_sum (hS : ShuffleSumRecursive) (h4 : PullbackHasSum) (X : Setup K N) (b : X.ι ≃ Fin X.q ⊕ Fin X.q' ⊕ Unit)
    (o : X.ι ≃ Fin (X.q + X.q' + 1)) (P : ∀ σ, Matrix (Fin N) (Fin N) ℂ → Matrix (Fin (X.d σ)) (Fin (X.d σ)) ℂ)
    (φ : Setup.Test (K := K) (N := N)) (hP : X.IsPol P) (hφ : X.IsTest φ) (κ : ℤˣ)
    (hκ : ∀ α : Frac X.ι, Good α → ∀ V : Fin (X.q + X.q' + 1) → X.ι → X.ι → ℂ, (∀ k, V k ∈ Dom X.ι) →
      ∫ u in Setup.simp (X.q + X.q'), ray ((eb X b).symm none) α (affineSimplexMap V u)
        (fun i => (eb X b i).elim 0 fun m => V m.succ - V 0) = (κ : ℂ) * gauss (fun i => Matrix.of (V (o i))) α)
    (c' : FiniteAdelicGeneralLinear₂ K N × (Fin (X.q + 1) → X.H)) (v' : X.δ → ℂ) (c : FiniteAdelicGeneralLinear₂ K N × (Fin (X.q' + 1) → X.H)) (v : X.δ → ℂ)
    (hc' : ∀ i, c'.2 i ∈ X.cone) (hc : ∀ i, c.2 i ∈ X.cone)
    (β : (X.ι → X.ι → ℂ) → (X.ι → X.ι → ℂ) [⋀^Fin (X.q + X.q')]→L[ℝ] ℂ)
    (hβ3 : ∀ H ∈ Dom X.ι, ∀ w, β H w = fractionRayForm X b (X.frac P φ c'.1 c.1 v' v) H w) :
    ArtinGaloisProofs.EilenbergZilberSlant.sh (List.ofFn c'.2) (List.ofFn c.2) (fun l => simplexFormIntegral β (affineCell (fun p : X.H × X.H => F0 X p.1 p.2) l)) =
      (κ : ℂ) * shuffleSummand X o P φ c' v' c v := by
  have hpull := (h4 K N X).2 P φ c'.1 c.1 v' v hP hφ
  rw [← ofFn_vx_eq X c'.2, ← ofFn_vx_eq X c.2, ← hS X.H X.H X.q X.q' _ (fun i => X.vx c'.2 i) (fun j => X.vx c.2 j)]
  unfold shuffleSummand
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun A hA => ?_
  have hg : ∀ k : Fin (X.q + X.q' + 1), F0 X (X.vx c'.2 (A.filter (· < k.val)).card)
      (X.vx c.2 (k.val - (A.filter (· < k.val)).card)) ∈ Dom X.ι := by
    intro k
    have hb := path_bounds X.q X.q' A hA k (by omega)
    exact (hpull.2 _ (vertex_mem_cone X c'.2 hc' _ hb.1) _ (vertex_mem_cone X c.2 hc _ hb.2)).1
  rw [simplexIntegral_affineCell X b _ β hβ3 (fun k => (X.vx c'.2 (A.filter (· < k.val)).card,
    X.vx c.2 (k.val - (A.filter (· < k.val)).card))) hg, hκ _ hpull.1 _ hg, mul_left_comm]
  rfl

end ArtinGaloisProofs.z6cyc2
