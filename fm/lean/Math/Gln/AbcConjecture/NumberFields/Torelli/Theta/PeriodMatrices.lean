import Gln.AbcConjecture.NumberFields.Torelli.Theta.Siegel
import Gln.AbcConjecture.NumberFields.Torelli.Curve.Corollaries

namespace AbcNumberFields.Torelli

open Complex Set Filter Metric Matrix
open scoped InnerProductSpace Topology ComplexConjugate Real

section
variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W]

private lemma symplectic_sum_ofReal_smul_left {g : ℕ} (a : Fin g → ℝ) (u : Fin g → W) (y : W) :
    sy (∑ m, (a m : ℂ) • u m) y = ∑ m, a m * sy (u m) y := by
  simp [sy, Complex.im_sum]

private lemma symplectic_sum_smul {g : ℕ} (u : Fin g → W) (h1 : ∀ m n, sy (u m) (u n) = 0)
    (α β : Fin g → ℂ) : sy (∑ m, α m • u m) (∑ n, β n • u n) =
      ∑ m, ∑ n, (⟪u m, u n⟫_ℂ).re * ((α m).re * (β n).im - (α m).im * (β n).re) := by
  rw [sy, sum_inner, Complex.im_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [inner_smul_left, inner_sum, Finset.mul_sum, Complex.im_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  have h : ⟪u m, u n⟫_ℂ = ((⟪u m, u n⟫_ℂ).re : ℂ) := Complex.ext rfl (by simpa [sy] using h1 m n)
  rw [inner_smul_right, h]
  simp only [Complex.mul_im, Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.ofReal_re,
    Complex.ofReal_im]
  ring


private lemma linearIndependent_of_symplectic_dual {g : ℕ} (u v : Fin g → W) (h1 : ∀ m n, sy (u m) (u n) = 0)
    (h2 : ∀ j k, sy (u j) (v k) = if j = k then 1 else 0) : LinearIndependent ℂ u := by
  have hreal : ∀ a : Fin g → ℝ, ∑ m, (a m : ℂ) • u m = 0 → a = 0 := by
    intro a ha
    funext k
    have := congrArg (fun x => sy x (v k)) ha
    simp only [symplectic_sum_ofReal_smul_left, h2, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true] at this
    simpa [sy] using this
  rw [Fintype.linearIndependent_iff]
  intro c hc
  set x : W := ∑ m, ((c m).re : ℂ) • u m with hx
  set x' : W := ∑ m, ((c m).im : ℂ) • u m with hx'
  have hsum : x + I • x' = 0 := by
    rw [← hc, hx, hx', Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [smul_smul, ← add_smul, mul_comm, Complex.re_add_im]
  have hxx : sy x' x = 0 := by
    rw [hx, hx', symplectic_sum_smul u h1]
    simp
  have hI : sy x' (I • x') = ‖x'‖ ^ 2 := by
    simp [sy, inner_self_eq_norm_sq_to_K, ← Complex.ofReal_pow]
  have hneg : I • x' = -x := by rw [← sub_eq_zero, sub_neg_eq_add, add_comm, hsum]
  have hx'0 : x' = 0 := by
    have h : ‖x'‖ ^ 2 = 0 := by
      rw [← hI, hneg, sy, inner_neg_right, Complex.neg_im, ← sy, hxx, neg_zero]
    simpa using h
  have hx0 : x = 0 := by rwa [hx'0, smul_zero, add_zero] at hsum
  have hre := hreal (fun m => (c m).re) (by simpa [hx] using hx0)
  have him := hreal (fun m => (c m).im) (by simpa [hx'] using hx'0)
  intro m
  exact Complex.ext (congrFun hre m) (congrFun him m)

private lemma upper_of_riemann_relations {g : ℕ} (u : Fin g → W) (Ω : ComplexSquareMatrix₈ g) (h1 : ∀ m n, sy (u m) (u n) = 0)
    (h2 : ∀ j k, sy (u j) (∑ m, Ω m k • u m) = if j = k then 1 else 0)
    (h3 : ∀ k l, sy (∑ m, Ω m k • u m) (∑ m, Ω m l • u m) = 0) : Upper Ω := by
  set G : Matrix (Fin g) (Fin g) ℝ := Matrix.of fun m n => (⟪u m, u n⟫_ℂ).re with hG
  set Bm : Matrix (Fin g) (Fin g) ℝ := Ω.map im with hB
  have hreal (m n : Fin g) : ⟪u m, u n⟫_ℂ = (G m n : ℂ) :=
    Complex.ext rfl (by simpa [sy] using h1 m n)
  have hleft (j : Fin g) (β : Fin g → ℂ) : sy (u j) (∑ n, β n • u n) = ∑ n, G j n * (β n).im := by
    rw [sy, inner_sum, Complex.im_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [inner_smul_right, hreal, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  have hGB : G * Bm = 1 := by
    ext j k
    have := h2 j k
    rw [hleft] at this
    simpa [Matrix.mul_apply, Matrix.one_apply, hB] using this
  have hGt : Gᵀ = G := by
    ext m n
    simp only [Matrix.transpose_apply, hG, Matrix.of_apply]
    rw [← inner_conj_symm, Complex.conj_re]
  have hBG : Bmᵀ * G = 1 := by
    simpa [Matrix.transpose_mul, hGt] using congrArg Matrix.transpose hGB
  have hBt : Bmᵀ = Bm := by
    calc Bmᵀ = Bmᵀ * (G * Bm) := by rw [hGB, Matrix.mul_one]
      _ = Bmᵀ * G * Bm := by rw [Matrix.mul_assoc]
      _ = Bm := by rw [hBG, Matrix.one_mul]
  have e1 (m l : Fin g) : ∑ n, G m n * (Ω n l).im = if m = l then 1 else 0 := by
    simpa [Matrix.mul_apply, Matrix.one_apply, hB] using congrFun (congrFun hGB m) l
  have e2 (k n : Fin g) : ∑ m, (Ω m k).im * G m n = if k = n then 1 else 0 := by
    simpa [Matrix.mul_apply, Matrix.one_apply, hB] using congrFun (congrFun hBG k) n
  have hA (k l : Fin g) : (Ω l k).re = (Ω k l).re := by
    have h := h3 k l
    rw [symplectic_sum_smul u h1] at h
    have hsplit : ∑ m, ∑ n, (⟪u m, u n⟫_ℂ).re * ((Ω m k).re * (Ω n l).im - (Ω m k).im * (Ω n l).re) =
        ∑ m, (Ω m k).re * ∑ n, G m n * (Ω n l).im -
          ∑ n, (∑ m, (Ω m k).im * G m n) * (Ω n l).re := by
      simp only [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm (f := fun n m => (Ω m k).im * G m n * (Ω n l).re), ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun n _ => ?_
      simp only [hG, Matrix.of_apply]
      ring
    rw [hsplit] at h
    simp only [e1, e2, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h
    linarith
  have hli : LinearIndependent ℝ u := by
    rw [Fintype.linearIndependent_iff]
    intro r hr k
    have := congrArg (fun x => sy x (∑ m, Ω m k • u m)) hr
    simp only [← Complex.coe_smul] at this
    simp only [symplectic_sum_ofReal_smul_left, h2, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true] at this
    simpa [sy] using this
  let _ : InnerProductSpace ℝ W := InnerProductSpace.complexToReal
  have hGg : G = Matrix.gram ℝ u := by
    ext m n
    rw [Matrix.gram_apply, real_inner_eq_re_inner ℂ]
    rfl
  refine ⟨?_, ?_⟩
  · ext k l
    rw [Matrix.transpose_apply]
    refine Complex.ext (hA l k).symm ?_
    have := congrFun (congrFun hBt k) l
    simpa [hB] using this
  · change Bm.PosDef
    rw [← Matrix.inv_eq_right_inv hGB, hGg]
    exact (Matrix.posDef_gram_of_linearIndependent hli).inv

end

private lemma symplectic_single_single {g : ℕ} (j k : Fin g) (a b : ℂ) :
    sy (EuclideanSpace.single j a : Euc g) (EuclideanSpace.single k b) =
      if j = k then (conj a * b).im else 0 := by
  unfold sy
  rw [EuclideanSpace.inner_single_left]
  by_cases h : j = k
  · subst h; simp
  · simp [h]

theorem Theta.periodsExist_proof [UptoEnergy] : PeriodsExist := by
  intro W _ _ _ B _ _ F g T hT
  have hdim : Module.finrank ℂ W = g := by
    have h := T.toLinearEquiv.finrank_eq
    rw [finrank_real_of_complex, finrank_real_of_complex, finrank_euclideanSpace_fin] at h
    omega
  obtain ⟨E⟩ : Nonempty (W ≃L[ℂ] (Fin g → ℂ)) :=
    ⟨ContinuousLinearEquiv.ofFinrankEq (by simp [hdim])⟩
  set E' : W →L[ℂ] (Fin g → ℂ) := E.toContinuousLinearMap with hE'
  set q : Fin g → W := fun j => T (EuclideanSpace.single j 1) with hq
  set p : Fin g → W := fun j => T (EuclideanSpace.single j I) with hp
  set Φ : B → (Fin g → ℂ) →L[ℂ] W :=
    fun b => ∑ j, ContinuousLinearMap.smulRightL ℂ (Fin g → ℂ) W (ContinuousLinearMap.proj j)
      (F.z b (q j)) with hΦ
  set Ψ : B → (Fin g → ℂ) →L[ℂ] (Fin g → ℂ) := fun b => E'.comp (Φ b) with hΨ
  set N : B → W →L[ℂ] (Fin g → ℂ) := fun b => (Ring.inverse (Ψ b)).comp E' with hN
  set Ω : B → ComplexSquareMatrix₈ g := fun b => Matrix.of fun i j => N b (F.z b (p j)) i with hΩ
  have hΦa (c : Fin g → ℂ) (b : B) : Φ b c = ∑ j, c j • F.z b (q j) := by
    simp [hΦ]
  have h11 (j k : Fin g) : sy (q j) (q k) = 0 := by
    rw [hT, symplectic_single_single]; split_ifs <;> simp
  have h12 (j k : Fin g) : sy (q j) (p k) = if j = k then 1 else 0 := by
    rw [hT, symplectic_single_single]; split_ifs <;> simp
  have h22 (j k : Fin g) : sy (p j) (p k) = 0 := by
    rw [hT, symplectic_single_single]; split_ifs <;> simp
  have key : ∀ b ∈ F.D, IsUnit (Ψ b) ∧ (∀ c, N b (Φ b c) = c) ∧ ∀ y, Φ b (N b y) = y := by
    intro b hb
    set u : Fin g → W := fun j => F.M b (F.z b (q j))
    set v : Fin g → W := fun j => F.M b (F.z b (p j))
    have hli : LinearIndependent ℂ u := linearIndependent_of_symplectic_dual u v
      (fun m n => by simp only [u]; rw [F.symp b hb]; exact h11 m n)
      (fun m n => by simp only [u, v]; rw [F.symp b hb]; exact h12 m n)
    have hinj : Function.Injective (Ψ b) := by
      intro c c' hcc
      have h0 : ∑ j, (c - c') j • u j = 0 := by
        have : Φ b c = Φ b c' := E.injective hcc
        have h' : ∑ j, (c - c') j • u j = F.M b (Φ b c - Φ b c') := by
          simp [hΦa, u, map_sum, map_smul, sub_smul, Finset.sum_sub_distrib]
        rw [h', this, sub_self, map_zero]
      have := Fintype.linearIndependent_iff.1 hli _ h0
      funext j; simpa [sub_eq_zero] using this j
    have hu : IsUnit (Ψ b) := ContinuousLinearMap.isUnit_iff_bijective.2
      ⟨hinj, LinearMap.injective_iff_surjective.1 hinj⟩
    refine ⟨hu, fun c => ?_, fun y => ?_⟩
    · change (Ring.inverse (Ψ b) * Ψ b) c = c
      rw [Ring.inverse_mul_cancel _ hu]; rfl
    · apply E.injective
      change (Ψ b * Ring.inverse (Ψ b)) (E y) = E y
      rw [Ring.mul_inverse_cancel _ hu]; rfl
  have hanΦ : AnalyticOnNhd ℂ Φ F.D := by
    intro b hb
    convert Finset.analyticAt_sum Finset.univ fun j _ =>
      ((ContinuousLinearMap.smulRightL ℂ (Fin g → ℂ) W (ContinuousLinearMap.proj j)).analyticAt _).comp
        (F.an (q j) b hb) using 1
    funext b'
    simp [hΦ, Finset.sum_apply]
  have hanN : AnalyticOnNhd ℂ N F.D := by
    intro b hb
    have hΨa : AnalyticAt ℂ Ψ b :=
      ((ContinuousLinearMap.compL ℂ (Fin g → ℂ) W (Fin g → ℂ) E').analyticAt _).comp (hanΦ b hb)
    have hinv : AnalyticAt ℂ (fun b => Ring.inverse (Ψ b)) b :=
      (analyticOnNhd_inverse _ (key b hb).1).comp hΨa
    exact (((ContinuousLinearMap.compL ℂ W (Fin g → ℂ) (Fin g → ℂ)).flip E').analyticAt _).comp hinv
  refine ⟨Ω, N, ⟨?_, ?_, hanN, ?_⟩⟩
  · intro b hb
    obtain ⟨-, -, hΦN⟩ := key b hb
    set u : Fin g → W := fun j => F.M b (F.z b (q j))
    have hv (k : Fin g) : F.M b (F.z b (p k)) = ∑ m, Ω b m k • u m := by
      have hzp : F.z b (p k) = ∑ m, Ω b m k • F.z b (q m) := by
        calc F.z b (p k) = Φ b (N b (F.z b (p k))) := (hΦN _).symm
          _ = ∑ m, Ω b m k • F.z b (q m) := by rw [hΦa]; rfl
      simp [hzp, u, map_sum, map_smul]
    refine upper_of_riemann_relations u (Ω b) (fun m n => ?_) (fun j k => ?_) (fun k l => ?_)
    · simp only [u]; rw [F.symp b hb]; exact h11 m n
    · rw [← hv]; simp only [u]; rw [F.symp b hb]; exact h12 j k
    · rw [← hv, ← hv, F.symp b hb]; exact h22 k l
  · intro i j b hb
    have h := (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin g => ℂ) i).analyticAt _ |>.comp
      ((ContinuousLinearMap.apply ℂ (Fin g → ℂ) :
        W →L[ℂ] (W →L[ℂ] (Fin g → ℂ)) →L[ℂ] (Fin g → ℂ)).analyticAt_bilinear _ |>.comp
        ((F.an (p j) b hb).prod (hanN b hb)))
    exact h
  · intro b hb x
    obtain ⟨-, hNΦ, -⟩ := key b hb
    have hx : x = ∑ j, ((x j).re • EuclideanSpace.single j (1 : ℂ) + (x j).im • EuclideanSpace.single j I) := by
      ext i
      simp only [WithLp.ofLp_sum, WithLp.ofLp_add, WithLp.ofLp_smul, Finset.sum_apply, Pi.add_apply,
        Pi.smul_apply, Finset.sum_add_distrib]
      simp [Complex.re_add_im]
    have hq' (j : Fin g) : N b (F.z b (q j)) = Pi.single j 1 := by
      rw [← hNΦ (Pi.single j 1), hΦa]
      simp [Pi.single_apply]
    have hp' (j : Fin g) : N b (F.z b (p j)) = fun i => Ω b i j := rfl
    conv_lhs => rw [hx]
    have eq1 (j : Fin g) : T (EuclideanSpace.single j 1) = q j := rfl
    have eq2 (j : Fin g) : T (EuclideanSpace.single j I) = p j := rfl
    simp only [map_sum, map_add, map_smul, ContinuousLinearMap.map_smul_of_tower, eq1, eq2, hq', hp']
    ext i
    simp [per, Matrix.mulVec, dotProduct, Pi.single_apply, Finset.sum_add_distrib, mul_comm, add_comm]

end AbcNumberFields.Torelli
