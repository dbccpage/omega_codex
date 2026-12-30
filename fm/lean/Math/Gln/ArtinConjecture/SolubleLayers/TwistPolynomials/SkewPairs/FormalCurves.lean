import Gln.ArtinConjecture.SolubleLayers.TwistPolynomials.SkewPairs.NormalForm
namespace ArtinSoluble.G.Sk
open Matrix Charts Function
open PowerSeries (C X constantCoeff)
variable {ι κ ν R R' K : Type} [CommRing R] [CommRing R'] [Field K] {c : ι → ι}

local notation "ε" => (X : PowerSeries K)

theorem eval_eq_zero_of_curves [Infinite K] (g : MvPolynomial ι K) (x₀ : ι → K)
    (h : ∀ v : ι → K, ∃ w : ι → PowerSeries K, g.aeval (fun i => C (x₀ i) + ε * C (v i) + ε ^ 2 * w i) = 0) (x : ι → K) :
    g.aeval x = 0 := by
  obtain ⟨q, hq⟩ : ∃ q : Polynomial (MvPolynomial ι K), ∀ (A : Type) [CommRing A] [Algebra K A] (u : ι → A) (e : A),
      q.eval₂ (MvPolynomial.aeval u).toRingHom e = g.aeval fun i => algebraMap K A (x₀ i) + e * u i := by
    refine ⟨g.aeval fun i => .C (.C (x₀ i)) + .X * .C (.X i), fun A _ _ u e => ?_⟩
    clear h
    induction g using MvPolynomial.induction_on with
    | C a => simp
    | add a b ha hb => simp only [map_add, Polynomial.eval₂_add, ha, hb]
    | mul_X a i ha => simp only [map_mul, Polynomial.eval₂_mul, ha]; simp [mul_comm e]
  suffices q = 0 by simpa [this] using (hq K (x - x₀) 1).symm
  by_contra h0
  obtain ⟨r, hr, nd⟩ := q.exists_eq_pow_rootMultiplicity_mul_and_not_dvd h0 0
  rw [map_zero, sub_zero] at hr nd
  refine nd (Polynomial.X_dvd_iff.2 (MvPolynomial.funext fun v => ?_))
  obtain ⟨w, hw⟩ := h v
  have := (hq _ (fun i => C (v i) + ε * w i) ε).trans (Eq.trans (by congr 2; funext i; simp; ring) hw)
  rw [hr, Polynomial.eval₂_mul, Polynomial.eval₂_X_pow] at this
  have := congrArg constantCoeff ((mul_eq_zero.1 this).resolve_left (pow_ne_zero _ PowerSeries.X_ne_zero))
  rw [Polynomial.hom_eval₂, PowerSeries.constantCoeff_X, Polynomial.eval₂_at_zero] at this
  rw [RingHom.map_zero] at this ⊢
  rw [← this]
  congr 1; ext <;> simp

variable [Fintype ι] [DecidableEq ι] [Fintype ν] [DecidableEq ν]

theorem isUnit_det {M : Matrix ι ι (PowerSeries K)} {N : Matrix ι ι K} (h : IsUnit N.det) (e : M.map constantCoeff = N) :
    IsUnit M.det := by
  rwa [PowerSeries.isUnit_iff_constantCoeff, RingHom.map_det, RingHom.mapMatrix_apply, e]

theorem lift_gram {D E : Matrix ι ι R} {U P : Matrix ι ν R} {V L : Matrix ν ι R} {B B' : Matrix ν ν R} {δ : R} (s : Dᵀ = -D)
    (hD : D = U * V) (e : D = P * B * Pᵀ + δ • E) (hL : L * P = 1) (hB : B' = B + δ • (L * E * Lᵀ)) (u : IsUnit B'.det) :
    ∃ P' : Matrix ι ν R, (P + δ • P') * B' * (P + δ • P')ᵀ = D := by
  have e1 : D * Lᵀ = P * B + δ • (E * Lᵀ) := by
    rw [e, Matrix.add_mul, Matrix.mul_assoc, ← transpose_mul, hL]; simp
  have e2 : B' = L * D * Lᵀ := by rw [hB, Matrix.mul_assoc L D, e1]; simp [Matrix.mul_add, ← Matrix.mul_assoc, hL]
  use (E * Lᵀ - P * (L * E * Lᵀ)) * B'⁻¹
  generalize hQ : P + _ = Q
  have e3 : Q * B' = D * Lᵀ := by
    rw [← hQ, Matrix.add_mul, Matrix.smul_mul, nonsing_inv_mul_cancel_right _ _ u, e1, hB]
    simp [Matrix.mul_add, smul_sub]
  have e4 : B' * Qᵀ = L * D := by simpa [show B'ᵀ = -B' from e2 ▸ gram_alt s L, s] using congrArg transpose e3
  have e5 : B' = L * U * (V * Lᵀ) := by simp [e2, hD, Matrix.mul_assoc]
  have u' : IsUnit (L * U).det := by rw [e5, det_mul] at u; exact isUnit_of_mul_isUnit_left u
  have e6 : V * Lᵀ * Qᵀ = V := by
    rw [e5, hD, Matrix.mul_assoc (L * U), ← Matrix.mul_assoc L U V] at e4
    simpa only [nonsing_inv_mul_cancel_left _ _ u'] using congrArg ((L * U)⁻¹ * ·) e4
  rw [e3, hD, Matrix.mul_assoc U, Matrix.mul_assoc U, e6]

theorem psi_line (t : R) (A A') (P P' : Matrix ι ν R) (B B' e) : ∃ F : Matrix ι ι R, psi c (A + t • A') (P + t • P') (B + t • B') e =
    psi c A P B e + t • sk c (A' + cond e 0 (P * (B' * Pᵀ + B * P'ᵀ - Bᵀ * P'ᵀ))) + t ^ 2 • F := by
  cases e
  · have : sk c (P * Bᵀ * P'ᵀ) = -sk c (P' * B * Pᵀ) := by simp [← sk_transpose, Matrix.mul_assoc]
    refine ⟨sk c (P' * B' * Pᵀ + P' * B * P'ᵀ + P * B' * P'ᵀ + t • (P' * B' * P'ᵀ)), ?_⟩
    simp [psi, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, ← Matrix.mul_assoc, this]
    module
  · exact ⟨0, by simp [psi]⟩

structure IsCurve (c : ι → ι) (n : ℕ) (G T : Pair ι K) (H : Pair ι (PowerSeries K)) : Prop where
  skew : ∀ e, IsSkew c (H e)
  rank : ∃ (U : Matrix ι (Fin n ⊕ Fin n) (PowerSeries K)) (V : Matrix (Fin n ⊕ Fin n) ι (PowerSeries K)), diff H = U * V
  jet : ∀ e, ∃ F : Matrix ι ι (PowerSeries K), H e = (G e).map C + ε • (T e).map C + ε ^ 2 • F

theorem smooth (h2 : (2 : K) ≠ 0) (hc : Involutive c) {n : ℕ} {G : Pair ι K} (h : SkewPair c (2 * n) G) (hr : 2 * n ≤ (diff G).rank) :
    ∃ x₀ : Par ι (Fin n ⊕ Fin n) → K, ∀ v : _ → K, ∃ A Y : Matrix ι ι K, ∀ H, IsCurve c n G (fun e => sk c (A + cond e 0 (diff G * Y))) H →
      ∃ w : _ → PowerSeries K, (psiAt c fun i => C (x₀ i) + ε * C (v i) + ε ^ 2 * w i) = H := by
  obtain ⟨A, P, B, hB, rfl⟩ := exists_psi h2 hc n (by omega) h
  rw [diff_psi, hB] at hr ⊢
  obtain ⟨L, hL⟩ := left_inv (P := P) <| by
    simpa [two_mul] using hr.trans ((rank_submatrix_le _ _ _).trans ((rank_mul_le_left _ _).trans (rank_mul_le_left _ _)))
  obtain ⟨Z, hZ⟩ : ∃ Z : Matrix ι (Fin n ⊕ Fin n) K, (P * J (Fin n) K * Pᵀ).submatrix id c * Z = P :=
    ⟨(Lᵀ * -J (Fin n) K).submatrix c id, by
      rw [← submatrix_mul _ _ _ _ _ hc.bijective, Matrix.mul_assoc _ Pᵀ, ← Matrix.mul_assoc Pᵀ, ← transpose_mul, hL]
      simp [Matrix.mul_assoc, J_squared]⟩
  refine ⟨par A P B, fun v => ?_⟩
  obtain ⟨A', P', B', rfl⟩ : ∃ A P B, par A P B = v := ⟨of fun a b => v (.inl (a, b)), of fun a b => v (.inr (.inl (a, b))),
    of fun a b => v (.inr (.inr (a, b))), by ext (_ | _ | _) <;> rfl⟩
  refine ⟨A', Z * (B' * Pᵀ + B * P'ᵀ - Bᵀ * P'ᵀ), fun H hH => ?_⟩
  rw [← Matrix.mul_assoc, hZ] at hH
  let A₁ := A.map C + ε • A'.map C
  let P₁ := P.map C + ε • P'.map C
  let B₁ := B.map C + ε • B'.map C
  suffices ∃ A₂ P₂ B₂, psi c (A₁ + ε ^ 2 • A₂) (P₁ + ε ^ 2 • P₂) (B₁ + ε ^ 2 • B₂) = H from
    let ⟨A₂, P₂, B₂, e⟩ := this; ⟨par A₂ P₂ B₂, e⟩
  have (e : Bool) : ∃ E, H e = psi c A₁ P₁ B₁ e + ε ^ 2 • sk c E := by
    obtain ⟨F, hF⟩ := hH.jet e
    obtain ⟨F', hF' : psi c A₁ P₁ B₁ e = _⟩ := psi_line (c := c) ε (A.map C) (A'.map C) (P.map C) (P'.map C) (B.map C) (B'.map C) e
    have d : H e - psi c A₁ P₁ B₁ e = ε ^ 2 • (F - F') := by
      rw [hF, hF', psi_map, sk_map]
      cases e <;> simp [Matrix.map_add, Matrix.map_sub, transpose_map, smul_sub]
    have := sk_half (h := C (2⁻¹ : K)) (by rw [← map_ofNat C 2, ← map_mul, inv_mul_cancel₀ h2, map_one])
      (skew_sub (N := psi c A₁ P₁ B₁ e) (hH.skew e) (sk_skew hc _)) hc
    exact ⟨C (2⁻¹ : K) • (F - F').submatrix id c, eq_add_of_sub_eq' (by rw [← this, d, ← map_smul, smul_comm]; rfl)⟩
  choose E hE using this
  obtain ⟨L₁, hL₁⟩ : ∃ L₁ : Matrix (Fin n ⊕ Fin n) ι (PowerSeries K), L₁ * P₁ = 1 := ⟨(L.map C * P₁)⁻¹ * L.map C, by
    rw [Matrix.mul_assoc]
    exact nonsing_inv_mul _ (isUnit_det (N := L * P) (by simp [hL]) (by ext; simp [mul_apply, P₁]))⟩
  obtain ⟨U, V, hUV⟩ := hH.rank
  let E₀ := E false - E true
  let B₂ := L₁ * E₀ * L₁ᵀ
  obtain ⟨P₂, hP₂⟩ := lift_gram (D := (diff H).submatrix id c) (U := U) (V := V.submatrix id c) (B := B₁ - B₁ᵀ) (δ := ε ^ 2)
    (E := E₀ - E₀ᵀ) (B' := (B₁ + ε ^ 2 • B₂) - (B₁ + ε ^ 2 • B₂)ᵀ) (alt_of_skew hc (skew_sub (hH.skew _) (hH.skew _)))
    (by rw [hUV]; rfl)
    (by rw [← gram_sub]; refine Matrix.ext fun a b => ?_; simp [diff, hE, psi, sk_apply, hc _, E₀, -transpose_mul]; ring) hL₁
    (by rw [← gram_sub, transpose_add, transpose_smul, smul_sub]; exact add_sub_add_comm _ _ _ _)
    (isUnit_det (isUnit_det_J (Fin n) K) (by ext; simp [← hB, B₁]))
  refine ⟨E true, P₂, B₂, ?_⟩
  have t : psi c (A₁ + ε ^ 2 • E true) (P₁ + ε ^ 2 • P₂) (B₁ + ε ^ 2 • B₂) true = H true := by simp [hE, psi]
  have d := diff_psi (c := c) (A₁ + ε ^ 2 • E true) (P₁ + ε ^ 2 • P₂) (B₁ + ε ^ 2 • B₂)
  rw [hP₂, submatrix_submatrix, hc.comp_self, diff, t] at d
  exact funext (Bool.forall_bool.2 ⟨sub_left_inj.1 d, t⟩)

noncomputable def curve (G : Matrix ι ι K) (t : ι → K) : Matrix ι ι (PowerSeries K) := matrixResolventSlope (G.map C) fun i => ε * C (t i)

theorem unit_curve (G : Matrix ι ι K) (t : ι → K) : IsUnit (1 + diagonal (fun i => ε * C (t i)) * G.map C).det :=
  isUnit_det (N := 1) (by simp) (by ext; simp [one_apply])

theorem matrixResolventSlope_eq_iff {G M : Matrix ι ι R} {t : ι → R} (u : IsUnit (1 + diagonal t * G).det) :
    matrixResolventSlope G t = M ↔ M + M * diagonal t * G = G := by
  have := invertibleOfIsUnitDet _ u
  rw [matrixResolventSlope, mul_inv_eq_iff_eq_mul_of_invertible, mul_add, mul_one, mul_assoc, eq_comm]

theorem slope_swap {G M T : Matrix ι ι R} (h : M + M * T * G = G) : M + G * T * M = G := by
  have : (1 + G * T) * (1 - M * T) = 1 := mul_eq_one_comm.1 (by linear_combination (norm := noncomm_ring) -(h * T))
  linear_combination (norm := noncomm_ring) this * G + (1 + G * T) * h

theorem isCurve (h2 : (2 : K) ≠ 0) (hc : Involutive c) {n} {G : Pair ι K} (h : SkewPair c (2 * n) G) {t : ι → K}
    (ht : ∀ z, t (c z) = -t z) : IsCurve c n G (fun e => -(G e * diagonal t * G e)) fun e => curve (G e) t := by
  have e1 e := (matrixResolventSlope_eq_iff (M := curve (G e) t) (unit_curve (G e) t)).1 rfl
  have e2 e := slope_swap (e1 e)
  refine ⟨fun e a b => ?_, ?_, fun e => ?_⟩
  · have : curve (G e) t = dagger c (curve (G e) t) := (matrixResolventSlope_eq_iff (unit_curve _ _)).2 <| Matrix.ext fun a b => by
      have := congrFun₂ (e2 e) (c b) (c a)
      rw [Matrix.add_apply, mul_apply] at this ⊢
      rw [← hc.bijective.sum_comp] at this
      simp only [mul_diagonal, dagger, of_apply, map_apply, h.skew e _ _, ht, map_neg] at this ⊢
      rw [← neg_inj, ← this, neg_add, neg_neg, ← Finset.sum_neg_distrib]
      congr 2; funext x; ring
    simp [congrFun₂ this a b, dagger]
  · obtain ⟨A, P, B, -, hG⟩ := exists_psi h2 hc n (by omega) h
    obtain ⟨V, hV⟩ : ∃ V : Matrix _ ι K, diff G = P * V :=
      ⟨((B - Bᵀ) * Pᵀ).submatrix id c, by rw [← hG, diff_psi, Matrix.mul_assoc]; rfl⟩
    generalize diagonal (fun i => ε * C (t i)) = T at e1 e2
    have : (diff fun e => curve (G e) t) = (1 - curve (G false) t * T) * (diff G).map C * (1 - T * curve (G true) t) := by
      rw [diff, diff, Matrix.map_sub _ (map_sub C)]
      linear_combination (norm := noncomm_ring) e1 false * (1 - T * curve (G true) t) - (1 - curve (G false) t * T) * e2 true
    rw [hV, Matrix.map_mul, ← Matrix.mul_assoc, Matrix.mul_assoc] at this
    exact ⟨_, _, this⟩
  · have := eq_sub_of_add_eq (e1 e)
    rw [show diagonal (fun i => ε * C (t i)) = ε • (diagonal t).map C by rw [diagonal_map (map_zero _), ← diagonal_smul]; rfl] at this
    rw [Matrix.map_neg _ (map_neg C), Matrix.map_mul, Matrix.map_mul]
    generalize (diagonal t).map C = T at this ⊢
    refine ⟨curve (G e) t * T * (G e).map C * T * (G e).map C, ?_⟩
    conv_lhs => rw [this, this]
    simp [sub_mul, smul_sub, smul_smul, sq]; abel

omit [Fintype ι] [DecidableEq ι] in
theorem IsCurve.block {cZ : κ → κ} {n} {G T : Pair (ι ⊕ κ) K} {H} (h : IsCurve (Sum.map c cZ) n G T H) :
    IsCurve c n (fun e => (G e).toBlocks₁₁) (fun e => (T e).toBlocks₁₁) fun e => (H e).toBlocks₁₁ :=
  ⟨fun e a b => h.skew e (.inl a) (.inl b),
    let ⟨U, V, e⟩ := h.rank; ⟨U.submatrix .inl id, V.submatrix id .inl, congrArg toBlocks₁₁ e⟩,
    fun e => let ⟨F, e⟩ := h.jet e; ⟨F.toBlocks₁₁, congrArg toBlocks₁₁ e⟩⟩

theorem aeval_curve [Infinite K] {σ τ : Type} [Fintype σ] {W : σ → Type} [∀ s, Fintype (W s)] [∀ s, DecidableEq (W s)]
    (G : ∀ s, Matrix (W s) (W s) K) (t : ∀ s, W s → K) (s : τ → σ) (a b : ∀ k, W (s k)) (f : MvPolynomial τ K)
    (h : ∀ x : K, (∀ s, (1 + diagonal (x • t s) * G s).det ≠ 0) → f.eval (fun k => matrixResolventSlope (G _) (x • t _) (a k) (b k)) = 0) :
    f.aeval (fun k => curve (G _) (t _) (a k) (b k)) = 0 := by
  let δ {A : Type} [CommRing A] [Algebra K A] (x : A) : A :=
    ∏ s, (1 + diagonal (fun i => x * algebraMap K A (t s i)) * (G s).map (algebraMap K A)).det
  let z {A : Type} [CommRing A] [Algebra K A] (x : A) : A :=
    f.aeval fun k => matrixResolventSlope ((G _).map (algebraMap K A)) (fun i => x * algebraMap K A (t _ i)) (a k) (b k)
  have hδ {A B : Type} [CommRing A] [Algebra K A] [CommRing B] [Algebra K B] (j : A →ₐ[K] B) x : j (δ x) = δ (j x) := by
    simp only [δ, map_prod, AlgHom.map_det, map_add, map_mul, map_one]; simp [comp_def]
  have hz {A B : Type} [CommRing A] [Algebra K A] [CommRing B] [Algebra K B] (j : A →ₐ[K] B) x (u : IsUnit (δ x)) :
      j (z x) = z (j x) := by
    have u' : IsUnit (δ (j x)) := hδ j x ▸ u.map j
    simp only [z, MvPolynomial.comp_aeval_apply]
    congr 2; funext k
    have := congrArg j.mapMatrix ((matrixResolventSlope_eq_iff (IsUnit.prod_univ_iff.1 u (s k))).1 rfl)
    generalize matrixResolventSlope ((G (s k)).map (algebraMap K A)) _ = M at this ⊢
    simp only [map_add, map_mul] at this
    rw [(matrixResolventSlope_eq_iff (M := M.map j) (IsUnit.prod_univ_iff.1 u' (s k))).2 (by simpa [comp_def] using this)]; rfl
  have h0 (x : K) (u : δ x ≠ 0) : z x = 0 := h x fun s => Finset.prod_ne_zero_iff.1 u s (Finset.mem_univ _)
  have uε : IsUnit (δ ε) := IsUnit.prod_univ_iff.2 fun s => unit_curve (G s) (t s)
  show z ε = 0
  clear_value z δ
  let d := δ (.X : Polynomial K)
  let i := IsScalarTower.toAlgHom K (Polynomial K) (Localization.Away d)
  have hd {A : Type} [CommRing A] [Algebra K A] (x : A) : Polynomial.aeval x d = δ x := by rw [hδ, Polynomial.aeval_X]
  obtain ⟨m, q, hq : z (i .X) * i d ^ m = i q⟩ := IsLocalization.Away.surj d (z (i .X))
  have key {A : Type} [CommRing A] [Algebra K A] (x : A) (u : IsUnit (δ x)) : z x * δ x ^ m = Polynomial.aeval x q := by
    obtain ⟨j, hj⟩ : ∃ j : _ →ₐ[K] A, ∀ q, j (i q) = Polynomial.aeval x q :=
      ⟨IsLocalization.liftAlgHom (M := .powers d) (f := Polynomial.aeval x) (by rintro ⟨_, n, rfl⟩; simpa [hd] using u.pow n),
        fun q => by simp [i]⟩
    rw [← hj, ← hq, map_mul, hz _ _ (hδ i _ ▸ IsLocalization.Away.algebraMap_isUnit d), map_pow, hj, hj, hd, Polynomial.aeval_X]
  have : q * d = 0 := Polynomial.funext fun x => by
    rw [← Polynomial.coe_aeval_eq_eval, map_mul, hd, map_zero]
    by_cases u : δ x = 0
    · simp [u]
    · rw [← key x (Ne.isUnit u), h0 x u]; simp
  simpa [← key ε uε, hd, uε.ne_zero] using congrArg (Polynomial.aeval ε) this

end ArtinSoluble.G.Sk
