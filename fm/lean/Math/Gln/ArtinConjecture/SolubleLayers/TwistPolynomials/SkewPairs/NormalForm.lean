import Gln.ArtinConjecture.SolubleLayers.TwistPolynomials.Basic
namespace ArtinSoluble.G.Sk
open Matrix Charts Function
variable {ι κ ν R R' K : Type} [CommRing R] [CommRing R'] [Field K] {c : ι → ι}

theorem alt_iff {M : Matrix ι ι R} : IsSkew id M ↔ Mᵀ = -M := by rw [← Matrix.ext_iff]; rfl

def sk (c : ι → ι) : Matrix ι ι R →ₗ[R] Matrix ι ι R where
  toFun X := (X - Xᵀ).submatrix id c
  map_add' _ _ := by ext; simp; ring
  map_smul' _ _ := by ext; simp; ring

theorem sk_def (X : Matrix ι ι R) : sk c X = (X - Xᵀ).submatrix id c := rfl
theorem sk_apply (X : Matrix ι ι R) (a b) : sk c X a b = X a (c b) - X (c b) a := rfl
theorem sk_skew (hc : Involutive c) (X : Matrix ι ι R) : IsSkew c (sk c X) := fun a b => by simp [sk_apply, hc _]
theorem sk_map (f : R →+* R') (X : Matrix ι ι R) : (sk c X).map f = sk c (X.map f) := by ext; simp [sk_apply]
theorem sk_transpose (X : Matrix ι ι R) : sk c Xᵀ = -sk c X := by ext; simp [sk_apply]
theorem sk_half {h : R} (hh : h * 2 = 1) {M : Matrix ι ι R} (s : IsSkew c M) (hc : Involutive c) :
    sk c (h • M.submatrix id c) = M := by ext a b; simp [sk_apply, hc _, s a b]; linear_combination M a b * hh
theorem skew_sub {M N : Matrix ι ι R} (h : IsSkew c M) (h' : IsSkew c N) : IsSkew c (M - N) := fun a b => by
  simp [h a b, h' a b]; ring
theorem alt_of_skew (hc : Involutive c) {M : Matrix ι ι R} (h : IsSkew c M) : (M.submatrix id c)ᵀ = -M.submatrix id c := by
  ext a b; simpa [hc _] using h a (c b)

variable [Fintype ν]

theorem gram_alt {M : Matrix ν ν R} (h : Mᵀ = -M) (P : Matrix ι ν R) : (P * M * Pᵀ)ᵀ = -(P * M * Pᵀ) := by
  simp [h, Matrix.mul_assoc]
theorem gram_sub (M : Matrix ν ν R) (P : Matrix ι ν R) : P * M * Pᵀ - (P * M * Pᵀ)ᵀ = P * (M - Mᵀ) * Pᵀ := by
  simp [Matrix.mul_assoc, Matrix.mul_sub, Matrix.sub_mul]

def psi (c : ι → ι) (A : Matrix ι ι R) (P : Matrix ι ν R) (B : Matrix ν ν R) : Pair ι R :=
  fun e => sk c (A + cond e 0 (P * B * Pᵀ))

theorem psi_map (f : R →+* R') (A) (P : Matrix ι ν R) (B e) : (psi c A P B e).map f = psi c (A.map f) (P.map f) (B.map f) e := by
  rw [psi, sk_map]; cases e <;> simp [psi, Matrix.map_add, transpose_map]

theorem diff_psi (A) (P : Matrix ι ν R) (B) : diff (psi c A P B) = (P * (B - Bᵀ) * Pᵀ).submatrix id c := by
  rw [← gram_sub, ← sk_def]; simp [diff, psi]

abbrev Par (ι ν : Type) := ι × ι ⊕ ι × ν ⊕ ν × ν
def par (A : Matrix ι ι R) (P : Matrix ι ν R) (B : Matrix ν ν R) : Par ι ν → R :=
  Sum.elim (fun x => A x.1 x.2) (Sum.elim (fun x => P x.1 x.2) fun x => B x.1 x.2)
def psiAt (c : ι → ι) (x : Par ι ν → R) : Pair ι R :=
  psi c (of fun a b => x (.inl (a, b))) (of fun a b => x (.inr (.inl (a, b)))) (of fun a b => x (.inr (.inr (a, b))))

theorem map_psiAt (f : R →+* R') (x : Par ι ν → R) (k) : f (ents (psiAt c x) k) = ents (psiAt c fun i => f (x i)) k :=
  congrFun₂ (psi_map f _ _ _ k.1) _ _

theorem aeval_psiAt [Algebra R R'] {τ : Type} (x : τ → R') (j : Par ι ν → τ) (k) :
    MvPolynomial.aeval x (ents (psiAt c fun i => MvPolynomial.X (R := R) (j i)) k) = ents (psiAt c fun i => x (j i)) k :=
  (map_psiAt (MvPolynomial.aeval (R := R) x).toRingHom _ k).trans (by simp)

variable [Fintype ι] [Fintype κ]

theorem rank_gram (M : Matrix ν ν K) (P : Matrix ι ν K) : (P * M * Pᵀ).rank ≤ M.rank :=
  (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)

theorem skeleton {μ : Type} {M : Matrix ι κ K} (a : μ → ι) (b : ν → κ) (h : M.rank ≤ (M.submatrix a b).rank) :
    ∃ T : Matrix ν κ K, M.submatrix id b * T = M := by
  have h := h.trans (rank_submatrix_le (M.submatrix id b) a id)
  have e : LinearMap.range (M.submatrix id b).mulVecLin = LinearMap.range M.mulVecLin := by
    refine Submodule.eq_of_le_of_finrank_le ?_ h
    rw [range_mulVecLin, range_mulVecLin]
    exact Submodule.span_mono (by rintro _ ⟨i, rfl⟩; exact ⟨b i, rfl⟩)
  choose T hT using fun k => e.ge ((range_mulVecLin M).ge (Submodule.subset_span ⟨k, rfl⟩))
  exact ⟨(of T)ᵀ, Matrix.ext fun i k => congrFun (hT k) i⟩

variable [DecidableEq ι] [DecidableEq κ] [DecidableEq ν]

theorem psi_skewPair (hc : Involutive c) {r} (h : Fintype.card ν ≤ r) (A) (P : Matrix ι ν K) (B) : SkewPair c r (psi c A P B) :=
  ⟨fun _ => sk_skew hc _, by
    rw [diff_psi]; exact (rank_submatrix_le _ _ _).trans <| (rank_gram _ _).trans <| (rank_le_card_width _).trans h⟩

theorem left_inv {P : Matrix ι ν K} (h : Fintype.card ν ≤ P.rank) : ∃ L : Matrix ν ι K, L * P = 1 := by
  have : LinearMap.range Pᵀ.mulVecLin = ⊤ := Submodule.eq_of_le_of_finrank_le le_top <| by
    rw [finrank_top, Module.finrank_fintype_fun_eq_card]; exact h.trans (rank_transpose P).ge
  obtain ⟨L, hL⟩ := mulVec_surjective_iff_exists_right_inverse.1 (LinearMap.range_eq_top.1 this)
  exact ⟨Lᵀ, by simpa using congrArg transpose hL⟩

theorem step (h2 : (2 : K) ≠ 0) {M : Matrix ι ι K} (h : Mᵀ = -M) (h0 : M ≠ 0) :
    ∃ x y, (M - wedge id x y).rank + 2 ≤ M.rank := by
  obtain ⟨i, j, n⟩ : ∃ i j, M i j ≠ 0 := by simpa [← Matrix.ext_iff] using h0
  have s a b : M b a = -M a b := congrFun₂ h a b
  have d a : M a a = 0 := mul_left_cancel₀ h2 (by linear_combination s a a)
  use fun a => M a i / M i j, fun a => M a j
  generalize hN : M - _ = N
  have N' a b : N a b = M a b - (M a i / M i j * M b j - M a j * (M b i / M i j)) := by rw [← hN]; rfl
  have col b : M.col b ∈ LinearMap.range M.mulVecLin := ⟨Pi.single b 1, by simp⟩
  have le (V : Submodule K (ι → K)) (h : ∀ b, N.col b ∈ V) : LinearMap.range N.mulVecLin ≤ V := by
    rwa [range_mulVecLin, Submodule.span_le, Set.range_subset_iff]
  let V := LinearMap.range M.mulVecLin ⊓ LinearMap.ker (LinearMap.proj i)
  have h1 : V < LinearMap.range M.mulVecLin := inf_lt_left.2 fun h => n (h (col j))
  have h3 : LinearMap.range N.mulVecLin < V := by
    refine lt_of_le_not_ge (le _ fun b => ⟨?_, by simp [N', d, s i b]; field_simp; ring⟩) fun h => n ?_
    · rw [show N.col b = M.col b - (M b j / M i j) • M.col i + (M b i / M i j) • M.col j by ext; simp [N']; ring]
      exact add_mem (sub_mem (col _) (Submodule.smul_mem _ _ (col _))) (Submodule.smul_mem _ _ (col _))
    · simpa [s i j] using le (LinearMap.ker (LinearMap.proj j)) (fun b => by simp [N', d, s j b, s i j, neg_div, n]) (h ⟨col i, d i⟩)
  exact (Nat.succ_le_succ (Submodule.finrank_lt_finrank_of_lt h3)).trans (Submodule.finrank_lt_finrank_of_lt h1)

theorem wedges (h2 : (2 : K) ≠ 0) (n : ℕ) {M : Matrix ι ι K} (h : Mᵀ = -M) (hr : M.rank ≤ 2 * n + 1) :
    ∃ x y : Fin n → ι → K, M = ∑ i, wedge id (x i) (y i) := by
  by_cases h0 : M = 0
  · exact ⟨0, 0, by ext; simp [h0, wedge, Matrix.sum_apply, -Finset.sum_const]⟩
  obtain ⟨a, b, e⟩ := step h2 h h0
  match n with
  | 0 => omega
  | n + 1 =>
    obtain ⟨x, y, e⟩ := wedges h2 n (M := M - wedge id a b)
      (alt_iff.1 (skew_sub (alt_iff.2 h) fun _ _ => by simp [wedge]; ring)) (by omega)
    exact ⟨Fin.cons a x, Fin.cons b y, by simp [Fin.sum_univ_succ, ← e]⟩

theorem normal (h2 : (2 : K) ≠ 0) (n : ℕ) {M : Matrix ι ι K} (h : Mᵀ = -M) (hr : M.rank ≤ 2 * n + 1) :
    ∃ P : Matrix ι (Fin n ⊕ Fin n) K, P * J (Fin n) K * Pᵀ = M := by
  obtain ⟨x, y, rfl⟩ := wedges h2 n h hr
  refine ⟨fromCols (of y)ᵀ (of x)ᵀ, ?_⟩
  rw [J, fromCols_mul_fromBlocks]
  ext a b
  simp [mul_apply, wedge, Matrix.sum_apply, ← sub_eq_add_neg]

theorem rank_even (h2 : (2 : K) ≠ 0) (hc : Involutive c) {M : Matrix ι ι K} (h : IsSkew c M) : ∃ n, M.rank = 2 * n := by
  have e : (M.submatrix id c).rank = M.rank := rank_submatrix M (.refl _) hc.toPerm
  obtain ⟨P, hP⟩ := normal h2 (M.rank / 2) (alt_of_skew hc h) (by omega)
  have := (rank_gram (J _ K) P).trans (rank_le_card_width _)
  simp only [hP, Fintype.card_sum, Fintype.card_fin] at this
  exact ⟨M.rank / 2, by omega⟩

theorem exists_psi (h2 : (2 : K) ≠ 0) (hc : Involutive c) {r} (n : ℕ) (hr : r ≤ 2 * n + 1) {G : Pair ι K} (h : SkewPair c r G) :
    ∃ A P B, B - Bᵀ = J (Fin n) K ∧ psi c A P B = G := by
  obtain ⟨P, hP⟩ := normal h2 n (alt_of_skew hc (skew_sub (h.skew false) (h.skew true)))
    ((rank_submatrix_le _ _ _).trans (h.rank.trans hr))
  have hh := inv_mul_cancel₀ h2
  refine ⟨(2⁻¹ : K) • (G true).submatrix id c, P, (2⁻¹ : K) • J _ K,
    sk_half hh (alt_iff.2 (J_transpose _ _)) fun _ => rfl, funext fun e => ?_⟩
  refine .trans (congrArg (sk c) ?_) (sk_half hh (h.skew e) hc)
  cases e
  · ext; simp [hP]; ring
  · simp

theorem represents (h2 : (2 : K) ≠ 0) {M : Matrix κ κ K} {N : Matrix ι ι K} (hM : Mᵀ = -M) (hN : Nᵀ = -N)
    (h : N.rank ≤ M.rank) : ∃ Q : Matrix ι κ K, Q * M * Qᵀ = N := by
  obtain ⟨n, hn⟩ := rank_even h2 (fun _ => rfl) (alt_iff.2 hM)
  obtain ⟨P', rfl⟩ := normal h2 n hN (by omega)
  obtain ⟨P, rfl⟩ := normal h2 n hM (by omega)
  obtain ⟨L, hL⟩ := left_inv (P := P) <| by
    simpa [two_mul] using hn.ge.trans ((rank_mul_le_left _ _).trans (rank_mul_le_left _ _))
  refine ⟨P' * L, ?_⟩
  calc _ = P' * (L * P) * J (Fin n) K * (P' * (L * P))ᵀ := by simp [Matrix.mul_assoc]
    _ = _ := by rw [hL, Matrix.mul_one]

def extendMatrixByZero (f : κ → ι) (M : Matrix κ κ K) : Matrix ι ι K :=
  (1 : Matrix ι ι K).submatrix id f * M * ((1 : Matrix ι ι K).submatrix id f)ᵀ

theorem submatrix_extendMatrixByZero {f : κ → ι} (hf : Injective f) (M : Matrix κ κ K) : (extendMatrixByZero f M).submatrix f f = M := by
  ext; simp [extendMatrixByZero, mul_apply, one_apply, hf.eq_iff]

variable (K) in
theorem exists_alt {r : ℕ} (hr : Even r) (h : r ≤ Fintype.card ι) : ∃ M : Matrix ι ι K, Mᵀ = -M ∧ M.rank = r := by
  obtain ⟨n, rfl⟩ := hr
  obtain ⟨f⟩ : Nonempty (Fin n ⊕ Fin n ↪ ι) := Embedding.nonempty_of_card_le (by simpa)
  refine ⟨extendMatrixByZero f (J _ K), gram_alt (J_transpose _ _) _, (le_antisymm (rank_gram _ _) ?_).trans ?_⟩
  · exact (congrArg rank (submatrix_extendMatrixByZero f.injective _)).ge.trans (rank_submatrix_le _ _ _)
  · simpa using rank_of_det_ne_zero (isUnit_det_J (Fin n) K).ne_zero

theorem exists_extension (hc : Involutive c) {f : κ → ι} (hf : Injective f) {c' : κ → κ} (e : ∀ i, f (c' i) = c (f i)) {r}
    {H : Pair κ K} (h : SkewPair c' r H) : ∃ G : Pair ι K, SkewPair c r G ∧ (fun e => (G e).submatrix f f) = H := by
  have hc' : Involutive c' := fun i => hf (by simp [e, hc _])
  refine ⟨fun t => extendMatrixByZero f (H t), ⟨fun t a b => ?_, ?_⟩, funext fun _ => submatrix_extendMatrixByZero hf _⟩
  · simp only [extendMatrixByZero, mul_apply, Finset.sum_mul, ← Finset.sum_neg_distrib]
    rw [Finset.sum_comm]
    refine (Fintype.sum_bijective _ hc'.bijective _ _ fun x => Fintype.sum_bijective _ hc'.bijective _ _ fun y => ?_).symm
    simp only [transpose_apply, submatrix_apply, id, e, one_apply, hc.injective.eq_iff, h.skew t y x]; ring
  · simp only [diff, extendMatrixByZero, ← Matrix.sub_mul, ← Matrix.mul_sub]
    exact (rank_gram _ _).trans h.rank

theorem exists_both [Infinite K] (F G : MvPolynomial (ι × κ) K) {f g : Matrix ι κ K → K}
    (h : ∀ j : MvPolynomial (ι × κ) K →+* K, j ∘ MvPolynomial.C = id →
      j F = f ((mvPolynomialX ι κ K).map j) ∧ j G = g ((mvPolynomialX ι κ K).map j))
    (hf : ∃ P, f P ≠ 0) (hg : ∃ P, g P ≠ 0) : ∃ P, f P ≠ 0 ∧ g P ≠ 0 := by
  have e (P : Matrix ι κ K) : F.eval (fun x => P x.1 x.2) = f P ∧ G.eval (fun x => P x.1 x.2) = g P := by
    convert h (MvPolynomial.eval fun x => P x.1 x.2) (by ext; simp) <;> (ext; simp)
  obtain ⟨⟨P, hP⟩, Q, hQ⟩ := And.intro hf hg
  have : F * G ≠ 0 := mul_ne_zero (fun z => hP (by simp [← (e P).1, z])) fun z => hQ (by simp [← (e Q).2, z])
  obtain ⟨x, hx⟩ := not_forall.1 (mt MvPolynomial.funext this)
  exact ⟨of fun a b => x (a, b), by simpa [← (e _).1, ← (e _).2] using hx⟩

end ArtinSoluble.G.Sk
