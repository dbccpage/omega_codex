import Gln.ArtinConjecture.SolubleLayers.TwistPolynomials.SkewPairs.NormalForm
namespace ArtinSoluble.G.Sk
open Matrix Charts Function
variable {ι κ ν R R' K K' : Type} [CommRing R] [CommRing R'] [Field K] [Field K'] [Fintype ι] [DecidableEq ι] [Fintype κ]
  [DecidableEq κ] {c : ι → ι} {cZ : κ → κ}

theorem exact_of_special [Fintype ν] [DecidableEq ν] (i : R →+* K) (f : R →+* K') (hi : Injective i) (A : Matrix ι κ R) (B : Matrix ν ι R)
    (h0 : ∀ z, B.map i *ᵥ (A.map i).col z = 0) (h : LinearMap.ker (B.map f).mulVecLin ≤ LinearMap.range (A.map f).mulVecLin) :
    LinearMap.ker (B.map i).mulVecLin ≤ LinearMap.range (A.map i).mulVecLin := by
  have le {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] (M : Matrix m n R) : (M.map f).rank ≤ (M.map i).rank := by
    obtain ⟨a, b, e⟩ := (G.le_rank_iff (M.map f) _).1 le_rfl
    refine (G.le_rank_iff _ _).2 ⟨a, b, fun z => e ((f.map_det (M.submatrix a b)).symm.trans ?_)⟩
    rw [(map_eq_zero_iff i hi).1 ((i.map_det (M.submatrix a b)).trans z), map_zero]
  refine (Submodule.eq_of_le_of_finrank_le (by rwa [range_mulVecLin, Submodule.span_le, Set.range_subset_iff]) ?_).ge
  have := Submodule.finrank_mono h
  have := (B.map f).mulVecLin.finrank_range_add_finrank_ker
  have := (B.map i).mulVecLin.finrank_range_add_finrank_ker
  have a := le A
  have b := le B
  unfold rank at a b
  have : Module.finrank K (ι → K) = Module.finrank K' (ι → K') := by simp
  omega

def wd (x y : Bool → ι → R) (k : Bool × ι × ι) : R := x k.1 k.2.1 * y k.1 k.2.2 - y k.1 k.2.1 * x k.1 k.2.2

def dMat (cZ : κ → κ) (G : Pair (ι ⊕ κ) R) : Matrix (Bool × ι × ι) κ R :=
  of fun k z => wd (fun e a => G e (.inl a) (.inr z)) (fun e a => G e (.inl a) (.inr (cZ z))) k

def eMat (X : Matrix ι ι R) : Matrix (Bool × ι × ι ⊕ ι × ι) (Bool × ι × ι) R :=
  fromRows (of fun k l => (if l = (k.1, k.2.2, k.2.1) then 1 else 0) + if l = k then 1 else 0)
    (of fun k l => (if l.1 then -1 else 1) * (X k.1 l.2.1 * X k.2 l.2.2))

theorem eMat_iff (X : Matrix ι ι R) (T : Pair ι R) : eMat X *ᵥ ents T = 0 ↔ (∀ e, IsSkew id (T e)) ∧ X * (diff T * Xᵀ) = 0 := by
  rw [funext_iff, Sum.forall, ← Matrix.ext_iff]
  simp only [Prod.forall]
  refine and_congr (forall₃_congr fun e a b => ?_) (forall₂_congr fun a b => Eq.congr_left ?_)
  · simp [eMat, mulVec, dotProduct, add_mul, Finset.sum_add_distrib, ents, add_eq_zero_iff_eq_neg]
  · simp only [mulVec, dotProduct, Fintype.sum_prod_type, Fintype.sum_bool, mul_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
    congr! 2; simp [eMat, ents, diff]; ring

theorem eMat_wd {X : Matrix ι ι R} {x y : Bool → ι → R} (hx : X *ᵥ (x false - x true) = 0) (hy : X *ᵥ (y false - y true) = 0) :
    eMat X *ᵥ wd x y = 0 := by
  rw [mulVec_sub, sub_eq_zero] at hx hy
  refine (eMat_iff X fun e => vecMulVec (x e) (y e) - vecMulVec (y e) (x e)).2 ⟨fun e a b => by simp [vecMulVec]; ring, ?_⟩
  simp [diff, sub_mul, mul_sub, vecMulVec_mul, mul_vecMulVec, vecMul_transpose, hx, hy]

theorem exists_cols {V : Type} [Zero V] [Fintype ν] (hZ : Involutive cZ) (sp : ∀ z, cZ z ≠ z) (h : 2 * Fintype.card ν ≤ Fintype.card κ)
    (x y : ν → V) : ∃ v : κ → V, ∀ a, ∃ z, v z = x a ∧ v (cZ z) = y a := by
  have o := Fintype.equivFin κ
  have := Fintype.card_le_of_surjective (fun z : Bool × {z // o z < o (cZ z)} => cond z.1 z.2.1 (cZ z.2)) fun z =>
    (lt_or_gt_of_ne (o.injective.ne (sp z))).elim (fun l => ⟨(false, ⟨cZ z, by rwa [hZ]⟩), hZ z⟩) fun l => ⟨(true, ⟨z, l⟩), rfl⟩
  rw [Fintype.card_prod, Fintype.card_bool] at this
  obtain ⟨f⟩ : Nonempty (ν ↪ {z // o z < o (cZ z)}) := Embedding.nonempty_of_card_le (by omega)
  have inj : Injective fun a => (f a).1 := Subtype.val_injective.comp f.injective
  refine ⟨fun z => if o z < o (cZ z) then extend (fun a => (f a).1) x 0 z else extend (fun a => (f a).1) y 0 (cZ z),
    fun a => ⟨f a, (if_pos (f a).2).trans (inj.extend_apply _ _ a), ?_⟩⟩
  simp only [hZ _]
  exact (if_neg (f a).2.not_gt).trans (inj.extend_apply _ _ a)

theorem exists_special (h2 : (2 : K) ≠ 0) (hc : Involutive c) (hZ : Involutive cZ) (sp : ∀ z, cZ z ≠ z)
    (large : 8 * Fintype.card ι ^ 2 ≤ Fintype.card κ) {M : Matrix ι ι K} (hM : Mᵀ = -M) :
    ∃ H : Pair (ι ⊕ κ) K, SkewPair (Sum.map c cZ) M.rank H ∧ (diff H).toBlocks₁₁ = M.submatrix id c ∧
      ∀ g : Matrix ι ι K, LinearMap.ker (eMat (1 - M * g)).mulVecLin ≤ LinearMap.range (dMat cZ H).mulVecLin := by
  obtain ⟨v, hv⟩ := exists_cols (ν := Bool × ι × ι) (V := (ι → K) × (ι → K)) hZ sp (by simp; nlinarith)
    (fun k => cond k.1 (Pi.single k.2.1 1, 0) (0, Pi.single k.2.1 1)) fun k => (Pi.single k.2.2 1, 0)
  choose z hz using hv
  have inv : Involutive (Sum.map c cZ) := by rintro (a | a) <;> simp [hc _, hZ _]
  let P : Matrix (ι ⊕ κ) ι K := fromRows 1 (of fun z => (v (cZ z)).2)
  let H := psi (Sum.map c cZ) (fromBlocks 0 (of fun a z => (v (cZ z)).1 a) 0 0) P ((2⁻¹ : K) • M)
  have half {N : Matrix ι ι K} (h : IsSkew id N) : (2⁻¹ : K) • N - ((2⁻¹ : K) • N)ᵀ = N := sk_half (inv_mul_cancel₀ h2) h fun _ => rfl
  have d : diff H = (P * M * Pᵀ).submatrix id (Sum.map c cZ) := by rw [diff_psi, half (alt_iff.2 hM)]
  have t a z : H true (.inl a) (.inr z) = (v z).1 a := by simp [H, psi, sk_apply, hZ _]
  have f a z : H false (.inl a) (.inr z) = (v z).1 a + (M *ᵥ (v z).2) a := by
    rw [eq_add_of_sub_eq' d]; simp [t, P, hZ _, mul_apply, mulVec, dotProduct]
  refine ⟨H, ⟨fun _ => sk_skew inv _, d ▸ (rank_submatrix_le _ _ _).trans (rank_gram _ _)⟩,
    by ext; simp [d, toBlocks₁₁, P, mul_apply, one_apply], fun g T hT => ?_⟩
  obtain ⟨T, rfl⟩ : ∃ T' : Pair ι K, ents T' = T := ⟨fun e => of fun a b => T (e, a, b), rfl⟩
  obtain ⟨s, e⟩ := (eMat_iff _ T).1 hT
  obtain ⟨A, hA⟩ : ∃ A, A - Aᵀ = T true := ⟨_, half (s _)⟩
  obtain ⟨N, hN⟩ : ∃ N, N - Nᵀ = diff T := ⟨_, half (skew_sub (s _) (s _))⟩
  obtain ⟨Y, hY⟩ : ∃ Y : Matrix ι ι K, diff T = M * Y - (M * Y)ᵀ := ⟨g * (N - Nᵀ - N * (M * g)ᵀ), by
    simp only [← hN, transpose_mul, transpose_sub, transpose_transpose, transpose_one] at e ⊢
    linear_combination (norm := noncomm_ring) e⟩
  have : ents T = ∑ k, cond k.1 A Y k.2.1 k.2.2 • (dMat cZ H).col (z k) := by
    ext ⟨e, a, b⟩
    cases e <;> simp [ents, eq_add_of_sub_eq' hY, ← hA, dMat, wd, t, f, hz, Fintype.sum_prod_type, mul_sub, Pi.single_apply,
      mul_apply, mul_comm (Y _ _)]
    ring
  rw [this]
  exact sum_mem fun k _ => Submodule.smul_mem _ _ ⟨Pi.single (z k) 1, by simp⟩

theorem span_of_spec (h2 : (2 : K') ≠ 0) (hc : Involutive c) (hZ : Involutive cZ) (sp : ∀ z, cZ z ≠ z) {r} (hr : Even r)
    (hι : r ≤ Fintype.card ι) (large : 8 * Fintype.card ι ^ 2 ≤ Fintype.card κ) {G : Pair (ι ⊕ κ) K} (hG : SkewPair (Sum.map c cZ) r G)
    (h : ∀ H : Pair (ι ⊕ κ) K', SkewPair (Sum.map c cZ) r H → Spec (ents G) (ents H)) :
    r ≤ (diff G).toBlocks₁₁.rank ∧ ∀ x y : Bool → ι → K,
      (∃ u v, x false - x true = (diff G).toBlocks₁₁ *ᵥ u ∧ y false - y true = (diff G).toBlocks₁₁ *ᵥ v) →
      ∃ t : κ → K, (∀ z, t (cZ z) = -t z) ∧ ∀ e, (G e).toBlocks₁₂ * diagonal t * (G e).toBlocks₂₁ = wedge c (x e) (y e) := by
  obtain ⟨M, hM, rfl⟩ := exists_alt K' hr hι
  obtain ⟨H, hH, d, ex⟩ := exists_special h2 hc hZ sp large hM
  obtain ⟨A, _, i, f, N, hi, loc, eG, eH⟩ := (h H hH).exists_pair
  have dG : diff G = (diff N).map i := by ext; simp [← eG, diff]
  have dH : (diff N).toBlocks₁₁.map f = M.submatrix id c := by rw [← d]; ext; simp [← eH, diff, toBlocks₁₁]
  obtain ⟨a, b, n⟩ := (ArtinSoluble.G.le_rank_iff (M.submatrix id c) M.rank).1 (rank_submatrix M (.refl _) hc.toPerm).ge
  let Q := (diff N).toBlocks₁₁.submatrix id b
  have u : IsUnit (Q.submatrix a id).det := loc _ (by rw [← dH] at n; rwa [f.map_det])
  have n : ((diff G).toBlocks₁₁.submatrix a b).det ≠ 0 := by rw [dG]; exact (i.map_det _).symm.trans_ne (u.map i).ne_zero
  refine ⟨(ArtinSoluble.G.le_rank_iff _ _).2 ⟨a, b, n⟩, ?_⟩
  obtain ⟨g, hg⟩ : ∃ g : Matrix (Fin M.rank) ι A, g * Q = 1 := ⟨(Q.submatrix a id)⁻¹ * (1 : Matrix ι ι A).submatrix a id, by
    rw [Matrix.mul_assoc, ← nonsing_inv_mul _ u]; congr 1; ext; simp [mul_apply, one_apply]⟩
  let X := 1 - Q * g
  have kill : X.map i * (diff G).submatrix Sum.inl id = 0 := by
    obtain ⟨T, hT⟩ := skeleton (M := diff G) (.inl ∘ a) (.inl ∘ b) (hG.rank.trans ((rank_of_det_ne_zero n).trans (Fintype.card_fin _)).ge)
    rw [show (diff G).submatrix Sum.inl id = Q.map i * T by rw [← hT, dG]; rfl, ← Matrix.mul_assoc, ← Matrix.map_mul,
      show X * Q = 0 by simp [X, Matrix.sub_mul, Matrix.mul_assoc, hg]]
    simp
  have md {k : Type} [CommRing k] (j : A →+* k) : (dMat cZ N).map j = dMat cZ fun e => (N e).map j := by ext; simp [dMat, wd]
  have me {k : Type} [CommRing k] (j : A →+* k) : (eMat X).map j = eMat (X.map j) := by ext (_ | _) <;> simp [eMat, apply_ite j]
  have key := exact_of_special i f hi (dMat cZ N) (eMat X)
  simp only [md, me, eG, eH] at key
  have Xf : X.map f = 1 - M * ((1 : Matrix ι ι K').submatrix id (c ∘ b) * g.map f) := by
    have : M * (1 : Matrix ι ι K').submatrix id (c ∘ b) = Q.map f := by
      ext x y; simpa [mul_apply, one_apply, Q] using (congrFun₂ dH x (b y)).symm
    rw [← Matrix.mul_assoc, this]; simp [X, Matrix.map_sub]
  have k1 : X.map i * (diff G).toBlocks₁₁ = 0 := congrArg (submatrix · id Sum.inl) kill
  rintro x y ⟨u, v, hu, hv⟩
  let E z e a := G e (.inl a) (.inr z)
  have k2 z : X.map i *ᵥ (E z false - E z true) = 0 := funext fun a => congrFun₂ kill a (.inr z)
  obtain ⟨t, ht⟩ := key (fun z => eMat_wd (x := E z) (y := E (cZ z)) (k2 _) (k2 _)) (Xf ▸ ex _)
    (eMat_wd (X := X.map i) (x := x) (y := y) (by simp [hu, k1]) (by simp [hv, k1]))
  refine ⟨fun z => t (cZ z) - t z, by simp [hZ _], fun e => Matrix.ext fun a b => .trans ?_ (congrFun ht (e, a, c b))⟩
  have s z : G e (.inr z) (.inl b) = -G e (.inl (c b)) (.inr (cZ z)) := by simpa [hc _, hZ _] using hG.skew e (.inl (c b)) (.inr (cZ z))
  rw [mul_apply]
  simp only [mul_diagonal, mul_sub, sub_mul, Finset.sum_sub_distrib]
  rw [← hZ.bijective.sum_comp, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun z _ => by simp [toBlocks₁₂, toBlocks₂₁, dMat, wd, s, hZ _]; ring

end ArtinSoluble.G.Sk
