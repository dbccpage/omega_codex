import Gln.ArtinConjecture.SolubleLayers.TwistPolynomials.Basic
import Gln.ForMathlib.Compatibility.MemLp
namespace ArtinSoluble.G.Gauge
open Matrix
variable {σ J J' F R K Ω : Type} [CommRing R] [Field K] [Field Ω] [CommRing F] [IsDomain F] [Algebra F K]

theorem rank_map_le [Fintype J] [Fintype J'] (i : R →+* K) (f : R →+* Ω) (h : Function.Injective i) (M : Matrix J J' R) :
    (M.map f).rank ≤ (M.map i).rank := by
  classical
  obtain ⟨a, b, e⟩ := (le_rank_iff (M.map f) _).1 le_rfl
  refine (le_rank_iff _ _).2 ⟨a, b, fun e' => e ((f.map_det (M.submatrix a b)).symm.trans ?_)⟩
  rw [(map_eq_zero_iff i h).1 ((i.map_det (M.submatrix a b)).trans e'), map_zero]

theorem rank_scale [Fintype J] [Fintype J'] {M : Matrix J J K} {N : Matrix J' J' K} {r} (hM : M.rank ≤ r) (a b : J' → J)
    (u v : J' → K) (h : ∀ i j, N i j = u i * M (a i) (b j) * v j) : N.rank ≤ r := by
  classical
  rw [show N = diagonal u * M.submatrix a b * diagonal v by ext; simp [h]]
  exact (rank_mul_le_left _ _).trans ((rank_mul_le_right _ _).trans ((rank_submatrix_le _ _ _).trans hM))

variable (F) in
theorem exists_params {k b : ℕ} {M : Matrix (Fin k) (Fin k) K} (h : M.rank ≤ b) :
    ∃ s : Finset K, s.card ≤ 2 * (k * b) ∧ ∀ i j, M i j ∈ Algebra.adjoin F (s : Set K) := by
  classical
  rw [rank_eq_finrank_span_cols] at h
  obtain ⟨u, -, hu, -⟩ := Submodule.exists_fun_fin_finrank_span_eq K (Set.range M.col)
  choose v hv using fun j => (Submodule.mem_span_range_iff_exists_fun K).1 (hu.ge (Submodule.subset_span ⟨j, rfl⟩))
  refine ⟨Finset.univ.image fun x : Bool × Fin k × _ => cond x.1 (v x.2.1 x.2.2) (u x.2.2 x.2.1),
    Finset.card_image_le.trans (by simpa using Nat.mul_le_mul_left k h), fun i j => ?_⟩
  rw [← col_apply M j i, ← hv, Finset.sum_apply, Finset.coe_image]
  exact sum_mem fun l _ => mul_mem (Algebra.subset_adjoin ⟨(true, j, l), by simp⟩) (Algebra.subset_adjoin ⟨(false, i, l), by simp⟩)

theorem count {k b : ℕ} {g g' : Matrix (Fin k) (Fin k) K} {h : Matrix (Fin k) (Fin k) F} {e : K} {x y : Fin k → K}
    (ind : AlgebraicIndependent F fun t : Fin k × Fin k => g t.1 t.2)
    (h1 : (of fun i j => g i j - x i * y j * g' i j).rank ≤ b)
    (h2 : (of fun i j => g' i j - e * g i j - algebraMap F K (h i j)).rank ≤ b) (hne : ∀ i j, x i * y j * e ≠ 1) :
    k * k ≤ 4 * (k * b) + 2 * k + 1 := by
  classical
  have := (faithfulSMul_iff_algebraMap_injective F K).2 ind.algebraMap_injective
  obtain ⟨s₁, c1, m1⟩ := exists_params F h1
  obtain ⟨s₂, c2, m2⟩ := exists_params F h2
  let s := s₁ ∪ s₂ ∪ Finset.univ.image x ∪ Finset.univ.image y ∪ {e}
  have hs : s.card ≤ 4 * (k * b) + 2 * k + 1 := by
    unfold s
    grw [Finset.card_union_le, Finset.card_union_le, Finset.card_union_le, Finset.card_union_le, Finset.card_image_le,
      Finset.card_image_le]
    simp; omega
  have hI : (AlgebraicIndependent.matroid F K).Indep (Set.range fun t : Fin k × Fin k => g t.1 t.2) := ind.coe_range
  have := (hI.encard_le_eRk_of_subset (X := (AlgebraicIndependent.matroid F K).closure s) ?_).trans
    ((Matroid.eRk_closure_eq _ _).le.trans (Matroid.eRk_le_encard _ _))
  · rw [← Set.image_univ, ind.injective.encard_image, Set.encard_coe_eq_coe_finsetCard] at this
    simp only [Set.encard_univ, ENat.card_eq_coe_fintype_card, Nat.cast_le, Fintype.card_prod, Fintype.card_fin] at this
    omega
  rintro _ ⟨⟨i, j⟩, rfl⟩
  rw [AlgebraicIndependent.matroid_closure_eq]
  let A := Algebra.adjoin F (s : Set K)
  have hd : x i * y j ∈ A := mul_mem (Algebra.subset_adjoin (by simp [s])) (Algebra.subset_adjoin (by simp [s]))
  have he : e ∈ A := Algebra.subset_adjoin (by simp [s])
  have a1 : _ ∈ A := Algebra.adjoin_mono (fun z (hz : z ∈ s₁) => by simp [s, hz]) (m1 i j)
  have a2 : _ ∈ A := Algebra.adjoin_mono (fun z (hz : z ∈ s₂) => by simp [s, hz]) (m2 i j)
  have alg : ∀ z ∈ A, IsAlgebraic A z := fun z hz => isAlgebraic_algebraMap (⟨z, hz⟩ : A)
  refine IsAlgebraic.of_mul (mem_nonZeroDivisors_of_ne_zero (sub_ne_zero.2 (hne i j).symm))
    (alg _ (sub_mem (one_mem _) (mul_mem hd he))) (alg _ ?_)
  convert add_mem a1 (mul_mem hd (add_mem a2 (A.algebraMap_mem (h i j)))) using 1
  simp only [of_apply]; ring

theorem indep_of_coeff {x : σ → K} (h : ∀ P : MvPolynomial σ ℤ, MvPolynomial.aeval x P = 0 → ∀ m, (Int.cast (P.coeff m) : Ω) = 0) :
    AlgebraicIndependent (⊥ : Subring K) x := by
  refine algebraicIndependent_iff.2 fun P hP => ?_
  obtain ⟨P, rfl⟩ := MvPolynomial.map_surjective (algebraMap ℤ (⊥ : Subring K))
    (fun z => (Subring.mem_bot.1 z.2).imp fun _ e => Subtype.ext e) P
  rw [MvPolynomial.aeval_map_algebraMap] at hP
  ext m
  suffices (Int.cast (P.coeff m) : K) = 0 by simpa [CompatibilityTheory.MvPolynomial.coeff_map]
  induction hn : (P.coeff m).natAbs using Nat.strong_induction_on generalizing P with | _ n ih
  obtain ⟨Q, rfl⟩ := (CompatibilityTheory.MvPolynomial.C_dvd_iff_dvd_coeff (ringChar Ω : ℤ) P).2 fun m =>
    (CharP.intCast_eq_zero_iff Ω _ _).1 (h P hP m)
  rw [CompatibilityTheory.MvPolynomial.coeff_C_mul] at hn ⊢
  by_contra a
  rw [Int.cast_mul, mul_eq_zero, not_or, Int.cast_natCast] at a
  refine a.2 (ih _ ?_ Q (by simpa [a.1] using hP) rfl)
  have h0 : ringChar Ω ≠ 0 := fun e => a.1 (by simp [e])
  have h1 := CharP.ringChar_ne_one (R := Ω)
  rw [← hn, Int.natAbs_mul, Int.natAbs_natCast]
  exact lt_mul_left (Int.natAbs_pos.2 fun e => a.2 (by simp [e])) (by omega)

theorem indep_of_spec [Algebra Ω R] {x : σ → K} {x' : σ → R} (s : Spec x x') (h : AlgebraicIndependent Ω x') :
    AlgebraicIndependent (⊥ : Subring K) x := indep_of_coeff (Ω := Ω) fun P hP m => by
  have := algebraicIndependent_iff.1 h (P.map (algebraMap ℤ Ω)) (by rw [MvPolynomial.aeval_map_algebraMap, s P hP])
  simpa [MvPolynomial.coeff_map] using congrArg (MvPolynomial.coeff m) this

theorem indep_of_forall_spec [Infinite Ω] {x : σ → K} (s : ∀ x' : σ → Ω, Spec x x') :
    AlgebraicIndependent (⊥ : Subring K) x := indep_of_coeff (Ω := Ω) fun P hP m => by
  have : P.map (algebraMap ℤ Ω) = 0 := MvPolynomial.funext fun z => by rw [MvPolynomial.eval_map]; exact s z P hP
  simpa [MvPolynomial.coeff_map] using congrArg (MvPolynomial.coeff m) this

structure Ratios (ρ : J → J → K → Prop) : Prop where
  refl : ∀ i, ρ i i 1
  trans : ∀ {i j l x y}, ρ i j x → ρ j l y → ρ i l (x * y)
  total : ∀ i j, (∃ x, ρ i j x) ∨ ∃ x, ρ j i x
  inv : ∀ {i j x}, ρ i j x → x ≠ 0 → ρ j i x⁻¹
  uniq : ∀ {i j x y}, ρ i j x → ρ i j y → x = y

structure Bound (ρ : J → J → K → Prop) (H H' : Matrix J J K) (r : ℕ) : Prop extends Ratios ρ where
  rank : ∀ {n} (a b o : Fin n → J) (x : Fin n → K) (δ : Fin n → Fin n → K), (∀ j, ρ (b j) (o j) (x j)) →
    (∀ i j, ρ (a i) (o j) (δ i j)) → (of fun i j => H (a i) (b j) * x j - δ i j * H' (a i) (b j)).rank ≤ r

variable {ρ : J → J → K → Prop} {H H' : Matrix J J K} {r : ℕ}

theorem Bound.one [Fintype J] (h : (H - H').rank ≤ r) : Bound (fun _ _ x => x = 1) H H' r :=
  ⟨by constructor <;> simp +contextual, fun a b _ x δ hx hδ => rank_scale h a b 1 1 (by simp [hx, hδ])⟩

theorem Bound.comp (h : Bound ρ H H' r) (s : J' → J) : Bound (fun i j => ρ (s i) (s j)) (H.submatrix s s) (H'.submatrix s s) r :=
  ⟨⟨fun _ => h.refl _, h.trans, fun _ _ => h.total _ _, h.inv, h.uniq⟩, fun a b o => h.rank (s ∘ a) (s ∘ b) (s ∘ o)⟩

theorem Bound.gauge {u v : J → K} (h : Bound ρ (gauge u H) (gauge v H') r) (hu : ∀ i, u i ≠ 0) (hv : ∀ i, v i ≠ 0) :
    Bound (fun i j x => ρ i j (x * (u i * v j / (v i * u j)))) H H' r := by
  have ne : ∀ i j, u i * v j / (v i * u j) ≠ 0 := by simp [hu, hv]
  have ex : ∀ i j, (∃ x, ρ i j x) → ∃ x, ρ i j (x * (u i * v j / (v i * u j))) := fun i j ⟨x, a⟩ =>
    ⟨x / _, (div_mul_cancel₀ x (ne i j)).symm ▸ a⟩
  refine ⟨⟨fun i => ?_, fun a b => ?_, fun i j => (h.total i j).imp (ex i j) (ex j i), fun a b => ?_,
    fun a b => mul_right_cancel₀ (ne _ _) (h.uniq a b)⟩, fun a b o x δ hx hδ =>
    rank_scale (h.rank a b o _ _ hx hδ) id id (fun i => (u (a i))⁻¹) (fun j => v (b j) * u (o j) / v (o j)) fun i j => ?_⟩
  · convert h.refl i using 1; field_simp [hu, hv]
  · convert h.trans a b using 1; field_simp [hu, hv]
  · convert h.inv a (mul_ne_zero b (ne _ _)) using 1; field_simp [hu, hv]
  · simp only [of_apply, ArtinSoluble.G.gauge, id]; field_simp [hu, hv]

theorem Bound.reduce [IsDomain R] [ValuationRing R] [Algebra R K] [IsFractionRing R K] {G G' : Matrix J J R}
    (h : Bound ρ (G.map (algebraMap R K)) (G'.map (algebraMap R K)) r) (f : R →+* Ω) [IsLocalHom f] :
    Bound (fun i j x => ∃ u, ρ i j (algebraMap R K u) ∧ f u = x) (G.map f) (G'.map f) r where
  refl i := ⟨1, by simpa using h.refl i⟩
  trans := by rintro _ _ _ _ _ ⟨u, a, rfl⟩ ⟨v, b, rfl⟩; exact ⟨u * v, by simpa using h.trans a b⟩
  total i j := by
    have : ∀ i j, (∃ x, ρ i j x) → (∃ x u, ρ i j (algebraMap R K u) ∧ f u = x) ∨ ∃ x u, ρ j i (algebraMap R K u) ∧ f u = x := by
      rintro i j ⟨x, a⟩
      obtain rfl | h0 := eq_or_ne x 0
      · exact .inl ⟨0, 0, by simpa⟩
      exact (ValuationRing.isInteger_or_isInteger R x).imp (fun ⟨u, e⟩ => ⟨_, u, e ▸ a, rfl⟩) fun ⟨u, e⟩ => ⟨_, u, e ▸ h.inv a h0, rfl⟩
    exact (h.total i j).elim (this i j) fun a => (this j i a).symm
  inv := by
    rintro _ _ _ ⟨u, a, rfl⟩ h0
    obtain ⟨u, rfl⟩ := isUnit_of_map_unit f u h0.isUnit
    exact ⟨↑u⁻¹, by simpa using h.inv a (by simp)⟩
  uniq := by rintro _ _ _ _ ⟨u, a, rfl⟩ ⟨v, b, rfl⟩; rw [IsFractionRing.injective R K (h.uniq a b)]
  rank a b o x δ hx hδ := by
    choose x' hx ex using hx
    choose δ' hδ eδ using hδ
    refine le_trans ?_ (h.rank a b o _ _ hx hδ)
    convert rank_map_le _ f (IsFractionRing.injective R K) (of fun i j => G (a i) (b j) * x' j - δ' i j * G' (a i) (b j)) using 2 <;>
      ext <;> simp [ex, eδ]

variable (F) in
def Indep (H : Matrix J J K) : Prop :=
  ∀ (k : ℕ) (a b : Fin k ↪ J), (∀ i j, a i ≠ b j) → AlgebraicIndependent F fun t : Fin k × Fin k => H (a t.1) (b t.2)

variable [Fintype J]

section
variable {e : K} {h : Matrix J J F} (B : Bound ρ H H' r) (ind : Indep F H) (he : e * e = 1)
  (h2 : (H' - e • H - h.map (algebraMap F K)).rank ≤ r)
include B ind he h2

theorem Bound.no_block {X X' : Finset J} (hd : Disjoint X X') (hX : 4 * r + 3 ≤ X.card) (hX' : 4 * r + 3 ≤ X'.card) (m : J)
    (hx : ∀ i ∈ X, ∃ x, ρ i m x) (hy : ∀ j ∈ X', ∃ y, ρ m j y) : ∃ i ∈ X, ∃ j ∈ X', ρ i j e := by
  obtain ⟨a, ha⟩ := Function.Embedding.exists_of_card_le_finset (α := Fin (4 * r + 3)) (s := X) (by simpa using hX)
  obtain ⟨b, hb⟩ := Function.Embedding.exists_of_card_le_finset (α := Fin (4 * r + 3)) (s := X') (by simpa using hX')
  rw [Set.range_subset_iff] at ha hb
  choose x hx using fun i => hx _ (ha i)
  choose y hy using fun i => hy _ (hb i)
  by_contra hn
  have := count (g := H.submatrix a b) (g' := H'.submatrix a b) (h := h.submatrix a b) (e := e) (x := x) (y := y) (b := r)
    (ind _ a b fun i j => hd.forall_ne_finset (ha i) (hb j))
    (by simpa using B.rank a b b _ _ (fun _ => B.refl _) fun i j => B.trans (hx i) (hy j))
    (rank_scale h2 a b 1 1 (by simp)) fun i j e' => hn ⟨_, ha i, _, hb j, left_inv_eq_right_inv e' he ▸ B.trans (hx i) (hy j)⟩
  nlinarith

theorem Bound.exists_class (hJ : 4 * r + 3 ≤ Fintype.card J) :
    ∃ (m : J) (Y : Finset J), Y.card ≤ 8 * r + 4 ∧ ∀ i ∉ Y, ρ i m 1 ∨ ρ i m e := by
  classical
  let key (i : J) := toLex ({l | ∃ x, ρ l i x}.ncard, Fintype.equivFin (Set J) {l | ρ l i 1 ∨ ρ l i e})
  have sub {i j x} (a : ρ i j x) : {l | ∃ x, ρ l i x} ⊆ {l | ∃ x, ρ l j x} := fun l ⟨_, b⟩ => ⟨_, B.trans b a⟩
  have sub' {i j} (a : ρ i j e) : {l | ρ l i 1 ∨ ρ l i e} ⊆ {l | ρ l j 1 ∨ ρ l j e} := fun l b =>
    b.symm.imp (fun b => he ▸ B.trans b a) fun b => one_mul e ▸ B.trans b a
  have k1 {i j} (a : key i ≤ key j) : ∃ x, ρ i j x := (B.total i j).elim id fun ⟨_, b⟩ =>
    (Set.eq_of_subset_of_ncard_le (sub b) (Prod.Lex.monotone_fst _ _ a)).ge ⟨_, B.refl i⟩
  have k2 {i j} (a : ρ i j e) : key i = key j := by
    have b : ρ j i e := inv_eq_of_mul_eq_one_left he ▸ B.inv a (left_ne_zero_of_mul_eq_one he)
    simp only [key, (sub a).antisymm (sub b), (sub' a).antisymm (sub' b)]
  have k3 {i j} (a : key i = key j) : ρ i j 1 ∨ ρ i j e :=
    ((Fintype.equivFin (Set J)).injective (congrArg (fun z => (ofLex z).2) a)).le (.inl (B.refl i))
  clear_value key
  have top : ∀ X : Finset J, 4 * r + 3 ≤ X.card → ∃ m ∈ X, 4 * r + 3 ≤ Finset.card {i | key i ≤ key m} := fun X hX => by
    obtain ⟨m, hm, a⟩ := X.exists_max_image key (Finset.card_pos.1 (by omega))
    exact ⟨m, hm, hX.trans (Finset.card_le_card fun i hi => by simpa using a i hi)⟩
  obtain ⟨m, hm, hmin⟩ := Set.exists_min_image {m | 4 * r + 3 ≤ Finset.card {i | key i ≤ key m}} key (Set.toFinite _)
    ((top .univ hJ).imp fun _ a => a.2)
  have c1 : ¬ 4 * r + 3 ≤ Finset.card {i | key i < key m} := fun a => by
    obtain ⟨l, hl, b⟩ := top _ a
    exact (hmin l b).not_gt (Finset.mem_filter.1 hl).2
  have c2 : ¬ 4 * r + 3 ≤ Finset.card {i | key m < key i} := fun a => by
    obtain ⟨i, hi, j, hj, b⟩ := B.no_block ind he h2 (Finset.disjoint_filter.2 fun _ _ => not_lt.2) hm a m
      (fun i hi => k1 (Finset.mem_filter.1 hi).2) fun i hi => k1 (Finset.mem_filter.1 hi).2.le
    exact ((Finset.mem_filter.1 hi).2.trans_lt (Finset.mem_filter.1 hj).2).ne (k2 b)
  exact ⟨m, ({i | key i < key m} : Finset J) ∪ ({i | key m < key i} : Finset J), (Finset.card_union_le _ _).trans (by omega),
    fun i hi => k3 (by simpa using hi)⟩

theorem Bound.sign (hJ : 24 * r + 16 ≤ Fintype.card J) : e = 1 := by
  classical
  obtain ⟨m, Y, hY, hm⟩ := B.exists_class ind he h2 (by omega)
  by_contra hne
  have small : ∀ s ≠ 0, ¬ 8 * r + 6 ≤ Finset.card {i | ρ i m s} := fun s hs a => by
    obtain ⟨X, hX, c⟩ := Finset.exists_subset_card_eq (n := 4 * r + 3) (le_trans (by omega) a)
    have r1 := fun i hi => (Finset.mem_filter.1 (@hX i hi)).2
    have r2 := fun j (hj : j ∈ ({i | ρ i m s} : Finset J) \ X) => B.inv (Finset.mem_filter.1 (Finset.mem_sdiff.1 hj).1).2 hs
    obtain ⟨i, hi, j, hj, b⟩ := B.no_block ind he h2 Finset.disjoint_sdiff c.ge
      (by rw [Finset.card_sdiff_of_subset hX]; omega) m (fun i hi => ⟨_, r1 i hi⟩) fun j hj => ⟨_, r2 j hj⟩
    exact hne ((B.uniq b (B.trans (r1 i hi) (r2 j hj))).trans (mul_inv_cancel₀ hs))
  have c1 := small 1 one_ne_zero
  have c2 := small e (left_ne_zero_of_mul_eq_one he)
  have : Fintype.card J ≤ (Y ∪ (({i | ρ i m 1} : Finset J) ∪ ({i | ρ i m e} : Finset J))).card :=
    Finset.card_le_card fun i _ => by simpa using or_iff_not_imp_left.2 (hm i)
  grw [Finset.card_union_le, Finset.card_union_le] at this
  omega

end

theorem Bound.most (B : Bound ρ H H' r) (ind : Indep F H) (h2 : (H - H').rank ≤ r) (hJ : 4 * r + 3 ≤ Fintype.card J) :
    ∃ (m : J) (Y : Finset J), Y.card ≤ 8 * r + 4 ∧ ∀ i ∉ Y, ρ i m 1 := by
  simpa using B.exists_class ind (one_mul 1) (h := 0) (rank_scale h2 id id (-1) 1 (by simp)) hJ

theorem const_of_rank (ind : Indep F H) {d : J → K} (hd : ∀ i, d i ≠ 0) (h1 : (H - ArtinSoluble.G.gauge d H').rank ≤ r)
    (h2 : (H - H').rank ≤ r) : ∃ Y : Finset J, Y.card ≤ 8 * r + 4 ∧ ∀ i ∉ Y, ∀ j ∉ Y, d i = d j := by
  by_cases hJ : 4 * r + 3 ≤ Fintype.card J
  swap
  · exact ⟨.univ, by rw [Finset.card_univ]; omega, by simp⟩
  rw [show H = ArtinSoluble.G.gauge 1 H by ext; simp [ArtinSoluble.G.gauge]] at h1
  obtain ⟨m, Y, hY, a⟩ := ((Bound.one h1).gauge (by simp) hd).most ind h2 hJ
  simp only [Pi.one_apply, one_mul, mul_one, div_eq_one_iff_eq (hd _)] at a
  exact ⟨Y, hY, fun i hi j hj => (a i hi).symm.trans (a j hj)⟩

end ArtinSoluble.G.Gauge
