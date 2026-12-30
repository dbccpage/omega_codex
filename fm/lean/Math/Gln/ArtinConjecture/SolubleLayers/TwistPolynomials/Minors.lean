import Gln.ArtinConjecture.SolubleLayers.TwistPolynomials.Gauge.Valuations
import Gln.ArtinConjecture.SolubleLayers.TwistPolynomials.Minors.Loewy
import Gln.ArtinConjecture.SolubleLayers.GaussianForms.IntegralGauge
namespace ArtinSoluble.G
open Matrix Charts
set_option linter.unusedSectionVars false
variable {σ σ' ι κ R R' R'' K K' : Type} [CommRing R] [CommRing R'] [CommRing R''] [Field K] [Field K']
variable [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

namespace Minor
theorem mem_range_iff [IsDomain R] [ValuationRing R] [Algebra R K] [IsFractionRing R K] {x : K} :
    x ∈ (algebraMap R K).range ↔ ValuationRing.valuation R K x ≤ 1 := (ValuationRing.mem_integer_iff R K x).symm
variable (R K) in
theorem integers [IsDomain R] [ValuationRing R] [Algebra R K] [IsFractionRing R K] : (ValuationRing.valuation R K).Integers R :=
  ⟨IsFractionRing.injective R K, fun x => mem_range_iff.1 ⟨x, rfl⟩, fun _ => mem_range_iff.2⟩
theorem rigid_of_map (f : R →+* R') {G : Matrix ι ι R} (h : Rigid (G.map f)) : Rigid G :=
  ⟨h.four, fun X a b t => h.no_cut X a b fun a ha a' ha' b hb b' hb' => by simpa using congrArg f (t a ha a' ha' b hb b' hb')⟩
theorem rigid_map {f : R →+* R'} (hf : Function.Injective f) {G : Matrix ι ι R} (h : Rigid G) : Rigid (G.map f) :=
  ⟨h.four, fun X a b t => h.no_cut X a b fun a ha a' ha' b hb b' hb' => hf (by simpa using t a ha a' ha' b hb b' hb')⟩
theorem rigid_transpose {G : Matrix ι ι R} (h : Rigid G) : Rigid Gᵀ :=
  ⟨h.four, fun X a b t => h.no_cut Xᶜ b (by simpa) fun a ha a' ha' b hb b' hb' =>
    (t b (not_not.1 hb) b' (not_not.1 hb') a ha a' ha').trans (mul_comm _ _)⟩
theorem rigid_gauge {d : ι → K} (d0 : ∀ i, d i ≠ 0) {G : Matrix ι ι K} : Rigid (gauge d G) ↔ Rigid G := by
  have k : ∀ X, Thin (gauge d G) X ↔ Thin G X := fun X => forall₄_congr fun a _ a' _ => forall₄_congr fun b _ b' _ => by
    rw [← mul_right_inj' (show d a * d a' / (d b * d b') ≠ 0 by simp [d0]) (b := G a b * G a' b')]
    simp only [gauge, of_apply]
    constructor <;> intro h <;> linear_combination h
  exact ⟨fun h => ⟨h.four, by simpa only [k] using h.no_cut⟩, fun h => ⟨h.four, by simpa only [k] using h.no_cut⟩⟩
theorem rank_blocks (B : κ → Matrix ι ι K) : (blockDiagonal B).rank = ∑ s, (B s).rank := by
  let i : (∀ s, LinearMap.range (B s).mulVecLin) →ₗ[K] ι × κ → K :=
    ⟨⟨fun x a => (x a.2).1 a.1, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  let f := LinearMap.pi fun s => (B s).mulVecLin.rangeRestrict ∘ₗ LinearMap.funLeft K K fun a : ι => (a, s)
  have e : (blockDiagonal B).mulVecLin = i ∘ₗ f := LinearMap.ext fun x => funext fun a =>
    show (blockDiagonal B *ᵥ x) a = (B a.2 *ᵥ fun b => x (b, a.2)) a.1 by
      simp [mulVec, dotProduct, Fintype.sum_prod_type, blockDiagonal_apply]
  rw [Matrix.rank, e, LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.2 fun y => ?_),
    LinearMap.finrank_range_of_inj fun x y h => by ext s a; exact congrFun h (a, s)]
  · exact Module.finrank_pi_fintype K
  · choose x hx using fun s => (y s).2
    exact ⟨fun a => x a.2 a.1, funext fun s => Subtype.ext (hx s)⟩
end Minor

theorem Rigid.irred {G : Matrix ι ι K} (h : Rigid G) : Irred G := by
  intro X h1 h2
  by_contra! z
  have c := Set.ncard_add_ncard_compl X
  have n1 := h1.ncard_pos
  have n2 := h2.ncard_pos
  have k : ∀ Y : Set ι, 2 ≤ Y.ncard → Y.ncard + 2 ≤ Nat.card ι → ¬Thin G Y := fun Y a b =>
    h.no_cut Y (Set.one_lt_ncard_iff_nontrivial.1 a)
      (Set.one_lt_ncard_iff_nontrivial.1 (by have := Set.ncard_add_ncard_compl Y; omega))
  have four := h.four
  obtain ⟨⟨x, hx⟩, y, hy⟩ := And.intro h1 h2
  have e1 := Set.ncard_insert_of_notMem (s := X) hy
  have e2 := Set.ncard_diff_singleton_add_one hx
  by_cases a : X.ncard + 3 ≤ Nat.card ι
  · refine k (insert y X) (by omega) (by omega) fun a ha a' ha' b hb b' hb' => ?_
    clear * - z ha ha' hb hb'; grind
  by_cases b : 3 ≤ X.ncard
  · refine k (X \ {x}) (by omega) (by omega) fun a ha a' ha' b hb b' hb' => ?_
    clear * - z ha ha' hb hb'; grind
  · exact k X (by omega) (by omega) fun a ha a' _ b hb b' hb' => by simp [z a ha b hb, z a ha b' hb']
theorem hartfiel_loewy {G H : Matrix ι ι K} (hH : Rigid H) (h : pminor G = pminor H) :
    ∃ d : ι → K, (∀ i, d i ≠ 0) ∧ (G = gauge d H ∨ G = gauge d Hᵀ) := Minor.loewy_of_rigid hH h
theorem exists_integral_gauge [IsDomain R] [ValuationRing R] [Algebra R K] [IsFractionRing R K] [Infinite (IsLocalRing.ResidueField R)]
    {G : Matrix ι ι K} (h : ∀ J, pminor G J ∈ (algebraMap R K).range) :
    ∃ (d : ι → K) (G' : Matrix ι ι R), (∀ i, d i ≠ 0) ∧ G'.map (algebraMap R K) = gauge d G := by
  have I := Minor.integers R K
  obtain ⟨s, hs⟩ := (IsLocalRing.residue_surjective (R := R)).hasRightInverse
  obtain ⟨d, d0, hd⟩ := Lin.exists_gauge (ValuationRing.valuation R K) (τ := fun x => algebraMap R K (s x)) (fun _ => I.map_le_one _)
    (fun x y n => by
      beta_reduce
      rw [← _root_.map_sub]
      exact I.one_of_isUnit ((IsLocalRing.residue_ne_zero_iff_isUnit _).1 (by rwa [_root_.map_sub, hs, hs, sub_ne_zero])))
    (algebraMap R K).range (fun _ => ⟨_, rfl⟩) id id G fun w hw m => by
      rw [← Minor.mem_range_iff, ← IsDiag.diagonal_diag (A := w) hw, ← ev_pminor]
      exact sum_mem fun J _ => mul_mem (h J) (prod_mem fun i _ => m i i)
  choose G' hG' using fun a b => I.exists_of_le_one (hd a b)
  exact ⟨d, of G', d0, Matrix.ext hG'⟩
theorem Minor.exists_reduce [IsAlgClosed K] {G : Matrix ι ι K} {a : Finset ι → K'} (h : Spec (pminor G) a) :
    ∃ (V : ValuationSubring K) (Ω : Type) (_ : Field Ω) (j : K' →+* Ω) (f : V →+* Ω) (d : ι → K) (G' : Matrix ι ι V),
      (∀ i, d i ≠ 0) ∧ G'.map (algebraMap V K) = gauge d G ∧ ∀ J, pminor (G'.map f) J = j (a J) := by
  obtain ⟨V, Ω, _, j, f, y, -, h1, h2⟩ := Gauge.exists_place h
  have := Gauge.infinite_residue V K
  obtain ⟨d, G', d0, e⟩ := exists_integral_gauge (R := V) fun J => ⟨_, h1 J⟩
  refine ⟨V, Ω, _, j, f, d, G', d0, e, fun J => ?_⟩
  rw [principalMinor_map₂, ← h2]
  exact congrArg f (IsFractionRing.injective V K (by rw [← principalMinor_map₂, e, pminor_gauge d0, h1]))
theorem exists_matrix_of_closure [IsAlgClosed K] {a : Finset ι → K}
    (h : ∀ f : MvPolynomial (Finset ι) ℤ, (∀ (k : Type) [Field k] (G : Matrix ι ι k), MvPolynomial.aeval (pminor G) f = 0) → MvPolynomial.aeval a f = 0) :
    ∃ G : Matrix ι ι K, pminor G = a := by
  obtain ⟨k, _, _, G, -, s⟩ := Gauge.exists_pair_spec_polys_of_inC (r := 0) (a := a ∘ Prod.snd) fun f hf =>
    (MvPolynomial.aeval_rename _ _ _).symm.trans
      (h _ fun k _ G => (MvPolynomial.aeval_rename _ _ _).trans (hf k (fun _ => G) (by simp [diff])))
  obtain ⟨V, Ω, _, j, f, -, G', -, -, e⟩ := Minor.exists_reduce (G := G true) (a := a) (s.comp fun J => (true, J))
  obtain ⟨H, e, -⟩ := Gauge.exists_down j (a := a ∘ Prod.snd) (G := fun _ => G'.map f) fun x => e x.2
  exact ⟨H true, funext fun J => congrFun e (true, J)⟩
theorem Rigid.of_spec {G : Matrix ι ι K} {H : Matrix ι ι K'} (hH : Rigid H) (h : Spec (pminor G) (pminor H)) : Rigid G := by
  obtain ⟨L, _, _, -, ⟨i⟩⟩ := Gauge.exists_big K
  obtain ⟨V, Ω, _, j, f, d, G', d0, h1, h2⟩ := Minor.exists_reduce (G := G.map i) (a := pminor H)
    (by rw [funext (principalMinor_map₂ i G)]; exact (Gauge.spec_inj i.injective _).trans h)
  have r := Minor.rigid_map j.injective hH
  refine Minor.rigid_of_map i ((Minor.rigid_gauge d0).1 (h1 ▸ Minor.rigid_map (IsFractionRing.injective V L) (Minor.rigid_of_map f ?_)))
  obtain ⟨c, c0, e | e⟩ := hartfiel_loewy r (funext fun J => (h2 J).trans (principalMinor_map₂ j H J).symm) <;> rw [e, Minor.rigid_gauge c0]
  exacts [r, Minor.rigid_transpose r]
theorem integral_of_pushes [IsDomain R] [ValuationRing R] [Algebra R K] [IsFractionRing R K] [IsAlgClosed K]
    {G : Matrix ι ι K} {g : Matrix κ κ R} {π : ι → κ} (hπ : Function.Surjective π) (h : ∀ J, pminor G J ∈ (algebraMap R K).range)
    (inv : ∀ a b, π a = π b → ∃ δ : Equiv.Perm ι, δ a = b ∧ π ∘ δ = π ∧ G.submatrix δ δ = G)
    (hg : Pushes π G (g.map (algebraMap R K))) (irr : Irred (g.map (IsLocalRing.residue R))) (a b) : G a b ∈ (algebraMap R K).range := by
  have := Gauge.infinite_residue R K
  obtain ⟨d, G', d0, e⟩ := exists_integral_gauge h
  have I := Minor.integers R K
  rw [Minor.mem_range_iff]
  generalize ValuationRing.valuation R K = v at I
  have pos := fun a => (v.pos_iff).2 (d0 a)
  choose m hm le using fun q => Set.exists_max_image {a | π a = q} (fun a => v (d a)) (Set.toFinite _) (hπ q)
  have k : ∀ a b, v (d a * G a b) ≤ v (d (m (π b))) := fun a b => by
    refine le_trans ?_ (le _ b rfl)
    rw [← div_le_one₀ (pos b), ← v.map_div]
    exact (congrArg v (congrFun₂ e a b)).ge.trans (I.map_le_one _)
  have c : v (d (m (π b))) ≤ v (d (m (π a))) := by
    by_contra n
    obtain ⟨q, hq, q', hq', u⟩ := irr {q | v (d (m (π b))) ≤ v (d (m q))} ⟨π b, le_refl (v _)⟩ ⟨π a, n⟩
    have s := v.map_sum_le (s := {b | π b = q'}) (f := fun b => d (m q) * G (m q) b) (g := v (d (m q')))
      fun b hb => (Finset.mem_filter.1 hb).2 ▸ k _ b
    rw [← Finset.mul_sum, hg, show π (m q) = q from hm q, v.map_mul, map_apply,
      I.one_of_isUnit ((IsLocalRing.residue_ne_zero_iff_isUnit _).1 u), mul_one] at s
    exact hq' (le_trans hq s)
  obtain ⟨δ, h1, h2, h3⟩ := inv a (m (π a)) (Eq.symm (hm _))
  have s := k (δ a) (δ b)
  rw [show G (δ a) (δ b) = G a b from congrFun₂ h3 a b, show π (δ b) = π b from congrFun h2 b, h1, v.map_mul] at s
  exact (mul_le_iff_le_one_right (pos _)).1 (s.trans c)
theorem connected_of_bracket_ne_zero {a : Finset ι → R} (h1 : a ∅ = 1) (h : ∀ X : Finset ι, X.Nonempty → Xᶜ.Nonempty → ∃ i ∈ X, ∃ j ∉ X, br a i j ≠ 0) : Connected a := by
  intro X hX x hx y
  by_contra hy
  obtain ⟨i, hi, j, hj, n⟩ := h X ⟨x, hx⟩ ⟨y, Finset.mem_compl.2 hy⟩
  refine n (sub_eq_zero.2 ((hX _).trans ?_))
  clear * - hi hj
  congr 2 <;> grind
theorem Connected.of_spec {a : Finset ι → R} {a' : Finset ι → R'} (h : Connected a') (s : Spec a a') : Connected a := 
  fun X hX => h X fun J => by
    simpa [sub_eq_zero] using s (.X J - .X (J ∩ X) * .X (J \ X)) (by simpa [sub_eq_zero] using hX J)
theorem Connected.irred {G : Matrix ι ι K} (h : Connected (pminor G)) : Irred G := by
  rintro X ⟨x, hx⟩ ⟨y, hy⟩
  lift X to Finset ι using X.toFinite
  by_contra! z
  refine hy (h X (fun J => ?_) x hx y)
  simp only [pminor]
  rw [← det_piecewise_one_eq_submatrix_det, ← det_piecewise_one_eq_submatrix_det, ← det_piecewise_one_eq_submatrix_det, ← det_mul]
  refine congrArg det (Matrix.ext fun a b => ?_)
  by_cases h1 : a ∈ J
  · by_cases h2 : a ∈ X
    · refine Eq.trans (b := ∑ c, G a c * (1 : Matrix ι ι K) c b) (by simp [h1, Matrix.one_apply]) (Finset.sum_congr rfl fun c _ => ?_)
      by_cases h3 : c ∈ X
      · simp [h1, h2, h3]
      · simp [h1, h2, z a h2 c h3]
    · simp [Matrix.mul_apply, h1, h2, Matrix.one_apply]
  · simp [Matrix.mul_apply, h1, Matrix.one_apply]
theorem Connected.prime [Nontrivial ι] {a : Finset ι → K} (h : Connected a) (h1 : a ∅ = 1) :
    Prime (ev (fun J => MvPolynomial.C (a J)) MvPolynomial.X : MvPolynomial ι K) := Minor.prime_poly h h1
theorem Connected.factor [Infinite K] [Nontrivial ι] [Fintype σ] [Fintype σ'] {a : σ → Finset ι → K} {b : σ' → Finset ι → K} (ha : ∀ s, a s ∅ = 1)
    (hb : ∀ s, b s ∅ = 1) (h : ∀ t, ∏ s, ev (a s) t = ∏ s, ev (b s) t) {s} (hs : Connected (a s)) : ∃ s', b s' = a s := by
  simpa using Minor.exists_eq_of_dvd hs (ha s) hb (t := .univ)
    ((Finset.dvd_prod_of_mem (fun s => Minor.poly (a s)) (Finset.mem_univ s)).trans (MvPolynomial.funext (by simpa using h)).dvd)
theorem Connected.perm [Infinite K] [Nontrivial ι] [Fintype σ] {a b : σ → Finset ι → K} (ha : ∀ s, a s ∅ = 1)
    (hb : ∀ s, b s ∅ = 1) (h : ∀ t, ∏ s, ev (a s) t = ∏ s, ev (b s) t) (hs : ∀ s, Connected (a s)) : ∃ e : Equiv.Perm σ, ∀ s, b (e s) = a s := by
  obtain ⟨e, he⟩ := Minor.exists_inj ha hb hs .univ .univ (MvPolynomial.funext (by simpa using h)).dvd
  simp only [Finset.mem_univ, true_and, forall_const] at he
  exact ⟨.ofBijective e (Finite.injective_iff_bijective.1 fun i => (he i).2), fun i => (he i).1⟩
theorem blocks {Δ : Type} [Group Δ] [Fintype Δ] [DecidableEq Δ] [Fintype σ] {η : σ → Δ →* K} (inj : Function.Injective η)
    (hc : Fintype.card σ = Fintype.card Δ) {G : Matrix (ι × Δ) (ι × Δ) K} (inv : ∀ q q' h g g', G (q, h * g) (q', h * g') = G (q, g) (q', g')) :
    (∀ t : ι → K, ev (pminor G) (t ∘ Prod.fst) = ∏ s, ev (pminor (of fun q q' => ∑ g, G (q, 1) (q', g) * η s g)) t) ∧
      G.rank = ∑ s, (of fun q q' => ∑ g, G (q, 1) (q', g) * η s g).rank := by
  let e := (Fintype.equivOfCardEq hc).symm
  let U : Matrix (ι × Δ) (ι × Δ) K := kroneckerMap (· * ·) 1 (of fun g s => η (e s) g)
  have hU : IsUnit U.det := by
    rw [det_kronecker, det_one, one_pow, one_mul]
    exact ((isUnit_iff_isUnit_det _).1 (linearIndependent_cols_iff_isUnit.1
      ((linearIndependent_monoidHom Δ K).comp _ (inj.comp e.injective)))).pow _
  let B : σ → Matrix ι ι K := fun s => of fun q q' => ∑ g, G (q, 1) (q', g) * η s g
  have k : G * U = U * blockDiagonal fun s => B (e s) := by
    ext ⟨q, h⟩ ⟨q', s⟩
    suffices ∑ g, G (q, h) (q', g) * η (e s) g = ∑ g, η (e s) h * (G (q, 1) (q', g) * η (e s) g) by
      simpa [Matrix.mul_apply, U, B, Fintype.sum_prod_type, blockDiagonal_apply, Matrix.one_apply, Finset.mul_sum]
    exact (Fintype.sum_equiv (.mulLeft h) _ _ fun g => by rw [← inv q q' h]; simp [mul_left_comm]).symm
  refine ⟨fun t => hU.mul_right_cancel ?_, ?_⟩
  · have d : diagonal (t ∘ Prod.fst) * U = U * diagonal (t ∘ Prod.fst) := by
      ext a b; by_cases h : a.1 = b.1 <;> simp [U, h, mul_comm]
    simp only [ev_pminor]
    rw [← det_mul, add_mul, mul_assoc, k, ← mul_assoc, d, one_mul, mul_assoc, ← mul_one_add, det_mul, mul_comm, ← e.prod_comp,
      ← det_blockDiagonal]
    congr 2
    ext a b
    by_cases h : a.2 = b.2 <;> simp [blockDiagonal_apply, h, Matrix.one_apply, Prod.ext_iff, B]
  · rw [← rank_mul_eq_left_of_isUnit_det U G hU, k, rank_mul_eq_right_of_isUnit_det _ _ hU, Minor.rank_blocks, ← e.sum_comp]

end ArtinSoluble.G
