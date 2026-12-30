import Gln.ArtinConjecture.SolubleLayers.TwistPolynomials.Descent.GroupRing
import Gln.ArtinConjecture.SolubleLayers.TwistPolynomials.Minors
import Gln.ArtinConjecture.SolubleLayers.TwistPolynomials.RecognisingDeterminants
noncomputable section
namespace ArtinSoluble.G.PlaceDescent
open Finset Matrix Charts Descent
set_option linter.unusedSectionVars false
variable {ι κ R K K' : Type} [CommRing R] [Field K] [Field K'] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

def IsDet (a : Finset ι → R) : Prop := ∃ G : Matrix ι ι R, pminor G = a

theorem IsDet.spec [IsAlgClosed K'] {a : Finset ι → K} {b : Finset ι → K'} (h : IsDet a) (s : Spec a b) : IsDet b := by
  obtain ⟨G, rfl⟩ := h; exact exists_matrix_of_closure fun f hf => s f (hf _ G)

theorem IsDet.part {a : Finset ι → R} (h : IsDet a) {f : κ → ι} (hf : Function.Injective f) : IsDet (part f a) := by
  obtain ⟨G, rfl⟩ := h; exact ⟨_, (part_pminor_eq_pminor_submatrix hf G).symm⟩

theorem bracket_ne_zero_of_spec {R' : Type} [CommRing R'] {a : Finset ι → R} {b : Finset ι → R'} (s : Spec a b) {i j} (h : br b i j ≠ 0) : br a i j ≠ 0 :=
  mt (by simpa [br] using s (br .X i j)) h

def scale (x : R) (a : Finset ι → R) (J : Finset ι) : R := x ^ J.card * a J

theorem ev_scale (x : R) (a : Finset ι → R) (t) : ev (scale x a) t = ev a (x • t) :=
  sum_congr rfl fun J _ => by simp [scale, prod_mul_distrib]; ring

theorem scale_inv {x : K} (h : x ≠ 0) (a : Finset ι → K) : scale x⁻¹ (scale x a) = a := by ext; simp [scale, h]

theorem IsDet.scale {a : Finset ι → R} (h : IsDet a) (x : R) : IsDet (scale x a) := by
  obtain ⟨G, rfl⟩ := h; exact ⟨_, funext fun J => (pminor_scale (fun _ => x) 1 G J).trans (by simp [PlaceDescent.scale])⟩

theorem spec_scale {a b : Finset ι → K} {n : ℕ} (hn : (n : K) ≠ 0) (h : Spec a (scale (n : K) b)) : Spec (scale (n : K)⁻¹ a) b := by
  obtain ⟨A, _, i, f, y, inj, un, h1, h2⟩ := h.exists_hom
  obtain ⟨u, hu⟩ := un n (by simpa)
  exact (Spec.of_inj i inj f (scale (↑u⁻¹) y)).congr (by simp [scale, hu, h1]) (by simp [scale, hu, h2, hn])

theorem ev_split (X : Finset ι) (a b : Finset ι → R) (t : ι → R) : ev (fun J => a (J ∩ X) * b (J \ X)) t =
    ev a (fun i => if i ∈ X then t i else 0) * ev b fun i => if i ∉ X then t i else 0 := by
  simp only [ev, prod_ite_zero, mul_ite, mul_zero, ← sum_filter]
  rw [sum_mul_sum, ← sum_product']
  refine sum_bij' (fun J _ => (J ∩ X, J \ X)) (fun x _ => x.1 ∪ x.2) (by simp) (by simp) (by grind) (fun x hx => ?_) fun J _ => ?_
  · simp only [mem_product, mem_filter] at hx; ext <;> grind
  · rw [← prod_inter_mul_prod_sdiff J X]; ring

theorem recognise' [IsAlgClosed K] [Uncountable K] [CharZero K] {a : Finset ι → K} {b : Finset ι → K'} {n : ℕ} (hn : (n : K) ≠ 0) (ha : a ∅ = 1) (hb : b ∅ = 1)
    (five : 5 ≤ Fintype.card ι) {f : Fin 4 → ι} (hf : Function.Injective f) (h1 : ∀ t, ev a t ≠ 0 → IsDet (part f (slope a t)))
    (h2 : ∀ X : Finset ι, ∃ a', Spec a (scale (n : K) a') ∧ Spec a' fun J => b (J ∩ X) * b (J \ X)) (h3 : ∀ i j, i ≠ j → br b i j ≠ 0)
    (h4 : disc b (f 0) (f 1) (f 2) ≠ 0) : IsDet (scale (n : K)⁻¹ a) := by
  refine recognise (by simp [scale, ha]) hb five hf (fun t _ ht => ?_) (fun X => (h2 X).elim fun _ h => (spec_scale hn h.1).trans h.2) h3 h4
  rw [ev_scale] at ht
  rw [show slope (scale (n : K)⁻¹ a) t = scale (n : K)⁻¹ (slope a ((n : K)⁻¹ • t)) from ev_injective fun s => by simp [ev_scale, ev_slope]]
  obtain ⟨G, h⟩ := (h1 _ ht).scale (n : K)⁻¹
  exact ⟨G, h.trans (funext fun J => by simp [scale, part, card_image_of_injective _ hf])⟩

theorem shift_single (a : Finset ι → R) (y : ι) (s : R) {J} (h : y ∉ J) : shift a (Pi.single y s) J = a J + a (J ∪ {y}) * s := by
  rw [shift, sum_eq_add_of_mem ∅ {y} (by simp) (by simpa) (by simp)]; · simp
  intro I _ n
  obtain ⟨i, hi, n⟩ := not_subset.1 (mt subset_singleton_iff.1 (not_or.2 n))
  rw [prod_eq_zero hi (Pi.single_eq_of_ne (by simpa using n) _), mul_zero]

theorem exists_slope [Infinite K] {a : Finset ι → K} (h : a ∅ = 1) {u v y : ι} (nu : y ≠ u) (nv : y ≠ v) (hu : br a u y ≠ 0) (hv : br a v y ≠ 0) :
    ∃ s, ev a (Pi.single y s) ≠ 0 ∧ br (slope a (Pi.single y s)) u v ≠ 0 := by
  by_contra! H
  have e (s) : ev a (Pi.single y s) = 1 + a {y} * s := by simpa [shift, ev, h] using shift_single a y s (notMem_empty y)
  obtain ⟨c₁, h1⟩ : ∃ c, c = a {u, v} * a {y} + a {u, v, y} - a {u} * a {v, y} - a {v} * a {u, y} := ⟨_, rfl⟩
  obtain ⟨c₂, h2⟩ : ∃ c, c = a {u, v, y} * a {y} - a {u, y} * a {v, y} := ⟨_, rfl⟩
  have : (1 + .C (a {y}) * .X : Polynomial K) * (.C (br a u v) + .C c₁ * .X + .C c₂ * .X ^ 2) = 0 := Polynomial.funext fun s => by
    simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_pow,
      Polynomial.eval_zero, mul_eq_zero, or_iff_not_imp_left]
    intro n
    have := H s (by rwa [e])
    rw [br, slope, slope, slope, shift_single _ _ _ (by simp [nu, nv]), shift_single _ _ _ (by simpa), shift_single _ _ _ (by simpa), e] at this
    simp only [insert_union, singleton_union, Ring.inverse_eq_inv] at this
    field_simp at this
    rw [br, h1, h2]; linear_combination this
  have := (mul_eq_zero.1 this).resolve_left fun z => by simpa using congr(($z).coeff 0)
  have z0 : br a u v = 0 := by simpa using congr(($this).coeff 0)
  have z1 : c₁ = 0 := by simpa using congr(($this).coeff 1)
  have z2 : c₂ = 0 := by simpa using congr(($this).coeff 2)
  subst h1 h2
  exact mul_ne_zero hu hv (by unfold br at *; linear_combination -z2 + a {y} * z1 - a {y} ^ 2 * z0)

theorem disc_iff [IsDomain R] (G : Matrix ι ι R) : (∀ i j k, i ≠ j → i ≠ k → j ≠ k → disc (pminor G) i j k = 0) ↔
    ∀ i j k, G i j * G j k * G k i = G j i * G k j * G i k := by
  refine forall₃_congr fun i j k => ?_
  by_cases h : i ≠ j ∧ i ≠ k ∧ j ≠ k
  · have : disc (pminor G) i j k = (G i j * G j k * G k i - G j i * G k j * G i k) ^ 2 := by
      rw [disc, tripleBracket_principalMinor G h.1 h.2.1 h.2.2, bracket_principalMinor G h.1, bracket_principalMinor G h.2.1, bracket_principalMinor G h.2.2]; ring
    simp [this, h, sub_eq_zero]
  · refine iff_of_true (by tauto) ?_
    obtain rfl | rfl | rfl : i = j ∨ i = k ∨ j = k := by tauto
    all_goals ring

def IsSym (a : Finset ι → R) : Prop := ∃ S : Matrix ι ι R, Sᵀ = S ∧ pminor S = a

theorem IsDet.isSym [IsAlgClosed K] [Nonempty ι] {a : Finset ι → K} (h : IsDet a) (lk : ∀ i j, i ≠ j → br a i j ≠ 0)
    (z : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → disc a i j k = 0) : IsSym a := by
  obtain ⟨G, rfl⟩ := h
  obtain ⟨o⟩ := ‹Nonempty ι›
  have ne {i j} (n : i ≠ j) : G i j ≠ 0 := fun e => lk i j n (by simp [bracket_principalMinor G n, e])
  choose d hd using fun i => IsAlgClosed.exists_pow_nat_eq (if i = o then 1 else G o i / G i o) two_pos
  have d0 (i) : d i ≠ 0 := (pow_ne_zero_iff two_ne_zero).1 (by
    rw [hd]; split_ifs with n; exacts [one_ne_zero, div_ne_zero (ne (Ne.symm n)) (ne n)])
  refine ⟨gauge d G, Matrix.ext fun i j => ?_, pminor_gauge d0 G⟩
  have : d j ^ 2 * G j i = d i ^ 2 * G i j := by
    rw [hd, hd]; split_ifs with m n n
    · rw [m, n]
    · rw [m, div_mul_cancel₀ _ (ne n), one_mul]
    · rw [n, div_mul_cancel₀ _ (ne m), one_mul]
    · rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_eq_div_iff (ne m) (ne n)]; linear_combination (disc_iff G).1 z o j i
  exact (div_eq_div_iff (d0 _) (d0 _)).2 (by linear_combination this)

theorem IsSym.spec [IsAlgClosed K'] {a : Finset ι → K} {b : Finset ι → K'} (h : IsSym a) (s : Spec a b) : IsSym b := by
  obtain ⟨S, sy, rfl⟩ := h
  have int (J) : IsIntegral (Subring.closure (Set.range (pminor S))) (pminor S J) :=
    isIntegral_algebraMap (x := (⟨_, Subring.subset_closure ⟨J, rfl⟩⟩ : Subring.closure (Set.range (pminor S))))
  obtain ⟨S', s⟩ := s.extend (fun x : ι × ι => S x.1 x.2) fun ⟨i, j⟩ => by
    obtain rfl | n := eq_or_ne i j
    · simpa using int {i}
    refine .of_pow two_pos ?_
    rw [show S i j ^ 2 = -br (pminor S) i j by rw [bracket_principalMinor S n, show S j i = S i j from congr($sy i j)]; ring]
    exact ((int _).sub ((int _).mul (int _))).neg
  obtain ⟨A, _, i, f, y, inj, -, h1, h2⟩ := s.exists_hom
  obtain ⟨M, rfl⟩ : ∃ M : Matrix ι ι A, M.map i = S := ⟨of fun a b => y (.inr (a, b)), Matrix.ext fun a b => h1 _⟩
  refine ⟨M.map f, Matrix.ext fun a b => congrArg f (inj congr($sy a b)), funext fun J => ?_⟩
  rw [principalMinor_map₂, ← inj ((h1 (.inl J)).trans (principalMinor_map₂ ..))]; exact h2 _

open PowerSeries in
theorem IsSym.deform {G : Matrix ι ι R} (h : IsSym (pminor G)) (y : ι) : ∃ G' : Matrix ι ι R⟦X⟧, IsSym (pminor G') ∧
    ∀ i j, constantCoeff (G' i j) = G i j ∧ coeff 1 (G' i j) = -(G i y * G y j) := by
  obtain ⟨S, sy, e⟩ := h
  set t : ι → R⟦X⟧ := fun i => if i = y then X else 0 with ht
  have u (M : Matrix ι ι R⟦X⟧) : IsUnit (ev (pminor M) t) := by
    rw [isUnit_iff_constantCoeff, map_ev]; simp [ht, apply_ite constantCoeff, ev_zero']
  have eq (M : Matrix ι ι R⟦X⟧) : matrixResolventSlope M t * (1 + diagonal t * M) = M := nonsing_inv_mul_cancel_right _ _ (ev_pminor M t ▸ u M)
  refine ⟨matrixResolventSlope (G.map C) t, ⟨matrixResolventSlope (S.map C) t, ?_, ?_⟩, ?_⟩
  · have sy : (S.map C)ᵀ = S.map C := by rw [← transpose_map, sy]
    generalize S.map C = M at sy
    have h1 := congrArg transpose (eq M)
    simp only [transpose_mul, transpose_add, transpose_one, diagonal_transpose, sy] at h1
    have h2 : (1 + M * diagonal t) * matrixResolventSlope M t = M := by
      rw [matrixResolventSlope, ← mul_assoc, show (1 + M * diagonal t) * M = M * (1 + diagonal t * M) by noncomm_ring]
      exact mul_nonsing_inv_cancel_right _ _ (ev_pminor M t ▸ u M)
    exact ((isUnit_iff_isUnit_det _).2 (by rw [det_one_add_mul_comm, ← ev_pminor]; exact u M)).mul_left_cancel (h1.trans h2.symm)
  · rw [← slope_pminor (u _), ← slope_pminor (u _)]; congr 1; funext J; rw [principalMinor_map₂, principalMinor_map₂, e]
  have := eq (G.map C)
  generalize matrixResolventSlope (G.map C) t = N at this
  rw [mul_add, mul_one] at this
  have h (i j) : N i j + N i y * C (G y j) * X = C (G i j) := by
    have := congr($this i j)
    rw [Matrix.add_apply, mul_apply] at this
    simp [ht] at this
    linear_combination this
  have h0 (i j) : constantCoeff (N i j) = G i j := by simpa using congrArg constantCoeff (h i j)
  exact fun i j => ⟨h0 i j, eq_neg_of_add_eq_zero_left (by simpa [h0] using congrArg (coeff 1) (h i j))⟩

theorem IsSym.cycle {G : Matrix ι ι K} (h : IsSym (pminor G)) {v : ℕ → ι} (ne : ∀ k, G (v k) (v (k + 1)) ≠ 0) {n} (cl : v (n + 1) = v 0) :
    ∏ k ∈ range (n + 1), G (v k) (v (k + 1)) = ∏ k ∈ range (n + 1), G (v (k + 1)) (v k) := by
  obtain ⟨R, _, _, M, f, ⟨S, sy, e⟩, hf, ch⟩ : ∃ (R : Type) (_ : CommRing R) (_ : IsDomain R) (M : Matrix ι ι R) (f : R →+* K),
      IsSym (pminor M) ∧ (∀ i j, f (M i j) = G i j) ∧ ∀ k ≤ n, M (v 0) (v (k + 1)) ≠ 0 := by
    clear cl
    induction n with
    | zero => exact ⟨K, _, inferInstance, G, .id _, h, fun _ _ => rfl, by simpa using ne 0⟩
    | succ n ih =>
      obtain ⟨R, _, _, M, f, s, hf, ch⟩ := ih
      obtain ⟨N, s, H⟩ := s.deform (v (n + 1))
      refine ⟨_, _, inferInstance, N, f.comp PowerSeries.constantCoeff, s, fun i j => by simp [(H i j).1, hf], fun k hk z => ?_⟩
      have := H (v 0) (v (k + 1))
      rw [z, map_zero, map_zero, zero_eq_neg] at this
      obtain hk | rfl := Nat.of_le_succ hk
      exacts [ch k hk this.1.symm, mul_ne_zero (ch n le_rfl) (fun z => ne (n + 1) (by rw [← hf, z, map_zero])) this.2]
  have tri := (disc_iff M).1 (e ▸ (disc_iff S).2 fun i j k => congr($sy j i * $sy k j * $sy i k))
  have key (m) (hm : m ≤ n) : (∏ k ∈ range (m + 1), M (v k) (v (k + 1))) * M (v (m + 1)) (v 0) =
      (∏ k ∈ range (m + 1), M (v (k + 1)) (v k)) * M (v 0) (v (m + 1)) := by
    induction m with
    | zero => simp [mul_comm]
    | succ m ih =>
      rw [prod_range_succ _ (m + 1), prod_range_succ _ (m + 1)]
      refine mul_left_cancel₀ (ch m (by omega)) ?_
      linear_combination (∏ k ∈ range (m + 1), M (v k) (v (k + 1))) * tri (v 0) (v (m + 1)) (v (m + 1 + 1)) +
        M (v (m + 1 + 1)) (v (m + 1)) * M (v 0) (v (m + 1 + 1)) * ih (by omega)
  have h1 := key n le_rfl
  have h2 := ch n le_rfl
  rw [cl] at h1 h2
  simpa only [map_prod, hf] using congrArg f (mul_right_cancel₀ h2 h1)

theorem not_isSym {p : ℕ} [Fact p.Prime] [CharP K p] (odd : Odd p) {Δ : Type} [CommGroup Δ] [Fintype Δ] [DecidableEq Δ] [Nontrivial Δ] (hΔ : IsPGroup p Δ)
    {b : Matrix (Unit × Δ) (Unit × Δ) K} {a} (T : Tower a (pminor b)) (inv : IsInv b) (sk : IsSkew id b) : ¬ IsSym (pminor b) := fun h => by
  have nil : IsNilpotent (p : K) := by simp
  obtain rfl : b = 0 := by
    ext ⟨⟨⟩, x⟩ ⟨⟨⟩, y⟩
    rw [inv.eq]; generalize x⁻¹ * y = d
    by_contra ne
    obtain ⟨k, hk⟩ := hΔ d
    obtain ⟨n, hn⟩ := odd.pow (n := k)
    have e (k : ℕ) : b ((), d ^ k) ((), d ^ (k + 1)) = b ((), 1) ((), d) := by rw [inv.eq, pow_succ, inv_mul_cancel_left]
    have e' (k : ℕ) : b ((), d ^ (k + 1)) ((), d ^ k) = -b ((), 1) ((), d) := e k ▸ sk _ _
    have := h.cycle (v := fun k => ((), d ^ k)) (fun k => (e k).trans_ne ne) (n := 2 * n) (by simp [← hn, hk])
    simp only [e, e', prod_const, card_range, (odd_two_mul_add_one n).neg_pow] at this
    exact pow_ne_zero _ ne ((Ring.eq_self_iff_eq_zero_of_char_ne_two (by rw [ringChar.eq K p]; grind)).1 this.symm)
  obtain ⟨-, -, -, hY, -⟩ := exists_Y T.one ()
  have mom (j : ℕ) : (a {()} * (-a {()}) ^ j).coeff 1 = 0 := by
    have u := isUnit_ev Prod.fst T.one'
    rw [← hY, T.trace]
    simp only [logDerivSeries, ← principalMinor_map₂] at u ⊢
    rw [slope_pminor u]; simp [matrixResolventSlope]
  have z : a {()} = 0 := by
    ext d
    obtain ⟨P, hP⟩ := T.surj hΔ nil () (.single d⁻¹ 1)
    have : (a {()} * P.aeval (-a {()})).coeff 1 = 0 := by
      rw [Polynomial.aeval_eq_sum_range, mul_sum]; simp [mom]
    rw [hP] at this; simpa using this
  obtain ⟨δ, u, h1, h2, h3⟩ := T.gen ()
  rw [h3, (isUnit_of_aug hΔ nil h2).mul_left_eq_zero, sub_eq_zero, map_eq_one_iff _ MonoidAlgebra.of_injective] at z
  obtain ⟨g, hg⟩ := exists_ne (1 : Δ)
  obtain ⟨n, rfl⟩ := h1 g
  simp [z] at hg

end ArtinSoluble.G.PlaceDescent
