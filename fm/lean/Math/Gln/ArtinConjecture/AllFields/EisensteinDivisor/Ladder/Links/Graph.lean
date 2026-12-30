import Gln.ArtinConjecture.AllFields.RigidSpaces.CohenMacaulay
noncomputable section
namespace ArtinAllFields.EisensteinLadder.LinkLocus
open MvPolynomial
variable {R ι : Type} [CommRing R] [Fintype ι] [DecidableEq ι]

theorem mem_iff_const {W : Ideal (MvPolynomial ι R)} (h : ∀ i, X i ∈ W) (f) : f ∈ W ↔ C (constantCoeff f) ∈ W := by
  have : Ideal.Quotient.mk W = (Ideal.Quotient.mk W).comp (C.comp constantCoeff) :=
    ringHom_ext (by simp) fun i => by simpa using Ideal.Quotient.eq_zero_iff_mem.2 (h i)
  simp only [← Ideal.Quotient.eq_zero_iff_mem]
  exact Eq.congr_left congr($this f)

theorem height_const [IsNoetherianRing R] (W : Ideal (MvPolynomial ι R)) [W.IsPrime] (h : ∀ i, X i ∈ W) :
    (W.comap C).height + Fintype.card ι ≤ W.height := by
  let x (s : Finset ι) (i : ι) : MvPolynomial ι (R ⧸ W.comap C) := if i ∈ s then 0 else X i
  let e s := eval₂Hom (C.comp (Ideal.Quotient.mk (W.comap C))) (x s)
  have _ s := RingHom.ker_isPrime (e s)
  have (s : Finset ι) : (W.comap C).height + s.card ≤ (RingHom.ker (e s)).height := by
    induction s using Finset.induction with
    | empty =>
      have : (RingHom.ker (e ∅)).LiesOver (W.comap C) := ⟨by ext; simp [e, Ideal.Quotient.eq_zero_iff_mem]⟩
      rw [Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown (W.comap C) (RingHom.ker (e ∅))]; simp
    | insert i s hi ih =>
      rw [Finset.card_insert_of_notMem hi, Nat.cast_succ, ← add_assoc]
      refine (add_le_add ih le_rfl).trans (Ideal.height_add_one_le_of_lt_of_isPrime (SetLike.lt_iff_le_and_exists.2 ⟨fun f hf => ?_, X i, by simp [e, x, hi]⟩))
      have : e (insert i s) = (eval₂Hom C (x (insert i s))).comp (e s) := ringHom_ext (by simp [e]) fun j => by by_cases a : j ∈ s <;> simp [e, x, a]
      rw [this, RingHom.mem_ker, RingHom.comp_apply, hf, map_zero]
  refine (this .univ).trans (Ideal.height_mono fun f hf => (mem_iff_const h f).2 ?_)
  simpa [e, x, Ideal.Quotient.eq_zero_iff_mem] using hf

theorem exists_height_le [IsNoetherianRing R] {σ : Type} [Fintype σ] (x : σ → R) (N : Ideal R) [N.IsPrime] (h : ∀ i, x i ∈ N) :
    ∃ P ≤ N, P.IsPrime ∧ (∀ i, x i ∈ P) ∧ P.height ≤ Fintype.card σ := by
  classical
  obtain ⟨P, m, l⟩ := Ideal.exists_minimalPrimes_le (I := .span (Finset.univ.image x)) (J := N) (Ideal.span_le.2 (by simpa [Set.range_subset_iff]))
  exact ⟨P, l, m.1.1, fun i => m.1.2 (Ideal.subset_span (by simp)),
    (Ideal.height_le_card_of_mem_minimalPrimes_span_finset m).trans (Nat.cast_le.2 Finset.card_image_le)⟩

structure Graph (s : Fin 3 → R) (x y : ι → R) (P : Ideal (MvPolynomial ι R)) (𝔴 : Ideal R) : Prop where
  prime : P.IsPrime
  prime' : 𝔴.IsPrime
  on : ∀ i, C (s i) ∈ P
  eq : ∀ i, C (y i) - X i * C (x i) ∈ P
  ne : ∀ i, C (x i) ∉ P
  le : P ≤ 𝔴.comap constantCoeff

variable {s : Fin 3 → R} {x y : ι → R} {P : Ideal (MvPolynomial ι R)} {𝔫 : Ideal R}

theorem Graph.cut [IsNoetherianRing R] [IsCM R] (h : Graph s x y P 𝔫) : ∃ Q ≤ P, ∃ 𝔴 ≤ 𝔫, Graph s x y Q 𝔴 ∧ 𝔴.height ≤ 3 + Fintype.card ι := by
  have := h.1; have := h.2
  obtain ⟨Q, l, hQ, m, ht⟩ := exists_height_le (Sum.elim (fun i => C (s i)) fun i => C (y i) - X i * C (x i)) P (Sum.forall.2 ⟨h.on, h.eq⟩)
  have := Ideal.isPrime_map_quotientMk_of_isPrime (l.trans h.le)
  obtain ⟨W, l', _, m', ht'⟩ := exists_height_le (fun i => Ideal.Quotient.mk Q (X i)) ((𝔫.comap constantCoeff).map (Ideal.Quotient.mk Q))
    fun i => Ideal.mem_map_of_mem _ (by simp)
  have le : Q ≤ W.comap (Ideal.Quotient.mk Q) := Ideal.mk_ker.ge.trans (Ideal.ker_le_comap _)
  refine ⟨Q, l, (W.comap (Ideal.Quotient.mk Q)).comap C, fun r a => by simpa using (Ideal.mem_quotient_iff_mem (l.trans h.le)).1 (l' a),
    ⟨hQ, inferInstance, (m <| .inl ·), (m <| .inr ·), fun i a => h.ne i (l a), fun f a => (mem_iff_const (W := W.comap _) m' f).1 (le a)⟩, ?_⟩
  refine (ENat.add_le_add_iff_right (ENat.coe_ne_top _)).1 ((height_const (W.comap _) m').trans ?_)
  rw [← IsCM.height_add_height le, Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective]
  exact add_le_add (by simpa using ht) ht'

theorem Graph.comap {R' : Type} [CommRing R'] (h : Graph s x y P 𝔫) (f : R' →+* R) {s' x' y'} (hs : ∀ i, C (f (s' i)) ∈ P)
    (hx : ∀ i, f (x' i) = x i) (hy : ∀ i, f (y' i) = y i) : Graph s' x' y' (P.comap (map f)) (𝔫.comap f) :=
  ⟨h.1.comap _, h.2.comap _, by simpa, by simpa [hx, hy] using h.eq, by simpa [hx] using h.ne, fun _ a => by simpa using h.le a⟩

theorem Graph.y_mem (h : Graph s x y P 𝔫) (i) : y i ∈ 𝔫 := by simpa using h.le (h.eq i)

theorem Graph.coeff_mem (h : Graph s x y P 𝔫) (k) {c : Finset ι → R} (e : s k = ∑ J, c J * ((∏ i ∈ J, y i) * ∏ i ∈ Jᶜ, x i)) : c ∅ ∈ 𝔫 := by
  have := h.1
  have : (∑ J, C (c J) * ∏ i ∈ J, X i) * ∏ i, C (x i) ∈ P := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, ← Ideal.Quotient.eq_zero_iff_mem.2 (h.on k), e]
    simp only [Finset.sum_mul, map_sum, map_mul, map_prod, fun i => Ideal.Quotient.eq.2 (h.eq i), Finset.prod_mul_distrib, mul_assoc,
      Finset.prod_mul_prod_compl]
  simpa [zero_pow_eq] using h.le ((h.1.2 this).resolve_right (by simpa [Ideal.IsPrime.prod_mem_iff] using h.ne))

theorem exists_expansion (π : ι → R →+* R) (h : ∀ i r, r - π i r ∈ Ideal.span {y i, x i}) (fix : ∀ i j, j ≠ i → π i (y j) = y j ∧ π i (x j) = x j)
    {z : R} (hz : ∀ i, π i z = 0) : ∃ c : Finset ι → R, z = ∑ J, c J * ((∏ i ∈ J, y i) * ∏ i ∈ Jᶜ, x i) := by
  have A i (s : Finset ι) (hi : i ∉ s) : ∀ r ∈ ∏ j ∈ s, Ideal.span {y j, x j}, r - π i r ∈ .span {y i, x i} * ∏ j ∈ s, Ideal.span {y j, x j} := by
    rw [Ideal.prod_span]
    intro r hr
    obtain ⟨n, c, g, rfl⟩ := Submodule.mem_span_set'.1 hr
    rw [map_sum, ← Finset.sum_sub_distrib]
    refine sum_mem fun k _ => ?_
    have : π i (g k) = g k := by
      obtain ⟨u, m, e⟩ := (Set.mem_finset_prod _ _ _).1 (g k).2
      rw [← e, map_prod]
      refine Finset.prod_congr rfl fun j a => ?_
      obtain e | (e : _ = _) := m a <;> simp [e, fix i j (ne_of_mem_of_not_mem a hi)]
    rw [smul_eq_mul, map_mul, this, ← sub_mul]
    exact Ideal.mul_mem_mul (h i _) (Ideal.subset_span (g k).2)
  have B (s : Finset ι) : z ∈ ∏ j ∈ s, Ideal.span {y j, x j} := by
    induction s using Finset.induction with
    | empty => simp
    | insert i s hi ih => simpa [hz, hi] using A i s hi z ih
  have := B .univ
  simp only [Ideal.span_insert, ← Ideal.add_eq_sup, Fintype.prod_add, Ideal.prod_span_singleton, Ideal.span_singleton_mul_span_singleton] at this
  rw [Ideal.sum_eq_sup, Finset.sup_univ_eq_iSup, ← Ideal.span_range_eq_iSup] at this
  exact (Ideal.mem_span_range_iff_exists_fun.1 this).imp fun _ => Eq.symm

end ArtinAllFields.EisensteinLadder.LinkLocus
