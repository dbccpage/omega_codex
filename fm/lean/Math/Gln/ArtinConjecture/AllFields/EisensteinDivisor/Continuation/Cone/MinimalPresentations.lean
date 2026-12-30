import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Cone.PrimeIdeal
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Cone.InitialForms
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Cone.VersalAdjugate
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Cone.SchurReduction
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Cone.LocalCoordinates
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Regularity
namespace ArtinAllFields.EisensteinContinuation₃.ConeAux
open Matrix
variable {Λ R U n : Type} [CommRing Λ] [CommRing R] [Fintype n] [DecidableEq n]

theorem trace_adj (B B' : Matrix (Fin 2) (Fin 2) R) :
    trace (B.adjugate * B') = B' 1 1 * B 0 0 + B' 0 0 * B 1 1 - B' 1 0 * B 0 1 - B' 0 1 * B 1 0 := by
  simp only [trace_fin_two, mul_apply]; simp [adjugate_fin_two]; ring

open MvPolynomial in
theorem cone' (B B' : Matrix (Fin 2) (Fin 2) R) (coord : IsCoord fun i : Fin 2 × Fin 2 => B i.1 i.2)
    (𝔫 J : Ideal R) (h𝔫 : 𝔫 = ideal fun i : Fin 2 × Fin 2 => B i.1 i.2)
    (hJ : J = Ideal.span {B.det, trace (B.adjugate * B')}) (node : B'.det ∉ 𝔫)
    (far : 6 ≤ (𝔫 ⊔ ideal fun i : Fin 2 × Fin 2 => B' i.1 i.2).height) :
    Prime B.det ∧ J.IsPrime ∧ ∀ (j : ℕ) (s x : R), s ∉ 𝔫 → s * x ∈ J ⊔ 𝔫 ^ j → x ∈ J ⊔ 𝔫 ^ j := by
  subst h𝔫 hJ
  set τ := fun i : Fin 2 × Fin 2 => B i.1 i.2
  have := coord.1
  have := coord_regular coord
  have pr := coord_prime coord
  have := RegularLocalRings.ufd (R ⧸ ideal τ)
  let M := B'.map (Ideal.Quotient.mk (ideal τ))
  have hM : M.det ≠ 0 := fun e => node (by rwa [← Ideal.Quotient.eq_zero_iff_mem, RingHom.map_det])
  have p2 := isPrime_forms M (fun π hπ d => by
    obtain ⟨π, rfl⟩ := Ideal.Quotient.mk_surjective π
    have := (Ideal.span_singleton_prime hπ.ne_zero).2 hπ
    have e : ideal (Sum.elim ![π] τ) = (Ideal.span {Ideal.Quotient.mk _ π}).comap (Ideal.Quotient.mk (ideal τ)) := by
      rw [← Set.image_singleton, ← Ideal.map_span, Ideal.comap_map_quotientMk, sup_comm, ← Ideal.span_union]
      simp [ideal]
    have := far.trans ((Ideal.height_mono ?_).trans (height_le (I := ideal (Sum.elim ![π] τ)) (τ := Sum.elim ![π] τ)
      (by rw [e, Ideal.minimalPrimes_eq_subsingleton_self]; rfl)))
    · norm_num at this
    · exact sup_le (ideal_le.2 fun i => mem_ideal (Sum.elim ![π] τ) (.inr i))
        (e ▸ ideal_le.2 fun i => Ideal.mem_span_singleton.2 (d i.1 i.2))) hM
  have p1 := (Ideal.span_singleton_prime prime_detF.ne_zero).2 (prime_detF (A := R ⧸ ideal τ))
  have iX (i j) : IsInitialForm τ 1 (B i j) (X (i, j)) := ⟨_, isHomogeneous_X _ (i, j), eval_X _, map_X _ _⟩
  have iC (i j) : IsInitialForm τ 0 (B' i j) (C (M i j)) := ⟨_, isHomogeneous_C _ _, eval_C _, map_C _ _⟩
  have i1 : IsInitialForm τ 2 B.det (detF _) := by
    rw [det_fin_two]; exact ((iX 0 0).mul (iX 1 1)).sub ((iX 0 1).mul (iX 1 0))
  have i2 : IsInitialForm τ 1 (trace (B.adjugate * B')) (trF M) := by
    rw [trace_adj]
    exact ((((iC 1 1).mul (iX 0 0)).add ((iC 0 0).mul (iX 1 1))).sub ((iC 1 0).mul (iX 0 1))).sub ((iC 0 1).mul (iX 1 0))
  have s0 := std_bot coord.isFrame
  have s1 := s0.sup Ideal.isPrime_bot i1 prime_detF.ne_zero
  rw [sup_bot_eq, sup_bot_eq] at s1
  have s2 := s1.sup p1 i2 fun h => hM (by simp [eq_zero_of_dvd (Ideal.mem_span_singleton.1 h)])
  rw [sup_comm, ← Ideal.span_insert, sup_comm, ← Ideal.span_insert] at s2
  exact ⟨(Ideal.span_singleton_prime fun e : B.det = 0 => prime_detF.ne_zero (Ideal.mem_bot.1 (s0.down i1 (e ▸ zero_mem _)))).1 (s1.isPrime pr.ne_top p1),
    s2.isPrime pr.ne_top p2, fun j s x => s2.primary p2 (Ideal.span_le.2 (Set.pair_subset
      (Ideal.pow_le_self (by simp) i1.mem) (Ideal.pow_le_self (by simp) i2.mem)))⟩

variable {S : Eis Λ U} {𝔶 I N J : Ideal Λ}

theorem J_eq : S.J = ideal ![(S.p : Λ), S.L, S.L'] := by
  simp only [ideal_cons, ideal_nil, sup_bot_eq, Eis.J, Ideal.span_insert]

theorem exists_dL_notMem_of_good (h : S.Good 𝔶) : ∃ a, S.dL a ∉ 𝔶 := by
  obtain ⟨a, b, e⟩ := h.indep
  by_contra! m
  exact e (sub_mem (𝔶.mul_mem_right _ (m a)) (𝔶.mul_mem_right _ (m b)))

theorem good_coordAt (h : S.Good 𝔶) (sm : CoordAt 𝔶 ![(S.p : Λ)]) : CoordAt 𝔶 ![(S.p : Λ), S.L, S.L'] :=
  have := h.prime; ((ind_pair (der := S.der) (J_le.1 h.le).2.1 (J_le.1 h.le).2.2).2 h.indep).coordAt sm

theorem ideal_five (p : Λ) (C : Matrix (Fin 2) (Fin 2) Λ) :
    ideal ![p, C 0 0, C 0 1, C 1 0, C 1 1] = Ideal.span {p} ⊔ ideal fun i : Fin 2 × Fin 2 => C i.1 i.2 :=
  eq_of_forall_ge_iff fun I => by simp [ideal_le, Fin.forall_fin_succ, and_assoc]

theorem versal_min {C C' : Matrix n n Λ} {der : U → Derivation ℤ Λ Λ} (h : Versal (Ideal.Quotient.mk 𝔶) der C C')
    (mem : ∀ i j, C i j ∈ 𝔶) (A A' : Matrix n n (Λ ⧸ 𝔶))
    (h1 : A' * C'.map (Ideal.Quotient.mk 𝔶) = 0 ∧ C'.map (Ideal.Quotient.mk 𝔶) * A' = 0)
    (e : ∀ a, ∑ i, ∑ j, (A i j * Ideal.Quotient.mk 𝔶 (der a (C j i)) + A' i j * Ideal.Quotient.mk 𝔶 (der a (C' j i))) = 0) :
    ∀ i j, A i j = 0 ∧ A' i j = 0 := by
  have z : C.map (Ideal.Quotient.mk 𝔶) = 0 := Matrix.ext fun i j => Ideal.Quotient.eq_zero_iff_mem.2 (mem i j)
  simp [h A A' (by simp [z]) (by simp [z]) (by simp [z, h1]) (by simp [z, h1])
    (by simpa [trace, mul_apply, Finset.sum_add_distrib] using e)]

theorem versal_of_ker_le {der : U → Derivation ℤ Λ Λ} {B B' : Matrix n n Λ} {K K' : Type} [CommRing K] [IsDomain K]
    [CommRing K'] [IsDomain K'] {z : Λ →+* K} (h : Versal z der B B') (z' : Λ →+* K')
    (le : RingHom.ker z' ≤ RingHom.ker z) : Versal z' der B B' := by
  obtain ⟨s, hs, H⟩ := versal_uniform h
  have hs' : z' s ≠ 0 := fun e => hs (le e)
  intro C C' a b c d e
  simpa [← Matrix.ext_iff, hs', forall_and] using H K' z' C C' (tangent_le.2 ⟨a, b, c, d, e⟩)

variable [pr : 𝔶.IsPrime]

theorem loc_pow (h : loc 𝔶 (J ⊔ I) = loc 𝔶 (J ⊔ N)) (j : ℕ) : loc 𝔶 (J ⊔ I ^ j) = loc 𝔶 (J ⊔ N ^ j) := by
  have e (I : Ideal Λ) : J ⊔ I ^ j = J ⊔ (J ⊔ I) ^ j := by
    rw [← Ideal.comap_map_quotientMk, ← Ideal.comap_map_quotientMk, Ideal.map_pow, Ideal.map_pow, Ideal.map_sup,
      Ideal.map_quotient_self, bot_sup_eq]
  rw [e I, e N]
  exact loc_sup (by rw [loc_eq_iff, Ideal.map_pow, Ideal.map_pow, loc_eq_iff.1 h]) _

section any
variable {B B' : Matrix n n Λ} (h : S.Presents 𝔶 B B')
include h

theorem det_mem : B.det ∈ loc 𝔶 (Ideal.span {S.L}) := loc_single h.det₂ ▸ le_loc (Ideal.mem_span_singleton_self _)

theorem adj_mem (i j) : B.adjugate i j ∈ loc 𝔶 S.sing := by
  have m : S.L ∈ S.sing := (J_le.1 le_sup_left).2.1
  exact loc_le_loc le_rfl (mem_loc.2 (versal_adjugate h.versal (loc_mono (by simpa) (det_mem h))
    (fun a => der_loc _ (det_mem h) m (Ideal.mem_sup_right (mem_ideal S.dL a))) i j))

theorem dL_mem_loc_of_det_adjugate_mem (h0 : B.det ∈ N) (m : ∀ i j, B.adjugate i j ∈ N) (a) : S.dL a ∈ loc 𝔶 N := by
  refine der_loc _ ((loc_single h.det₂).ge (le_loc (Ideal.mem_span_singleton_self _))) h0 ?_
  rw [der_det]
  exact N.sum_mem fun i _ => N.sum_mem fun j _ => N.mul_mem_right _ (m i j)

theorem loc_eis {G : Λ} (e : (B + S.q • B').det = B.det + S.q * G) (nd : B.det ∉ loc 𝔶 (Ideal.span {(S.p : Λ)})) :
    loc 𝔶 (Ideal.span {B.det, G}) = loc 𝔶 (Ideal.span {S.L, S.L'}) := by
  obtain ⟨k, hk⟩ := S.pow
  have := loc_single h.det₁
  rw [e, Eis.L₁, hk, Nat.cast_pow] at this
  exact loc_pair h.smooth (loc_single h.det₂) this nd

end any

theorem one_good {C C' : Matrix (Fin 1) (Fin 1) Λ} (h : S.Presents 𝔶 C C') (mem : ∀ i j, C i j ∈ 𝔶) : S.Good 𝔶 := by
  obtain ⟨hp, hL, hL'⟩ := J_le.1 h.le
  have z {x} := (Ideal.Quotient.eq_zero_iff_mem (I := 𝔶) (a := x)).2
  have E := loc_eis h (G := C' 0 0) (by simp only [det_fin_one, Matrix.add_apply, Matrix.smul_apply]; ring) fun m => by
    simpa using versal_min h.versal mem 1 0 (by simp)
      (fun a => by simpa using z (loc_self.le (der_loc (S.der a) m hp (by simp)))) 0 0
  have m1 : C 0 0 ∈ _ := E.le (le_loc (Ideal.subset_span (by simp)))
  have m2 : C' 0 0 ∈ _ := E.le (le_loc (Ideal.subset_span (by simp)))
  have mem' : C' 0 0 ∈ 𝔶 := loc_le le_rfl (Ideal.span_le.2 (Set.pair_subset hL hL')) m2
  have z' : C'.map (Ideal.Quotient.mk 𝔶) = 0 := by simp [← Matrix.ext_iff, z mem']
  obtain ⟨a, b, ne⟩ := (ind_pair (der := S.der) (mem 0 0) mem').1 ⟨by simp [mem, mem'], fun c hc => by
    simpa using versal_min h.versal mem (of fun _ _ => c 0) (of fun _ _ => c 1) (by simp [z']) (by simpa using hc) 0 0⟩
  have lin {x} (m : x ∈ loc 𝔶 (Ideal.span {S.L, S.L'})) (hx : x ∈ 𝔶) : ∃ s u v, s ≠ 0 ∧ ∀ a,
      s * Ideal.Quotient.mk 𝔶 (S.der a x) = u * Ideal.Quotient.mk 𝔶 (S.dL a) + v * Ideal.Quotient.mk 𝔶 (S.der a S.L') := by
    obtain ⟨s, hs, e⟩ := mem_loc.1 m
    obtain ⟨u, v, e⟩ := Ideal.mem_span_pair.1 e
    exact ⟨s, u, v, mt Ideal.Quotient.eq_zero_iff_mem.1 hs, fun a => by
      simpa [z hx, z hL, z hL', Eis.dL] using congrArg (fun y => Ideal.Quotient.mk 𝔶 (S.der a y)) e.symm⟩
  obtain ⟨s, u, v, hs, e⟩ := lin m1 (mem 0 0)
  obtain ⟨s', u', v', hs', e'⟩ := lin m2 mem'
  refine ⟨pr, h.le, a, b, fun m => ne ?_⟩
  simp only [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul] at m ⊢
  refine mul_left_cancel₀ (mul_ne_zero hs hs') ?_
  linear_combination congr($(e a) * $(e' b)) - congr($(e b) * $(e' a)) + (u * v' - v * u') * m

variable {C C' : Matrix (Fin 2) (Fin 2) Λ}

omit pr in
theorem ind_eight (h : Versal (Ideal.Quotient.mk 𝔶) S.der C C') (mem : ∀ i j, C i j ∈ 𝔶) (mem' : ∀ i j, C' i j ∈ 𝔶) :
    Ind S.der 𝔶 ![C 0 0, C 0 1, C 1 0, C 1 1, C' 0 0, C' 0 1, C' 1 0, C' 1 1] := by
  have z : C'.map (Ideal.Quotient.mk 𝔶) = 0 := Matrix.ext fun i j => Ideal.Quotient.eq_zero_iff_mem.2 (mem' i j)
  refine ⟨by simp [Fin.forall_fin_succ, mem, mem'], fun c hc i => ?_⟩
  simp only [Fin.sum_univ_eight, cons_val] at hc
  have H := versal_min h mem !![c 0, c 2; c 1, c 3] !![c 4, c 6; c 5, c 7] (by rw [z]; exact ⟨mul_zero _, zero_mul _⟩)
    fun a => by simp; linear_combination hc a
  fin_cases i
  exacts [(H 0 0).1, (H 1 0).1, (H 0 1).1, (H 1 1).1, (H 0 0).2, (H 1 0).2, (H 0 1).2, (H 1 1).2]

theorem six_le_height (h : Versal (Ideal.Quotient.mk 𝔶) S.der C C') (sm : CoordAt 𝔶 ![(S.p : Λ)])
    (mem : ∀ i j, C i j ∈ 𝔶) (d : C'.det ∈ 𝔶) : 6 ≤ 𝔶.height := by
  by_cases mem' : ∀ i j, C' i j ∈ 𝔶
  · exact le_trans (by norm_num) (coordAt_card ((ind_eight h mem mem').coordAt sm))
  suffices Ind S.der 𝔶 ![C 0 0, C 0 1, C 1 0, C 1 1, C'.det] from le_trans (by norm_num) (coordAt_card (this.coordAt sm))
  refine ⟨by simp [Fin.forall_fin_succ, mem, d], fun c hc i => ?_⟩
  rw [← Ideal.Quotient.eq_zero_iff_mem, RingHom.map_det, RingHom.mapMatrix_apply] at d
  simp [Fin.sum_univ_five, det_fin_two] at hc
  have H := versal_min h mem !![c 0, c 2; c 1, c 3] (c 4 • (C'.map (Ideal.Quotient.mk 𝔶)).adjugate)
    (by simp [adjugate_mul, mul_adjugate, d]) fun a => by simp [adjugate_fin_two]; linear_combination hc a
  have : c 4 = 0 := by_contra fun ne => mem' (by
    simp [adjugate_fin_two, ne, Ideal.Quotient.eq_zero_iff_mem] at H; simp [H])
  fin_cases i
  exacts [(H 0 0).1, (H 1 0).1, (H 0 1).1, (H 1 1).1, this]

variable (h : S.Presents 𝔶 C C') (mem : ∀ i j, C i j ∈ 𝔶)
include h mem

omit pr in
theorem ind_four : Ind S.der 𝔶 ![C 0 0, C 0 1, C 1 0, C 1 1] := by
  refine ⟨by simp [Fin.forall_fin_succ, mem], fun c hc i => ?_⟩
  simp only [Fin.sum_univ_four, cons_val] at hc
  have H := versal_min h.versal mem !![c 0, c 2; c 1, c 3] 0 (by simp) fun a => by simp; linear_combination hc a
  fin_cases i
  exacts [(H 0 0).1, (H 1 0).1, (H 0 1).1, (H 1 1).1]

theorem two_node : C'.det ∉ loc 𝔶 (ideal ![(S.p : Λ), C 0 0, C 0 1, C 1 0, C 1 1]) := fun d => by
  have c := (ind_four h mem).coordAt h.smooth
  have p := coordAt_prime c
  obtain ⟨a, b⟩ := sup_le_iff.1 ((ideal_five (S.p : Λ) C).ge.trans (le_loc (𝔶 := 𝔶)))
  have := six_le_height (versal_of_ker_le h.versal _ (by simpa only [Ideal.mk_ker] using loc_le_self p))
    (smooth_mono h.smooth (loc_le_self p) (a (Ideal.mem_span_singleton_self _))) (fun i j => ideal_le.1 b (i, j)) d
  rw [coordAt_height c] at this
  norm_num at this

theorem two_facts (hN : N = ideal fun i : Fin 2 × Fin 2 => C i.1 i.2) :
    loc 𝔶 (Ideal.span {C.det, trace (C.adjugate * C') + S.q * C'.det}) = loc 𝔶 (Ideal.span {S.L, S.L'}) ∧
    (loc 𝔶 (Ideal.span {(S.p : Λ), S.L})).IsPrime ∧ (loc 𝔶 S.J).IsPrime ∧
    ∀ (j : ℕ) s x, s ∉ loc 𝔶 (Ideal.span {(S.p : Λ)} ⊔ N) → s * x ∈ loc 𝔶 (S.J ⊔ N ^ j) → x ∈ loc 𝔶 (S.J ⊔ N ^ j) := by
  obtain ⟨R, _, π, unit, cm, co⟩ := exists_fibre h.smooth
  have ker {x} (hx : x ∈ loc 𝔶 (Ideal.span {(S.p : Λ)})) : π x = 0 := by
    simpa using (cm ⊥).ge (loc_mono le_sup_left hx)
  have q0 := ker (le_loc (q_mem (Ideal.mem_span_singleton_self _)))
  obtain ⟨a, b, c⟩ := cone' (π.mapMatrix C) (π.mapMatrix C') (by
      convert (co _ _ ((ind_four h mem).coordAt h.smooth)).comp (finProdFinEquiv (m := 2) (n := 2)).injective using 1
      ext ⟨i, j⟩; fin_cases i <;> fin_cases j <;> rfl)
    (N.map π) ((Ideal.span {C.det, trace (C.adjugate * C') + S.q * C'.det}).map π) (hN ▸ map_ideal _ _)
    (by rw [Ideal.map_span, Set.image_pair, map_add, map_mul, q0]; simp [trace_adj, det_fin_two])
    (by rw [← RingHom.map_det, ← Ideal.mem_comap, cm, hN, ← ideal_five]; exact two_node h mem) (by
      set I := N.map π ⊔ ideal fun i : Fin 2 × Fin 2 => π.mapMatrix C' i.1 i.2
      have m1 (i j) : π (C i j) ∈ I := Ideal.mem_sup_left (Ideal.mem_map_of_mem _ (ideal_le.1 hN.ge (i, j)))
      have m2 (i j) : π (C' i j) ∈ I := Ideal.mem_sup_right (Ideal.subset_span ⟨(i, j), rfl⟩)
      by_cases! mem' : ∀ i j, C' i j ∈ 𝔶
      · refine le_trans (by norm_num) ((coord_height (co _ _ ((ind_eight h.versal mem mem').coordAt h.smooth))).ge.trans
          (Ideal.height_mono (ideal_le.2 ?_)))
        simp [Fin.forall_fin_succ, m1, m2]
      · obtain ⟨i, j, u⟩ := mem'
        simp [I.eq_top_of_isUnit_mem (m2 i j) (unit _ u)])
  rw [← RingHom.map_det] at a
  have E := loc_eis h (G := trace (C.adjugate * C') + S.q * C'.det)
    (by simp only [det_fin_two, trace_adj, Matrix.add_apply, Matrix.smul_apply]; ring) fun m => a.ne_zero (ker m)
  have EJ : loc 𝔶 S.J = _ := (congrArg (loc 𝔶 ·) (Ideal.span_insert _ _)).trans (loc_sup E.symm _)
  refine ⟨E, ?_, by rw [EJ, ← cm]; exact b.comap _, fun j s x => ?_⟩
  · rw [Ideal.span_insert, ← loc_sup (loc_single h.det₂), ← cm, Ideal.map_span, Set.image_singleton]
    exact ((Ideal.span_singleton_prime a.ne_zero).2 a).comap _
  · rw [sup_comm S.J, loc_sup EJ, sup_comm (N ^ j), sup_assoc, ← cm, ← cm, Ideal.map_sup, Ideal.map_pow]
    simp only [Ideal.mem_comap, map_mul]
    exact c j _ _

theorem two_sing : loc 𝔶 S.sing = loc 𝔶 (ideal ![(S.p : Λ), C 0 0, C 0 1, C 1 0, C 1 1]) := by
  apply le_antisymm <;> apply loc_le_loc
  · obtain ⟨a, b⟩ := sup_le_iff.1 (ideal_five (S.p : Λ) C).ge
    generalize ideal ![(S.p : Λ), C 0 0, C 0 1, C 1 0, C 1 1] = I at a b
    have z (i j) : Ideal.Quotient.mk I (C i j) = 0 := Ideal.Quotient.eq_zero_iff_mem.2 (ideal_le.1 b (i, j))
    have d : C.det ∈ I := by simp [← Ideal.Quotient.eq_zero_iff_mem, det_fin_two, z]
    refine sup_le ?_ (ideal_le.2 (dL_mem_loc_of_det_adjugate_mem h d (by simp [← Ideal.Quotient.eq_zero_iff_mem, adjugate_fin_two, z])))
    rw [Eis.J, Ideal.span_insert]
    exact sup_le (a.trans le_loc) (le_loc.trans ((two_facts h mem rfl).1.ge.trans (loc_mono (Ideal.span_le.2 (Set.pair_subset d
      (I.add_mem (by simp [← Ideal.Quotient.eq_zero_iff_mem, trace_adj, z]) (I.mul_mem_right _ (q_mem (by simpa using a)))))))))
  · have := adj_mem h
    have hp : (S.p : Λ) ∈ loc 𝔶 S.sing := le_loc (J_le.1 le_sup_left).1
    simp [adjugate_fin_two] at this
    simp [ideal_le, Fin.forall_fin_succ, this, hp]

end ArtinAllFields.EisensteinContinuation₃.ConeAux
