import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Cone.MinimalPresentations
import Gln.ArtinConjecture.AllFields.RigidSpaces.RegularLocalRings
import Gln.ArtinConjecture.AllFields.RigidSpaces.CohenMacaulay
namespace ArtinAllFields.EisensteinContinuation₃
open Matrix IsLocalRing ConeAux
variable {Λ D R U n : Type} [CommRing Λ] [CommRing D] [CommRing R] [Fintype n] [DecidableEq n]

theorem cone (B B' : Matrix (Fin 2) (Fin 2) R) (coord : IsCoord fun i : Fin 2 × Fin 2 => B i.1 i.2)
    (𝔫 J : Ideal R) (h𝔫 : 𝔫 = ideal fun i : Fin 2 × Fin 2 => B i.1 i.2)
    (hJ : J = Ideal.span {B.det, trace (B.adjugate * B')}) (two : IsUnit (2 : R)) (node : B'.det ∉ 𝔫)
    (far : 6 ≤ (𝔫 ⊔ ideal fun i : Fin 2 × Fin 2 => B' i.1 i.2).height) :
    Prime B.det ∧ J.IsPrime ∧ ∀ (j : ℕ) (s x : R), s ∉ 𝔫 → s * x ∈ J ⊔ 𝔫 ^ j → x ∈ J ⊔ 𝔫 ^ j := by
  exact cone' B B' coord 𝔫 J h𝔫 hJ node far

variable {der : U → Derivation ℤ Λ Λ} {B B' : Matrix n n Λ}

theorem Versal.of_ker_le {K K' : Type} [CommRing K] [IsDomain K] [CommRing K'] [IsDomain K']
    {z : Λ →+* K} (h : Versal z der B B') (z' : Λ →+* K') (le : RingHom.ker z' ≤ RingHom.ker z) :
    Versal z' der B B' := by
  exact versal_of_ker_le h z' le

namespace Eis
variable {S : Eis Λ U} {𝔶 𝔤 : Ideal Λ}

theorem Presents.nodal (h : S.Presents 𝔶 B B') : S.Nodal 𝔶 := by
  exact ⟨_, _, _, presents_equiv h (Fintype.equivFin n).symm⟩

theorem Presents.mono (h : S.Presents 𝔶 B B') [𝔤.IsPrime] (le : 𝔤 ≤ 𝔶) (hJ : S.J ≤ 𝔤) :
    S.Presents 𝔤 B B' := by
  have := h.smooth.1
  have det {x y : Λ} : (∃ s ∉ 𝔶, ∃ s' ∉ 𝔶, s * x = s' * y) → ∃ s ∉ 𝔤, ∃ s' ∉ 𝔤, s * x = s' * y :=
    fun ⟨s, a, s', b, e⟩ => ⟨s, fun m => a (le m), s', fun m => b (le m), e⟩
  refine ⟨h.noeth, smooth_mono h.smooth le (J_le.1 hJ).1, hJ, det h.det₂, det h.det₁,
    h.versal.of_ker_le _ (by simpa only [Ideal.mk_ker]), fun v hv li => ?_⟩
  obtain ⟨m, C, C', hm, -, -, E, F, s, hs, H⟩ := presents_min h
  choose w _ hw using fun i => (H _ _).1 _ (hv i)
  have s0 : Ideal.Quotient.mk 𝔤 s ≠ 0 := fun e => hs (le (Ideal.Quotient.eq_zero_iff_mem.1 e))
  have : LinearIndependent (Λ ⧸ 𝔤) w := .of_comp (E.map (Ideal.Quotient.mk 𝔤)).mulVecLin (by
    rw [show (E.map (Ideal.Quotient.mk 𝔤)).mulVecLin ∘ w = _ from funext hw]
    rw [Fintype.linearIndependent_iff] at li ⊢
    simpa only [smul_comm _ (Ideal.Quotient.mk 𝔤 s), ← Finset.smul_sum, smul_eq_zero_iff_right s0] using li)
  have : 3 ≤ m := by simpa using this.fintype_card_le_finrank
  omega

theorem Presents.sing_le (h : S.Presents 𝔶 B B') (bad : ¬ S.Good 𝔶) : S.sing ≤ 𝔶 := by
  have := h.smooth.1
  obtain ⟨m, C, C', rfl | rfl, h, mem, -⟩ := presents_min h
  · exact (bad (one_good h mem)).elim
  · exact le_loc.trans ((two_sing h mem).trans_le (loc_le le_rfl (coordAt_le ((ind_four h mem).coordAt h.smooth))))

theorem Presents.good_iff (h : S.Presents 𝔶 B B') : S.Good 𝔶 ↔ ∃ i j, B.adjugate i j ∉ 𝔶 := by
  have := h.smooth.1
  refine ⟨fun g => ?_, fun ⟨i, j, u⟩ => by_contra fun bad => u (loc_le le_rfl (h.sing_le bad) (adj_mem h i j))⟩
  by_contra! m
  obtain ⟨a, ha⟩ := exists_dL_notMem_of_good g
  exact ha (loc_self.le (dL_mem_loc_of_det_adjugate_mem h (loc_le le_rfl (by simpa using (J_le.1 h.le).2.1) (det_mem h)) m a))

theorem Nodal.good_iff (h : S.Nodal 𝔶) : S.Good 𝔶 ↔ ∃ a, S.dL a ∉ 𝔶 := by
  obtain ⟨_, _, _, h⟩ := h
  exact ⟨exists_dL_notMem_of_good, fun ⟨a, u⟩ => by_contra fun bad => u (h.sing_le bad (Ideal.mem_sup_right (mem_ideal _ a)))⟩

theorem Presents.two (h : S.Presents 𝔶 B B') (bad : ¬ S.Good 𝔶) :
    ∃ (C C' : Matrix (Fin 2) (Fin 2) Λ) (E : Matrix n (Fin 2) Λ) (F : Matrix (Fin 2) n Λ) (s : Λ),
      S.Presents 𝔶 C C' ∧ (∀ i j, C i j ∈ 𝔶) ∧ s ∉ 𝔶 ∧ ∀ (D : Type) [CommRing D] (ψ : Λ →+* D),
      (∀ b, B.map ψ *ᵥ b = 0 → ∃ b', C.map ψ *ᵥ b' = 0 ∧ E.map ψ *ᵥ b' = ψ s • b) ∧
      ∀ c, c ᵥ* (B + S.q • B').map ψ = 0 →
        ∃ c', c' ᵥ* (C + S.q • C').map ψ = 0 ∧ c' ᵥ* F.map ψ = ψ s • c := by
  have := h.smooth.1
  obtain ⟨m, C, C', rfl | rfl, h, mem, E, F, s, H⟩ := presents_min h
  exacts [(bad (one_good h mem)).elim, ⟨C, C', E, F, s, h, mem, H⟩]

section two
variable {C C' : Matrix (Fin 2) (Fin 2) Λ} (h : S.Presents 𝔶 C C') (mem : ∀ i j, C i j ∈ 𝔶)
include h mem

theorem Presents.coord : CoordAt 𝔶 ![(S.p : Λ), C 0 0, C 0 1, C 1 0, C 1 1] := by
  have := h.smooth.1
  exact (ind_four h mem).coordAt h.smooth

theorem Presents.memAt_eis (x : Λ) : MemAt 𝔶 (Ideal.span {S.L, S.L'}) x ↔
    MemAt 𝔶 (Ideal.span {C.det, trace (C.adjugate * C') + S.q * C'.det}) x := by
  have := h.smooth.1
  rw [← mem_loc, ← mem_loc, (two_facts h mem rfl).1]

theorem Presents.memAt_sing (x : Λ) :
    MemAt 𝔶 S.sing x ↔ MemAt 𝔶 (ideal ![(S.p : Λ), C 0 0, C 0 1, C 1 0, C 1 1]) x := by
  have := h.smooth.1
  rw [← mem_loc, ← mem_loc, two_sing h mem]

theorem Presents.node : ¬ MemAt 𝔶 S.sing C'.det := by
  have := h.smooth.1
  rw [← mem_loc, two_sing h mem]
  exact two_node h mem

end two

theorem Nodal.isPrime (h : S.Nodal 𝔶) : 𝔶.IsPrime := let ⟨_, _, _, h⟩ := h; h.smooth.1

theorem Nodal.mono (h : S.Nodal 𝔶) [𝔤.IsPrime] (le : 𝔤 ≤ 𝔶) (hJ : S.J ≤ 𝔤) : S.Nodal 𝔤 :=
  let ⟨_, _, _, h⟩ := h; (h.mono le hJ).nodal

theorem Nodal.loc_isPrime [𝔶.IsPrime] (h : S.Nodal 𝔶) :
    (loc 𝔶 (Ideal.span {(S.p : Λ), S.L})).IsPrime ∧ (loc 𝔶 S.J).IsPrime := by
  obtain ⟨_, _, _, h⟩ := h
  obtain ⟨m, C, C', rfl | rfl, h, mem, -⟩ := presents_min h
  · have c := good_coordAt (one_good h mem) h.smooth
    rw [J_eq, ← range_cons_cons_empty _ _ ![]]
    refine ⟨coordAt_prime ⟨c.1, ?_⟩, coordAt_prime c⟩
    convert c.2.comp (Fin.castSucc_injective 2) using 1
    ext i; fin_cases i <;> rfl
  · exact (two_facts h mem rfl).2.imp_right And.left

theorem Nodal.good_of_height_le (h : S.Nodal 𝔶) (le : 𝔶.height ≤ 4) : S.Good 𝔶 := by
  have := h.isPrime
  obtain ⟨_, _, _, h⟩ := h
  obtain ⟨m, C, C', rfl | rfl, h, mem, -⟩ := presents_min h
  exacts [one_good h mem, absurd ((coordAt_card (h.coord mem)).trans le) (by norm_num)]

theorem Nodal.good_loc [𝔶.IsPrime] (h : S.Nodal 𝔶) : S.Good (loc 𝔶 S.J) := by
  have p := h.loc_isPrime.2
  have ⟨_, _, _, P⟩ := h
  have := P.noeth
  refine (h.mono (loc_le_self p) le_loc).good_of_height_le ?_
  rw [J_eq] at p ⊢
  exact (height_le (loc_minimal p)).trans (by norm_num)

theorem Nodal.primeAt_L (h : S.Nodal 𝔶) : PrimeAt 𝔶 (Ideal.span {(S.p : Λ), S.L}) := by
  have := h.isPrime
  exact primeAt_of_loc h.loc_isPrime.1

theorem Nodal.primeAt (h : S.Nodal 𝔶) : PrimeAt 𝔶 S.J := by
  have := h.isPrime
  exact primeAt_of_loc h.loc_isPrime.2

theorem Nodal.exists_good (h : S.Nodal 𝔶) : ∃ 𝔢 ≤ 𝔶, S.Good 𝔢 ∧ ∀ x ∈ 𝔢, MemAt 𝔶 S.J x := by
  have := h.isPrime
  exact ⟨_, loc_le_self h.loc_isPrime.2, h.good_loc, fun _ => mem_loc.1⟩

theorem Nodal.isRegular [𝔶.IsPrime] (h : S.Nodal 𝔶) :
    RingTheory.Sequence.IsRegular (Localization.AtPrime 𝔶)
      ([(S.p : Λ), S.L, S.L'].map (algebraMap Λ (Localization.AtPrime 𝔶))) := by
  obtain ⟨p2, p3⟩ := h.loc_isPrime
  have ⟨_, _, _, P⟩ := h
  have := P.noeth
  have p1 : (loc 𝔶 (Ideal.span {(S.p : Λ)})).IsPrime := by simpa [ideal] using coordAt_prime P.smooth
  have few {x} (hx : x ∈ S.J) (a : S.L ∈ loc 𝔶 (Ideal.span {(S.p : Λ), x})) : S.L' ∉ loc 𝔶 (Ideal.span {(S.p : Λ), x}) := fun b => by
    have e : loc 𝔶 S.J = loc 𝔶 (ideal ![(S.p : Λ), x]) := by
      rw [ideal, range_cons_cons_empty]
      exact le_antisymm (loc_le_loc (J_le.2 ⟨le_loc (Ideal.subset_span (by simp)), a, b⟩))
        (loc_mono (Ideal.span_le.2 (Set.pair_subset (J_le.1 le_rfl).1 hx)))
    have c := coordAt_card (good_coordAt h.good_loc (smooth_mono P.smooth (loc_le_self p3) (J_le.1 le_loc).1))
    rw [e] at c
    exact absurd (c.trans (height_le (loc_minimal (e ▸ p3)))) (by norm_num)
  have r1 : RingTheory.Sequence.IsWeaklyRegular (Localization.AtPrime 𝔶) ([(S.p : Λ)].map (algebraMap Λ (Localization.AtPrime 𝔶))) :=
    have := P.smooth.2.1
    have := RegularLocalRings.isDomain (Localization.AtPrime 𝔶)
    (RingTheory.Sequence.isWeaklyRegular_singleton_iff _ _).2 (mul_right_injective₀ (smooth_prime P.smooth).ne_zero)
  have r2 := regular_snoc (x := S.L) r1 (by simp) p1 fun m =>
    few (J_le.1 le_rfl).2.2 (loc_mono (Ideal.span_mono (by simp)) m) (le_loc (Ideal.subset_span (by simp)))
  refine ⟨regular_snoc r2 (by simp [Ideal.span_insert]) p2 (few (J_le.1 le_rfl).2.1 (le_loc (Ideal.subset_span (by simp)))), ?_⟩
  rw [← Ideal.map_ofList, smul_eq_mul, Ideal.mul_top, show Ideal.ofList _ = S.J by simp [J, Ideal.span_insert]]
  exact (map_prime p3).ne_top.symm

theorem Nodal.exists_node (h : S.Nodal 𝔶) (bad : ¬ S.Good 𝔶) :
    ∃ 𝔫 ≤ 𝔶, 𝔫 ∈ S.sing.minimalPrimes ∧ 𝔫.height = 5 ∧ (∀ x ∈ 𝔫, MemAt 𝔶 S.sing x) ∧
      (∀ (j : ℕ) x, MemAt 𝔫 (S.J ⊔ ideal S.dL ^ j) x → MemAt 𝔶 (S.J ⊔ ideal S.dL ^ j) x) ∧
      ∀ x ∈ 𝔫, (∀ a, S.der a x ∈ 𝔶) → MemAt 𝔶 (Ideal.span {(S.p : Λ)} ⊔ 𝔶 ^ 2) x := by
  have := h.isPrime
  obtain ⟨_, _, _, h⟩ := h
  obtain ⟨C, C', -, -, -, h, mem, -⟩ := h.two bad
  have E := two_sing h mem
  have p : (loc 𝔶 S.sing).IsPrime := E ▸ coordAt_prime (h.coord mem)
  refine ⟨_, loc_le_self p, loc_minimal p, by rw [E, coordAt_height (h.coord mem)]; rfl, fun _ => mem_loc.1, ?_, fun x hx d => ?_⟩
  · rintro j x ⟨s, hs, m⟩
    rw [ideal_five] at E
    have e : loc 𝔶 (S.J ⊔ ideal S.dL) = loc 𝔶 (S.J ⊔ ideal fun i : Fin 2 × Fin 2 => C i.1 i.2) :=
      le_antisymm (E.trans_le (loc_mono (sup_le_sup_right (Ideal.span_mono (by simp)) _)))
        (loc_le_loc (sup_le (le_sup_left.trans le_loc) (le_sup_right.trans (le_loc.trans E.ge))))
    exact mem_loc.1 ((loc_pow e j).ge ((two_facts h mem rfl).2.2.2 j s x (E ▸ hs) ((loc_pow e j).le (le_loc m))))
  · obtain ⟨s, hs, m⟩ := mem_loc.1 (E.le hx)
    rw [ideal_cons, Ideal.mem_span_singleton_sup] at m
    obtain ⟨u, v, hv, e⟩ := m
    obtain ⟨c, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.1 hv
    refine ⟨s, hs, Ideal.mem_span_singleton_sup.2 ⟨_, _, Ideal.sum_mem _ fun i _ => ?_, e⟩⟩
    rw [sq]
    refine Ideal.mul_mem_mul ((ind_four h mem).coeff (x := u) (J_le.1 h.le).1 (fun a => ?_) i) ((ind_four h mem).1 i)
    rw [e, Derivation.leibniz]
    exact add_mem (𝔶.mul_mem_left _ (d a)) (𝔶.mul_mem_right _ (loc_le_self p hx))

theorem Nodal.site (h : S.Nodal 𝔶) [IsDomain D] (ψ : Λ →+* D) (prime : Prime (S.p : D))
    (hL : ψ S.L = 0) (hL' : ψ S.L' = 0)
    (min : (Ideal.span {(S.p : D)}).comap ψ ∈ S.J.minimalPrimes)
    (le : (Ideal.span {(S.p : D)}).comap ψ ≤ 𝔶) : S.Site 𝔶 ψ := by
  have := h.isPrime
  have := min.1.1
  exact ⟨h.isPrime, inferInstance, prime, hL, hL', h.primeAt.1, fun x d =>
    mem_loc.1 (min.2 ⟨h.loc_isPrime.2, le_loc⟩ (loc_le le min.1.2) (Ideal.mem_span_singleton.2 d))⟩

theorem Nodal.memAt_of_forall_good (h : S.Nodal 𝔶) {s r : Λ} (hs : ¬ MemAt 𝔶 S.J s)
    (H : ∀ 𝔤 ≤ 𝔶, S.Good 𝔤 → MemAt 𝔤 (Ideal.span {s} ⊔ S.J) r) : MemAt 𝔶 (Ideal.span {s} ⊔ S.J) r := by
  have := h.isPrime
  have ⟨_, _, _, P⟩ := h
  have := P.smooth.2.1
  have := RegularLocalRings.isCohenMacaulay_of_isRegularLocalRing₂ (Localization.AtPrime 𝔶)
  have e : Ideal.ofList [(S.p : Λ), S.L, S.L'] = S.J := by simp [J, Ideal.span_insert]
  have cm := IsCM.quotient_regular (regular_snoc h.isRegular.1 e h.loc_isPrime.2 (mt mem_loc.1 hs))
  rw [← Ideal.map_ofList, Ideal.ofList_append, e, Ideal.ofList_singleton, sup_comm] at cm
  refine mem_loc.1 (Ideal.mem_comap.2 (IsCM.mem_of_minimalPrimes _ fun Q hQ => ?_))
  have q := hQ.1.1
  have le : Q.under Λ ≤ 𝔶 := fun x hx => (IsLocalization.AtPrime.to_map_mem_maximal_iff _ 𝔶 x).1 (le_maximalIdeal q.ne_top hx)
  obtain ⟨t, ht, m⟩ := H _ le ((h.mono le (le_sup_right.trans (Ideal.le_comap_of_map_le hQ.1.2))).good_of_height_le (by
    rw [J_eq, ← ideal_cons, map_ideal] at hQ
    exact (IsLocalization.height_under 𝔶.primeCompl Q).trans_le (height_le hQ)))
  exact ⟨algebraMap Λ _ t, ht, by rw [← map_mul]; exact Ideal.mem_map_of_mem _ m⟩

theorem Nodal.hartogs (h : S.Nodal 𝔶) {ψ : Λ →+* D} (site : S.Site 𝔶 ψ) {k : ℕ} {d f : D}
    (hd : ¬ (S.p : D) ∣ d) (sec : S.Sec 𝔶 ψ k (fun _ => d) f) :
    ∃ s ∉ 𝔶, ∃ r, (S.p : D) ^ k ∣ ψ s * f - ψ r * d := by
  have pr := h.isPrime
  have := site.dom
  have hJ {x} (m : x ∈ S.J) : ∃ a, ψ x = S.p * ψ a := by
    obtain ⟨a, b, c, rfl⟩ := Submodule.mem_span_triple.1 m
    exact ⟨a, by simp [site.mapL, site.mapL', mul_comm]⟩
  have cross {s r s' r' f} (a : (S.p : D) ∣ ψ s * f - ψ r * d) (b : (S.p : D) ∣ ψ s' * f - ψ r' * d) :
      MemAt 𝔶 S.J (s * r' - s' * r) := by
    refine site.generic _ ((site.prime.dvd_or_dvd ?_).resolve_right hd)
    exact (dvd_sub (a.mul_left (ψ s')) (b.mul_left (ψ s))).trans (dvd_of_eq (by simp only [map_sub, map_mul]; ring))
  induction k generalizing f with
  | zero => exact ⟨1, pr.one_notMem, 0, by simp⟩
  | succ k ih =>
    have low : (S.p : D) ∣ (S.p : D) ^ (k + 1) := dvd_pow_self _ k.succ_ne_zero
    obtain ⟨t, ht, r, f₁, e⟩ : ∃ t ∉ 𝔶, ∃ r, (S.p : D) ∣ ψ t * f - ψ r * d := by
      obtain ⟨a, ha⟩ := exists_dL_notMem_of_good h.good_loc
      obtain ⟨s₀, hs₀, r₀, e₀⟩ := sec _ (loc_le_self h.loc_isPrime.2) h.good_loc a ha
      rw [mem_loc] at hs₀
      obtain ⟨t, ht, m⟩ := h.memAt_of_forall_good (r := r₀) hs₀ fun 𝔤 le g => by
        obtain ⟨a, ha⟩ := exists_dL_notMem_of_good g
        obtain ⟨s, hs, r, e⟩ := sec _ le g a ha
        obtain ⟨u, hu, m⟩ := cross (low.trans e) (low.trans e₀)
        exact ⟨u * s, g.prime.mul_notMem (fun m => hu (le m)) hs, Ideal.mem_span_singleton_sup.2 ⟨u * r, _, m, by ring⟩⟩
      obtain ⟨r, b, hb, e⟩ := Ideal.mem_span_singleton_sup.1 m
      obtain ⟨c, hc⟩ := hJ hb
      obtain ⟨w, hw⟩ := low.trans e₀
      have e := congrArg ψ e
      simp only [map_add, map_mul, hc] at e
      exact ⟨t, ht, r, (site.prime.dvd_or_dvd ⟨ψ t * w + ψ c * d, by linear_combination ψ t * hw - d * e⟩).resolve_left
        (mt (site.generic _) hs₀)⟩
    obtain ⟨s, hs, r₁, w, hw⟩ := @ih f₁ fun 𝔤 le g a ha => by
      obtain ⟨s, hs, r', e'⟩ := sec _ le g a ha
      obtain ⟨u, hu, m⟩ := cross ⟨_, e⟩ (low.trans e')
      obtain ⟨c, hc⟩ := hJ m
      obtain ⟨w, hw⟩ := e'
      refine ⟨u * s, g.prime.mul_notMem (fun m => hu (le m)) hs, c, ψ u * ψ t * w, mul_left_cancel₀ site.prime.ne_zero ?_⟩
      simp only [map_sub, map_mul] at hc hw ⊢
      linear_combination ψ u * ψ t * hw - ψ u * ψ s * e + d * hc
    refine ⟨s * t, pr.mul_notMem hs ht, s * r + S.p * r₁, w, ?_⟩
    simp only [map_add, map_mul, map_natCast]
    linear_combination ψ s * e + S.p * hw

end Eis
end ArtinAllFields.EisensteinContinuation₃
