import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Law.Main
namespace ArtinAllFields.EisensteinContinuation₃.NodeAlgebra
open Matrix IsLocalRing ConeAux
open scoped ContinuationLaws
variable {Λ Λ' D D' U U' : Type} [CommRing Λ] [CommRing Λ'] [CommRing D] [CommRing D'] {S : Eis Λ U} {𝔶 : Ideal Λ}

theorem not_memAt_sq [pr : 𝔶.IsPrime] {x : Λ} (h : IsCoord ![x]) (hx : x ∈ 𝔶) : ¬ MemAt 𝔶 (𝔶 ^ 2) x := by
  obtain ⟨_, mem, ind⟩ := h
  let e := IsLocalization.atUnits Λ (maximalIdeal Λ).primeCompl (S := Localization.AtPrime (maximalIdeal Λ))
    fun _ h => notMem_maximalIdeal.1 h
  have he := map_maximalIdeal_of_surjective (algebraMap Λ (Localization.AtPrime (maximalIdeal Λ))) e.surjective
  have : CoordAt (maximalIdeal Λ) ![x] := by
    refine ⟨inferInstance, .of_ringEquiv e.toRingEquiv, fun i => he ▸ Ideal.mem_map_of_mem _ (mem i), fun c hc i => ?_⟩
    have bij : Function.Bijective (algebraMap Λ (Localization.AtPrime (maximalIdeal Λ))) := e.bijective
    obtain ⟨c, rfl⟩ := bij.2.comp_left c
    simp only [Function.comp_apply, ← map_mul, ← map_sum, ← he, ← Ideal.map_pow] at hc ⊢
    exact Ideal.mem_map_of_mem _ (ind c ((Ideal.comap_map_of_bijective _ bij).le hc) i)
  obtain ⟨_, _, -, H⟩ := smooth_mono this (le_maximalIdeal pr.ne_top) hx
  intro m
  have := Ideal.mem_comap.1 (mem_loc.2 m)
  rw [Ideal.map_pow, Localization.AtPrime.map_eq_maximalIdeal] at this
  exact H 1 (by simpa using this) 0 isUnit_one

theorem not_memAt [pr : 𝔶.IsPrime] {k : ℕ} {p : Λ} {t : Fin k → Λ} (h : IsCoord (vecCons p t)) (hp : p ∈ 𝔶) {i} (hx : t i ∈ 𝔶) :
    ¬ MemAt 𝔶 (Ideal.span {p} ⊔ 𝔶 ^ 2) (t i) := by
  rintro ⟨s, hs, m⟩
  have reg := coord_regular (h.comp (f := fun _ : Unit => 0) fun _ _ _ => rfl)
  rw [show ideal (vecCons p t ∘ fun _ : Unit => 0) = Ideal.span {p} from congrArg Ideal.span (Set.range_const (c := p))] at reg
  have le := (Ideal.span_singleton_le_iff_mem _).2 hp
  have := Ideal.isPrime_map_quotientMk_of_isPrime le
  refine not_memAt_sq ?_ (Ideal.mem_map_of_mem (Ideal.Quotient.mk (.span {p})) hx) ⟨_, mt (Ideal.mem_quotient_iff_mem le).1 hs, ?_⟩
  · convert (coord_quot h (Ideal.Quotient.mk (.span {p})) Ideal.Quotient.mk_surjective Ideal.mk_ker).comp (f := fun _ : Fin 1 => i)
      (Function.injective_of_subsingleton _) using 1
    ext; simp
  · simpa only [Ideal.map_sup, Ideal.map_quotient_self, bot_sup_eq, Ideal.map_pow, map_mul] using
      Ideal.mem_map_of_mem (Ideal.Quotient.mk (.span {p})) m

theorem not_good (le : S.sing ≤ 𝔶) : ¬ S.Good 𝔶 := fun g =>
  let ⟨a, ha⟩ := exists_dL_notMem_of_good g; ha (le (Ideal.mem_sup_right (mem_ideal _ a)))

theorem node_facts (h : S.Nodal 𝔶) (node : 𝔶 ∈ S.sing.minimalPrimes) : 𝔶.height = 5 ∧ (∀ x ∈ 𝔶, MemAt 𝔶 S.sing x) ∧
    ∀ x ∈ 𝔶, (∀ a, S.der a x ∈ 𝔶) → MemAt 𝔶 (Ideal.span {(S.p : Λ)} ⊔ 𝔶 ^ 2) x := by
  obtain ⟨𝔫, le, min, a, b, -, c⟩ := h.exists_node (not_good node.1.2)
  obtain rfl := le.antisymm (node.2 min.1 le)
  exact ⟨a, b, c⟩

theorem not_dvd_L (h : S.Nodal 𝔶) : ¬ (S.p : Λ) ∣ S.L := by
  rintro ⟨c, e⟩
  obtain ⟨𝔢, -, g, -⟩ := h.exists_good
  obtain ⟨a, ha⟩ := exists_dL_notMem_of_good g
  exact ha (by simpa [Eis.dL, e] using 𝔢.mul_mem_right (S.der a c) (ContinuationLaws.p_mem g.le))

theorem order_two (h : S.Nodal 𝔶) (node : 𝔶 ∈ S.sing.minimalPrimes) {a : U} {c : Λˣ}
    (e : S.dL a - c * S.L' ∈ Ideal.span {(S.p : Λ), S.L}) : S.der a (S.dL a) ∉ 𝔶 := by
  have pr := h.isPrime
  obtain ⟨-, sing, -⟩ := node_facts h node
  obtain ⟨_, _, _, h⟩ := h
  obtain ⟨C, C', _, _, _, h, mem, -⟩ := h.two (not_good node.1.2)
  have hδ : C'.det ∉ 𝔶 := fun e => h.node mem (sing _ e)
  obtain ⟨s, hs, s', hs', e₁⟩ := h.det₂
  obtain ⟨t, ht, e₂⟩ := (h.memAt_eis mem (trace (C.adjugate * C') + S.q * C'.det)).2 ⟨1, pr.one_notMem, Ideal.subset_span (by simp)⟩
  obtain ⟨u, l, e₂⟩ := Ideal.mem_span_pair.1 e₂
  obtain ⟨v, w, e₃⟩ := Ideal.mem_span_pair.1 e
  obtain ⟨hp, hL, hL'⟩ := J_le.1 h.le
  have hd b : S.der b S.L ∈ 𝔶 := node.1.2 (Ideal.mem_sup_right (mem_ideal S.dL b))
  have ind := (ind_four h mem).2
  simp only [← Ideal.Quotient.eq_zero_iff_mem] at mem hδ hs hs' ht hp hL hL' hd ⊢
  generalize Ideal.Quotient.mk 𝔶 = π at *
  rw [map_natCast] at hp
  have hq : (S.q : Λ ⧸ 𝔶) = 0 := by obtain ⟨k, hk⟩ := S.pow; simp [hk, hp]
  have two : (2 : Λ ⧸ 𝔶) ≠ 0 := Ring.two_ne_zero ((CharP.ringChar_of_prime_eq_zero S.prime hp).trans_ne S.odd)
  obtain ⟨d, hD⟩ : ∃ d : U → Fin 2 → Fin 2 → Λ ⧸ 𝔶, ∀ b i j, π (S.der b (C i j)) = d b i j := ⟨_, fun _ _ _ => rfl⟩
  have E₁ b : π s * (d a 1 1 * d b 0 0 + d a 0 0 * d b 1 1 - d a 1 0 * d b 0 1 - d a 0 1 * d b 1 0) = π s' * π (S.der b (S.dL a)) := by
    have := congrArg (fun x => π (S.der b (S.der a x))) e₁
    simp only [det_fin_two, Derivation.leibniz, map_add, map_sub, smul_eq_mul, map_mul, mem, hL, hd, hD] at this
    rw [Eis.dL]; linear_combination this
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = π t * π s' * π c := ⟨_, rfl⟩
  have H := ind ![κ * π (C' 1 1) - π l * π s * d a 1 1, π l * π s * d a 1 0 - κ * π (C' 1 0),
      π l * π s * d a 0 1 - κ * π (C' 0 1), κ * π (C' 0 0) - π l * π s * d a 0 0] fun b => by
    have E₂ := congrArg (fun x => π (S.der b x)) e₂
    have E₃ := congrArg (fun x => π (S.der b x)) e₃
    simp only [trace_adj, Derivation.leibniz, map_add, map_sub, smul_eq_mul, map_mul, mem, hL, hL', hd, hD, Derivation.map_natCast,
      map_natCast, map_zero, hp, hq] at E₂ E₃
    simp only [Fin.sum_univ_four, cons_val, hD, hκ]
    linear_combination -π l * E₁ b - π s' * π c * E₂ + π l * π s' * E₃
  have det : κ ^ 2 * π C'.det = (π l * π s) ^ 2 * (d a 0 0 * d a 1 1 - d a 0 1 * d a 1 0) := by
    have A := congrArg₂ (· * ·) (sub_eq_zero.1 (H 0)) (sub_eq_zero.1 (H 3))
    have B := congrArg₂ (· * ·) (sub_eq_zero.1 (H 1)) (sub_eq_zero.1 (H 2))
    simp only [det_fin_two, map_sub, map_mul]
    linear_combination A + B
  have ne := right_ne_zero_of_mul (det ▸ mul_ne_zero (pow_ne_zero 2 (hκ.trans_ne (mul_ne_zero (mul_ne_zero ht hs') (c.isUnit.map π).ne_zero))) hδ)
  exact fun z => mul_ne_zero (mul_ne_zero two hs) ne (by linear_combination E₁ a + π s' * z)

theorem iso_map {ψ : Λ →+* D} {γ γ' : U → D} {S' : Eis Λ' U'} {𝔶' 𝔢 : Ideal Λ'} {ψ' : Λ' →+* D'} (f : Λ →+* Λ') (g : D →+* D') (ι : U' → U)
    (site : S.Site 𝔶 ψ) (h : S.Iso (𝔶'.comap f) ψ γ γ') (hp : S'.p = S.p) (st : S'.Site 𝔢 ψ') (l₀ : 𝔢 ≤ 𝔶') (g₀ : S'.Good 𝔢)
    (comm : ∀ r, g (ψ r) = ψ' (f r)) {o : U'} (ho : S'.dL o ∉ 𝔢) (m : IsUnit (γ (ι o))) (m' : IsUnit (γ' (ι o)))
    (good : ∀ 𝔤, S'.Good 𝔤 → S.Good (𝔤.comap f) ∧ ∀ a, S'.dL a ∉ 𝔤 → f (S.dL (ι a)) ∉ 𝔤)
    {x x' : U' → D'} (u : D'ˣ) (hx : ∀ a, g (γ (ι a)) = x a) (hx' : ∀ a, g (γ' (ι a)) = u * x' a) : S'.Iso 𝔶' ψ' x x' := fun k => by
  have := site.dom
  obtain ⟨c, c', hc, -, h⟩ := h k
  replace h 𝔤 l gd a ha := h _ (Ideal.comap_mono l) (good 𝔤 gd).1 (ι a) ((good 𝔤 gd).2 a ha)
  obtain ⟨s, hs, s', hs', e⟩ := h 𝔢 l₀ g₀ o ho
  refine ⟨_, _, mt (m'.map g).dvd_mul_right.1 (ContinuationLaws.not_dvd st (s := f s') hs'),
    mt ((m.map g).mul u.isUnit).dvd_mul_right.1 (ContinuationLaws.not_dvd st (s := f s) hs), fun 𝔤 l gd a ha => ?_⟩
  obtain ⟨t, ht, t', ht', e'⟩ := h 𝔤 l gd a ha
  have : (S.p : D) ^ k ∣ ψ t * (ψ s' * γ' (ι o)) * γ (ι a) - ψ t' * (ψ s * γ (ι o)) * γ' (ι a) := by
    refine site.prime.pow_dvd_of_dvd_mul_left k hc ?_
    dvd_by (e'.mul_left (ψ s' * γ' (ι o))).sub (e.mul_left (ψ t' * γ' (ι a)))
  exact ⟨f t, ht, f t', ht', by simpa [hp, comm, hx, hx', mul_assoc] using map_dvd g this⟩

end ArtinAllFields.EisensteinContinuation₃.NodeAlgebra
