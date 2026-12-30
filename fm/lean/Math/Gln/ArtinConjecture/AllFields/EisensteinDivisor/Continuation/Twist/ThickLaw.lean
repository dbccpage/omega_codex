import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Twist.LocalLaws
namespace ArtinAllFields.EisensteinContinuation₃.TrivialisationTwist
open IsLocalRing
variable {Λ R D U Z : Type} [CommRing Λ] [CommRing R] [CommRing D] [CommRing Z]
  {S : Eis Λ U} {𝔶 𝔡 : Ideal Λ} {ι : Λ →+* R} {χ : Λ →+* Z} {ρ : Z →+* D}

def Same (_ : Loc S 𝔶 𝔡 ι) (χ : Λ →+* Z) (z : Z) (x : R) : Prop :=
  ∃ s ∉ 𝔡, ∃ r, χ s * z - χ r ∈ ((thick S ι).comap ι).map χ ∧ ι r = ι s * x

variable {H : Loc S 𝔶 𝔡 ι} {T : S.Twist 𝔶 χ} {g : R →+* R}

namespace Same
variable {z z' : Z} {x x' : R}

theorem base (r : Λ) : Same H χ (χ r) (ι r) := ⟨1, H.good.prime.one_notMem, r, by simp, by simp⟩

theorem nat (n : ℕ) : Same H χ n n := by simpa using base (H := H) (χ := χ) n

theorem mul (h : Same H χ z x) (h' : Same H χ z' x') : Same H χ (z * z') (x * x') := by
  obtain ⟨s, hs, r, m, e⟩ := h
  obtain ⟨s', hs', r', m', e'⟩ := h'
  refine ⟨_, H.good.prime.mul_notMem hs hs', r * r', mem2 m m' (χ s' * z') (χ r) ?_, ?_⟩ <;>
    simp only [map_mul, e, e'] <;> ring

theorem sub (h : Same H χ z x) (h' : Same H χ z' x') : Same H χ (z - z') (x - x') := by
  obtain ⟨s, hs, r, m, e⟩ := h
  obtain ⟨s', hs', r', m', e'⟩ := h'
  refine ⟨_, H.good.prime.mul_notMem hs hs', r * s' - s * r', mem2 m m' (χ s') (-χ s) ?_, ?_⟩ <;>
    simp only [map_mul, map_sub, e, e'] <;> ring

theorem act (hg : ∀ r, g (ι r) = ι (T.gΛ r)) (fix : ∀ s ∉ 𝔡, T.gΛ s ∉ 𝔡) (h : Same H χ z x) :
    Same H χ (T.gZ z) (g x) := by
  obtain ⟨s, hs, r, m, e⟩ := h
  obtain ⟨v, hv⟩ := H.map_gL' T
  have : ((thick S ι).comap ι).map χ ≤ (((thick S ι).comap ι).map χ).comap T.gZ :=
    Ideal.map_le_iff_le_comap.2 fun r hr => by
      obtain ⟨a, b, e⟩ := Ideal.mem_span_pair.1 (Ideal.mem_comap.1 hr)
      rw [Ideal.mem_comap, Ideal.mem_comap, T.comm]
      refine Ideal.mem_map_of_mem _ (Ideal.mem_comap.2 (Ideal.mem_span_pair.2 ⟨g a * ι v, g b, ?_⟩))
      rw [← hg, ← e]
      simp only [map_add, map_mul, map_pow, map_natCast, hg, hv]; ring
  exact ⟨_, fix s hs, T.gΛ r, by simpa [T.comm] using this m, by simpa [hg] using congrArg g e⟩

theorem mem {I : Ideal Z} {I' : Ideal R} (le : thick S ι ≤ I') (iff : ∀ r, ι r ∈ I' ↔ χ r ∈ I)
    (h : Same H χ z x) (hz : z ∈ I) : x ∈ I' := by
  obtain ⟨s, hs, r, m, e⟩ := h
  have : ((thick S ι).comap ι).map χ ≤ I := Ideal.map_le_iff_le_comap.2 fun r hr => (iff r).1 (le hr)
  rw [← Ideal.unit_mul_mem_iff_mem _ (H.unit s hs), ← e, iff]
  exact mem2 hz (this m) (χ s) (-1) (by ring)

end Same

variable (H) {γ γ' : U → Z}

theorem exists_isLocalRingLaw_of_isThick [IsLocalRing Z] (flat : χ.Flat) (le : 𝔡 ≤ (maximalIdeal Z).comap χ)
    (hg : ∀ r, g (ι r) = ι (T.gΛ r)) (fix : ∀ s ∉ 𝔡, T.gΛ s ∉ 𝔡) (h : T.IsThick γ) :
    ∃ u x, IsLocalRingLaw T ι g x ∧ ∀ a, Same H χ (u * γ a) (x a) := by
  have iff (I : Ideal R) (r) : ι r ∈ I ↔ χ r ∈ (I.comap ι).map χ := by
    refine ⟨fun h => Ideal.mem_map_of_mem _ h, fun h => ?_⟩
    obtain ⟨s, hs, e⟩ := memAt_of_flat flat h
    rwa [Ideal.mem_comap, map_mul, Ideal.unit_mul_mem_iff_mem _ (H.unit s fun e => hs (le e))] at e
  have pL {I : Ideal Λ} (hp : (S.p : Λ) ∈ I) (hL : S.L ∈ I) : Ideal.span {(S.p : Z), χ S.L} ≤ I.map χ :=
    Ideal.span_le.2 (Set.pair_subset (by simpa using Ideal.mem_map_of_mem χ hp) (Ideal.mem_map_of_mem χ hL))
  have plus : S.plus.map χ ≤ ((thick S ι).comap ι).map χ := Ideal.map_mono <| Ideal.span_le.2 <|
    Set.pair_subset (by simp [H.mapL]) (Ideal.mem_comap.2 (Ideal.subset_span (by simp)))
  have sec (𝔤) (le : 𝔤 ≤ 𝔶) (good : S.Good 𝔤) (a) (ha : S.dL a ∉ 𝔤) (b) :
      ∃ s ∉ 𝔤, ∃ r, χ s * γ b - χ r * γ a ∈ ((thick S ι).comap ι).map χ := by
    obtain ⟨n, hn⟩ := q_eq Z S
    obtain ⟨s, hs, r, e⟩ := h.sec 𝔤 le good a ha b ((n + 1) * 2)
    refine ⟨s, hs, r, sup_le plus ?_ e⟩
    rw [pow_mul, ← hn, Ideal.span_singleton_le_iff_mem]
    rw [← map_natCast χ, ← χ.map_pow]
    exact (iff (thick S ι) (S.q ^ 2)).1 (Ideal.subset_span (by simp))
  obtain ⟨a₀, u₀⟩ := h.unit
  have ha₀ : S.dL a₀ ∉ 𝔡 := fun ha => by
    obtain ⟨b, hb⟩ := exists_dL_notMem_of_eis_good H.good
    obtain ⟨hp, hL, -⟩ := J_le.1 H.good.le
    obtain ⟨s, hs, e⟩ := memAt_of_flat flat (x := S.dL b) ((Ideal.unit_mul_mem_iff_mem _ u₀).1
      (mem2 (pL hp hL (h.modp a₀ b)) (Ideal.mem_map_of_mem χ ha) 1 (γ b) (by ring)))
    exact H.good.prime.mul_notMem (fun e => hs (le e)) hb e
  obtain ⟨w, hw⟩ := u₀.exists_left_inv
  obtain ⟨u, hu⟩ : ∃ u, u = χ (S.dL a₀) * w := ⟨_, rfl⟩
  have (a : U) : ∃ x, Same H χ (u * γ a) x := by
    obtain ⟨s, hs, r, e⟩ := sec _ H.le H.good a₀ ha₀ a
    obtain ⟨x, hx⟩ : _ ∣ ι (r * S.dL a₀) := (H.unit s hs).dvd
    exact ⟨x, s, hs, _, mem1 e u (by rw [map_mul, hu]; linear_combination χ r * χ (S.dL a₀) * hw), hx⟩
  choose x hx using this
  refine ⟨u, x, ⟨fun a => ?_, fun 𝔤 le good a ha => ?_, ?_, ?_, fun a b => ?_⟩, hx⟩
  · rw [← Ideal.mem_span_singleton]
    exact ((hx a).sub (.base _)).mem (fun z hz => Ideal.mem_span_singleton.2 ((p_dvd_q R S).trans (thick_dvd hz)))
      (iff _) (mem1 (pL (by simp) (by simp [H.mapL]) (h.modp a a₀)) w
        (by rw [hu]; linear_combination χ (S.dL a) * hw))
  · obtain ⟨s, hs, r, e⟩ := sec 𝔤 le good a ha T.σ
    exact ⟨s, hs, r, (((Same.base s).mul (hx _)).sub ((Same.base r).mul (hx _))).mem le_rfl (iff _)
      (mem1 e u (by ring))⟩
  · exact ((Same.nat _).mul (hx _)).mem le_rfl (iff _) (mem1 (plus h.tors) u (by ring))
  · exact (((hx _).sub (hx _)).sub ((Same.nat _).mul (hx _))).mem le_rfl (iff _) (mem1 (plus h.cocycle) u (by ring))
  · exact ((((hx a).act hg fix).mul (hx _)).sub (((hx b).act hg fix).mul (hx _))).mem le_rfl (iff _)
      (mem1 (plus (h.equiv a b)) (u * T.gZ u) (by simp only [map_mul]; ring))

theorem exists_gen (site : S.Site 𝔶 (ρ.comp χ)) {u : Z} {x : U → R} (hx : ∀ a, Same H χ (u * γ a) (x a))
    (iso : S.Iso 𝔶 (ρ.comp χ) (ρ ∘ γ) 1) :
    ∃ F, ∀ 𝔤 ≤ 𝔶, S.Good 𝔤 → ∀ a, S.dL a ∉ 𝔤 → Rel ι (.span {ι S.L', (S.q : R) ^ 2}) 𝔤 (x a) F := by
  have := site.dom
  obtain ⟨n, hn⟩ := q_eq R S
  obtain ⟨c, c', hc, -, h⟩ := iso ((n + 1) * 2)
  obtain ⟨a₀, ha₀⟩ := exists_dL_notMem_of_eis_good H.good
  obtain ⟨t, -, t', ht', e₀⟩ := h _ H.le H.good a₀ ha₀
  obtain ⟨F, hF⟩ : _ ∣ ι t * x a₀ := (H.unit t' ht').dvd
  refine ⟨F, fun 𝔤 le good a ha => ?_⟩
  obtain ⟨s, hs, s', hs', e⟩ := h 𝔤 le good a ha
  have := (((Same.base (s * t')).mul (hx a)).sub ((Same.base (s' * t)).mul (hx a₀))).mem thick_le
    (I := (Ideal.span {(S.p : D) ^ ((n + 1) * 2)}).comap ρ)
    (fun r => by rw [hn, ← pow_mul, H.mem_iff site, Ideal.mem_comap, Ideal.mem_span_singleton]; rfl)
    (Ideal.mem_comap.2 <| Ideal.mem_span_singleton.2 <| site.prime.pow_dvd_of_dvd_mul_left _ hc <|
      ((e.mul_left (ρ (χ t'))).sub (e₀.mul_left (ρ (χ s')))).trans ⟨ρ u, by simp; ring⟩)
  exact ⟨s, hs, s', hs', (Ideal.unit_mul_mem_iff_mem _ (H.unit t' ht')).1
    (mem1 this 1 (by simp only [map_mul]; linear_combination ι s' * hF))⟩

end ArtinAllFields.EisensteinContinuation₃.TrivialisationTwist
