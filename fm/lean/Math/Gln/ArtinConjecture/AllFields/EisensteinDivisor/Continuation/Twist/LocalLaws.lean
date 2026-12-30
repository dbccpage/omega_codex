import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Twist.LocalHartogs
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Germ.Defs
namespace ArtinAllFields.EisensteinContinuation₃.TrivialisationTwist
variable {Λ R D U Z 𝒟 : Type} [CommRing Λ] [CommRing R] [CommRing D] [CommRing Z] [CommRing 𝒟] [IsDomain 𝒟]
  {S : Eis Λ U} {𝔶 𝔡 𝔤 : Ideal Λ} {ι : Λ →+* R} {ψ : Λ →+* D} {χ : Λ →+* Z}

abbrev thick (S : Eis Λ U) (ι : Λ →+* R) : Ideal R := Ideal.span {S.q * ι S.L', (S.q : R) ^ 2}

theorem thick_dvd {z : R} (h : z ∈ thick S ι) : (S.q : R) ∣ z := by
  obtain ⟨a, b, rfl⟩ := Ideal.mem_span_pair.1 h
  exact ⟨a * ι S.L' + b * S.q, by ring⟩

theorem thick_le : thick S ι ≤ Ideal.span {ι S.L', (S.q : R) ^ 2} := fun z h => by
  obtain ⟨a, b, rfl⟩ := Ideal.mem_span_pair.1 h
  exact Ideal.mem_span_pair.2 ⟨a * S.q, b, by ring⟩

structure IsLocalRingLaw (T : S.Twist 𝔶 χ) (ι : Λ →+* R) (g : R →+* R) (x : U → R) : Prop where
  modp : ∀ a, (S.p : R) ∣ x a - ι (S.dL a)
  sec : ∀ 𝔤 ≤ 𝔶, S.Good 𝔤 → ∀ a, S.dL a ∉ 𝔤 → ∃ s ∉ 𝔤, ∃ r, ι s * x T.σ - ι r * x a ∈ thick S ι
  tors : S.q * x T.σ ∈ thick S ι
  cocycle : x (T.g T.e) - x T.e - S.q * x T.u ∈ thick S ι
  equiv : ∀ a b, g (x a) * x (T.g b) - g (x b) * x (T.g a) ∈ thick S ι

theorem g_onto (T : S.Twist 𝔶 χ) : Function.Surjective T.g := fun a =>
  ⟨T.g^[S.p - 1] a, by
    rw [← Function.iterate_succ_apply' T.g, Nat.succ_eq_add_one, Nat.sub_add_cancel S.prime.one_le, T.order]⟩

namespace Loc
variable (H : Loc S 𝔶 𝔡 ι)
include H

theorem map_gL (T : S.Twist 𝔶 χ) : ι (T.gΛ S.L) = 0 := by
  obtain ⟨u, hu⟩ := T.mapL.symm
  simp [← hu, H.mapL]

theorem map_gL' (T : S.Twist 𝔶 χ) : ∃ v, ι (T.gΛ S.L') = ι v * ι S.L' := by
  obtain ⟨v, hv⟩ := T.mapL₁.symm
  have := congrArg ι hv
  simp only [Eis.L₁, map_add, map_mul, map_natCast, H.mapL, H.map_gL] at this
  exact ⟨v, H.cancel (by linear_combination -this)⟩

variable {T : S.Twist 𝔶 χ} {g : R →+* R} {x x' : U → R} {v : Λ}

theorem law_unit (h : IsLocalRingLaw T ι g x) {a : U} (ha : S.dL a ∉ 𝔡) : IsUnit (x a) :=
  have := H.good.prime
  H.isUnit dvd_rfl (.of_sub (pair_of_dvd (h.modp a))) (H.unit _ ha)

variable (site : S.Site 𝔶 ψ)
include site

theorem good_comap (le : 𝔤 ≤ 𝔶) (good : S.Good 𝔤) {a : U} (ha : S.dL (T.g a) ∉ 𝔤) :
    𝔤.comap T.gΛ ≤ 𝔶 ∧ S.Good (𝔤.comap T.gΛ) ∧ S.dL a ∉ 𝔤.comap T.gΛ := by
  have := good.prime
  obtain ⟨hp, hL, -⟩ := J_le.1 good.le
  have h1 : 𝔤.comap T.gΛ ≤ 𝔶 := fun x hx => (T.fix x).1 (le hx)
  have h2 : S.dL a ∉ 𝔤.comap T.gΛ := fun h => by
    obtain ⟨u, hu⟩ := T.mapL.symm
    have := 𝔤.sub_mem (Ideal.mem_comap.1 h) (𝔤.mem_of_dvd (T.der a S.L) hp)
    refine ha ((𝔤.unit_mul_mem_iff_mem u.isUnit).1 (mem2 this hL 1 (-S.der (T.g a) u) ?_))
    simp only [Eis.dL, ← hu, Derivation.leibniz, smul_eq_mul]; ring
  obtain ⟨v, hv⟩ := H.map_gL' T
  exact ⟨h1, (H.nodal.mono h1 (J_le.2 ⟨by simpa using hp, 𝔤.mem_of_dvd T.mapL.symm.dvd hL,
    H.mem_good site le good _ (Ideal.mem_span_pair.2 ⟨ι v, 0, by simp [hv]⟩)⟩)).good_iff.2 ⟨a, h2⟩, h2⟩

theorem law (hv : g (ι S.L') = ι v * ι S.L') (h : IsLocalRingLaw T ι g x) : ∃ s₀ l,
    (∀ 𝔤 ≤ 𝔶, S.Good 𝔤 → ∀ a, S.dL a ∉ 𝔤 → Rel ι (.span {ι S.L', (S.q : R)}) 𝔤 s₀ (x a)) ∧
    (∀ a, g (x a) - l * x (T.g a) ∈ thick S ι) ∧ (S.q : R) ∣ ι v * g s₀ - l * s₀ := by
  obtain ⟨s₀, b, e⟩ := Ideal.mem_span_pair.1 h.tors
  have eσ : x T.σ = s₀ * ι S.L' + b * S.q := H.cancel (by linear_combination -e)
  obtain ⟨a₀, ha₀⟩ := (g_onto T).exists.1 (exists_dL_notMem_of_eis_good H.good)
  obtain ⟨l, hl⟩ : _ ∣ g (x a₀) := (H.law_unit h ha₀).dvd
  have eq (a) : g (x a) - l * x (T.g a) ∈ thick S ι :=
    (Ideal.unit_mul_mem_iff_mem _ (H.law_unit h ha₀)).1 (mem1 (h.equiv a a₀) 1 (by rw [hl]; ring))
  refine ⟨s₀, l, fun 𝔤 le good a ha => ?_, eq, ?_⟩
  swap
  · obtain ⟨k, hk⟩ := thick_dvd (eq T.σ)
    simp only [T.fixσ, eσ, map_add, map_mul, hv, map_natCast] at hk
    exact H.dvd ⟨k - g b + l * b, by linear_combination hk⟩
  have P := good.prime
  obtain ⟨c, hc⟩ := T.derσ
  have h₀ : (S.p : R) ∣ s₀ - ι c := by
    obtain ⟨α, β, hα⟩ := Ideal.mem_span_pair.1 hc
    have hα := congrArg ι hα
    simp only [map_add, map_mul, map_sub, H.mapL, map_natCast] at hα
    obtain ⟨w, hw⟩ := h.modp T.σ
    obtain ⟨q₁, hq⟩ := p_dvd_q R S
    exact H.regularModP _ ⟨w + ι α - b * q₁, by linear_combination hw - eσ - hα - b * hq⟩
  obtain ⟨s, hs, r, hk⟩ := h.sec 𝔤 le good a ha
  obtain ⟨k, hk⟩ := thick_dvd hk
  obtain ⟨d, hd, y, z, ed⟩ : ∃ d ∉ 𝔤, ∃ y z, ι d = x a * y + S.q * z := by
    obtain ⟨n, hn⟩ := q_eq R S
    obtain ⟨w, hw⟩ := h.modp a
    obtain ⟨y, hy⟩ := sub_dvd_pow_sub_pow (ι (S.dL a)) (S.p * -w) (n + 1)
    rw [mul_pow, ← hn, ← map_pow] at hy
    exact ⟨S.dL a ^ (n + 1), fun e => ha (P.mem_of_pow_mem _ e), y, (-w) ^ (n + 1), by linear_combination hy - y * hw⟩
  obtain ⟨t, ht, α, β, et⟩ := H.spread site (r * d) (Ideal.mem_span_pair.2
    ⟨ι s * s₀ * y, ι s * b * y - k * y + ι r * z, by rw [map_mul, ed]; linear_combination y * hk - y * ι s * eσ⟩)
  have key : (S.q : R) ∣ ι (t * d * s) * s₀ - ι α * x a := H.dvd ⟨ι t * ι d * (k - ι s * b) + ι β * x a, by
    simp only [map_mul] at et ⊢
    linear_combination ι t * ι d * hk - ι t * ι d * ι s * eσ + x a * et⟩
  have hu : t * d * s ∉ 𝔤 := P.mul_notMem (P.mul_notMem (fun e => ht (le e)) hd) hs
  refine ⟨_, hu, α, fun hα => hu ?_, pair_of_dvd key⟩
  have := H.mem_good site le good (c * (t * d * s) - α * S.dL a) <| pair_of_dvd <|
    ((((p_dvd_q R S).trans key).sub (h₀.mul_left (ι (t * d * s)))).add ((h.modp a).mul_left (ι α))).trans
      (dvd_of_eq (by simp only [map_sub, map_mul]; ring))
  exact (𝔤.unit_mul_mem_iff_mem c.isUnit).1 (mem2 this hα 1 (S.dL a) (by ring))

theorem glue (hg : ∀ r, g (ι r) = ι (T.gΛ r)) {s₀ l F : R} (hF : IsUnit F)
    (iso : ∀ 𝔤 ≤ 𝔶, S.Good 𝔤 → ∀ a, S.dL a ∉ 𝔤 → Rel ι (.span {ι S.L', (S.q : R) ^ 2}) 𝔤 (x a) F)
    (h1 : ∀ 𝔤 ≤ 𝔶, S.Good 𝔤 → ∀ a, S.dL a ∉ 𝔤 → Rel ι (.span {ι S.L', (S.q : R)}) 𝔤 s₀ (x a))
    (h2 : ∀ a, g (x a) - l * x (T.g a) ∈ thick S ι) (h3 : (S.q : R) ∣ ι v * g s₀ - l * s₀) :
    ∃ G η, IsUnit G ∧ l * G = (ι v + S.q * η) * g G ∧ ∃ s ∉ 𝔶, ∃ b c d, ι s * η = ι b + c * ι S.L' + d * S.q := by
  obtain ⟨G, hG, k, hk⟩ : ∃ G, Rel ι (.span {ι S.L', (S.q : R) ^ 2}) 𝔶 G F ∧ (S.q : R) ∣ l * G - ι v * g G := by
    obtain ⟨s, hs, s', hs', e⟩ := H.hartogs site (x := s₀) (q_eq R S) hF fun 𝔤 le good => by
      have := good.prime
      obtain ⟨a, ha⟩ := exists_dL_notMem_of_eis_good good
      exact (h1 𝔤 le good a ha).trans ((iso 𝔤 le good a ha).mono le_rfl (pair_mono _ (dvd_pow_self _ two_ne_zero)))
    obtain ⟨α, β, e⟩ := Ideal.mem_span_pair.1 e
    obtain ⟨β, rfl⟩ : ι s ∣ β := (H.unit s fun e => hs (H.le e)).dvd
    obtain ⟨k, hk⟩ := h3
    exact ⟨s₀ - β * S.q, ⟨s, hs, s', hs', Ideal.mem_span_pair.2 ⟨α, 0, by linear_combination e⟩⟩,
      -k - l * β + ι v * g β, by simp only [map_sub, map_mul, map_natCast]; linear_combination -hk⟩
  have uG := H.isUnit ((p_dvd_q R S).pow two_ne_zero) (hG.mono H.le le_rfl) hF
  obtain ⟨η, rfl⟩ : g G ∣ k := (uG.map g).dvd
  refine ⟨G, η, uG, by linear_combination hk, ?_⟩
  obtain ⟨n, hn⟩ := q_eq R S
  obtain ⟨t, ht, t', -, e⟩ := H.hartogs site (x := l * G) (m := S.q ^ 2) ⟨2 * n + 1, by rw [hn]; ring⟩ (uG.map g)
    fun 𝔤 le good => by
      have := good.prime
      obtain ⟨a, ha⟩ := (g_onto T).exists.1 (exists_dL_notMem_of_eis_good good)
      obtain ⟨le', good', ha'⟩ := H.good_comap site le good ha
      refine (((Rel.refl l).mul ((hG.mono le le_rfl).trans (iso 𝔤 le good _ ha).symm)).trans
        (Rel.of_sub (thick_le (h2 a))).symm).trans ?_
      obtain ⟨s, hs, s', hs', e⟩ := (iso _ le' good' a ha').trans (hG.mono le' le_rfl).symm
      obtain ⟨α, β, e⟩ := Ideal.mem_span_pair.1 e
      obtain ⟨w, hw⟩ := H.map_gL' T
      exact ⟨T.gΛ s, hs, T.gΛ s', hs', Ideal.mem_span_pair.2 ⟨g α * ι w, g β, by
        simpa [hg, hw, mul_assoc] using congrArg g e⟩⟩
  obtain ⟨α, β, e⟩ : ∃ α β, α * ι S.L' + β * S.q ^ 2 = ι t * (ι v + S.q * η) - ι t' := Ideal.mem_span_pair.1 <|
    (Ideal.unit_mul_mem_iff_mem _ (uG.map g)).1 (mem1 e 1 (by linear_combination -ι t * hk))
  obtain ⟨s, hs, a, b, es⟩ := H.spread site (t' - t * v)
    (Ideal.mem_span_pair.2 ⟨-α, ι t * η - β * S.q, by rw [map_sub, map_mul]; linear_combination -e⟩)
  rw [map_sub, map_mul] at es
  have E : ι S.L' * (ι a + ι s * α) = S.q * (ι s * ι t * η - ι s * β * S.q - ι b) := by
    linear_combination ι s * e - es
  obtain ⟨c, hc⟩ := H.dvd ⟨_, E⟩
  exact ⟨s * t, site.isPrime.mul_notMem hs ht, b, c, ι s * β,
    H.cancel (by rw [map_mul]; linear_combination ι S.L' * hc - E)⟩

theorem divides (hg : ∀ r, g (ι r) = ι (T.gΛ r)) (h : IsLocalRingLaw T ι g x) (h' : IsLocalRingLaw T ι g x') {F : R}
    (iso : ∀ 𝔤 ≤ 𝔶, S.Good 𝔤 → ∀ a, S.dL a ∉ 𝔤 → Rel ι (.span {ι S.L', (S.q : R) ^ 2}) 𝔤 (x a * x' a) F)
    {π : Λ →+* 𝒟} (prime : Prime (S.p : 𝒟)) (fix : ∀ r, π (T.gΛ r) = π r) (πL : π S.L = 0)
    (h𝔡 : ∀ r, r ∈ 𝔡 ↔ (S.p : 𝒟) ∣ π r) :
    ∃ s ∉ 𝔶, π (s * S.dL T.u) ∈ Ideal.span {(S.p : 𝒟), π (S.dL T.e)} := by
  obtain ⟨v, hv⟩ := H.map_gL' T
  rw [← hg] at hv
  obtain ⟨s₀, l, h1, h2, h3⟩ := H.law site hv h
  obtain ⟨s₀', l', h1', h2', h3'⟩ := H.law site hv h'
  obtain ⟨a₀, ha₀⟩ := exists_dL_notMem_of_eis_good H.good
  obtain ⟨G, η, uG, eG, s, hs, b, c, d, eη⟩ := H.glue site (v := v * v) (l := l * l') (s₀ := s₀ * s₀') hg
    (H.isUnit ((p_dvd_q R S).pow two_ne_zero) (iso _ H.le H.good a₀ ha₀).symm
      ((H.law_unit h ha₀).mul (H.law_unit h' ha₀))) iso
    (fun 𝔤 le good a ha => have := good.prime; (h1 𝔤 le good a ha).mul (h1' 𝔤 le good a ha))
    (fun a => mem2 (h2 a) (h2' a) (g (x' a)) (l * x (T.g a)) (by rw [map_mul]; ring))
    (((h3.mul_left (ι v * g s₀')).add (h3'.mul_left (l * s₀))).trans (dvd_of_eq (by simp only [map_mul]; ring)))
  obtain ⟨O, _, _, j, pO, uO, dO, -⟩ := exists_local prime
  have d1 := dO 1
  simp only [pow_one] at d1
  have un (s) (hs : s ∉ 𝔡) : IsUnit (j (π s)) := uO _ (by rwa [d1, ← h𝔡])
  obtain ⟨f, hf⟩ := H.lift O (j.comp π) (by simp [πL]) un
  simp only [RingHom.comp_apply] at hf
  have fg (z) : f (g z) = f z := by
    obtain ⟨s, hs, r, e⟩ := H.surj z
    have e1 := congrArg f e
    have e2 := congrArg f (congrArg g e)
    simp only [map_mul, hg, hf, fix] at e1 e2
    exact (un s hs).mul_right_cancel (e2.symm.trans e1)
  have fL : (S.p : O) ∣ j (π S.L') := by rw [d1, ← h𝔡]; exact (J_le.1 H.good.le).2.2
  have ft {z} (hz : z ∈ thick S ι) : (S.p * S.q : O) ∣ f z := by
    obtain ⟨a, b, rfl⟩ := Ideal.mem_span_pair.1 hz
    simp only [map_add, map_mul, sq, map_natCast, hf]
    rw [mul_comm (S.q : O) (j _)]
    exact ((mul_dvd_mul_right fL _).mul_left _).add ((mul_dvd_mul_right (p_dvd_q O S) _).mul_left _)
  let k := Ideal.Quotient.mk (Ideal.span {(S.p : O)})
  have k0 {z} : k z = 0 ↔ (S.p : O) ∣ z := Ideal.Quotient.eq_zero_iff_dvd _ _
  have sc {x l} (h : IsLocalRingLaw T ι g x) (h2 : ∀ a, g (x a) - l * x (T.g a) ∈ thick S ι) :
      ∃ μ, f l = 1 + S.q * μ ∧ k μ * k (j (π (S.dL T.e))) + k (j (π (S.dL T.u))) = 0 := by
    obtain ⟨μ, e, d⟩ := scalar S.prime S.odd pO S.pow T.order (y := fun a => f (x a)) (l := f l) (e := T.e)
      (u := T.u) ((H.law_unit h ha₀).map f) (fun a => by simpa [fg] using ft (h2 a)) (by simpa using ft h.cocycle)
    have (a : U) : k (f (x a)) = k (j (π (S.dL a))) := by
      rw [← sub_eq_zero, ← map_sub, k0]
      simpa [hf] using map_dvd f (h.modp a)
    exact ⟨μ, e, by simpa only [map_add, map_mul, this] using k0.2 d⟩
  obtain ⟨μ, el, eμ⟩ := sc h h2
  obtain ⟨μ', el', eμ'⟩ := sc h' h2'
  have E : j (π (v * v) - 1) = S.q * (μ + μ' + S.q * μ * μ' - f η) := (uG.map f).mul_right_cancel <| by
    have := congrArg f eG
    simp only [map_mul, map_add, map_sub, map_one, map_natCast, fg, hf, el, el'] at this ⊢
    linear_combination -this
  obtain ⟨n, hn⟩ := S.pow
  obtain ⟨m, hm⟩ := (dO (n + 1) (π (v * v) - 1)).1 (by rw [← Nat.cast_pow, ← hn]; exact ⟨_, E⟩)
  rw [hm, ← Nat.cast_pow, ← hn, map_mul, map_natCast] at E
  have E := congrArg k (mul_left_cancel₀ (by rw [hn, Nat.cast_pow]; exact pow_ne_zero _ pO.ne_zero) E)
  have eη := congrArg k (congrArg f eη)
  simp only [f.map_add, f.map_mul, hf, map_natCast f] at eη
  simp only [map_mul, map_add, map_sub, k0.2 fL, k0.2 (p_dvd_q O S)] at E eη
  obtain ⟨w, hw⟩ : (S.p : 𝒟) ∣ π (2 * s * S.dL T.u) + (π s * m + π b) * π (S.dL T.e) := by
    rw [← d1, ← k0]
    simp only [map_mul, map_add, map_ofNat]
    linear_combination k (j (π s)) * (eμ + eμ') + k (j (π (S.dL T.e))) * (k (j (π s)) * E - eη)
  refine ⟨2 * s, site.isPrime.mul_notMem (fun two => ?_) hs,
    Ideal.mem_span_pair.2 ⟨w, -(π s * m + π b), by linear_combination -hw⟩⟩
  obtain ⟨i, hi⟩ := S.prime.odd_of_ne_two S.odd
  exact site.isPrime.one_notMem (mem2 (J_le.1 site.le).1 two 1 (-i) (by rw [hi]; push_cast; ring))

end Loc
end ArtinAllFields.EisensteinContinuation₃.TrivialisationTwist
