import Gln.ArtinConjecture.AllFields.PatchedComplexes.Continuation.ColonIdeals
namespace ArtinAllFields.CyclicPatchedModules.DeepPrimes₂
open IsLocalRing Ideal
variable {B Y Z : Type} [CommRing B] [CommRing Y] [CommRing Z] (f : B →+* Y) (φ : B →+* Z) (J : Ideal Y) (𝔪 : Ideal Z)

structure Same : Prop where
  prime : J.IsPrime
  mem : ∀ (m : ℕ) b, φ b ∈ 𝔪 ^ m ↔ f b ∈ J ^ m
  here : ∀ (𝔞 : Ideal B) (m : ℕ) b, f b ∈ J ^ m ⊔ 𝔞.map f → ∃ d, IsUnit (f d) ∧ ∃ y ∈ 𝔞, φ (d * b - y) ∈ 𝔪 ^ m
  there : ∀ (𝔞 : Ideal B) (m : ℕ) b, φ b ∈ 𝔪 ^ m ⊔ 𝔞.map φ → ∃ d, φ d ∉ 𝔪 ∧ ∃ y ∈ 𝔞, φ (d * b - y) ∈ 𝔪 ^ m

def Goes (x : Z) (r : Y) : Prop := ∀ m : ℕ, ∃ d, IsUnit (f d) ∧ ∃ b, φ d * x - φ b ∈ 𝔪 ^ m ∧ f d * r - f b ∈ J ^ m

variable {f φ J 𝔪} {x : Z} {r : Y}

theorem comb {a b z : Y} (ha : a ∈ J) (hb : b ∈ J) (u v : Y) (e : z = u * a + v * b) : z ∈ J := e ▸ add_mem (mul_mem_left _ _ ha) (mul_mem_left _ _ hb)

theorem mem_sup_span {d b t} (h : f d * (f t * r) - f b ∈ J) : f b ∈ J ⊔ (span {t}).map f :=
  comb (mem_sup_left h) (mem_sup_right (mem_map_of_mem f (mem_span_singleton_self t))) (-1) (f d * r) (by ring)

theorem Same.average {I : Ideal B} (h : Same f φ (I.map f) 𝔪) (g : Goes f φ (I.map f) 𝔪 x r) {ρ : B →+* B} (inv : ∀ b, ρ (ρ b) = b) (τ : Y →+* Y)
    (comm : ∀ b, τ (f b) = f (ρ b)) (fix : τ r = r) (two : IsUnit (2 : Y)) (m : ℕ) : ∃ d b, ρ d = d ∧ ρ b = b ∧ IsUnit (f d) ∧ φ d * x - φ b ∈ 𝔪 ^ m := by
  obtain ⟨d, u, b, hx, hr⟩ := g m
  have k := mem_map_of_mem τ hr
  rw [← Ideal.map_pow, Ideal.map_map, show τ.comp f = f.comp ρ from RingHom.ext comm, ← Ideal.map_map] at k
  obtain ⟨e, u', y, hy, q⟩ := h.here _ m (b * ρ d - ρ b * d) (comb (mem_sup_left hr) (mem_sup_right k) (-f (ρ d)) (f d) (by simp [comm, fix]; ring))
  obtain ⟨z, hz, rfl⟩ := (mem_map_iff_of_surjective ρ fun b => ⟨_, inv b⟩).1 hy
  have hz := (h.mem m z).2 (Ideal.map_pow f I m ▸ mem_map_of_mem f hz)
  refine ⟨2 * (e * ρ e) * (d * ρ d), ρ e * e * (b * ρ d + ρ b * d) + ρ e * ρ z + e * z, by simp only [_root_.map_mul, map_ofNat, inv]; ring,
    by simp only [_root_.map_mul, map_add, inv]; ring, ?_, comb hx (comb q hz (φ (ρ e)) (-φ e) rfl) (2 * φ e * φ (ρ e) * φ (ρ d)) 1 ?_⟩
  · simp only [_root_.map_mul, map_ofNat, ← comm]; exact (two.mul (u'.mul (u'.map τ))).mul (u.mul (u.map τ))
  · simp only [_root_.map_mul, map_ofNat, map_add, map_sub]; ring

variable [IsNoetherianRing Y] [IsDomain Y]

theorem Same.dvd (h : Same f φ J 𝔪) {t} (pr : Prime (f t)) (ht : f t ∈ J) {u} (hu : f t ∣ f u) {m : ℕ} (g : Goes f φ J 𝔪 (φ (u ^ m) * x) r) : f t ^ m ∣ r := by
  have := h.prime
  have k : algebraMap Y (Localization.AtPrime J) r ∈ (span {f t ^ m}).map (algebraMap Y _) := by
    refine ArtinAllFieldsProofs.ColonsAlongFlatMaps.mem_of_forall_sup (Localization.AtPrime.map_eq_maximalIdeal (I := J)).le fun k => ?_
    obtain ⟨d, un, b, hx, hr⟩ := g k
    obtain ⟨e, ne, y, hy, q⟩ := h.there _ k b (mem_sup_span hx)
    have hy : f y ∈ span {f t ^ m} := mem_span_singleton.2 ((pow_dvd_pow_of_dvd hu m).trans (f.map_pow u m ▸ map_dvd f (mem_span_singleton.1 hy)))
    rw [← Ideal.map_pow, ← Ideal.map_sup, IsLocalization.algebraMap_mem_map_algebraMap_iff J.primeCompl]
    exact ⟨f e * f d, fun m => ne (by simpa using (h.mem 1 e).2 (by simpa using (mul_unit_mem_iff_mem J un).1 m)),
      comb (mem_sup_left hy) (mem_sup_right (comb hr ((h.mem _ _).1 q) (f e) 1 rfl)) 1 1 (by simp only [_root_.map_mul, map_sub]; ring)⟩
  obtain ⟨y, n, d⟩ := (IsLocalization.algebraMap_mem_map_algebraMap_iff J.primeCompl _ _ _).1 k
  exact pr.pow_dvd_of_dvd_mul_left m (fun d => n (J.mem_of_dvd d ht)) (mem_span_singleton.1 d)

variable (J) in
theorem rees {u : Y} (n : u ≠ 0) (m : ℕ) : ∃ M : ℕ, ∀ k ≥ M, ∀ y, y * u ∈ J ^ k → y ∈ J ^ m := by
  obtain ⟨M, h⟩ := ArtinAllFieldsProofs.ColonsAlongFlatMaps.exists_colon_le ⊥ J (span {u}) m
  refine ⟨M, fun k l y q => sup_le (le_refl (J ^ m)) (fun z c => ?_) (h (Ideal.mem_colon_span_singleton.2 (mem_sup_right (pow_le_pow_right l q))))⟩
  rw [(mul_eq_zero.1 (mem_bot.1 (Ideal.mem_colon_span_singleton.1 c))).resolve_right n]; exact zero_mem _

theorem Same.div [IsNoetherianRing Z] [IsDomain Z] (h : Same f φ J 𝔪) {u} (n : f u ≠ 0) (g : Goes f φ J 𝔪 (φ u * x) (f u * r)) : Goes f φ J 𝔪 x r := fun m => by
  obtain ⟨M, a⟩ := rees J n m
  obtain ⟨N, c⟩ := rees 𝔪 (u := φ u) (fun z => n ((iInf_pow_eq_bot_of_isDomain J h.prime.ne_top).le (mem_iInf.2 fun k => (h.mem k u).1 (z ▸ zero_mem _)))) m
  obtain ⟨d, un, b, hx, hr⟩ := g (M + N)
  obtain ⟨e, ue, y, hy, q⟩ := h.here _ _ b (mem_sup_span hr)
  obtain ⟨z, rfl⟩ := mem_span_singleton.1 hy
  refine ⟨e * d, f.map_mul e d ▸ ue.mul un, z, c (M + N) (by omega) _ (comb hx q (φ e) 1 ?_), a (M + N) (by omega) _ (comb hr ((h.mem _ _).1 q) (f e) 1 ?_)⟩
  all_goals simp only [_root_.map_mul, map_sub]; ring

end ArtinAllFields.CyclicPatchedModules.DeepPrimes₂
