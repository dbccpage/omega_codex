import Gln.ArtinConjecture.SolubleLayers.Algebra.IwasawaAlgebra.Main
import Gln.ArtinConjecture.SolubleLayers.Algebra.CompleteLocalRings.Completeness
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace ArtinGaloisProofs.SliceCompleteLocal
open IsLocalRing

theorem exists_pow_mem {p : ℕ} [Fact p.Prime] {G : Type} [CommGroup G] [TopologicalSpace G] {d : ℕ}
    (e : G ≃ₜ* Multiplicative (Fin d → ℤ_[p])) (K : Subgroup G) {N : ℕ} (hN : N ≠ 0) (hK : ∀ g, g ^ N ∈ K) :
    ∃ m : ℕ, ∀ g, g ^ p ^ m ∈ K := by
  obtain ⟨m, u, hu, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hN p (Fact.out : p.Prime).ne_one
  refine ⟨m, fun g => ?_⟩
  have h1 : IsUnit ((u : ℤ) : ℤ_[p]) := by
    rw [PadicInt.isUnit_iff]
    refine le_antisymm (PadicInt.norm_le_one _) (not_lt.1 fun h => hu ?_)
    rw [PadicInt.norm_intCast_lt_one_iff] at h
    exact_mod_cast h
  obtain ⟨v, hv⟩ := h1.exists_right_inv
  have hg : (e.symm (Multiplicative.ofAdd (v • Multiplicative.toAdd (e g)))) ^ u = g := by
    apply e.injective
    rw [map_pow, e.apply_symm_apply, ← ofAdd_nsmul, ← Nat.cast_smul_eq_nsmul ℤ_[p], smul_smul,
      show ((u : ℕ) : ℤ_[p]) * v = 1 by exact_mod_cast hv, one_smul, ofAdd_toAdd]
  rw [← hg, ← pow_mul, mul_comm]
  exact hK _

theorem sub_one_mem {R : Type} [CommRing R] {p : ℕ} [Fact p.Prime] {Q : Ideal R} [Q.IsPrime] (hp : (p : R) ∈ Q)
    {x : R} {m : ℕ} (h : x ^ p ^ m - 1 ∈ Q) : x - 1 ∈ Q := by
  have : CharP (R ⧸ Q) p := (CharP.charP_iff_prime_eq_zero Fact.out).2
    ((map_natCast (Ideal.Quotient.mk Q) p).symm.trans (Ideal.Quotient.eq_zero_iff_mem.2 hp))
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_one] at h ⊢
  rw [map_pow] at h
  exact eq_zero_of_pow_eq_zero (n := p ^ m) (by rw [sub_pow_char_pow, one_pow, h])

theorem frob_inj {R : Type} [CommRing R] [IsDomain R] {p : ℕ} [Fact p.Prime] (hp : (p : R) = 0) {x y : R} {m : ℕ}
    (h : x ^ p ^ m = y ^ p ^ m) : x = y := by
  have : CharP R p := (CharP.charP_iff_prime_eq_zero Fact.out).2 hp
  exact sub_eq_zero.1 (eq_zero_of_pow_eq_zero (n := p ^ m) (by rw [sub_pow_char_pow, h, sub_self]))

theorem approx {R : Type} [CommRing R] {I : Ideal R} (K : Subring R) {X : Set R} (hI : I = Ideal.span X)
    (hX : X ⊆ K) (hres : ∀ r, ∃ k ∈ K, r - k ∈ I) : ∀ (n : ℕ) (r : R), ∃ k ∈ K, r - k ∈ I ^ n := by
  have step : ∀ n : ℕ, ∀ y ∈ I ^ n, ∃ k ∈ K, y - k ∈ I ^ (n + 1) := by
    intro n
    induction n with
    | zero => intro y _; simpa using hres y
    | succ n ih =>
      intro y hy
      rw [pow_succ' I n] at hy
      induction hy using Submodule.mul_induction_on' with
      | mem_mul_mem a ha b hb =>
        have ha' : a ∈ Submodule.span R X := by rw [hI] at ha; exact ha
        clear ha
        induction ha' using Submodule.span_induction generalizing b with
        | mem x hx =>
          obtain ⟨k, hk, hk'⟩ := ih b hb
          refine ⟨x * k, K.mul_mem (hX hx) hk, ?_⟩
          rw [← mul_sub, pow_succ' I (n + 1)]
          exact Ideal.mul_mem_mul (hI ▸ Ideal.subset_span hx) hk'
        | zero => exact ⟨0, K.zero_mem, by simp⟩
        | add x x' _ _ h h' =>
          obtain ⟨k, hk, hk2⟩ := h b hb
          obtain ⟨k', hk', hk2'⟩ := h' b hb
          exact ⟨k + k', K.add_mem hk hk', by rw [add_mul, add_sub_add_comm]; exact add_mem hk2 hk2'⟩
        | smul r x _ h =>
          rw [show r • x * b = x * (r * b) by rw [smul_eq_mul]; ring]
          exact h _ (Ideal.mul_mem_left _ r hb)
      | add x _ x' _ h h' =>
        obtain ⟨k, hk, hk2⟩ := h
        obtain ⟨k', hk', hk2'⟩ := h'
        exact ⟨k + k', K.add_mem hk hk', by rw [add_sub_add_comm]; exact add_mem hk2 hk2'⟩
  intro n
  induction n with
  | zero => exact fun r => ⟨0, K.zero_mem, by simp⟩
  | succ n ih =>
    intro r
    obtain ⟨k, hk, hk'⟩ := ih r
    obtain ⟨k', hk2, hk2'⟩ := step n _ hk'
    exact ⟨k + k', K.add_mem hk hk2, by rw [← sub_sub]; exact hk2'⟩

theorem frob_range {S R : Type} [CommRing S] [CommRing R] [IsLocalRing S] [IsNoetherianRing R] (p : ℕ) [Fact p.Prime]
    [CharP R p] (f : S →+* R) (hf : f.Finite) {I : Ideal R} {X : Set R} (hI : I = Ideal.span X)
    (hrad : I ≤ ((maximalIdeal S).map f).radical) (m : ℕ) (hX : ∀ x ∈ X, x ^ p ^ m ∈ f.range)
    (hres : ∀ r, ∃ k, k ^ p ^ m ∈ f.range ∧ r - k ∈ I) : ∀ r : R, r ^ p ^ m ∈ f.range := by
  algebraize [f]
  let K : Subring R := f.range.comap (iterateFrobenius R p m)
  have hK : ∀ r, r ∈ K ↔ r ^ p ^ m ∈ f.range := fun r => by simp [K, Subring.mem_comap, iterateFrobenius_def]
  let N : Submodule S R :=
    { carrier := {r | r ^ p ^ m ∈ f.range}
      zero_mem' := (hK 0).1 K.zero_mem
      add_mem' := fun {a b} ha hb => (hK _).1 (K.add_mem ((hK a).2 ha) ((hK b).2 hb))
      smul_mem' := fun s r hr => by
        show (s • r) ^ p ^ m ∈ f.range
        rw [Algebra.smul_def, RingHom.algebraMap_toAlgebra, mul_pow]
        exact f.range.mul_mem (f.range.pow_mem ⟨s, rfl⟩ _) hr }
  obtain ⟨n, hn⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hrad (IsNoetherian.noetherian _)
  have h : (⊤ : Submodule S R) ≤ N ⊔ maximalIdeal S • ⊤ := fun r _ => by
    obtain ⟨k, hk, hk'⟩ := approx K hI (fun x hx => (hK x).2 (hX x hx))
      (fun r => let ⟨k, hk, hk'⟩ := hres r; ⟨k, (hK k).2 hk, hk'⟩) n r
    rw [Ideal.smul_top_eq_map]
    exact Submodule.mem_sup.2 ⟨k, (hK k).1 hk, r - k, hn hk', by ring⟩
  exact fun r => Submodule.le_of_le_smul_of_le_jacobson_bot Module.Finite.fg_top
    (IsLocalRing.maximalIdeal_le_jacobson _) h (Submodule.mem_top (x := r))

theorem height_eq_one {R : Type} [CommRing R] [IsDomain R] [IsNoetherianRing R] {Q : Ideal R} [Q.IsPrime] (x : R)
    (hx : x ∈ Q) (hmin : ∀ Q' : Ideal R, Q'.IsPrime → x ∈ Q' → Q' ≤ Q → Q' = Q) :
    ∀ Q' : Ideal R, Q'.IsPrime → Q' < Q → Q' = ⊥ := by
  intro Q' hQ' hlt
  have hm : Q ∈ (Ideal.span {x}).minimalPrimes := ⟨⟨inferInstance, by simpa using hx⟩,
    fun J hJ hle => (hmin J hJ.1 (hJ.2 (Ideal.mem_span_singleton_self x)) hle).ge⟩
  have h1 := Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes _ Q hm
  have h2 : Q'.height < Q.height := Ideal.height_strict_mono_of_isPrime_of_isPrime hlt
  exact Ideal.height_eq_zero_iff_eq_bot.1 (Order.lt_one_iff.1 (h2.trans_le h1))

theorem height_eq_one_of_integral {R S : Type} [CommRing R] [CommRing S] [IsDomain R] [IsDomain S] [Algebra R S]
    [Algebra.IsIntegral R S] [IsNoetherianRing S] (hinj : Function.Injective (algebraMap R S)) (P : Ideal S) [P.IsPrime]
    (h : ∀ Q' : Ideal R, Q'.IsPrime → Q' < P.comap (algebraMap R S) → Q' = ⊥)
    (hne : P ≠ ⊥) : P.height = 1 := by
  have hlow : ∀ P' : Ideal S, P'.IsPrime → P' < P → P' = ⊥ := fun P' hP' hlt => by
    obtain ⟨z, hz, hz'⟩ := Set.exists_of_ssubset hlt
    exact Ideal.eq_bot_of_comap_eq_bot (h _ inferInstance
      (Ideal.comap_lt_comap_of_integral_mem_sdiff hlt.le ⟨hz, hz'⟩ (Algebra.IsIntegral.isIntegral z)))
  refine le_antisymm ?_ ?_
  · rw [← Nat.cast_one, Ideal.height_le_iff]
    intro P' hP' hlt
    rw [hlow P' hP' hlt, Ideal.height_bot]
    exact_mod_cast zero_lt_one
  · exact ENat.one_le_iff_ne_zero.2 fun h0 => hne (Ideal.height_eq_zero_iff_eq_bot.1 h0)

theorem eq_of_comap_eq {R S : Type} [CommRing R] [CommRing S] {f : R →+* S} (hf : f.IsIntegral) {I J : Ideal S}
    [I.IsPrime] (hle : I ≤ J) (h : J.comap f ≤ I.comap f) : I = J := by
  by_contra hne
  algebraize [f]
  obtain ⟨z, hz, hz'⟩ := Set.exists_of_ssubset (lt_of_le_of_ne hle hne : I < J)
  exact (Ideal.comap_lt_comap_of_integral_mem_sdiff hle ⟨hz, hz'⟩ (hf z)).not_ge h

theorem lift_finite {R S : Type} [CommRing R] [CommRing S] (N : Ideal R) (g : R →+* S) (h : ∀ x ∈ N, g x = 0)
    (hg : g.Finite) : (Ideal.Quotient.lift N g h).Finite :=
  RingHom.Finite.of_comp_finite (f := Ideal.Quotient.mk N) (by rwa [Ideal.Quotient.lift_comp_mk])

theorem comp_finite {R S T U : Type} [CommRing R] [CommRing S] [CommRing T] [CommRing U] {f : R →+* S} {g : S →+* T}
    {k : T →+* U} (hf : f.Finite) (hg : g.Finite) (hk : Function.Surjective k) : (k.comp (g.comp f)).Finite :=
  (RingHom.Finite.of_surjective k hk).comp (hg.comp hf)

theorem agree {T S M L : Type} [CommRing T] [CommRing S] [CommRing M] [CommRing L] [IsDomain L] {p : ℕ} [Fact p.Prime]
    (hp : (p : L) = 0) (α : T →+* M) (sW : S →+* T) (σ : S →+* M) (hσ : ∀ y, α (sW y) = σ y) (s : T →+* L) (g : M →+* L)
    (hfg : ∀ y, s (sW y) = g (σ y)) (N : Ideal M) (hs : ∀ t, α t ∈ N → s t = 0) (hg : ∀ x ∈ N, g x = 0) {m : ℕ}
    (hfrob : ∀ x, ∃ y, x ^ p ^ m - σ y ∈ N) (t : T) : g (α t) = s t := by
  obtain ⟨y, hy⟩ := hfrob (α t)
  have h1 : s (t ^ p ^ m - sW y) = 0 := hs _ (by rwa [map_sub, map_pow, hσ])
  have h2 := hg _ hy
  rw [map_sub, map_pow, sub_eq_zero] at h1 h2
  exact frob_inj hp (by rw [h1, h2, hfg])

end ArtinGaloisProofs.SliceCompleteLocal
