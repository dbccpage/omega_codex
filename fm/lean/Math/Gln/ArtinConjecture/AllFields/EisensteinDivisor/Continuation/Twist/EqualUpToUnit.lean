import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Theorems.Defs
namespace ArtinAllFields.EisensteinContinuation₃.TrivialisationTwist
open IsLocalRing RingTheory.Sequence
variable {Λ R U : Type} [CommRing Λ] [CommRing R]

theorem mem1 {I : Ideal R} {x z : R} (h : x ∈ I) (a : R) (e : z = a * x) : z ∈ I := e ▸ I.mul_mem_left _ h
theorem mem2 {I : Ideal R} {x y z : R} (h : x ∈ I) (h' : y ∈ I) (a b : R) (e : z = a * x + b * y) : z ∈ I :=
  e ▸ I.add_mem (I.mul_mem_left _ h) (I.mul_mem_left _ h')

def Rel (ι : Λ →+* R) (I : Ideal R) (𝔤 : Ideal Λ) (x y : R) : Prop :=
  ∃ s ∉ 𝔤, ∃ s' ∉ 𝔤, ι s * x - ι s' * y ∈ I

namespace Rel
variable {ι : Λ →+* R} {I I' : Ideal R} {𝔤 𝔶 : Ideal Λ} {x y z w : R}

theorem symm (h : Rel ι I 𝔤 x y) : Rel ι I 𝔤 y x :=
  let ⟨s, hs, t, ht, h⟩ := h; ⟨t, ht, s, hs, mem1 h (-1) (by ring)⟩

theorem mono (h : Rel ι I 𝔶 x y) (le : 𝔤 ≤ 𝔶) (le' : I ≤ I') : Rel ι I' 𝔤 x y :=
  let ⟨s, hs, t, ht, h⟩ := h; ⟨s, fun e => hs (le e), t, fun e => ht (le e), le' h⟩

variable [P : 𝔤.IsPrime]

theorem of_sub (h : x - y ∈ I) : Rel ι I 𝔤 x y := ⟨1, P.one_notMem, 1, P.one_notMem, by simpa⟩
theorem refl (x : R) : Rel ι I 𝔤 x x := of_sub (by simp)

theorem trans (h : Rel ι I 𝔤 x y) (h' : Rel ι I 𝔤 y z) : Rel ι I 𝔤 x z := by
  obtain ⟨s, hs, t, ht, h⟩ := h
  obtain ⟨s', hs', t', ht', h'⟩ := h'
  exact ⟨_, P.mul_notMem hs hs', _, P.mul_notMem ht ht', mem2 h h' (ι s') (ι t) (by simp only [map_mul]; ring)⟩

theorem mul (h : Rel ι I 𝔤 x y) (h' : Rel ι I 𝔤 z w) : Rel ι I 𝔤 (x * z) (y * w) := by
  obtain ⟨s, hs, t, ht, h⟩ := h
  obtain ⟨s', hs', t', ht', h'⟩ := h'
  exact ⟨_, P.mul_notMem hs hs', _, P.mul_notMem ht ht',
    mem2 h h' (ι s' * z) (ι t * y) (by simp only [map_mul]; ring)⟩

theorem pow (h : Rel ι I 𝔤 x y) (n : ℕ) : Rel ι I 𝔤 (x ^ n) (y ^ n) := by
  induction n with
  | zero => simpa using refl (1 : R)
  | succ n ih => simpa only [pow_succ] using ih.mul h

theorem scale (h : Rel ι I 𝔤 x y) (c : R) (e : z = c * x) (e' : w = c * y) : Rel ι I 𝔤 z w :=
  e ▸ e' ▸ (refl c).mul h

end Rel

theorem exists_dL_notMem_of_eis_good {S : Eis Λ U} {𝔤 : Ideal Λ} (h : S.Good 𝔤) : ∃ a, S.dL a ∉ 𝔤 := by
  by_contra! H
  obtain ⟨a, b, h⟩ := h.indep
  exact h (sub_mem (𝔤.mul_mem_right _ (H a)) (𝔤.mul_mem_right _ (H b)))

theorem exists_local [IsDomain R] {p : ℕ} (hp : Prime (p : R)) :
    ∃ (O : Type) (_ : CommRing O) (_ : IsDomain O) (j : R →+* O), Prime (p : O) ∧
      (∀ z : O, ¬ (p : O) ∣ z → IsUnit z) ∧ (∀ (k : ℕ) x, (p : O) ^ k ∣ j x ↔ (p : R) ^ k ∣ x) ∧
      ∀ z : O, ∃ c c', ¬ (p : R) ∣ c ∧ z * j c = j c' := by
  let P := Ideal.span {(p : R)}
  have : P.IsPrime := (Ideal.span_singleton_prime hp.ne_zero).2 hp
  let O := Localization.AtPrime P
  have inj : Function.Injective (algebraMap R O) := IsLocalization.injective O P.primeCompl_le_nonZeroDivisors
  have max : maximalIdeal O = Ideal.span {(p : O)} := by
    rw [← Localization.AtPrime.map_eq_maximalIdeal]
    exact (Ideal.map_span _ _).trans (by rw [Set.image_singleton, map_natCast])
  have surj (z : O) : ∃ c c', ¬ (p : R) ∣ c ∧ z * algebraMap R O c = algebraMap R O c' := by
    obtain ⟨⟨a, b⟩, h⟩ := IsLocalization.surj P.primeCompl z
    exact ⟨b, a, fun e => b.2 (Ideal.mem_span_singleton.2 e), h⟩
  refine ⟨O, inferInstance, inferInstance, algebraMap R O, ?_, fun z hz => ?_, fun k x => ⟨?_, fun h => ?_⟩, surj⟩
  · rw [← Ideal.span_singleton_prime, ← max]
    · infer_instance
    · exact fun e => hp.ne_zero (inj (by simpa using e))
  · rwa [← Ideal.mem_span_singleton, ← max, notMem_maximalIdeal] at hz
  · rintro ⟨z, hz⟩
    obtain ⟨c, c', hc, e⟩ := surj z
    refine hp.pow_dvd_of_dvd_mul_right k hc ⟨c', inj ?_⟩
    simp [hz, ← e, mul_assoc]
  · simpa using map_dvd (algebraMap R O) h

theorem memAt_of_flat [IsLocalRing R] {χ : Λ →+* R} (flat : χ.Flat) {I : Ideal Λ} {x : Λ}
    (h : χ x ∈ I.map χ) : MemAt ((maximalIdeal R).comap χ) I x := by
  let P := (maximalIdeal R).comap χ
  let A := Localization.AtPrime P
  let _ := χ.toAlgebra
  have : Module.Flat Λ R := flat
  let f : A →+* R := IsLocalization.lift (M := P.primeCompl) (g := χ) fun y => notMem_maximalIdeal.1 y.2
  have hf (x) : f (algebraMap Λ A x) = χ x := IsLocalization.lift_eq _ _
  let _ := f.toAlgebra
  have : IsScalarTower Λ A R := .of_algebraMap_eq fun x => (hf x).symm
  have : Module.Flat A R := (Module.flat_iff_of_isLocalization A P.primeCompl R).2 ‹_›
  have : IsLocalHom (algebraMap A R) := ⟨fun z hz => by
    obtain ⟨⟨a, b⟩, h⟩ := IsLocalization.surj P.primeCompl z
    have e := congrArg f h
    rw [map_mul, hf, hf] at e
    have : IsUnit (χ a) := e ▸ IsUnit.mul hz (notMem_maximalIdeal.1 b.2)
    have := IsLocalization.map_units A (⟨a, notMem_maximalIdeal.2 this⟩ : P.primeCompl)
    exact isUnit_of_dvd_unit ⟨_, h.symm⟩ this⟩
  have : Module.FaithfullyFlat A R := .of_flat_of_isLocalHom
  refine (IsLocalization.algebraMap_mem_map_algebraMap_iff P.primeCompl A I x).1 ?_
  rw [← Ideal.comap_map_eq_self_of_faithfullyFlat (B := R) (I.map (algebraMap Λ A)), Ideal.mem_comap,
    Ideal.map_map, ← IsScalarTower.algebraMap_eq, ← IsScalarTower.algebraMap_apply]
  exact h

theorem regular_three {a b c : R} (h : IsWeaklyRegular R [a, b, c]) :
    (∀ x, a * x = 0 → x = 0) ∧ (∀ x y, b * x = a * y → a ∣ x) ∧
      ∀ x y z, y * a + z * b = c * x → ∃ y z, y * a + z * b = x := by
  have H (i) (hi : i < [a, b, c].length) (x : R) (hx : [a, b, c][i] * x ∈ Ideal.ofList ([a, b, c].take i)) :
      x ∈ Ideal.ofList ([a, b, c].take i) := by
    have := (isSMulRegular_quotient_iff_mem_of_smul_mem _ _).1 (h.regular_mod_prev i hi) x
    simp only [smul_eq_mul, Ideal.mul_top] at this
    exact this hx
  have e : Ideal.ofList ([a, b, c].take 2) = Ideal.span {a, b} := by simp [Ideal.span_insert]
  refine ⟨by simpa using H 0 (by simp), fun x y e => ?_, fun x y z h => ?_⟩
  · exact (by simpa [Ideal.mem_span_singleton] using H 1 (by simp) x : a ∣ b * x → a ∣ x) ⟨y, e⟩
  · have := H 2 (by simp) x
    rw [e, Ideal.mem_span_pair, Ideal.mem_span_pair] at this
    exact this ⟨y, z, h⟩

theorem scalar [IsDomain R] {p q : ℕ} (pr : p.Prime) (odd : p ≠ 2) (hp : Prime (p : R))
    (hq : ∃ n, q = p ^ (n + 1)) {g : U → U} (ord : ∀ a, g^[p] a = a) {y : U → R} {l : R} {a e u : U}
    (ha : IsUnit (y a)) (eq : ∀ a, (p * q : R) ∣ y a - l * y (g a))
    (coc : (p * q : R) ∣ y (g e) - y e - q * y u) : ∃ μ, l = 1 + q * μ ∧ (p : R) ∣ μ * y e + y u := by
  obtain ⟨n, rfl⟩ := hq
  push_cast at *
  have it (m : ℕ) : (p * p ^ (n + 1) : R) ∣ l ^ m * y (g^[m] a) - y a := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      exact (ih.sub ((eq (g^[m] a)).mul_left (l ^ m))).trans (dvd_of_eq (by ring))
  have h1 := it p
  rw [ord, ← sub_one_mul, ha.dvd_mul_right] at h1
  have h2 : (p : R) ∣ l - 1 := by
    obtain ⟨r, hr⟩ := exists_add_pow_prime_eq pr (l - 1) 1
    obtain ⟨c, hc⟩ := dvd_of_mul_right_dvd h1
    rw [sub_add_cancel, one_pow] at hr
    exact hp.dvd_of_dvd_pow (n := p) ⟨c - (l - 1) * r, by linear_combination hc - hr⟩
  have h3 := emultiplicity_pow_prime_sub_pow_prime hp (pr.odd_of_ne_two odd) h2
    fun h => hp.not_dvd_one (by simpa using h.sub h2)
  rw [one_pow] at h3
  rw [← pow_succ', pow_dvd_iff_le_emultiplicity, h3, Nat.cast_succ,
    ENat.add_le_add_iff_right ENat.one_ne_top, ← pow_dvd_iff_le_emultiplicity] at h1
  obtain ⟨μ, hμ⟩ := h1
  obtain rfl := eq_add_of_sub_eq' hμ
  obtain ⟨b, hb⟩ := eq e
  obtain ⟨c, hc⟩ := coc
  refine ⟨μ, rfl, -b - (1 + p ^ (n + 1) * μ) * c - p ^ n * μ * y u,
    mul_left_cancel₀ (pow_ne_zero (n + 1) hp.ne_zero) ?_⟩
  linear_combination -hb - (1 + p ^ (n + 1) * μ) * hc

end ArtinAllFields.EisensteinContinuation₃.TrivialisationTwist
