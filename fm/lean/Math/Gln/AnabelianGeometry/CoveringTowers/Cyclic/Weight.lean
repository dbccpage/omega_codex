import Mathlib

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.Tower.Cyclic.Persistence

variable {S : Type} [CommRing S] (p : ℕ) (σ : S →+* S)

inductive HasWeight : ℕ → S → Prop
  | base (a : S) : HasWeight 0 a
  | dvd (k : ℕ) (a : S) : HasWeight k (p * a)
  | mono {k : ℕ} {t : S} : HasWeight (k + 1) t → HasWeight k t
  | add {k : ℕ} {t t' : S} : HasWeight k t → HasWeight k t' → HasWeight k (t + t')
  | mul {k l : ℕ} {t t' : S} : HasWeight k t → HasWeight l t' → HasWeight (k + l) (t * t')
  | sub {k : ℕ} {t : S} : HasWeight k t → HasWeight (k + 1) (σ t - t)

def weightIdeal (k : ℕ) : Ideal S where
  carrier := {t | HasWeight p σ k t}
  zero_mem' := by simpa using HasWeight.dvd (p := p) (σ := σ) k 0
  add_mem' := .add
  smul_mem' a _ h := by simpa using (HasWeight.base a).mul h

def difference : AddMonoid.End S := (σ.toAddMonoidHom - AddMonoidHom.id S : S →+ S)

theorem difference_apply (a : S) : difference σ a = σ a - a := rfl

variable {p σ}

theorem dvd_iterate_difference (hp : p.Prime) (hσ : ∀ a, σ^[p] a = a) (a : S) :
    (p : S) ∣ (difference σ)^[p] a := by
  obtain ⟨x, hx⟩ := (Commute.one_right (difference σ)).exists_add_pow_prime_eq hp
  have e : ⇑(difference σ + 1) = σ := funext fun a => sub_add_cancel (σ a) a
  rw [one_pow] at hx
  have h : (⇑(difference σ + 1))^[p] a = (difference σ)^[p] a + a + p • difference σ (x a) :=
    DFunLike.congr_fun hx a
  rw [e, hσ, nsmul_eq_mul] at h
  exact ⟨-difference σ (x a), by linear_combination -h⟩

theorem weightIdeal_le (hp : p.Prime) (hσ : ∀ a, σ^[p] a = a) {I : Ideal S} (hI : ∀ a, σ a - a ∈ I)
    (n : ℕ) : weightIdeal p σ (n * p) ≤ I ^ n ⊔ .span {(p : S)} := by
  let W (k : ℕ) (t : S) : Prop :=
    ∀ i n, n * p < k + i + p → (difference σ)^[i] t ∈ I ^ n ⊔ .span {(p : S)}
  have hsub {k t} (h : W k t) : W (k + 1) (σ t - t) := fun i n hn => h (i + 1) n (by omega)
  have hmap {k t} (h : W k t) : W k (σ t) := fun i n hn => by
    rw [← sub_add_cancel (σ t) t, iterate_map_add]
    exact add_mem (hsub h i n (by omega)) (h i n hn)
  have hmul (i : ℕ) : ∀ {k l t t'}, W k t → W l t' → ∀ n, n * p < k + l + i + p →
      (difference σ)^[i] (t * t') ∈ I ^ n ⊔ .span {(p : S)} := by
    induction i with
    | zero =>
      intro k l t t' h h' n hn
      have ceil (k : ℕ) : ∃ a, k ≤ a * p ∧ a * p < k + p := by
        have := Nat.div_add_mod' (k + p - 1) p
        have := Nat.mod_lt (k + p - 1) hp.pos
        exact ⟨(k + p - 1) / p, by omega, by omega⟩
      obtain ⟨a, ha, ha'⟩ := ceil k
      obtain ⟨b, hb, hb'⟩ := ceil l
      have hab : n ≤ a + b := by by_contra! c; nlinarith
      refine (?_ : _ ≤ I ^ n ⊔ .span {(p : S)}) (Ideal.mul_mem_mul (h 0 a ha') (h' 0 b hb'))
      rw [Ideal.sup_mul, Ideal.mul_sup, ← pow_add]
      exact sup_le (sup_le_sup (Ideal.pow_le_pow_right hab) (Ideal.mul_le_inf.trans inf_le_right))
        (le_sup_of_le_right (Ideal.mul_le_inf.trans inf_le_left))
    | succ i ih =>
      intro k l t t' h h' n hn
      have e : difference σ (t * t') = (σ t - t) * σ t' + t * (σ t' - t') := by
        rw [difference_apply, map_mul]; ring
      rw [Function.iterate_succ_apply, e, iterate_map_add]
      exact add_mem (ih (hsub h) (hmap h') n (by omega)) (ih h (hsub h') n (by omega))
  have key {k t} (h : HasWeight p σ k t) : W k t := by
    induction h with
    | base a =>
      rintro i (_ | _ | n) hn
      · simp
      · obtain ⟨i, rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
        rw [Function.iterate_succ_apply', zero_add, pow_one]
        exact Ideal.mem_sup_left (hI _)
      · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le (by nlinarith : p ≤ i)
        rw [Function.iterate_add_apply]
        exact Ideal.mem_sup_right (Ideal.mem_span_singleton.2 (dvd_iterate_difference hp hσ _))
    | dvd k a =>
      intro i n _
      rw [← nsmul_eq_mul, iterate_map_nsmul, nsmul_eq_mul]
      exact Ideal.mem_sup_right (Ideal.mem_span_singleton.2 (dvd_mul_right _ _))
    | mono _ h => exact fun i n hn => h i n (by omega)
    | add _ _ h h' =>
      intro i n hn
      rw [iterate_map_add]
      exact add_mem (h i n hn) (h' i n hn)
    | mul _ _ h h' => exact fun i => hmul i h h'
    | sub _ h => exact hsub h
  exact fun t ht => key ht 0 n (by have := hp.pos; omega)

variable {M : Type} [AddCommGroup M] [Module S M]

variable (p σ M) in
def filtration (k : ℕ) : Submodule S M := weightIdeal p σ k • ⊤

theorem filtration_succ_le (k : ℕ) : filtration p σ M (k + 1) ≤ filtration p σ M k :=
  Submodule.smul_mono_left fun _ => HasWeight.mono

theorem HasWeight.smul_mem {k : ℕ} {t : S} (h : HasWeight p σ k t) (m : M) :
    t • m ∈ filtration p σ M k :=
  Submodule.smul_mem_smul h trivial

theorem HasWeight.smul_mem_add {k l n : ℕ} {t : S} (h : HasWeight p σ k t) {m : M}
    (hm : m ∈ filtration p σ M l) (hn : k + l = n) : t • m ∈ filtration p σ M n := by
  subst hn
  refine Submodule.smul_induction_on hm (fun a ha x _ => ?_) fun x y hx hy => ?_
  · rw [smul_smul]; exact (h.mul ha).smul_mem x
  · rw [smul_add]; exact add_mem hx hy

theorem map_mem_filtration {k l n : ℕ} (f : Module.End S M) (h : ∀ m, f m ∈ filtration p σ M k) {m : M}
    (hm : m ∈ filtration p σ M l) (hn : l + k = n) : f m ∈ filtration p σ M n := by
  refine Submodule.smul_induction_on hm (fun a ha x _ => ?_) fun x y hx hy => ?_
  · rw [map_smul]; exact HasWeight.smul_mem_add ha (h x) hn
  · rw [map_add]; exact add_mem hx hy

variable (p σ) in
structure Approximates (φ : M ≃+ M) (R : Subring (Module.End S M)) (Z : Submonoid S) : Prop where
  semilinear : ∀ (a : S) m, φ (a • m) = σ a • φ m
  commute : ∀ z ∈ R, ∀ m, φ (z m) = z (φ m)
  fixed : ∀ s ∈ Z, σ s = s
  smul_mem : ∀ s ∈ Z, ∀ z ∈ R, s • z ∈ R
  scalar : ∀ a : S, ∃ z ∈ R, ∃ s ∈ Z, ∀ m, z m - s • a • m ∈ filtration p σ M 1
  deck : ∃ z ∈ R, ∃ s ∈ Z, ∀ m, z m - s • φ m ∈ filtration p σ M 1
  inverse : ∃ z ∈ R, ∃ s ∈ Z, ∀ m, z (φ m) - s • m ∈ filtration p σ M 1

variable {φ : M ≃+ M} {R : Subring (Module.End S M)} {Z : Submonoid S}

theorem Approximates.of_hasWeight (A : Approximates p σ φ R Z) {k : ℕ} {t : S}
    (h : HasWeight p σ k t) : ∃ z ∈ R, ∃ s ∈ Z, ∀ m, z m - s • t • m ∈ filtration p σ M (k + 1) := by
  induction h with
  | base a => exact A.scalar a
  | dvd k a =>
    exact ⟨0, zero_mem _, 1, one_mem _, fun m => by simpa using (HasWeight.dvd (k + 1) a).smul_mem m⟩
  | mono ht _ => exact ⟨0, zero_mem _, 1, one_mem _, fun m => by simpa using ht.smul_mem m⟩
  | add _ _ h h' =>
    obtain ⟨z, hz, s, hs, h⟩ := h
    obtain ⟨z', hz', s', hs', h'⟩ := h'
    refine ⟨s' • z + s • z', add_mem (A.smul_mem _ hs' _ hz) (A.smul_mem _ hs _ hz'), s * s',
      mul_mem hs hs', fun m => ?_⟩
    convert add_mem (Submodule.smul_mem _ s' (h m)) (Submodule.smul_mem _ s (h' m)) using 1
    simp only [LinearMap.add_apply, LinearMap.smul_apply]
    module
  | @mul k l t t' ht ht' h h' =>
    obtain ⟨z, hz, s, hs, h⟩ := h
    obtain ⟨z', hz', s', hs', h'⟩ := h'
    refine ⟨z * z', mul_mem hz hz', s * s', mul_mem hs hs', fun m => ?_⟩
    have hm : z' m ∈ filtration p σ M l := by
      simpa using add_mem (filtration_succ_le l (h' m)) (Submodule.smul_mem _ s' (ht'.smul_mem m))
    convert add_mem (map_mem_filtration (n := k + l + 1) (z - s • t • 1) h hm (by omega))
      (Submodule.smul_mem _ s (ht.smul_mem_add (h' m) rfl)) using 1
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.mul_apply, Module.End.one_apply]
    module
  | @sub k t ht h =>
    obtain ⟨z, hz, s, hs, h⟩ := h
    obtain ⟨w, hw, u, hu, hφ⟩ := A.deck
    obtain ⟨w', hw', u', hu', hφ'⟩ := A.inverse
    have raise {m : M} (hm : m ∈ filtration p σ M (k + 1)) :
        w m - u • φ m ∈ filtration p σ M (k + 1 + 1) := by
      refine Submodule.smul_induction_on hm (fun a ha x _ => ?_) fun x y hx hy => ?_
      · convert sub_mem (HasWeight.smul_mem_add ha (hφ x) rfl)
          ((HasWeight.sub ha).smul_mem (u • φ x)) using 1
        rw [map_smul, A.semilinear]
        module
      · convert add_mem hx hy using 1
        rw [map_add, map_add]
        module
    refine ⟨(z * w - w * z) * w', mul_mem (sub_mem (mul_mem hz hw) (mul_mem hw hz)) hw', s * u * u',
      mul_mem (mul_mem hs hu) hu', fun m => ?_⟩
    convert add_mem (sub_mem
      (map_mem_filtration (n := k + 1 + 1) (z - s • t • 1) h (hφ (w' m)) (by omega)) (raise (h (w' m))))
      (Submodule.smul_mem _ (s * u) (ht.sub.smul_mem_add (hφ' m) rfl)) using 1
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.mul_apply, Module.End.one_apply,
      map_sub, map_smul, A.semilinear, A.commute z hz, A.commute w' hw', A.fixed s hs]
    module

theorem Approximates.dense (A : Approximates p σ φ R Z) {ι : Type} [Fintype ι] {v : ι → M}
    (hv : ∀ n : ι → M, ∃ z ∈ R, ∃ s ∈ Z, ∀ l, z (v l) - s • n l ∈ filtration p σ M 1) (k : ℕ)
    (n : ι → M) : ∃ z ∈ R, ∃ s ∈ Z, ∀ l, z (v l) - s • n l ∈ filtration p σ M k := by
  classical
  induction k with
  | zero => exact ⟨0, zero_mem _, 1, one_mem _, fun l => by
      simpa using (HasWeight.base (p := p) (σ := σ) 1).smul_mem (n l)⟩
  | succ k ih =>
    let G : AddSubmonoid (ι → M) :=
      { carrier := {n | ∃ z ∈ R, ∃ s ∈ Z, ∀ l, z (v l) - s • n l ∈ filtration p σ M (k + 1)}
        zero_mem' := ⟨0, zero_mem _, 1, one_mem _, by simp⟩
        add_mem' := by
          rintro n n' ⟨z, hz, s, hs, h⟩ ⟨z', hz', s', hs', h'⟩
          refine ⟨s' • z + s • z', add_mem (A.smul_mem _ hs' _ hz) (A.smul_mem _ hs _ hz'), s * s',
            mul_mem hs hs', fun l => ?_⟩
          convert add_mem (Submodule.smul_mem _ s' (h l)) (Submodule.smul_mem _ s (h' l)) using 1
          simp only [LinearMap.add_apply, LinearMap.smul_apply, Pi.add_apply]
          module }
    have hsmul {t : S} (ht : HasWeight p σ k t) (n : ι → M) : t • n ∈ G := by
      obtain ⟨z, hz, s, hs, h⟩ := A.of_hasWeight ht
      obtain ⟨z', hz', s', hs', h'⟩ := hv n
      refine ⟨z * z', mul_mem hz hz', s * s', mul_mem hs hs', fun l => ?_⟩
      convert add_mem (h (z' (v l))) (Submodule.smul_mem _ s (ht.smul_mem_add (h' l) rfl)) using 1
      simp only [Module.End.mul_apply, Pi.smul_apply]
      module
    have hG (n : ι → M) (hn : ∀ l, n l ∈ filtration p σ M k) : n ∈ G := by
      rw [← Finset.univ_sum_single n]
      refine sum_mem fun l _ =>
        Submodule.smul_induction_on (hn l) (fun t ht x _ => ?_) fun x y hx hy => ?_
      · rw [Pi.single_smul]; exact hsmul ht _
      · rw [Pi.single_add]; exact add_mem hx hy
    obtain ⟨z, hz, s, hs, h⟩ := ih
    obtain ⟨z', hz', s', hs', h'⟩ := hG _ h
    refine ⟨s' • z - z', sub_mem (A.smul_mem _ hs' _ hz) hz', s * s', mul_mem hs hs', fun l => ?_⟩
    convert neg_mem (h' l) using 1
    simp only [LinearMap.sub_apply, LinearMap.smul_apply]
    module

end MainClauses.AnabelianReciprocity.Tower.Cyclic.Persistence
