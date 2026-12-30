import Mathlib
namespace ArtinAllFields.GammaSpaceModel.Witt

variable {Λ : Type} [CommRing Λ] {p : ℕ} [hp : Fact p.Prime]
variable {A B C D : Type} [AddCommGroup A] [Module Λ A] [AddCommGroup B] [Module Λ B] [AddCommGroup C] [Module Λ C]
  [AddCommGroup D] [Module Λ D]

variable (Λ A) in
def Red : Prop := ∀ J : Ideal Λ, J.IsRadical → ∀ (f : Λ) (y : A), f • f • y ∈ J • (⊤ : Submodule Λ A) → f • y ∈ J • (⊤ : Submodule Λ A)

theorem map_mem {J : Ideal Λ} (f : A →ₗ[Λ] B) {x : A} (h : x ∈ J • (⊤ : Submodule Λ A)) : f x ∈ J • (⊤ : Submodule Λ B) :=
  Submodule.smul_top_le_comap_smul_top J f h

theorem mem_mono {J I : Ideal Λ} (h : J ≤ I) {x : A} (hx : x ∈ J • (⊤ : Submodule Λ A)) : x ∈ I • (⊤ : Submodule Λ A) :=
  Submodule.smul_mono_left h hx

theorem Red.self : Red Λ Λ := fun J hJ f y h => by
  simp only [smul_eq_mul, Ideal.mul_top] at h ⊢
  exact hJ ⟨2, by convert J.mul_mem_right y h using 1; ring⟩

theorem Red.finsupp (h : Red Λ A) (ι : Type) : Red Λ (ι →₀ A) := fun J hJ f y hy => by
  rw [← Finsupp.sum_single (f • y)]
  exact Submodule.sum_mem _ fun i _ => map_mem (Finsupp.lsingle i) (h J hJ f (y i) (map_mem (Finsupp.lapply i) hy))

theorem Red.projective [Module.Projective Λ A] : Red Λ A := fun J hJ f y hy => by
  obtain ⟨s, hs⟩ := Module.projective_def.1 ‹Module.Projective Λ A›
  have := map_mem (Finsupp.linearCombination Λ id) (Red.self.finsupp A J hJ f (s y) (by simpa using map_mem s hy))
  rwa [map_smul, hs] at this

def Kills (I J : Ideal Λ) (f : A →ₗ[Λ] B) (g : B →ₗ[Λ] C) : Prop :=
  ∀ a ∈ I, ∀ x, g x ∈ J • (⊤ : Submodule Λ C) → ∃ y, a • x - f y ∈ J • (⊤ : Submodule Λ B)

def Acyc (I J : Ideal Λ) (f : A →ₗ[Λ] B) (g : B →ₗ[Λ] C) : Prop :=
  ∀ x ∈ I • (⊤ : Submodule Λ B), g x ∈ J • (⊤ : Submodule Λ C) → ∃ y ∈ I • (⊤ : Submodule Λ A), x - f y ∈ J • (⊤ : Submodule Λ B)

variable (p) in
structure Perf (J : Ideal Λ) : Prop where
  rad : J.IsRadical
  mem : (p : Λ) ∈ J
  root : ∀ x : Λ, ∃ y, x - y ^ p ∈ J

variable {I J K : Ideal Λ} {f : A →ₗ[Λ] B} {g : B →ₗ[Λ] C}

omit hp in
theorem Perf.mono (h : Perf p J) (le : J ≤ I) (hI : I.IsRadical) : Perf p I :=
  ⟨hI, le h.mem, fun x => (h.root x).imp fun _ e => le e⟩

omit hp in
theorem Perf.roots (h : Perf p J) (k : ℕ) (x : Λ) : ∃ y, x - y ^ p ^ k ∈ J := by
  simp_rw [← Ideal.Quotient.eq]
  induction k with
  | zero => exact ⟨x, by simp⟩
  | succ k ih =>
    obtain ⟨y, hy⟩ := ih
    obtain ⟨z, hz⟩ := h.root y
    exact ⟨z, by rw [hy, map_pow, Ideal.Quotient.eq.2 hz, ← map_pow, ← pow_mul, ← pow_succ']⟩

theorem Perf.sub_mem (h : Perf p J) (k : ℕ) {x y : Λ} (e : x ^ p ^ k - y ^ p ^ k ∈ J) : x - y ∈ J := by
  obtain ⟨r, hr⟩ := exists_add_pow_prime_pow_eq hp.out (x - y) y k
  rw [sub_add_cancel] at hr
  refine h.rad ⟨p ^ k, ?_⟩
  convert J.sub_mem e (J.mul_mem_right ((x - y) * y * r) h.mem) using 1
  rw [hr]; ring

theorem Perf.eventually (h : Perf p J) (a : Λ) {x : B} (hx : x ∈ (J ⊔ Ideal.span {a}).radical • (⊤ : Submodule Λ B)) :
    ∀ᶠ k in Filter.atTop, ∀ b, a - b ^ p ^ (k + 2) ∈ J → ∃ y, x - b ^ 3 • y ∈ J • (⊤ : Submodule Λ B) := by
  refine Submodule.smul_induction_on hx ?_ ?_
  · rintro r ⟨n, hn⟩ m -
    filter_upwards [Filter.eventually_ge_atTop n] with k hk b hb
    have h1 := Ideal.pow_mem_of_pow_mem _ hn (hk.trans (Nat.lt_pow_self hp.out.one_lt).le)
    rw [sup_comm, Ideal.mem_span_singleton_sup] at h1
    obtain ⟨l, j, hj, e⟩ := h1
    obtain ⟨u, hu⟩ := h.roots k l
    obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le (show 3 ≤ p ^ 2 by nlinarith [hp.out.two_le])
    have h2 : r - b ^ p ^ 2 * u ∈ J := h.sub_mem k <| by
      convert J.add_mem hj (J.add_mem (J.mul_mem_left l hb) (J.mul_mem_left (b ^ p ^ (k + 2)) hu)) using 1
      rw [← e]; ring
    refine ⟨(b ^ t * u) • m, ?_⟩
    rw [smul_smul, ← sub_smul, ← mul_assoc, ← pow_add, ← ht]
    exact Submodule.smul_mem_smul h2 trivial
  · intro x y hx hy
    filter_upwards [hx, hy] with k hx hy b hb
    obtain ⟨u, hu⟩ := hx b hb
    obtain ⟨v, hv⟩ := hy b hb
    exact ⟨u + v, by convert add_mem hu hv using 1; module⟩

theorem Kills.step (k : Kills I J f g) (h : Perf p J) (hI : I.IsRadical) (le : J ≤ I) (hC : Red Λ C) {a : Λ} (ha : a ∈ I) :
    Acyc (J ⊔ Ideal.span {a}).radical J f g := by
  intro x hx gx
  obtain ⟨n, hn⟩ := (h.eventually a hx).exists
  obtain ⟨b, hb⟩ := h.roots (n + 2) a
  obtain ⟨y, hy⟩ := hn b hb
  have b1 : b ∈ (J ⊔ Ideal.span {a}).radical := ⟨p ^ (n + 2), by
    simpa using (J ⊔ Ideal.span {a}).sub_mem (Ideal.mem_sup_right (Ideal.mem_span_singleton_self a)) (Ideal.mem_sup_left hb)⟩
  have b2 : b ∈ I := hI ⟨p ^ (n + 2), by simpa using I.sub_mem ha (le hb)⟩
  have c1 : b • g y ∈ J • (⊤ : Submodule Λ C) := hC J h.rad _ _ <| hC J h.rad _ _ <| by
    convert sub_mem gx (map_mem g hy) using 1
    simp only [map_sub, map_smul]; module
  obtain ⟨w, hw⟩ := k b b2 (b • y) (by rwa [map_smul])
  refine ⟨b • w, Submodule.smul_mem_smul b1 trivial, ?_⟩
  convert add_mem hy (Submodule.smul_mem _ b hw) using 1
  simp only [map_smul]; module

theorem Acyc.trans (h : Acyc I K f g) (h' : Acyc K J f g) (le : K ≤ I) (le' : J ≤ K) (dd : ∀ x, g (f x) = 0) : Acyc I J f g := by
  intro x hx gx
  obtain ⟨y, hy, e⟩ := h x hx (mem_mono le' gx)
  obtain ⟨z, hz, e⟩ := h' _ e (by simpa [dd] using gx)
  exact ⟨y + z, add_mem hy (mem_mono le hz), by rwa [map_add, ← sub_sub]⟩

theorem Kills.transfer {e : C →ₗ[Λ] D} (k : Kills I J f g) (h : Acyc K J g e) (le : J ≤ K) (dd : ∀ x, e (g x) = 0) :
    Kills I K f g := by
  intro a ha x gx
  obtain ⟨y, hy, e⟩ := h _ gx (by simp [dd])
  obtain ⟨z, hz⟩ := k a ha (x - y) (by rwa [map_sub])
  exact ⟨z, by convert add_mem (mem_mono le hz) (Submodule.smul_mem _ a hy) using 1; module⟩

theorem radical_induction (Q : Ideal Λ → Prop) (hJ : J.IsRadical) (hI : I.IsRadical) (le : J ≤ I) (h0 : Q J)
    (hs : ∀ K, K.IsRadical → J ≤ K → K ≤ I → Q K → ∀ a ∈ I, Q (K ⊔ Ideal.span {a}).radical)
    {x : B} (hx : x ∈ I • (⊤ : Submodule Λ B)) : ∃ K ≤ I, Q K ∧ x ∈ K • (⊤ : Submodule Λ B) := by
  suffices ∀ K, K.IsRadical → J ≤ K → K ≤ I → Q K → ∃ K' ≤ I, K'.IsRadical ∧ K ≤ K' ∧ Q K' ∧ x ∈ K' • (⊤ : Submodule Λ B) by
    obtain ⟨K, a, -, -, b⟩ := this J hJ le_rfl le h0
    exact ⟨K, a, b⟩
  refine Submodule.smul_induction_on hx ?_ ?_
  · intro a ha m _ K r l l' q
    exact ⟨_, hI.radical_le_iff.2 (sup_le l' ((Ideal.span_singleton_le_iff_mem _).2 ha)), Ideal.radical_isRadical _,
      le_sup_left.trans Ideal.le_radical, hs K r l l' q a ha,
      Submodule.smul_mem_smul (Ideal.le_radical (Ideal.mem_sup_right (Ideal.mem_span_singleton_self a))) trivial⟩
  · intro x y hx hy K r l l' q
    obtain ⟨K1, a1, r1, l1, q1, m1⟩ := hx K r l l' q
    obtain ⟨K2, a2, r2, l2, q2, m2⟩ := hy K1 r1 (l.trans l1) a1 q1
    exact ⟨K2, a2, r2, l1.trans l2, q2, add_mem (mem_mono l2 m1) m2⟩

theorem Acyc.refl : Acyc J J f g := fun x hx _ => ⟨0, zero_mem _, by simpa using hx⟩

theorem Kills.acyc {d : A →ₗ[Λ] A} (k : Kills I J d d) (h : Perf p J) (hI : I.IsRadical) (le : J ≤ I) (hA : Red Λ A)
    (dd : ∀ x, d (d x) = 0) : Acyc I J d d := by
  intro x hx gx
  obtain ⟨K, l, q, m⟩ := radical_induction (fun K => Acyc K J d d) h.rad hI le .refl (fun K r l l' q a ha =>
    ((k.transfer q l dd).step (h.mono l r) hI l' hA ha).trans q (le_sup_left.trans Ideal.le_radical) l dd) hx
  obtain ⟨y, hy, e⟩ := q x m gx
  exact ⟨y, mem_mono l hy, e⟩

theorem acyc_of_kills {L : ℕ → Type} [∀ n, AddCommGroup (L n)] [∀ n, Module Λ (L n)] (d : ∀ n, L (n + 1) →ₗ[Λ] L n)
    (h : Perf p J) (hI : I.IsRadical) (le : J ≤ I) (hL : ∀ n, Red Λ (L n)) (dd : ∀ n x, d n (d (n + 1) x) = 0)
    (k0 : Kills I J (d 0) (0 : L 0 →ₗ[Λ] L 0)) (k : ∀ n, Kills I J (d (n + 1)) (d n)) :
    Acyc I J (d 0) (0 : L 0 →ₗ[Λ] L 0) ∧ ∀ n, Acyc I J (d (n + 1)) (d n) := by
  have key := fun n (x : L n) => radical_induction (x := x)
    (fun K => Acyc K J (d 0) (0 : L 0 →ₗ[Λ] L 0) ∧ ∀ n, Acyc K J (d (n + 1)) (d n)) h.rad hI le ⟨.refl, fun _ => .refl⟩
    (fun K r l l' q a ha => by
      have l2 : K ≤ (K ⊔ Ideal.span {a}).radical := le_sup_left.trans Ideal.le_radical
      refine ⟨(Kills.step ?_ (h.mono l r) hI l' (hL _) ha).trans q.1 l2 l fun _ => rfl,
        fun n => (Kills.step ?_ (h.mono l r) hI l' (hL _) ha).trans (q.2 n) l2 l (dd n)⟩
      · exact fun a ha x _ => (k0 a ha x (zero_mem _)).imp fun _ => mem_mono l
      · cases n with
        | zero => exact (k 0).transfer q.1 l fun _ => rfl
        | succ n => exact (k _).transfer (q.2 n) l (dd n))
  refine ⟨fun x hx gx => ?_, fun n x hx gx => ?_⟩
  · obtain ⟨K, l, q, m⟩ := key _ x hx
    obtain ⟨y, hy, e⟩ := q.1 x m gx
    exact ⟨y, mem_mono l hy, e⟩
  · obtain ⟨K, l, q, m⟩ := key _ x hx
    obtain ⟨y, hy, e⟩ := q.2 n x m gx
    exact ⟨y, mem_mono l hy, e⟩

theorem Red.algebra (S : Type) [CommRing S] [Algebra Λ S] [CharP S p] [PerfectRing S p] (root : ∀ x : Λ, ∃ y, y ^ p = x) :
    Red Λ S := by
  intro J hJ a y h
  have key {s : S} (hs : s ∈ J • (⊤ : Submodule Λ S)) : (frobeniusEquiv S p).symm s ∈ J • (⊤ : Submodule Λ S) := by
    refine Submodule.smul_induction_on hs (fun r hr m _ => ?_) fun x y hx hy => by rw [map_add]; exact add_mem hx hy
    obtain ⟨t, rfl⟩ := root r
    rw [Algebra.smul_def _ m, map_mul, map_pow, frobeniusEquiv_symm_pow, ← Algebra.smul_def]
    exact Submodule.smul_mem_smul (hJ ⟨p, hr⟩) trivial
  obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le hp.out.two_le
  rw [← frobeniusEquiv_symm_pow S p (a • y)]
  refine key ?_
  convert map_mem (LinearMap.mulRight Λ (y * (a • y) ^ t)) h using 1
  simp only [LinearMap.mulRight_apply, Algebra.smul_def, ht]; ring

end ArtinAllFields.GammaSpaceModel.Witt
