import Gln.ArtinConjecture.AllFields.Complexes.KroneckerClass.Euler.Prisms
noncomputable section
set_option linter.unusedSectionVars false
namespace ArtinAllFields.Kron.EulerLocalisation
open Finset
variable {N V V' B B' : Type} [AddCommGroup N] [AddAction N V] [AddCommGroup B] [AddCommGroup B'] (p : ℕ)

def nrm (g : V → V) : Module.End ℤ (List V → B) := ∑ i ∈ range p, pull g^[i]
def sh (i : ZMod p) : ZMod p := i + 1

def E : ℕ → (List (ZMod p) → B) →ₗ[ℤ] B
  | 0 => LinearMap.proj [0]
  | k + 1 => (E k ∘ₗ (pull (sh p) - .id) ∘ₗ cone 0) ∘ₗ nrm p (sh p) ∘ₗ cone 0

def O (k : ℕ) : (List (ZMod p) → B) →ₗ[ℤ] B := E p k ∘ₗ (pull (sh p) - .id) ∘ₗ cone 0

variable {p}
section
variable (g : V → V) (c : List V → B) (i : ℕ)
theorem nrm_apply : nrm p g c = ∑ i ∈ range p, pull g^[i] c := LinearMap.sum_apply _ _ _
@[simp] theorem pull_id : pull id c = c := by ext; simp [pull_apply]
theorem pull_succ : pull g^[i + 1] c = pull g (pull g^[i] c) := by ext; simp [pull_apply]
theorem pull_succ' : pull g^[i + 1] c = pull g^[i] (pull g c) := by rw [Function.iterate_succ']; ext; simp [pull_apply]

theorem pull_nrm {g : V → V} (h : g^[p] = id) (c : List V → B) : pull g (nrm p g c) = nrm p g c := by
  simp only [nrm_apply, map_sum, ← pull_succ]
  rw [← sub_eq_zero, ← sum_sub_distrib, sum_range_sub (fun i => pull g^[i] c), h]; simp

theorem nrm_pull {g : V → V} (h : g^[p] = id) (c : List V → B) : nrm p g (pull g c) = nrm p g c := by
  rw [← pull_nrm h c]; simp only [nrm_apply, map_sum, ← pull_succ, ← pull_succ']
end

theorem sh_per : (sh p)^[p] = id := by unfold sh; ext; simp

theorem E_succ (k) (c : List (ZMod p) → B) : E p (k + 1) c = O p k (nrm p (sh p) (cone 0 c)) := rfl
theorem O_apply (k) (c : List (ZMod p) → B) : O p k c = E p k (pull (sh p) (cone 0 c) - cone 0 c) := rfl

theorem map_E (f : B →+ B') (k) (c : List (ZMod p) → B) : f (E p k c) = E p k (fun s => f (c s)) := by
  induction k generalizing c with
  | zero => rfl
  | succ k ih =>
    rw [E_succ, E_succ, O_apply, O_apply, ih]
    congr 1; ext s
    simp [pull_apply, cone_apply, nrm_apply]

theorem E_D_aux {k} (h : ∀ c : List (ZMod p) → B, O p k (D c) = E p k (pull (sh p) c) - E p k c) (c : List (ZMod p) → B) :
    E p (k + 1) (D c) = O p k (nrm p (sh p) c) := by
  have : nrm p (sh p) (D (cone 0 c)) = D (nrm p (sh p) (cone 0 c)) := by simp only [nrm_apply, map_sum, D_pull]
  rw [E_succ, cone_D, map_sub, map_sub, this, h, pull_nrm sh_per, sub_self, sub_zero]

theorem O_D (k) (c : List (ZMod p) → B) : O p k (D c) = E p k (pull (sh p) c) - E p k c := by
  have key : ∀ k, (∀ c : List (ZMod p) → B, E p k (D (pull (sh p) c)) = E p k (D c)) →
      ∀ c : List (ZMod p) → B, O p k (D c) = E p k (pull (sh p) c) - E p k c := fun k h c => by
    simp only [O_apply, cone_D, map_sub, ← D_pull, h]; abel
  induction k generalizing c with
  | zero => exact key 0 (fun _ => rfl) c
  | succ k ih => exact key _ (fun c => by rw [E_D_aux ih, E_D_aux ih, nrm_pull sh_per]) c

theorem zig (hB : ∀ b : B, p • b = 0) {α β : List (ZMod p) → B} (h : D α = pull (sh p) β - β) (k) :
    E p k (nrm p (sh p) α) = E p (k + 1) (D β) := by
  have : ∀ i, E p k (pull (sh p)^[i] α) = (E p k α - O p k β) + O p k (pull (sh p)^[i] β) := fun i => by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pull_succ, ← eq_sub_iff_add_eq.1 (O_D k _), ih, D_pull, h, pull_succ', map_sub, map_sub]; abel
  simp only [E_D_aux (O_D k), nrm_apply, map_sum, this, sum_add_distrib, sum_const, card_range, hB, zero_add]

theorem E_D (hB : ∀ b : B, p • b = 0) {β : List (ZMod p) → B} (h0 : β [] = 0) (h : pull (sh p) β = β) : ∀ k, E p k (D β) = 0
  | 0 => (sub_zero _).trans h0
  | k + 1 => by rw [← zig hB (α := 0) (by simp [h]), map_zero, map_zero]

open Polynomial in
theorem exists_assoc (hp : p.Prime) {R : Type} [Ring R] [Algebra ℤ R] {z : R} (h : ∑ i ∈ range p, z ^ i = 0) :
    ∃ f g : ℤ[X], (z - 1) ^ (p - 1) = aeval z f * p ∧ p = aeval z g * (z - 1) ^ (p - 1) := by
  obtain ⟨r, hr⟩ := exists_add_pow_prime_eq hp (X - 1 : ℤ[X]) 1
  have p1 : p - 1 ≠ 0 := by have := hp.two_le; omega
  have e : ∑ i ∈ range p, (X : ℤ[X]) ^ i = (X - 1 : ℤ[X]) ^ (p - 1) + (p : ℤ[X]) * r := by
    refine mul_right_cancel₀ (b := X - 1) (X_sub_C_ne_zero 1) ?_
    rw [sub_add_cancel] at hr
    rw [geom_sum_mul, hr, add_mul, pow_sub_one_mul hp.ne_zero]; ring
  obtain ⟨u, hu⟩ : X - 1 ∣ 1 - r := by
    have := congrArg (eval 1) e
    refine (dvd_iff_isRoot (a := 1)).2 ?_
    simp [p1, hp.ne_zero] at this
    simp [this]
  obtain ⟨w, hw⟩ := one_sub_dvd_one_sub_pow (1 - r) (p - 1)
  rw [sub_sub_cancel, hu, mul_pow] at hw
  have k : ∀ a b q : ℤ[X], a = b + q * ∑ i ∈ range p, X ^ i → aeval z a = aeval z b := fun a b q e => by simp [e, h]
  refine ⟨-r, p * u ^ (p - 1) - w, ?_, ?_⟩
  · have := k ((X - 1) ^ (p - 1)) (-r * p) 1 (by rw [e]; ring)
    rwa [map_pow, map_sub, aeval_X, map_one, map_mul, map_natCast] at this
  · have := k p (((p : ℤ[X]) * u ^ (p - 1) - w) * (X - 1 : ℤ[X]) ^ (p - 1)) w (by rw [e]; linear_combination (p : ℤ[X]) * hw)
    rwa [map_mul, map_pow, map_sub _ X, aeval_X, map_one, map_natCast] at this

theorem one_sub_pow (f : (List V → B) →ₗ[ℤ] B) (t : N) (n : ℕ) (c : List V → B) (h : ∀ i < n, f (T ((i + 1) • t) c) = 0) :
    f (((1 - T t) ^ n : Module.End ℤ (List V → B)) c) = f c := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ, Module.End.mul_apply, LinearMap.sub_apply, Module.End.one_apply, ih]
    · simpa using h 0 n.succ_pos
    · intro i hi
      rw [map_sub, map_sub, ← T_add, ← succ_nsmul', h i (by omega), h (i + 1) (by omega), sub_zero]

variable (p N V) in
structure Turn where
  σ : Module.End ℤ N
  g : V → V
  v : ZMod p → V
  sum : ∑ i ∈ range p, σ ^ i = 0
  div : ∀ x : N, ∃ y, p • y = x
  eqv : ∀ t x, g (σ t +ᵥ x) = t +ᵥ g x
  per : g^[p] = id
  orb : ∀ i, v (sh p i) = g (v i)

namespace Turn
variable (R : Turn N V p) (L : AddSubgroup N)

def e (k : ℕ) : (List V → B) →ₗ[ℤ] B := E p k ∘ₗ pull R.v

theorem zig (hB : ∀ b : B, p • b = 0) {α β : List V → B} (h : D α = pull R.g β - β) (k) : R.e k (nrm p R.g α) = R.e (k + 1) (D β) := by
  have s : ∀ i (c : List V → B), pull R.v (pull R.g^[i] c) = pull (sh p)^[i] (pull R.v c) := fun i c => by
    ext; simp only [pull_apply, List.map_map, (Function.Semiconj.iterate_right R.orb i).comp_eq]
  have := EulerLocalisation.zig hB (α := pull R.v α) (β := pull R.v β) (by rw [D_pull, h, map_sub]; exact congrArg (· - _) (s 1 β)) k
  simpa only [e, LinearMap.comp_apply, nrm_apply, map_sum, s, D_pull] using this

variable (B) in
def SemidirectCocycles : Submodule ℤ (List V → B) := Z V B L ⊓ LinearMap.eqLocus (pull R.g) LinearMap.id

def Fix : AddSubgroup N := L.comap (R.σ - 1).toAddMonoidHom

variable {R L} {c : List V → B} {t : N} {r : ℕ}

theorem pull_eq (hc : c ∈ R.SemidirectCocycles B L) : pull R.g c = c := hc.2

theorem T_mem (hc : c ∈ R.SemidirectCocycles B L) (ht : t ∈ R.Fix L) : T t c ∈ R.SemidirectCocycles B L :=
  ⟨EulerLocalisation.T_mem hc.1 t, show pull R.g (T t c) = T t c by rw [pull_T (R.eqv t), pull_eq hc]; exact T_congr hc.1 ht⟩

theorem pow_mem (hL : ∀ l ∈ L, R.σ l ∈ L) (ht : t ∈ L) (i : ℕ) : (R.σ ^ i) t ∈ L :=
  Module.End.pow_apply_mem_of_forall_mem (p := L.toIntSubmodule) i hL t ht

theorem orbit_sub (hL : ∀ l ∈ L, R.σ l ∈ L) (ht : t ∈ R.Fix L) (i j : ℕ) : (R.σ ^ i) t - (R.σ ^ j) t ∈ L := by
  have : ∀ i : ℕ, (R.σ ^ i) t - t ∈ L := fun i => by
    induction i with
    | zero => simp
    | succ i ih => simpa [pow_succ] using add_mem (pow_mem hL (t := R.σ t - t) ht i) ih
  simpa using sub_mem (this i) (this j)

section
variable (hr : p = 2 * r + 1) (hB : ∀ b : B, p • b = 0) (hL : ∀ l ∈ L, R.σ l ∈ L)
include hr hB hL

theorem theta_step (ht : t ∈ R.Fix L) (hc : c ∈ R.SemidirectCocycles B L) : theta (fun i => (R.σ ^ i) t) r c ∈ R.SemidirectCocycles B L ∧
    ∀ k, R.e k (theta (fun i => (R.σ ^ i) t) r c) = R.e (k + 1) (((1 - T t) ^ 2 : Module.End ℤ (List V → B)) c) := by
  have σp : R.σ ^ (2 * r + 1) = 1 := by rw [← hr, ← sub_eq_zero, ← geom_sum_mul, R.sum, zero_mul]
  have it : ∀ i, pull R.g^[i] (ι t (ι (R.σ t) c)) = ι ((R.σ ^ i) t) (ι ((R.σ ^ (i + 1)) t) c) := fun i => by
    induction i with
    | zero => simp
    | succ i ih => rw [pull_succ, ih, pull_ι (R.eqv _), pull_ι (R.eqv _), pull_eq hc]; simp only [pow_succ', Module.End.mul_apply]
  have e : theta (fun i => (R.σ ^ i) t) r c = nrm p R.g (ι t (ι (R.σ t) c)) := by
    rw [nrm_apply, congrArg range hr, sum_range_succ]
    simp only [it, σp, theta, LinearMap.add_apply, LinearMap.sum_apply, Module.End.mul_apply, pow_zero]
  refine ⟨⟨(theta_pow_pfaffian V B (orbit_sub hL ht) r).2.1 c hc.1, by rw [e]; exact pull_nrm R.per _⟩, fun k => ?_⟩
  have d0 : D c = 0 := hc.1.1
  rw [e, R.zig hB (β := ι t (T t c - c))]
  · congr 1
    simp only [D_ι, map_sub, D_T, d0, map_zero, sq, Module.End.mul_apply, LinearMap.sub_apply, Module.End.one_apply]; abel
  · rw [pull_ι (R.eqv _), pull_eq (sub_mem (T_mem hc ht) hc)]
    simp only [D_ι, map_sub, d0, map_zero, T_ι, T_congr (a := R.σ t) (b := t) hc.1 ht]; abel

theorem step (ht : t ∈ R.Fix L) (hc : c ∈ R.SemidirectCocycles B L) (n : ℕ) :
    (theta (fun i => (R.σ ^ i) t) r ^ n : Module.End ℤ (List V → B)) c ∈ R.SemidirectCocycles B L ∧ ∀ k, ∀ x ∈ R.Fix L,
      R.e k (T x ((theta (fun i => (R.σ ^ i) t) r ^ n : Module.End ℤ (List V → B)) c)) =
        R.e (k + n) (((1 - T t) ^ (2 * n) : Module.End ℤ (List V → B)) (T x c)) := by
  induction n with
  | zero => exact ⟨hc, fun _ _ _ => rfl⟩
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply]
    refine ⟨(theta_step hr hB hL ht ih.1).1, fun k x hx => ?_⟩
    have cm : ∀ (u : ℕ → N) (c : List V → B), T x (theta u r c) = theta u r (T x c) := fun u c => by
      simp only [theta, LinearMap.add_apply, LinearMap.sum_apply, Module.End.mul_apply, map_add, map_sum, T_ι]
    rw [cm, (theta_step hr hB hL ht (T_mem ih.1 hx)).2, Nat.mul_succ, pow_add, show k + (n + 1) = k + 1 + n by ring]
    simp only [sq, Module.End.mul_apply, LinearMap.sub_apply, Module.End.one_apply, map_sub, ← T_add]
    rw [ih.2 _ _ hx, ih.2 _ _ (add_mem hx ht), ih.2 _ _ (add_mem (add_mem hx ht) ht)]

variable (R) in
def core (G : AddSubgroup N) : AddSubgroup N := ⨅ i : ℕ, G.comap (R.σ ^ i).toAddMonoidHom

theorem tower [hp : Fact p.Prime] (hc : c ∈ R.SemidirectCocycles B L) (van : ∀ x ∈ R.Fix L, x ∉ L → ∀ k, R.e k (T x c) = 0) {m : ℕ}
    (idx : L.relIndex (R.Fix L) = p ^ m) (j : ℕ) (hj : j ≤ m) :
    ∃ (L' : AddSubgroup N) (A : Module.End ℤ (List V → B)) (us : List N), L ≤ L' ∧ L' ≤ R.Fix L ∧ L.relIndex L' = p ^ j ∧
      Rep L A (r.factorial ^ j) us ∧ us.length = 2 * (r * j) ∧ A c ∈ R.SemidirectCocycles B L ∧ (∀ x ∈ R.Fix L, x ∉ L' → ∀ k, R.e k (T x (A c)) = 0) ∧
      (∀ k, R.e k (A c) = R.e (k + r * j) c) ∧
      ∀ G : AddSubgroup N, (∀ u ∈ us, u ∈ G) → L' ≤ L ⊔ R.Fix (R.core G) := by
  induction j with
  | zero => exact ⟨L, 1, [], le_rfl, fun l hl => L.sub_mem (hL l hl) hl, by simp, Rep.one, rfl, hc, van, fun _ => rfl, fun _ _ => le_sup_left⟩
  | succ j ih =>
    obtain ⟨L', A, us, l1, l2, ix, rep, len, mem, van, val, gen⟩ := ih (by omega)
    obtain ⟨t, ht, nt⟩ := SetLike.exists_of_lt (l2.lt_of_ne fun e => by
      rw [e, idx] at ix; have := Nat.pow_right_injective hp.out.two_le ix; omega)
    have pt : p • t ∈ L := by
      have := L.sum_mem (t := range p) fun i _ => orbit_sub hL ht 0 i
      rw [sum_sub_distrib, ← LinearMap.sum_apply (range p) (R.σ ^ ·), R.sum] at this
      simpa using this
    have ord : addOrderOf (QuotientAddGroup.mk' L' t) = p :=
      addOrderOf_eq_prime ((QuotientAddGroup.eq_zero_iff (p • t)).2 (l1 pt)) (mt (QuotientAddGroup.eq_zero_iff t).1 nt)
    obtain ⟨ws, len', rep', gen'⟩ := (theta_pow_pfaffian V B (orbit_sub hL ht) r).2.2
    obtain ⟨mem', st⟩ := step hr hB hL ht mem r
    refine ⟨L' ⊔ .zmultiples t, _, us ++ ws, l1.trans le_sup_left, sup_le l2 (AddSubgroup.zmultiples_le.2 ht), ?_,
      pow_succ' r.factorial j ▸ rep'.mul rep, by rw [List.length_append, len, len']; ring, mem', fun x hx nx k => ?_, fun k => ?_,
      fun G hG => ?_⟩
    · have := AddSubgroup.relIndex_ker (.zmultiples t) (QuotientAddGroup.mk' L')
      rw [QuotientAddGroup.ker_mk', AddMonoidHom.map_zmultiples, Nat.card_zmultiples, ord] at this
      rw [← AddSubgroup.relIndex_mul_relIndex L L' _ l1 le_sup_left, ix, AddSubgroup.relIndex_sup_left, this, pow_succ]
    · rw [Module.End.mul_apply, st k x hx, one_sub_pow, van x hx fun h => nx (AddSubgroup.mem_sup_left h)]
      intro i _
      rw [← T_add]
      exact van _ (add_mem hx (nsmul_mem ht _)) (fun h => nx ((add_mem_cancel_right
        (AddSubgroup.mem_sup_right (AddSubgroup.nsmul_mem_zmultiples t (i + 1)))).1 (AddSubgroup.mem_sup_left h))) _
    · have := st k 0 (zero_mem _)
      rw [T_zero, T_zero] at this
      rw [Module.End.mul_apply, this, one_sub_pow, val, show k + r + r * j = k + r * (j + 1) by ring]
      intro i hi
      refine van _ (nsmul_mem ht _) (fun h => ?_) _
      exact nsmul_ne_zero_of_lt_addOrderOf (x := QuotientAddGroup.mk' L' t) i.succ_ne_zero (by omega)
        ((QuotientAddGroup.eq_zero_iff ((i + 1) • t)).2 h)
    · rw [List.forall_mem_append] at hG
      refine sup_le (gen G hG.1) (AddSubgroup.zmultiples_le.2 (AddSubgroup.mem_sup_right (AddSubgroup.mem_comap.2
        (AddSubgroup.mem_iInf.2 fun i => ?_))))
      have σp : R.σ ^ p = 1 := by rw [← sub_eq_zero, ← geom_sum_mul, R.sum, zero_mul]
      have : ∀ i : ℕ, (R.σ ^ i) t - t ∈ G := fun i => by
        rw [pow_eq_pow_mod i σp]
        exact gen' G hG.2 _ (by have := Nat.mod_lt i hp.out.pos; omega)
      simpa [pow_succ] using sub_mem (this (i + 1)) (this i)

theorem localise [hp : Fact p.Prime] (hc : c ∈ R.SemidirectCocycles B L) (van : ∀ x ∈ R.Fix L, x ∉ L → ∀ k, R.e k (T x c) = 0) {n : ℕ}
    (idx : L.relIndex (L.comap (nsmulAddMonoidHom p)) = p ^ n) (v : V) :
    ∃ us : List N, us.length = n ∧ Spans p L us ∧ AddSubgroup.zmultiples (ω v us c) = .zmultiples (R.e (n / 2) c) := by
  obtain ⟨f, g, hf, hg⟩ := exists_assoc hp.out R.sum
  have ae : ∀ f : Polynomial ℤ, ∀ l ∈ L, Polynomial.aeval R.σ f l ∈ L := fun f l hl =>
    Polynomial.aeval_apply_smul_mem_of_le_comap (q := L.toIntSubmodule) hl f R.σ hL
  have surj : Function.Surjective (R.σ - 1).toAddMonoidHom := fun x => by
    obtain ⟨y, rfl⟩ := R.div x
    have : (R.σ - 1) * -∑ i ∈ range p, ∑ j ∈ range i, R.σ ^ j = p := by
      rw [mul_neg, mul_sum]; simp [mul_geom_sum, R.sum]
    exact ⟨_, LinearMap.congr_fun this y⟩
  have le : ∀ k : ℕ, L ≤ L.comap ((R.σ - 1) ^ k).toAddMonoidHom := fun k l hl => by simpa using ae ((.X - 1) ^ k) l hl
  have pw : ∀ k : ℕ, L.relIndex (L.comap ((R.σ - 1) ^ k).toAddMonoidHom) = L.relIndex (R.Fix L) ^ k := fun k => by
    induction k with
    | zero => exact L.relIndex_self
    | succ k ih =>
      refine (AddSubgroup.relIndex_mul_relIndex L (R.Fix L) (R.Fix (L.comap ((R.σ - 1) ^ k).toAddMonoidHom)) (le 1)
        (AddSubgroup.comap_mono (le k))).symm.trans ?_
      rw [pow_succ', ← ih, Fix, Fix, AddSubgroup.relIndex_comap, AddSubgroup.map_comap_eq_self_of_surjective surj]
  have eq : L.comap (nsmulAddMonoidHom p) = L.comap ((R.σ - 1) ^ (p - 1)).toAddMonoidHom := by
    refine le_antisymm (fun x hx => by rw [hf]; exact ae f _ hx) fun x hx => ?_
    show (p : Module.End ℤ N) x ∈ L
    rw [hg]; exact ae g _ hx
  rw [eq, pw] at idx
  obtain ⟨m, -, hm⟩ := (Nat.dvd_prime_pow hp.out).1 (idx ▸ dvd_pow_self (L.relIndex (R.Fix L)) (by have := hp.out.two_le; omega))
  rw [hm, ← pow_mul] at idx
  obtain rfl : n = 2 * (r * m) := by rw [← Nat.pow_right_injective hp.out.two_le idx, hr, Nat.add_sub_cancel]; ring
  obtain ⟨L', A, us, l1, l2, ix, rep, len, -, -, val, gen⟩ := tower hr hB hL hc van hm m le_rfl
  have l3 : R.Fix L ≤ L' := by
    have := AddSubgroup.relIndex_mul_relIndex _ _ _ l1 l2
    rwa [ix, hm, mul_eq_left₀ (pow_ne_zero _ hp.out.ne_zero), AddSubgroup.relIndex_eq_one] at this
  refine ⟨us, len, ⟨rep.mem, fun G hG pG => ?_⟩, ?_⟩
  · have : ∀ k : ℕ, ∀ l ∈ L, ∃ l' ∈ L, l - ((R.σ - 1) ^ k) l' ∈ R.core G := fun k => by
      induction k with
      | zero => exact fun l hl => ⟨l, hl, by simp⟩
      | succ k ih =>
        intro l hl
        obtain ⟨x, rfl⟩ := surj l
        obtain ⟨y, hy, z, hz, rfl⟩ := AddSubgroup.mem_sup.1 (gen G hG (l3 hl))
        obtain ⟨l', hl', h⟩ := ih y hy
        have st : ∀ a ∈ R.core G, (R.σ - 1) a ∈ R.core G := fun a ha =>
          (R.core G).sub_mem (AddSubgroup.mem_iInf.2 fun i => AddSubgroup.mem_iInf.1 ha (i + 1)) ha
        refine ⟨l', hl', ?_⟩
        rw [map_add, add_sub_right_comm, pow_succ']
        exact add_mem (map_sub (R.σ - 1) _ _ ▸ st _ h) hz
    intro l hl
    obtain ⟨l', hl', h⟩ := this (p - 1) l hl
    have h : l - ((R.σ - 1) ^ (p - 1)) l' ∈ G := AddSubgroup.mem_iInf.1 h 0
    simpa [hf] using add_mem h (pG _ (ae f l' hl'))
  · have e : R.e (2 * (r * m) / 2) c = r.factorial ^ m • ω v us c := by
      rw [ω_base v hc.1 rep.mem (R.v 0), show 2 * (r * m) / 2 = 0 + r * m by omega, ← val]
      exact (rep.val c hc.1 (R.v 0) [] (by simp)).trans (by rw [List.append_nil])
    obtain ⟨k, hk⟩ := exists_nsmul_eq_self_of_coprime (x := ω v us c) (n := r.factorial ^ m)
      (((hp.out.coprime_factorial_of_lt (n := r) (by omega)).symm.pow_left m).coprime_dvd_right (addOrderOf_dvd_of_nsmul_eq_zero (hB _)))
    rw [e]
    refine le_antisymm (AddSubgroup.zmultiples_le.2 ?_) (AddSubgroup.zmultiples_le.2 (AddSubgroup.nsmul_mem_zmultiples _ _))
    exact ⟨k, (natCast_zsmul _ _).trans hk⟩
end
end Turn
end ArtinAllFields.Kron.EulerLocalisation
