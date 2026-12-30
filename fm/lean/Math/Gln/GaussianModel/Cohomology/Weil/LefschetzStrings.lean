import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Analysis.Complex.Norm
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic

namespace GaussianCohomology.Weil

open Module

variable {V V' : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup V'] [Module ℝ V'] (ω : End ℝ V) {m l : ℤ} {a b n d : ℕ} {x y : V}

def fil (m : ℤ) : Submodule ℝ V := ⨆ (a : ℕ) (b : ℕ) (_ : m ≤ a - b), (LinearMap.ker (ω ^ (a + b + 1))).map (ω ^ a)

variable {ω}

theorem pow_pow (a b : ℕ) (x : V) : (ω ^ a) ((ω ^ b) x) = (ω ^ (a + b)) x := by rw [pow_add]; rfl

theorem pow_mem_fil (h : (ω ^ n) x = 0) (a : ℕ) (e : m ≤ 2 * a + 1 - n) : (ω ^ a) x ∈ fil ω m := by
  obtain l | l := le_or_gt n a
  · simp [End.pow_map_zero_of_le l h]
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_lt l
  exact Submodule.mem_iSup_of_mem a (Submodule.mem_iSup_of_mem b (Submodule.mem_iSup_of_mem (by omega) ⟨x, h, rfl⟩))

theorem mem_fil (h : (ω ^ n) x = 0) (e : m ≤ 1 - n) : x ∈ fil ω m := pow_mem_fil h 0 (by omega)

theorem fil_le {S : Submodule ℝ V} (h : ∀ (a b : ℕ) x, m ≤ a - b → (ω ^ (a + b + 1)) x = 0 → (ω ^ a) x ∈ S) : fil ω m ≤ S :=
  iSup_le fun a => iSup₂_le fun b e => Submodule.map_le_iff_le_comap.2 fun x => h a b x e

theorem fil_anti : Antitone (fil ω) := fun _ _ _ => fil_le fun a _ _ _ h => pow_mem_fil h a (by omega)

theorem fil_eq_top (h : ω ^ (d + 1) = 0) (e : m ≤ -d) : fil ω m = ⊤ := eq_top_iff.2 fun x _ => mem_fil (n := d + 1) (by simp [h]) (by omega)

theorem fil_eq_bot (h : ω ^ (d + 1) = 0) (e : d < m) : fil ω m = ⊥ :=
  eq_bot_iff.2 <| fil_le fun a b x _ _ => by simp [pow_eq_zero_of_le (show d + 1 ≤ a by omega) h]

theorem pow_mem_of_mem (h : x ∈ fil ω m) (n : ℕ) (e : l ≤ m + 2 * n) : (ω ^ n) x ∈ fil ω l :=
  fil_le (S := (fil ω l).comap (ω ^ n)) (fun a b x _ h => by simpa only [Submodule.mem_comap, pow_pow] using pow_mem_fil h _ (by omega)) h

theorem map_pow_apply {ω' : End ℝ V'} {f : V →ₗ[ℝ] V'} {q : ℝ} (h : ∀ x, f (ω x) = q • ω' (f x)) (n : ℕ) (x : V) :
    f ((ω ^ n) x) = q ^ n • (ω' ^ n) (f x) := by
  induction n with
  | zero => simp
  | succ n ih => simp [pow_succ', h, ih, mul_smul]

theorem map_mem_fil {ω' : End ℝ V'} {f : V →ₗ[ℝ] V'} {q : ℝ} (q0 : q ≠ 0) (h : ∀ x, f (ω x) = q • ω' (f x)) (hx : x ∈ fil ω m) :
    f x ∈ fil ω' m := by
  refine fil_le (S := (fil ω' m).comap f) (fun a b x _ e => ?_) hx
  rw [Submodule.mem_comap, map_pow_apply h]
  exact Submodule.smul_mem _ _ (pow_mem_fil (n := a + b + 1) (by simpa [map_pow_apply h, q0] using congr(f $e)) a (by omega))

theorem exists_of_mem_fil (h : y ∈ fil ω m) (e : n ≤ m) : ∃ x ∈ fil ω (m - 2 * n), (ω ^ n) x = y := by
  refine fil_le (S := (fil ω (m - 2 * n)).map (ω ^ n)) (fun a b x _ h => ?_) h
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le (show n ≤ a by omega)
  exact ⟨_, pow_mem_fil h c (by omega), pow_pow ..⟩

theorem lefschetz_surjective (h : y ∈ fil ω n) : ∃ x ∈ fil ω (-n), (ω ^ n) x = y := by
  simpa [two_mul] using exists_of_mem_fil h le_rfl

theorem lefschetz_injective (h : (ω ^ n) x ∈ fil ω (n + 1)) : x ∈ fil ω (-n + 1) := by
  obtain ⟨y, hy, e⟩ := exists_of_mem_fil (n := n) h (by omega)
  simpa using add_mem (mem_fil (ω := ω) (n := n) (m := -n + 1) (x := x - y) (by simp [e]) (by omega)) (fil_anti (by omega) hy)

structure Hodge (B : LinearMap.BilinForm ℝ V) (ω : End ℝ V) (d : ℕ) : Prop where
  finite : FiniteDimensional ℝ V
  symm (x y : V) : B x y = B y x
  eq_zero {x : V} : (∀ y, B x y = 0) → x = 0
  adjoint (x y : V) : B (ω x) y = B x (ω y)
  nilpotent : ω ^ (d + 1) = 0
  odd {n i : ℕ} {x : V} : d = n + 2 * i + 1 → (ω ^ (n + 1)) x = 0 → B x ((ω ^ n) x) = 0
  even {n i : ℕ} {x : V} : d = n + 2 * i → (ω ^ (n + 1)) x = 0 → 0 ≤ (-1) ^ i * B x ((ω ^ n) x)

theorem adjoint_pow {B : LinearMap.BilinForm ℝ V} (h : ∀ x y, B (ω x) y = B x (ω y)) (n : ℕ) (x y : V) : B ((ω ^ n) x) y = B x ((ω ^ n) y) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => rw [pow_succ, End.mul_apply, ih, h, ← End.mul_apply, pow_mul_comm']

namespace Hodge

variable {B : LinearMap.BilinForm ℝ V} (H : Hodge B ω d)
include H

theorem orthogonal (hx : x ∈ fil ω m) (hy : y ∈ fil ω l) (e : 0 < m + l) : B x y = 0 := by
  refine fil_le (S := LinearMap.ker (B x)) (fun a b y _ hy => ?_) hy
  refine fil_le (S := LinearMap.ker (B.flip _)) (fun a' b' x _ hx => show B ((ω ^ a') x) ((ω ^ a) y) = 0 from ?_) hx
  obtain h | h : b < a' ∨ b' < a := by omega
  · rw [adjoint_pow H.adjoint, pow_pow, End.pow_map_zero_of_le (by omega) hy, map_zero]
  · rw [H.symm, adjoint_pow H.adjoint, pow_pow, End.pow_map_zero_of_le (by omega) hx, map_zero]

theorem exists_sign (n : ℕ) : ∃ s : ℝ, s ≠ 0 ∧ ∀ x, (ω ^ (n + 1)) x = 0 → 0 ≤ s * B x ((ω ^ n) x) := by
  refine ⟨(-1) ^ ((d - n) / 2), by simp, fun x h => ?_⟩
  obtain e | e | e : d = n + 2 * ((d - n) / 2) ∨ d = n + 2 * ((d - n) / 2) + 1 ∨ d + 1 ≤ n := by omega
  · exact H.even e h
  · simp [H.odd e h]
  · simp [pow_eq_zero_of_le e H.nilpotent]

theorem definite (h : (ω ^ (n + 1)) x = 0) : B x ((ω ^ n) x) = 0 ↔ x ∈ fil ω (-n + 1) := by
  refine ⟨fun e => ?_, fun e => H.orthogonal e (pow_mem_fil (m := n) h n (by omega)) (by omega)⟩
  have := H.finite
  obtain ⟨s, s0, hs⟩ := H.exists_sign n
  have nd : B.Nondegenerate := ⟨fun _ => H.eq_zero, fun y h => H.eq_zero fun x => (H.symm ..).trans (h x)⟩
  obtain ⟨z, hz⟩ : (ω ^ n) x ∈ LinearMap.range (ω ^ (n + 1)) := by
    rw [← B.orthogonal_orthogonal nd (fun x y h => (H.symm ..).trans h) (LinearMap.range _)]
    intro y hy
    replace hy : (ω ^ (n + 1)) y = 0 := H.eq_zero fun z => by rw [adjoint_pow H.adjoint, H.symm]; exact hy _ ⟨z, rfl⟩
    have c : B x ((ω ^ n) y) = B y ((ω ^ n) x) := by rw [H.symm, adjoint_pow H.adjoint]
    have := discrim_le_zero (a := s * B y ((ω ^ n) y)) (b := 2 * s * B y ((ω ^ n) x)) (c := 0) fun t => by
      refine (hs (x + t • y) (by simp [h, hy])).trans_eq ?_
      simp [e, c]; ring
    simpa [discrim, s0] using this
  exact lefschetz_injective (hz ▸ pow_mem_fil (n := 1 + (n + 1)) (by rw [← pow_pow, hz, pow_pow, add_comm, h]) _ (by omega))

theorem pos {i : ℕ} (e : d = n + 2 * i) (h : (ω ^ (n + 1)) x = 0) (hx : x ∉ fil ω (-n + 1)) : 0 < (-1) ^ i * B x ((ω ^ n) x) :=
  (H.even e h).lt_of_ne' (mul_ne_zero (by simp) ((H.definite h).not.2 hx))

theorem parity (o : Odd (d + m)) : fil ω m = fil ω (m + 1) := by
  refine le_antisymm (fil_le fun a b x e h => ?_) (fil_anti (by omega))
  obtain rfl | e := e.eq_or_lt
  · refine pow_mem_of_mem ((H.definite h).1 ?_) a (by omega)
    obtain ⟨_, o⟩ := o
    obtain e | e : d = a + b + 2 * ((d - (a + b)) / 2) + 1 ∨ d + 1 ≤ a + b := by omega
    · exact H.odd e h
    · simp [pow_eq_zero_of_le e H.nilpotent]
  · exact pow_mem_fil h a (by omega)

end Hodge

end GaussianCohomology.Weil
