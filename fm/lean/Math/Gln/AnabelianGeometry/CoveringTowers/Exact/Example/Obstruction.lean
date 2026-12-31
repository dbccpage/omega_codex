import Gln.AnabelianGeometry.CoveringTowers.Profinite.Completion

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.Tower.Exact.Example

open scoped commutatorElement
open Subgroup

variable {g : ℕ} {Γ E H : Type*} [Group Γ] [Group E] [Group H]

open scoped IsMulCommutative in
theorem surfaceRelator_pow_index (q : E →* H) (hq : Function.Surjective q) (hc : q.ker ≤ center E)
    (ψ : Γ →* H) {N : Subgroup Γ} [N.FiniteIndex] (l : N →* E) (hl : ∀ x : N, q (l x) = ψ x)
    {x : Fin g ⊕ Fin g → Γ} (hx : surfaceRelator x = 1) {y : Fin g ⊕ Fin g → E}
    (hy : ∀ i, q (y i) = ψ (x i)) : surfaceRelator y ^ N.index = 1 := by
  let P := (q.comp (.snd Γ E)).eqLocus (ψ.comp (.fst Γ E))
  let a : P →* Γ := (MonoidHom.fst Γ E).comp P.subtype
  let b : P →* E := (MonoidHom.snd Γ E).comp P.subtype
  have hi : (N.comap a).index = N.index :=
    N.index_comap_of_surjective fun u => let ⟨e, he⟩ := hq (ψ u); ⟨⟨(u, e), he⟩, rfl⟩
  have : (N.comap a).FiniteIndex := ⟨hi.trans_ne FiniteIndex.index_ne_zero⟩
  have hmem (u : N.comap a) : (l (a.subgroupComap N u))⁻¹ * b u ∈ center E :=
    hc (q.eq_iff.1 (u.1.2.trans (hl (a.subgroupComap N u)).symm))
  let φ : N.comap a →* center E := .mk' (fun u => ⟨_, hmem u⟩) fun u v => Subtype.ext <| by
    simp only [map_mul, coe_mul, mul_inv_rev]
    rw [← mul_assoc (_ * b u), ← mem_center_iff.1 (hmem u)]
    simp only [mul_assoc]
  let w : P := surfaceRelator fun i => ⟨(x i, y i), hy i⟩
  have ha : a w = 1 := (map_surfaceRelator a _).trans hx
  have hb : b w = surfaceRelator y := map_surfaceRelator b _
  have hw : w ∈ center P := mem_center_iff.2 fun u => Subtype.ext <| Prod.ext
    (show a u * a w = a w * a u by simp [ha])
    (mem_center_iff.1 (hc (w.2.trans ((congrArg ψ ha).trans ψ.map_one))) _)
  have h := φ.transfer_eq_pow w fun k u _ => by
    rw [mem_center_iff.1 (pow_mem hw k), inv_mul_cancel_right]
  rw [show φ.transfer w = 1 from (map_surfaceRelator _ _).trans (surfaceRelator_eq_one _)] at h
  have hφ (u : N.comap a) (hu : a u = 1) : φ u = b u := by
    simp [φ, show a.subgroupComap N u = 1 from Subtype.ext hu]
  simpa [hb, hi] using ((congrArg Subtype.val h).trans (hφ _ (by simp [ha]))).symm

theorem commutatorElement_pow_right {a b : E} (h : ⁅a, b⁆ ∈ center E) (n : ℕ) :
    ⁅a, b ^ n⁆ = ⁅a, b⁆ ^ n := by
  rw [commutatorElement_def, mul_inv_eq_iff_eq_mul, ← Commute.mul_pow (mem_center_iff.1 h b).symm,
    commutatorElement_def, inv_mul_cancel_right, conj_pow]

theorem commutatorElement_pow_left {a b : E} (h : ⁅a, b⁆ ∈ center E) (n : ℕ) :
    ⁅a ^ n, b⁆ = ⁅a, b⁆ ^ n := by
  rw [← commutatorElement_inv, commutatorElement_pow_right (commutatorElement_inv a b ▸ inv_mem h),
    ← inv_pow, commutatorElement_inv]

open scoped IsMulCommutative in
theorem surfaceRelator_pow {x : Fin g ⊕ Fin g → E} (h : ∀ i j, ⁅x i, x j⁆ ∈ center E) (n : ℕ) :
    (surfaceRelator fun i => x i ^ n) = surfaceRelator x ^ (n * n) := by
  have key (i j) : ⁅x i ^ n, x j ^ n⁆ = ⁅x i, x j⁆ ^ (n * n) := by
    have := commutatorElement_pow_right (h i j) n
    rw [commutatorElement_pow_left (this ▸ pow_mem (h i j) n), this, pow_mul]
  have := congrArg (center E).subtype <| map_list_prod (powMonoidHom (n * n))
    (List.ofFn fun i => (⟨_, h (.inl i) (.inr i)⟩ : center E))
  simpa [surfaceRelator, ← commutatorElement_def, key, Function.comp_def] using this.symm

theorem pow_mul_pow_of_mem_center {a b : E} (h : ⁅a, b⁆ ∈ center E) (n : ℕ) :
    a ^ n * b ^ n = ⁅a, b⁆ ^ n.choose 2 * (a * b) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right, pow_add ⁅a, b⁆, pow_succ (a * b), mul_assoc,
      ← mul_assoc (⁅a, b⁆ ^ n.choose 2), ← ih, mul_assoc, ← mul_assoc (⁅a, b⁆ ^ n),
      ← mem_center_iff.1 (pow_mem h n), ← commutatorElement_pow_right h, commutatorElement_def]
    simp [pow_succ, mul_assoc]

variable {N : Subgroup E} [N.Normal] (hN : ⁅N, N⁆ ≤ center E)

def quadraticSequences : Subgroup (ℕ → E) where
  carrier := {s | ∃ z ∈ center E, ∃ u ∈ N, ∃ x, ∀ k, s k = z ^ k.choose 2 * (u ^ k * x)}
  one_mem' := ⟨1, one_mem _, 1, one_mem _, 1, by simp⟩
  mul_mem' := fun ⟨z, hz, u, hu, x, h⟩ ⟨z', hz', u', hu', x', h'⟩ => by
    have hv := ‹N.Normal›.conj_mem u' hu' x
    have hc := hN (commutator_mem_commutator hu hv)
    refine ⟨_, mul_mem (mul_mem hz hz') hc, _, mul_mem hu hv, x * x', fun k => ?_⟩
    rw [Pi.mul_apply, h, h', Commute.mul_mul_mul_comm (mem_center_iff.1 (pow_mem hz' _) _),
      Commute.mul_pow (mem_center_iff.1 hc _), Commute.mul_pow (mem_center_iff.1 hz' _),
      mul_assoc _ (⁅_, _⁆ ^ _), ← mul_assoc (⁅_, _⁆ ^ _), ← pow_mul_pow_of_mem_center hc, conj_pow]
    simp [mul_assoc]
  inv_mem' := fun ⟨z, hz, u, hu, x, h⟩ =>
    ⟨z⁻¹, inv_mem hz, _, ‹N.Normal›.conj_mem _ (inv_mem hu) x⁻¹, x⁻¹, fun k => by
      rw [conj_pow, ← mem_center_iff.1 (pow_mem (inv_mem hz) _)]
      simp [h]⟩

include hN in
theorem surfaceRelator_pow_mul_eq_one {d x : Fin g ⊕ Fin g → E} (hd : ∀ i, d i ∈ N)
    (hx : surfaceRelator x = 1) {n : ℕ} (h : ∀ k : ℕ, (surfaceRelator fun i => d i ^ k * x i) ^ n = 1)
    (m : ℕ) : (surfaceRelator fun i => d i ^ (2 * (n * m)) * x i) = 1 := by
  let s (i) : quadraticSequences hN := ⟨fun k => d i ^ k * x i, 1, one_mem _, d i, hd i, x i, by simp⟩
  obtain ⟨z, hz, u, -, w, hs⟩ := (surfaceRelator s).2
  replace hs (k : ℕ) : (surfaceRelator fun i => d i ^ k * x i) = z ^ k.choose 2 * (u ^ k * w) :=
    (map_surfaceRelator ((Pi.evalMonoidHom _ k).comp (quadraticSequences hN).subtype) s).symm.trans (hs k)
  obtain rfl : 1 = w := by simpa [hx] using hs 0
  simp only [hs, mul_one] at h ⊢
  have hu : u ^ n = 1 := by simpa using h 1
  have hzn : z ^ n = 1 := by
    simpa [Commute.mul_pow (mem_center_iff.1 hz _).symm, pow_right_comm u 2, hu] using h 2
  rw [Nat.choose_two_right, mul_assoc, Nat.mul_div_cancel_left _ two_pos, mul_comm 2]
  simp [pow_mul, hu, hzn]

end MainClauses.AnabelianReciprocity.Tower.Exact.Example
