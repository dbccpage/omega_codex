import Mathlib

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.Tower.Exponent

section Prym

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {δ s : Module.End R M}

theorem range_pow_antitone (δ : Module.End R M) : Antitone fun n => LinearMap.range (δ ^ n) :=
  antitone_nat_of_succ_le fun _ _ ⟨x, hx⟩ => ⟨δ x, hx⟩

theorem pow_apply_sub_mem (hs : Commute s δ) {n : ℕ}
    (h : ∀ x, s (δ x) - δ x ∈ LinearMap.range (δ ^ (n + 2))) (k : ℕ) (x : M) :
    (s ^ k) (δ x) - δ x - k • (s (δ x) - δ x) ∈ LinearMap.range (δ ^ (n + 3)) := by
  have hc (i : ℕ) (y : M) : s ((δ ^ i) y) = (δ ^ i) (s y) := LinearMap.congr_fun (hs.pow_right i).eq y
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨y, hy⟩ := ih
    obtain ⟨z, hz⟩ := h x
    obtain ⟨z', hz'⟩ := range_pow_antitone δ (Nat.le_add_left 2 n) (h z)
    have h2 : (δ ^ (n + 3)) z' = s ((δ ^ (n + 2)) z) - (δ ^ (n + 2)) z := by
      have := congrArg (δ ^ (n + 1)) hz'
      rwa [← Module.End.mul_apply, ← pow_add, map_sub, ← hc] at this
    refine ⟨s y + k • z', ?_⟩
    rw [map_add, map_nsmul, ← hc, hy, h2, hz, pow_succ']
    simp only [map_sub, map_nsmul, Module.End.mul_apply]
    module

theorem pow_pow_apply_sub_mem {p : ℕ} (hδ : (δ + 1) ^ p = 1) (hs : Commute s δ)
    (h : ∀ x, s (δ x) - δ x ∈ LinearMap.range (δ ^ 2)) (n : ℕ) (x : M) :
    (s ^ p ^ n) (δ x) - δ x ∈ LinearMap.range (δ ^ (n + 2)) := by
  have hp (y : M) : p • (δ ^ 2) y ∈ LinearMap.range (δ ^ 3) := by
    have := pow_apply_sub_mem (n := 0) ((Commute.refl δ).add_left (.one_left δ))
      (fun x => ⟨x, by simp [sq]⟩) p y
    rw [hδ] at this
    simpa only [Module.End.one_apply, sub_self, zero_sub, neg_mem_iff, LinearMap.add_apply,
      add_sub_cancel_right, sq, Module.End.mul_apply] using this
  induction n generalizing x with
  | zero => simpa using h x
  | succ n ih =>
    obtain ⟨y, hy⟩ := ih x
    obtain ⟨z, hz⟩ := hp y
    rw [pow_succ p, pow_mul]
    refine (Submodule.sub_mem_iff_left _ (LinearMap.mem_range.2 ⟨z, ?_⟩)).1
      (pow_apply_sub_mem (hs.pow_left _) ih p x)
    rw [← hy, pow_add δ n 3, pow_add δ n 2, Module.End.mul_apply, hz, map_nsmul]
    rfl

end Prym

variable {p : ℕ} [hp : Fact p.Prime] {M T H : Type*} [AddCommGroup M] [Module ℤ_[p] M]
  [AddCommGroup T] [Module ℤ_[p] T] [Group H]

theorem eq_zero_of_forall_mem_range [Module.Finite ℤ_[p] M] {δ : Module.End ℤ_[p] M}
    (hδ : (δ + 1) ^ p = 1) {x : M} (h : ∀ n, x ∈ LinearMap.range (δ ^ n)) : x = 0 := by
  obtain ⟨r, hr⟩ := (Commute.one_right δ).exists_add_pow_prime_eq hp.out
  have hr' : δ ^ p = (p : ℤ_[p]) • -(δ * r) := by
    rw [hδ, one_pow, mul_one, add_right_comm, right_eq_add, mul_assoc] at hr
    rw [Nat.cast_smul_eq_nsmul, nsmul_eq_mul, mul_neg]
    exact eq_neg_of_add_eq_zero_left hr
  refine (Submodule.mem_bot ℤ_[p]).1 ?_
  rw [← Ideal.iInf_pow_smul_eq_bot_of_isLocalRing (IsLocalRing.maximalIdeal ℤ_[p])
    Ideal.IsPrime.ne_top', Submodule.mem_iInf]
  intro n
  obtain ⟨y, rfl⟩ := h (p * n)
  rw [pow_mul, hr', smul_pow]
  exact Submodule.smul_mem_smul (Ideal.pow_mem_pow PadicInt.p_nonunit n) trivial

section Heisenberg

variable (ω : LinearMap.BilinForm ℤ_[p] T) (ρ : Representation ℤ_[p] H T) (w : T)

structure IsHeisenberg (γ : H) (a : T) (c : ℤ_[p]) : Prop where
  orthogonal : ω w a = 0
  apply : ∀ x, ρ γ x = x + ω w x • a + (ω a x + c * ω w x) • w

def IsReflection (w' : T) (γ : H) : Prop :=
  ∀ x, ρ γ x = (2 * ω w x) • w' - (2 * ω w' x) • w - x

def ContainsStabilizer : Prop :=
  ∀ A : Module.End ℤ_[p] T, (∀ x y, ω (A x) (A y) = ω x y) → A w = w → ∃ γ, ρ γ = A

variable {ω ρ w} {w' a b : T} {γ γ' : H} {c d : ℤ_[p]} (hω : ω.IsAlt)
include hω

theorem IsHeisenberg.mul (h : IsHeisenberg ω ρ w γ a c) (h' : IsHeisenberg ω ρ w γ' b d) :
    IsHeisenberg ω ρ w (γ * γ') (a + b) (c + d + ω a b) := by
  refine ⟨by simp [h.orthogonal, h'.orthogonal], fun x => ?_⟩
  rw [map_mul, Module.End.mul_apply, h.apply, h'.apply]
  simp only [map_add, map_smul, LinearMap.add_apply, hω w, ← hω.neg_eq w a, h.orthogonal,
    h'.orthogonal, smul_eq_mul]
  module

theorem IsHeisenberg.inv (h : IsHeisenberg ω ρ w γ a c) : IsHeisenberg ω ρ w γ⁻¹ (-a) (-c) := by
  refine ⟨by simp [h.orthogonal], fun x => (ρ.apply_bijective γ).1 ?_⟩
  rw [ρ.self_inv_apply, h.apply]
  simp only [map_add, map_smul, map_neg, LinearMap.neg_apply, hω w, hω a, ← hω.neg_eq w a,
    h.orthogonal, smul_eq_mul]
  module

theorem IsReflection.sq (hw : ω w w' = 1) (h : IsReflection ω ρ w w' γ) : ρ γ ^ 2 = 1 := by
  ext x
  rw [_root_.sq, Module.End.mul_apply, h, h]
  simp only [map_sub, map_smul, hω w, hω w', ← hω.neg_eq w w', hw, smul_eq_mul,
    Module.End.one_apply]
  module

theorem IsHeisenberg.conj (hw : ω w w' = 1) (ha : ω w' a = 0) (h : IsHeisenberg ω ρ w γ a c)
    (h' : IsReflection ω ρ w w' γ') : IsHeisenberg ω ρ w (γ' * γ * γ'⁻¹) (-a) c := by
  refine ⟨by simp [h.orthogonal], fun x => ?_⟩
  obtain ⟨x, rfl⟩ := (ρ.apply_bijective γ').2 x
  simp only [map_mul, Module.End.mul_apply, ρ.inv_self_apply]
  rw [h', h', h.apply]
  simp only [map_sub, map_add, map_smul, map_neg, LinearMap.neg_apply, hω w, ← hω.neg_eq w w',
    ← hω.neg_eq w a, ← hω.neg_eq w' a, ha, h.orthogonal, hw, smul_eq_mul]
  module

theorem ContainsStabilizer.exists_isHeisenberg (h : ContainsStabilizer ω ρ w) (ha : ω w a = 0) :
    ∃ γ, IsHeisenberg ω ρ w γ a 0 := by
  obtain ⟨γ, hγ⟩ := h (1 + (ω w).smulRight a + (ω a).smulRight w) (fun x y => by
    simp [hω w, hω a, ← hω.neg_eq w a, ha, ← hω.neg_eq w x, ← hω.neg_eq a x]
    ring) (by simp [hω w, ← hω.neg_eq w a, ha])
  exact ⟨γ, ha, fun x => by simp [hγ]⟩

theorem ContainsStabilizer.exists_isReflection (h : ContainsStabilizer ω ρ w) (hw : ω w w' = 1) :
    ∃ γ, IsReflection ω ρ w w' γ := by
  obtain ⟨γ, hγ⟩ := h (((2 : ℤ_[p]) • ω w).smulRight w' - ((2 : ℤ_[p]) • ω w').smulRight w - 1)
    (fun x y => by
      simp [hω w, hω w', ← hω.neg_eq w w', hw, ← hω.neg_eq w x, ← hω.neg_eq w' x]
      ring) (by simp [hω w, ← hω.neg_eq w w', hw]; module)
  exact ⟨γ, fun x => by simp [hγ]⟩

theorem ContainsStabilizer.mem (h : ContainsStabilizer ω ρ w) (h2 : IsUnit (2 : ℤ_[p]))
    (hw : ω w w' = 1) {N : Submodule ℤ_[p] T} (hN : ∀ γ, ∀ x ∈ N, ρ γ x ∈ N)
    (hpN : ∀ x, (p : ℤ_[p]) • x ∈ N) {v : T} (hv : v ∈ N) (hwv : (p : ℤ_[p]) ∣ ω w v)
    (hav : IsUnit (ω a v)) : w ∈ N := by
  have hl (x : T) : ω w v • x ∈ N := by
    obtain ⟨c, hc⟩ := hwv
    rw [hc, mul_smul]
    exact hpN _
  obtain ⟨γ, hγ⟩ := h.exists_isHeisenberg hω (a := a - ω w a • w') (by simp [hw])
  obtain ⟨γ', hγ'⟩ := h.exists_isReflection hω hw
  rw [← N.smul_mem_iff_of_isUnit (h2.mul hav)]
  convert N.add_mem (N.smul_mem 2 (N.sub_mem (N.sub_mem (hN γ v hv) hv) (hl (a - ω w a • w'))))
    (N.smul_mem (ω w a) (N.sub_mem (N.sub_mem (N.smul_mem 2 (hl w')) hv) (hN γ' v hv))) using 1
  rw [hγ.apply, hγ']
  simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
  module

end Heisenberg

structure IsCyclicShape (j : M →ₗ[ℤ_[p]] T) (δ : Module.End ℤ_[p] M) : Prop where
  pow_eq_one : (δ + 1) ^ p = 1
  exact : ∀ x, j x = 0 → ∃ y, δ y = x
  injective : ∀ x, δ x = 0 → j x = 0 → x = 0
  transfer : ∀ t : T, ∃ x, δ x = 0 ∧ j x = (p : ℤ_[p]) • t
  primitive : ∃ x, δ x = 0 ∧ ∀ t : T, j x ≠ (p : ℤ_[p]) • t

variable [TopologicalSpace H] [CompactSpace H] [TopologicalSpace M] [IsTopologicalAddGroup M]
  [CompactSpace M] [T2Space M] [Module.Finite ℤ_[p] M] [TopologicalSpace T] [T2Space T]
  {δ : Module.End ℤ_[p] M} {ρ : Representation ℤ_[p] H T} {α : Representation ℤ_[p] H M}

theorem exists_eq_neg_on_range (hodd : Odd p) (hδ : (δ + 1) ^ p = 1) (hδc : Continuous δ)
    (hρ : ∀ x, Continuous fun γ => ρ γ x) (hα : ∀ x, Continuous fun γ => α γ x) {γ : H}
    (hc : Commute (α γ) δ) (hγ : ρ γ ^ 2 = 1) (h : ∀ x, α γ (δ x) + δ x ∈ LinearMap.range (δ ^ 2)) :
    ∃ γ', ρ γ' = ρ γ ∧ ∀ x, α γ' (δ x) = -δ x := by
  let F (n : ℕ) : Set H :=
    {γ' | (∀ t, ρ γ' t = ρ γ t) ∧ ∀ x, α γ' (δ x) + δ x ∈ LinearMap.range (δ ^ n)}
  have hF (n : ℕ) : IsClosed (F n) := by
    simp only [F, Set.ofPred_and, Set.ofPred_forall]
    refine (isClosed_iInter fun t => isClosed_eq (hρ t) continuous_const).inter
      (isClosed_iInter fun x => ?_)
    have : Continuous (δ ^ n) := by rw [Module.End.coe_pow]; exact hδc.iterate n
    exact (isCompact_range this).isClosed.preimage ((hα _).add continuous_const)
  have hne (n : ℕ) : γ ^ p ^ n ∈ F n := by
    refine ⟨fun t => ?_, fun x => range_pow_antitone δ (Nat.le_add_right n 2) ?_⟩
    · obtain ⟨i, hi⟩ := hodd.pow (n := n)
      rw [map_pow, hi, pow_succ, pow_mul, hγ, one_pow, one_mul]
    · have := pow_pow_apply_sub_mem hδ hc.neg_left
        (fun x => by rw [LinearMap.neg_apply, ← neg_add']; exact neg_mem (h x)) n x
      rwa [hodd.pow.neg_pow, LinearMap.neg_apply, ← neg_add', neg_mem_iff, ← map_pow] at this
  obtain ⟨γ', h'⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed F
    (fun n _ h => ⟨h.1, fun x => range_pow_antitone δ n.le_succ (h.2 x)⟩) (fun n => ⟨_, hne n⟩)
    (hF 0).isCompact hF
  rw [Set.mem_iInter] at h'
  exact ⟨γ', LinearMap.ext (h' 0).1, fun x =>
    eq_neg_of_add_eq_zero_left (eq_zero_of_forall_mem_range hδ fun n => (h' n).2 x)⟩

theorem exists_transvection (hodd : Odd p) {ω : LinearMap.BilinForm ℤ_[p] T} (hω : ω.IsAlt)
    (hperf : ∀ v : T, (∀ t, v ≠ (p : ℤ_[p]) • t) → ∃ a, IsUnit (ω a v)) {w w' a b : T}
    (hw : ω w w' = 1) (ha : ω w a = 0) (ha' : ω w' a = 0) (hb : ω w b = 0) (hab : ω a b = 1)
    {j : M →ₗ[ℤ_[p]] T} (hj : IsCyclicShape j δ) (hjw : ∀ x, (p : ℤ_[p]) ∣ ω w (j x))
    (hδc : Continuous δ) (hρ : ∀ x, Continuous fun γ => ρ γ x)
    (hα : ∀ x, Continuous fun γ => α γ x) (hc : ∀ γ, Commute (α γ) δ)
    (hjα : ∀ γ x, j (α γ x) = ρ γ (j x)) (hfull : ContainsStabilizer ω ρ w) :
    ∃ (e : H) (z : M) (c : ℤ_[p]), IsUnit c ∧ δ z = 0 ∧ j z = w ∧
      (∀ t, ρ e t = t + (c * ω w t) • w) ∧ ∀ x, α e x = x + (c * ω w (j x)) • z := by
  have h2 : IsUnit (2 : ℤ_[p]) := by
    simpa using PadicInt.isUnit_iff.2 (PadicInt.norm_natCast_eq_one_iff.2 hodd.coprime_two_right)
  have hc' (γ : H) (x : M) : α γ (δ x) = δ (α γ x) := LinearMap.congr_fun (hc γ).eq x
  obtain ⟨z, hz : δ z = 0, hzw⟩ : w ∈ (LinearMap.ker δ).map j := by
    obtain ⟨v, hv, hv'⟩ := hj.primitive
    obtain ⟨_, hu⟩ := hperf _ hv'
    refine hfull.mem hω h2 hw ?_ hj.transfer ⟨v, hv, rfl⟩ (hjw v) hu
    rintro γ _ ⟨x, hx : δ x = 0, rfl⟩
    exact ⟨α γ x, by simp [← hc', hx], hjα γ x⟩
  obtain ⟨r₀, hr₀⟩ := hfull.exists_isReflection hω hw
  obtain ⟨r, hr, hneg⟩ := exists_eq_neg_on_range hodd hj.pow_eq_one hδc hρ hα (hc r₀)
    (hr₀.sq hω hw) fun x => by
      obtain ⟨l, hl⟩ := hjw x
      obtain ⟨z', hz', hjz'⟩ := hj.transfer w'
      obtain ⟨y, hy⟩ := hj.exact (α r₀ x + x - (2 * l) • z' + (2 * ω w' (j x)) • z) (by
        simp only [map_add, map_sub, map_smul, hjα, hr₀ _, hl, hjz', hzw]
        module)
      exact ⟨y, by simp [sq, hy, hz, hz', hc']⟩
  obtain ⟨y, hy⟩ := hfull.exists_isHeisenberg hω ha
  obtain ⟨y', hy'⟩ := hfull.exists_isHeisenberg hω hb
  have hu := (hy.conj hω hw ha' (γ' := r) fun x => hr ▸ hr₀ x).mul hω (hy.inv hω)
  have he := ((hu.mul hω hy').mul hω (hu.inv hω)).mul hω (hy'.inv hω)
  have hscalar (γ γ' : H) (s : ℤ_[p]) (h : ∀ x, α γ (δ x) = s • δ x) (x : M) :
      α (γ * γ' * γ⁻¹ * γ'⁻¹) (δ x) = δ x := by
    obtain ⟨x, rfl⟩ := (α.apply_bijective (γ' * γ)).2 x
    rw [← hc', ← Module.End.mul_apply, ← map_mul,
      show γ * γ' * γ⁻¹ * γ'⁻¹ * (γ' * γ) = γ * γ' by group]
    simp only [map_mul, Module.End.mul_apply]
    rw [hc' γ', h, h, map_smul, hc']
  have hfix := hscalar (r * y * r⁻¹ * y⁻¹) y' 1 fun x => by
    rw [one_smul, hscalar r y (-1) (by simpa using hneg)]
  generalize r * y * r⁻¹ * y⁻¹ * y' * (r * y * r⁻¹ * y⁻¹)⁻¹ * y'⁻¹ = e at he hfix
  have hT (t : T) : ρ e t = t + (-(2 * 2) * ω w t) • w := by
    rw [he.apply]
    simp only [map_add, map_neg, LinearMap.add_apply, LinearMap.neg_apply, hω a, hω b,
      ← hω.neg_eq a b, hab]
    module
  refine ⟨e, z, _, (h2.mul h2).neg, hz, hzw, hT, fun x => sub_eq_zero.1 (hj.injective _ ?_ ?_)⟩
  · simp [← hc', hfix, hz]
  · simp [hjα, hT, hzw]

end MainClauses.AnabelianReciprocity.Tower.Exponent
