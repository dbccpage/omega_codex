import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Statements.TestFunctions
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Measures.PadicContinuity

noncomputable section
namespace ProPGrothendieck.MeasureValuedCocycles
open NumberField
section
variable {B G : Type*} [CommRing B] [Group G] [MulSemiringAction G B] {Q : Ideal B}

private theorem smul_mem_ideal_pow (h : G) (h0 : ∀ x ∈ Q, h • x ∈ Q) (m : ℕ) : ∀ x ∈ Q ^ m, h • x ∈ Q ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    intro x hx
    rw [pow_succ] at hx ⊢
    refine Submodule.mul_induction_on hx (fun a ha b hb => ?_) (fun a b ha hb => ?_)
    · rw [smul_mul']; exact Ideal.mul_mem_mul (ih a ha) (h0 b hb)
    · rw [smul_add]; exact add_mem ha hb

private theorem smul_sub_mem_ideal_pow_succ (g : G) (h0 : ∀ x, g • x - x ∈ Q) (h1 : ∀ x ∈ Q, g • x - x ∈ Q ^ 2) (m : ℕ) :
    ∀ x ∈ Q ^ m, g • x - x ∈ Q ^ (m + 1) := by
  induction m with
  | zero => simpa using h0
  | succ m ih =>
    intro x hx
    rw [pow_succ] at hx
    refine Submodule.mul_induction_on hx (fun a ha b hb => ?_) (fun a b ha hb => ?_)
    · have e : g • (a * b) - a * b = (g • a - a) * (g • b) + a * (g • b - b) := by rw [smul_mul']; ring
      rw [e]
      refine add_mem ?_ ?_
      · rw [pow_succ]
        exact Ideal.mul_mem_mul (ih a ha) (by simpa using add_mem (h0 b) hb)
      · rw [add_assoc, pow_add]
        exact Ideal.mul_mem_mul ha (h1 b hb)
    · have e : g • (a + b) - (a + b) = (g • a - a) + (g • b - b) := by rw [smul_add]; ring
      rw [e]; exact add_mem ha hb

private theorem smul_eq_self_of_smul_sub_mem_sq_of_pow_eq_one [IsNoetherianRing B] [IsDomain B] [hQ : Q.IsMaximal] (g : G) (h0 : ∀ x, g • x - x ∈ Q)
    (h1 : ∀ x ∈ Q, g • x - x ∈ Q ^ 2) (n : ℕ) (hn : (n : B) ∉ Q) (hg : g ^ n = 1) (x : B) : g • x = x := by
  have hk : ∀ x ∈ Q, g • x ∈ Q := fun x hx => by simpa using add_mem (h0 x) hx
  have H : ∀ m, g • x - x ∈ Q ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have : ∀ i : ℕ, (g ^ i) • x - x - (i : B) * (g • x - x) ∈ Q ^ (m + 1) := by
        intro i
        induction i with
        | zero => simp
        | succ i ih2 =>
          have e : (g ^ (i + 1)) • x - x - ((i + 1 : ℕ) : B) * (g • x - x) =
              g • ((g ^ i) • x - x - (i : B) * (g • x - x)) + (i : B) * (g • (g • x - x) - (g • x - x)) := by
            have : g • (i : B) = i := map_natCast (MulSemiringAction.toRingHom G B g) i
            rw [pow_succ', mul_smul]
            simp only [smul_sub, smul_mul', this]
            push_cast; ring
          rw [e]
          exact add_mem (smul_mem_ideal_pow g hk _ _ ih2) (Ideal.mul_mem_left _ _ (smul_sub_mem_ideal_pow_succ g h0 h1 m _ ih))
      have h2 := this n
      rw [hg, one_smul, sub_self, zero_sub, neg_mem_iff] at h2
      exact (Ideal.IsMaximal.mul_mem_pow Q h2).resolve_left hn
  have := Ideal.iInf_pow_eq_bot_of_isDomain Q hQ.ne_top
  have h3 : g • x - x ∈ ⨅ i : ℕ, Q ^ i := Submodule.mem_iInf _ |>.2 H
  rw [this] at h3
  exact sub_eq_zero.1 h3

private theorem pow_sub_one_smul_sub_mem_sq_of_commute [IsDedekindDomain B] [hQ : Q.IsMaximal] (hQ0 : Q ≠ ⊥) (g h : G) (h0 : ∀ x, g • x - x ∈ Q)
    (h0' : ∀ x, g⁻¹ • x - x ∈ Q) (q : ℕ) (hq : 0 < q) (hh : ∀ x, h • x - x ^ q ∈ Q) (hc : Commute g h) :
    ∀ x ∈ Q, g ^ (q - 1) • x - x ∈ Q ^ 2 := by
  have hk : ∀ x ∈ Q, g • x ∈ Q := fun x hx => by simpa using add_mem (h0 x) hx
  have hk' : ∀ x ∈ Q, h • x ∈ Q := fun x hx => by simpa using add_mem (hh x) (Q.pow_mem_of_mem hx q hq)
  have mm : ∀ a ∈ Q, ∀ b ∈ Q, a * b ∈ Q ^ 2 := fun a ha b hb => by rw [sq]; exact Ideal.mul_mem_mul ha hb
  obtain ⟨π, hπ, hπ'⟩ := Q.exists_mem_pow_notMem_pow_succ hQ0 hQ.ne_top 1
  have ex : ∀ x ∈ Q, ∃ d, ∃ e ∈ Q ^ 2, π * d + e = x := fun x hx =>
    Ideal.exists_mul_add_mem_pow_succ hQ0 π x hπ hπ' (by simpa using hx)
  rw [pow_one] at hπ
  obtain ⟨c, r, hr, hcr⟩ := ex _ (hk π hπ)
  have A : ∀ x ∈ Q, g • x - c * x ∈ Q ^ 2 := by
    intro x hx
    obtain ⟨d, e, he, rfl⟩ := ex x hx
    have : g • (π * d + e) - c * (π * d + e) = (g • π) * (g • d - d) + d * r + g • e - c * e := by
      rw [smul_add, smul_mul', ← hcr]; ring
    rw [this]
    exact sub_mem (add_mem (add_mem (mm _ (hk π hπ) _ (h0 d)) (Ideal.mul_mem_left _ _ hr)) (smul_mem_ideal_pow g hk _ _ he))
      (Ideal.mul_mem_left _ _ he)
  have Bq : ∀ y ∈ Q, (c ^ q - c) * y ∈ Q ^ 2 := by
    intro y hy
    have hx : h⁻¹ • y ∈ Q := by
      refine hQ.isPrime.mem_of_pow_mem q ?_
      simpa using sub_mem hy (hh (h⁻¹ • y))
    have h1 := smul_mem_ideal_pow h hk' _ _ (A _ hx)
    rw [smul_sub, smul_mul', ← mul_smul, ← hc.eq, mul_smul, smul_inv_smul] at h1
    have : (c ^ q - c) * y = (g • y - c * y) - (g • y - h • c * y) - (h • c - c ^ q) * y := by ring
    rw [this]
    exact sub_mem (sub_mem (A y hy) h1) (mm _ (hh c) _ hy)
  have C : ∀ k : ℕ, ∀ y ∈ Q, g ^ k • y - c ^ k * y ∈ Q ^ 2 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      intro y hy
      have : g ^ (k + 1) • y - c ^ (k + 1) * y = (g ^ k • (g • y) - c ^ k * (g • y)) + c ^ k * (g • y - c * y) := by
        rw [pow_succ, mul_smul]; ring
      rw [this]
      exact add_mem (ih _ (hk y hy)) (Ideal.mul_mem_left _ _ (A y hy))
  intro z hz
  have hy : g⁻¹ • z ∈ Q := by simpa using add_mem (h0' z) hz
  obtain ⟨q, rfl⟩ : ∃ k, q = k + 1 := ⟨q - 1, by omega⟩
  have h1 := C (q + 1) _ hy
  have h2 := A _ hy
  have h3 := Bq _ hy
  rw [pow_succ g, mul_smul, smul_inv_smul] at h1
  rw [smul_inv_smul] at h2
  convert add_mem (sub_mem h1 h2) h3 using 1
  simp only [Nat.add_sub_cancel]; ring
end

theorem thTM : TM := by
  intro F L _ _ _ _ _ _ p a Q g hc hQ hp hg hn
  have hQ0 : Q ≠ ⊥ := Ring.ne_bot_of_isMaximal_of_not_isField hQ (RingOfIntegers.not_isField L)
  have : Finite (𝓞 L ⧸ Q) := Ring.HasFiniteQuotients.finiteQuotient hQ0
  have : Finite (𝓞 F ⧸ Q.under (𝓞 F)) := .of_injective _ Ideal.algebraMap_quotient_injective
  obtain ⟨h, hh⟩ := IsArithFrobAt.exists_of_isInvariant (𝓞 F) (L ≃ₐ[F] L) Q
  have h2 := pow_sub_one_smul_sub_mem_sq_of_commute hQ0 g h hg (inv_mem hg) _ Nat.card_pos hh (hc h)
  have h3 := smul_eq_self_of_smul_sub_mem_sq_of_pow_eq_one _ (pow_mem hg _) h2 (p ^ a) (fun H => hp (hQ.isPrime.mem_of_pow_mem a (by simpa using H)))
    (by rw [← pow_mul, mul_comm, pow_mul, hn, one_pow])
  ext x
  obtain ⟨u, v, -, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 L) x
  rw [map_div₀, map_div₀]
  exact congrArg₂ (· / ·) (congrArg (algebraMap (𝓞 L) L) (h3 u)) (congrArg (algebraMap (𝓞 L) L) (h3 v))
end ProPGrothendieck.MeasureValuedCocycles
