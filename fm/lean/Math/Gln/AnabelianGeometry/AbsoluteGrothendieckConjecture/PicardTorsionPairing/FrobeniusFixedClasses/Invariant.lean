import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClassGroupTorsion.FrobeniusSemilinear.InvariantSpan
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClassGroupTorsion.FiniteFieldRank.ActionOnPlaces

namespace AbsoluteGrothendieck.PicTorsionPairing
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.ClassGroupPTorsion
open AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch (ord deg LL dm Dv IsRiemannGenus)
noncomputable section

def twistedNormProd {F : Type} [Field F] (σ : F ≃+* F) (f : F) : ℕ → F
  | 0 => 1
  | i + 1 => f * σ (twistedNormProd σ f i)

theorem twistedNormProd_ne_zero {F : Type} [Field F] (σ : F ≃+* F) {f : F} (hf : f ≠ 0) (i : ℕ) : twistedNormProd σ f i ≠ 0 := by
  induction i with
  | zero => exact one_ne_zero
  | succ i ih => exact mul_ne_zero hf ((map_ne_zero σ).2 ih)

theorem twistedNormProd_smul {L F : Type} [Field L] [Field F] [Algebra L F] {Q : ℕ} {σ : F ≃+* F}
    (hσ : ∀ c : L, σ (algebraMap L F c) = algebraMap L F (c ^ Q)) (f : F) (i : ℕ) :
    ∃ s : ℕ, (1 ≤ i → 0 < s) ∧ ∀ d : L, twistedNormProd σ (d • f) i = d ^ s • twistedNormProd σ f i := by
  induction i with
  | zero => exact ⟨0, fun h => absurd h (by omega), fun d => by rw [pow_zero, one_smul]; rfl⟩
  | succ i ih =>
    obtain ⟨s, -, h⟩ := ih
    refine ⟨1 + s * Q, fun _ => by omega, fun d => ?_⟩
    rw [twistedNormProd, twistedNormProd, h, semilinear_map_smul hσ, smul_mul_smul_comm, pow_add, pow_one, pow_mul]

theorem exists_mul_apply_eq_of_twistedNormProd_eq_one (l : ℕ) [Fact l.Prime] {F : Type} [Field F] [Algebra (Fb l) F] {n : ℕ} (hn : 1 ≤ n) {σ : F ≃+* F}
    (hσ : ∀ c : Fb l, σ (algebraMap (Fb l) F c) = algebraMap (Fb l) F (c ^ l ^ n)) {f : F} {M : ℕ} (hM : 1 ≤ M)
    (h1 : twistedNormProd σ f M = 1) : ∃ b : F, b ≠ 0 ∧ f * σ b = b := by
  have hQ : 1 < l ^ n := Nat.one_lt_pow (by omega) (Fact.out : l.Prime).one_lt
  obtain ⟨R, hc, hR⟩ := exists_finset_pow_prime_pow_eq_self l (j := n * M) (Nat.mul_pos hn hM)
  rw [pow_mul] at hc hR
  by_contra hb
  push Not at hb
  have h0 : ∀ c ∈ R, ∑ i ∈ Finset.range M, c ^ (l ^ n) ^ i • twistedNormProd σ f i = 0 := fun c hcR => by
    by_contra hne
    refine hb _ hne ?_
    have e1 := Finset.sum_range_succ (fun i => c ^ (l ^ n) ^ i • twistedNormProd σ f i) M
    have e2 := Finset.sum_range_succ' (fun i => c ^ (l ^ n) ^ i • twistedNormProd σ f i) M
    have e3 : twistedNormProd σ f 0 = 1 := rfl
    rw [e1, h1, (hR c).1 hcR, pow_zero, pow_one, e3] at e2
    refine Eq.trans ?_ (add_right_cancel e2).symm
    rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [semilinear_map_smul hσ, mul_smul_comm, twistedNormProd, pow_succ (l ^ n), pow_mul]
  refine one_ne_zero ((Module.forall_dual_apply_eq_zero_iff (Fb l) (1 : F)).1 fun ψ => ?_)
  refine coeff_zero_eq_zero_of_linearized_sum_eq_zero hQ hM R hc (fun i => ψ (twistedNormProd σ f i)) fun c hcR => ?_
  have h2 := congrArg ψ (h0 c hcR)
  rw [map_sum, map_zero] at h2
  rw [← h2]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul]

theorem exists_perm_pow_fixes_finset {X : Type} {τ : Equiv.Perm X} (h : ∀ x : X, ∃ m : ℕ, 1 ≤ m ∧ (τ ^ m) x = x) (S : Finset X) :
    ∃ M : ℕ, 1 ≤ M ∧ ∀ x ∈ S, (τ ^ M) x = x := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨1, le_rfl, fun x hx => absurd hx (Finset.notMem_empty x)⟩
  | insert a S _ ih =>
    obtain ⟨M, hM, h1⟩ := ih
    obtain ⟨m, hm, h2⟩ := h a
    refine ⟨M * m, Nat.mul_pos hM hm, fun x hx => ?_⟩
    rcases Finset.mem_insert.1 hx with rfl | hx
    · rw [mul_comm, pow_mul]; exact Equiv.Perm.pow_apply_eq_self_of_apply_eq_self h2 M
    · rw [pow_mul]; exact Equiv.Perm.pow_apply_eq_self_of_apply_eq_self (h1 x hx) m

theorem invariant_of_perm_fixes_support {X : Type} {τ : Equiv.Perm X} {D : X →₀ ℤ} (h : ∀ x ∈ D.support, τ x = x) : Inv τ D := by
  intro x
  by_cases hx : x ∈ D.support
  · rw [h x hx]
  · by_cases hy : τ x ∈ D.support
    · exact absurd (τ.injective (h _ hy) ▸ hy) hx
    · rw [Finsupp.notMem_support_iff.1 hx, Finsupp.notMem_support_iff.1 hy]

theorem exists_invariant_perm_pow {X : Type} {τ : Equiv.Perm X} (h : ∀ x : X, ∃ m : ℕ, 1 ≤ m ∧ (τ ^ m) x = x) (D : X →₀ ℤ) :
    ∃ M : ℕ, 1 ≤ M ∧ Inv (τ ^ M) D := by
  obtain ⟨M, hM, h1⟩ := exists_perm_pow_fixes_finset h D.support
  exact ⟨M, hM, invariant_of_perm_fixes_support h1⟩

theorem exists_invariant_add_principal_divisor (l : ℕ) [Fact l.Prime] {F : Type} [Field F] [Algebra (RatFunc (Fb l)) F]
    [FiniteDimensional (RatFunc (Fb l)) F] [Algebra (Fb l) F] [IsScalarTower (Fb l) (RatFunc (Fb l)) F]
    {n : ℕ} (hn : 1 ≤ n) {σ : F ≃+* F}
    (hσ : ∀ c : Fb l, σ (algebraMap (Fb l) F c) = algebraMap (Fb l) F (c ^ l ^ n))
    {τ : Equiv.Perm (Place (Fb l) F)} (hτ : ∀ (V : Place (Fb l) F) (y : F), ord (τ V) (σ y) = ord V y)
    (hp : ∀ V : Place (Fb l) F, ∃ m : ℕ, 1 ≤ m ∧ (τ ^ m) V = V) (D : Dv (Fb l) F) {f : F} (hf : f ≠ 0)
    (hD : ∀ V : Place (Fb l) F, ord (τ V) f = D V - D (τ V)) :
    ∃ b : F, b ≠ 0 ∧ Inv τ (D + C.dv (Fb l) b) := by
  have hN : ∀ (i : ℕ) (V : Place (Fb l) F), ord ((τ ^ i) V) (twistedNormProd σ f i) = D V - D ((τ ^ i) V) := fun i V => by
    induction i with
    | zero => rw [pow_zero, Equiv.Perm.one_apply, sub_self]; exact C.ord_one V
    | succ i ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, twistedNormProd, C.ord_mul _ hf ((map_ne_zero σ).2 (twistedNormProd_ne_zero σ hf i)), hτ, hD, ih]
      ring
  obtain ⟨M, hM, hI⟩ := exists_invariant_perm_pow hp D
  obtain ⟨c, hc⟩ := C.const_of_regular (k := Fb l) (f := twistedNormProd σ f M) fun V => by
    obtain ⟨U, rfl⟩ := (τ ^ M).surjective V
    rw [hN, hI U, sub_self]
  have hc0 : c ≠ 0 := fun h => twistedNormProd_ne_zero σ hf M (by rw [hc, h, map_zero])
  obtain ⟨s, hs, h1⟩ := twistedNormProd_smul hσ f M
  obtain ⟨d, hd⟩ := IsAlgClosed.exists_pow_nat_eq c⁻¹ (hs hM)
  have hd0 : d ≠ 0 := fun h => inv_ne_zero hc0 (by rw [← hd, h, zero_pow (hs hM).ne'])
  obtain ⟨b, hb, e⟩ := exists_mul_apply_eq_of_twistedNormProd_eq_one l hn hσ (f := d • f) hM (by
    rw [h1, hd, hc, Algebra.smul_def, ← map_mul, inv_mul_cancel₀ hc0, map_one])
  refine ⟨b, hb, fun V => ?_⟩
  have h2 := congrArg (ord (τ V)) e
  rw [C.ord_mul _ (smul_ne_zero hd0 hf) ((map_ne_zero σ).2 hb), C.ord_smul _ hd0, hτ, hD] at h2
  rw [Finsupp.add_apply, Finsupp.add_apply, C.principalDivisor_apply₂, C.principalDivisor_apply₂]
  omega

end
end AbsoluteGrothendieck.PicTorsionPairing
