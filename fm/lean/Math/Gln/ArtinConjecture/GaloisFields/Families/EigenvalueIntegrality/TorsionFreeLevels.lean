import Gln.ArtinConjecture.GaloisFields.Statements.CuspidalCohomology.BottomDegree
import Gln.ArtinConjecture.GaloisFields.Families.LevelComparison.NebentypusKernelLevels
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.SphericalCommutativity.CosetRepresentatives
set_option autoImplicit false
open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.EigenvalueIntegrality
open ArtinGalois.Fam

section mat
variable {R : Type} [Ring R]

lemma one_add_pow (X : R) : ∀ (S : Subring R), X ∈ S → ∀ n : ℕ, ∃ Y ∈ S, (1 + X) ^ n = 1 + n • X + X * X * Y := by
  intro S hX n
  induction n with
  | zero => exact ⟨0, zero_mem _, by simp⟩
  | succ n ih =>
    obtain ⟨Y, hY, e⟩ := ih
    refine ⟨n • 1 + Y + Y * X, add_mem (add_mem (nsmul_mem (one_mem _) n) hY) (mul_mem hY hX), ?_⟩
    rw [pow_succ, e]
    simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, succ_nsmul, mul_one, one_mul, mul_assoc]
    abel

end mat

variable {B : Base} (D : Datum B) (w : RamanujanSelberg.Pl D.K)
local instance : Fintype (Fin D.N) := inferInstance

abbrev Mw : Type := Matrix (Fin D.N) (Fin D.N) (w.adicCompletion D.K)

def intMat : Subring (Mw D w) where
  carrier := {X | ∀ i j, X i j ∈ w.adicCompletionIntegers D.K}
  mul_mem' {a b} ha hb i j := by
    rw [Matrix.mul_apply]
    exact sum_mem fun l _ => mul_mem (ha i l) (hb l j)
  one_mem' i j := by
    rw [Matrix.one_apply]
    split_ifs
    · exact one_mem _
    · exact zero_mem _
  add_mem' {a b} ha hb i j := add_mem (ha i j) (hb i j)
  zero_mem' i j := zero_mem _
  neg_mem' {a} ha i j := neg_mem (ha i j)

lemma exists_bound : ∃ c : WithZero (Multiplicative ℤ), c ≠ 0 ∧ c < 1 ∧
    ∀ l : ℕ, l.Prime → c < Valued.v (l : w.adicCompletion D.K) := by
  have hn : ∀ l : ℕ, Valued.v (l : w.adicCompletion D.K) ≤ 1 := fun l =>
    (mem_adicCompletionIntegers (𝓞 D.K) D.K w).1 (natCast_mem _ l)
  by_cases h : ∃ l : ℕ, l.Prime ∧ Valued.v (l : w.adicCompletion D.K) < 1
  · obtain ⟨l0, hl0, hlt⟩ := h
    have h0 : Valued.v (l0 : w.adicCompletion D.K) ≠ 0 := by
      rw [Valuation.ne_zero_iff, ← map_natCast (algebraMap D.K (w.adicCompletion D.K))]
      exact (map_ne_zero _).2 (Nat.cast_ne_zero.2 hl0.ne_zero)
    have he : (WithZero.exp (-1 : ℤ)) < 1 := by
      rw [← WithZero.exp_zero, WithZero.exp_lt_exp]; norm_num
    have hlow : Valued.v (l0 : w.adicCompletion D.K) * WithZero.exp (-1 : ℤ) < Valued.v (l0 : w.adicCompletion D.K) :=
      mul_lt_of_lt_one_right (zero_lt_iff.2 h0) he
    refine ⟨_, mul_ne_zero h0 WithZero.exp_ne_zero, hlow.trans hlt, fun l hl => ?_⟩
    by_cases hll : l = l0
    · exact hll ▸ hlow
    refine (hlow.trans hlt).trans_le (le_of_not_gt fun hc => ?_)
    have hco : Nat.Coprime l l0 := (Nat.coprime_primes hl hl0).2 hll
    obtain ⟨a, b, hab⟩ := Nat.Coprime.isCoprime hco
    have e : (a : w.adicCompletion D.K) * (l : w.adicCompletion D.K) + (b : w.adicCompletion D.K) * (l0 : w.adicCompletion D.K) = 1 := by
      exact_mod_cast congrArg (Int.cast : ℤ → w.adicCompletion D.K) hab
    have hz : ∀ z : ℤ, Valued.v (z : w.adicCompletion D.K) ≤ 1 := fun z =>
      (mem_adicCompletionIntegers (𝓞 D.K) D.K w).1 (intCast_mem _ z)
    have := Valued.v.map_add_lt (g := 1) (x := (a : w.adicCompletion D.K) * (l : w.adicCompletion D.K))
      (y := (b : w.adicCompletion D.K) * (l0 : w.adicCompletion D.K))
      (by rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_left' (hz a)) hc)
      (by rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_left' (hz b)) hlt)
    rw [e, map_one] at this
    exact lt_irrefl _ this
  · refine ⟨WithZero.exp (-1 : ℤ), WithZero.exp_ne_zero, ?_, fun l hl => ?_⟩
    · rw [← WithZero.exp_zero, WithZero.exp_lt_exp]; norm_num
    · push Not at h
      refine lt_of_lt_of_le ?_ (h l hl)
      rw [← WithZero.exp_zero, WithZero.exp_lt_exp]; norm_num

lemma isOpen_isCompact_KO : IsOpen (RamanujanSelberg.KO w D.N : Set (GL (Fin D.N) (w.adicCompletion D.K))) ∧
    IsCompact (RamanujanSelberg.KO w D.N : Set (GL (Fin D.N) (w.adicCompletion D.K))) := by
  have e : (RamanujanSelberg.KO w D.N : Set (GL (Fin D.N) (w.adicCompletion D.K))) = ArtinGaloisProofs.DoubleCosetLeftReps.IntegralGeneralLinear₄ w D.N := Set.ext fun g =>
    (ArtinGaloisProofs.NebentypusLocalLevels.mem_maximalCompact_iff_mem_integralGL₂ w g).trans Iff.rfl
  rw [e]
  exact ArtinGaloisProofs.DoubleCosetLeftReps.isOpen_and_isCompact_KO

lemma sub_compact {H : Subgroup (GL (Fin D.N) (w.adicCompletion D.K))} (hle : H ≤ RamanujanSelberg.KO w D.N)
    (ho : IsOpen (H : Set (GL (Fin D.N) (w.adicCompletion D.K)))) : IsCompact (H : Set (GL (Fin D.N) (w.adicCompletion D.K))) :=
  (isOpen_isCompact_KO D w).2.of_isClosed_subset (H.isClosed_of_isOpen ho) hle

def cong (c : WithZero (Multiplicative ℤ)) : Subgroup (GL (Fin D.N) (w.adicCompletion D.K)) where
  carrier := {k | k ∈ RamanujanSelberg.KO w D.N ∧ ∀ i j, Valued.v ((k.val - 1) i j) ≤ c}
  mul_mem' {a b} ha hb := by
    refine ⟨mul_mem ha.1 hb.1, fun i j => ?_⟩
    rw [show (a * b).val - 1 = (a.val - 1) * b.val + (b.val - 1) by rw [Units.val_mul, sub_mul, one_mul]; abel,
      Matrix.add_apply, Matrix.mul_apply]
    refine Valued.v.map_add_le (Valued.v.map_sum_le fun l _ => ?_) (hb.2 i j)
    rw [map_mul]
    exact (mul_le_of_le_one_right' (((ArtinGaloisProofs.NebentypusLocalLevels.mem_maximalCompact_iff_mem_integralGL₂ w b).1 hb.1).1 l j)).trans (ha.2 i l)
  one_mem' := ⟨one_mem _, fun i j => by simp⟩
  inv_mem' {a} ha := by
    refine ⟨inv_mem ha.1, fun i j => ?_⟩
    rw [show (a⁻¹).val - 1 = -((a⁻¹).val * (a.val - 1)) by rw [mul_sub, mul_one, Units.inv_mul, neg_sub],
      Matrix.neg_apply, Valuation.map_neg, Matrix.mul_apply]
    refine Valued.v.map_sum_le fun l _ => ?_
    rw [map_mul]
    exact (mul_le_of_le_one_left' (((ArtinGaloisProofs.NebentypusLocalLevels.mem_maximalCompact_iff_mem_integralGL₂ w a).1 ha.1).2 i l)).trans (ha.2 l j)

lemma cong_torsionFree {c : WithZero (Multiplicative ℤ)} (hc : c < 1) (hl : ∀ l : ℕ, l.Prime → c < Valued.v (l : w.adicCompletion D.K)) :
    ∀ k ∈ cong D w c, ∀ m : ℕ, 0 < m → k ^ m = 1 → k = 1 := by
  have key : ∀ k ∈ cong D w c, ∀ l : ℕ, l.Prime → k ^ l = 1 → k = 1 := by
    intro k hk l hlp he
    have hI : k.val - 1 ∈ intMat D w := fun i j => (mem_adicCompletionIntegers (𝓞 D.K) D.K w).2 ((hk.2 i j).trans hc.le)
    obtain ⟨Y, hY, e⟩ := one_add_pow (k.val - 1) _ hI l
    rw [add_sub_cancel, ← Units.val_pow_eq_pow_val, he, Units.val_one, add_assoc, left_eq_add] at e
    by_contra hne
    obtain ⟨p, -, hp⟩ := Finset.exists_max_image Finset.univ
      (fun p : Fin D.N × Fin D.N => Valued.v ((k.val - 1) p.1 p.2))
      ⟨(⟨0, by have : D.N = 2 * B.b + 1 := B.hp; omega⟩, ⟨0, by have : D.N = 2 * B.b + 1 := B.hp; omega⟩), Finset.mem_univ _⟩
    set M := Valued.v ((k.val - 1) p.1 p.2)
    have hM0 : M ≠ 0 := fun h0 => hne (Units.ext (sub_eq_zero.1 (Matrix.ext fun i j =>
      Valued.v.zero_iff.1 (le_zero_iff.1 ((hp (i, j) (Finset.mem_univ _)).trans h0.le)))))
    have h1 : Valued.v (((k.val - 1) * (k.val - 1) * Y) p.1 p.2) ≤ M * c := by
      rw [mul_assoc, Matrix.mul_apply]
      refine Valued.v.map_sum_le fun a _ => ?_
      rw [map_mul, Matrix.mul_apply]
      refine mul_le_mul' (hp (p.1, a) (Finset.mem_univ _)) (Valued.v.map_sum_le fun b _ => ?_)
      rw [map_mul]
      exact (mul_le_of_le_one_right' ((mem_adicCompletionIntegers (𝓞 D.K) D.K w).1 (hY b p.2))).trans (hk.2 a b)
    have h2 : Valued.v ((l • (k.val - 1)) p.1 p.2) = Valued.v (l : w.adicCompletion D.K) * M := by
      rw [Matrix.smul_apply, nsmul_eq_mul, map_mul]
    rw [eq_neg_of_add_eq_zero_right e, Matrix.neg_apply, Valuation.map_neg, h2] at h1
    rw [mul_comm M c] at h1
    exact absurd (le_of_mul_le_mul_right h1 (zero_lt_iff.2 hM0)) (not_le.2 (hl l hlp))
  intro k hk m
  induction m using Nat.strong_induction_on generalizing k with
  | _ m ih =>
    intro hm he
    by_cases h1 : m = 1
    · simpa [h1] using he
    obtain ⟨l, hlp, r, rfl⟩ := Nat.exists_prime_and_dvd h1
    have hr : 0 < r := Nat.pos_of_mul_pos_left hm
    exact ih r (lt_mul_of_one_lt_left hr hlp.one_lt) k hk hr
      (key _ (pow_mem hk r) l hlp (by rw [← pow_mul, mul_comm, he]))

lemma cong_open (c : WithZero (Multiplicative ℤ)) (h0 : c ≠ 0) :
    IsOpen (cong D w c : Set (GL (Fin D.N) (w.adicCompletion D.K))) := by
  have hKO : IsOpen (RamanujanSelberg.KO w D.N : Set (GL (Fin D.N) (w.adicCompletion D.K))) := (isOpen_isCompact_KO D w).1
  refine hKO.inter ?_
  show IsOpen {k : GL (Fin D.N) (w.adicCompletion D.K) | ∀ i j, Valued.v ((k.val - 1) i j) ≤ c}
  simp only [Set.ofPred_forall]
  refine isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => ?_
  obtain ⟨a, ha⟩ := valuedAdicCompletion_surjective D.K w c
  have hb : IsOpen {x : w.adicCompletion D.K | Valued.v x ≤ c} := by
    have he : {x : w.adicCompletion D.K | Valued.v x ≤ c} = (fun x => x * a⁻¹) ⁻¹' (w.adicCompletionIntegers D.K : Set (w.adicCompletion D.K)) := by
      ext x
      show Valued.v x ≤ c ↔ x * a⁻¹ ∈ w.adicCompletionIntegers D.K
      rw [mem_adicCompletionIntegers, map_mul, map_inv₀, ha, mul_inv_le_iff₀ (zero_lt_iff.2 h0), one_mul]
    rw [he]
    exact (Valued.isOpen_valuationSubring _).preimage (continuous_mul_const a⁻¹)
  have hc : Continuous fun k : GL (Fin D.N) (w.adicCompletion D.K) => (k.val - 1) i j := by
    have h : Continuous fun k : GL (Fin D.N) (w.adicCompletion D.K) => k.val - 1 := Units.continuous_val.sub continuous_const
    exact h.matrix_elem i j
  exact hb.preimage hc

end ArtinGaloisProofs.EigenvalueIntegrality
