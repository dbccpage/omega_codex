import Gln.ForMathlib.Compatibility02.Lemmas
import Gln.ForMathlib.Compatibility02.LemmasPart02
later_mathlib

noncomputable section

theorem Padic.norm_natCast_le_of_dvd {l M M' : ℕ} [Fact l.Prime] (dvd : M ∣ M') :
    ‖(M' : ℚ_[l])‖ ≤ ‖(M : ℚ_[l])‖ := by
  obtain ⟨c, rfl⟩ := dvd
  grw [Nat.cast_mul, norm_mul, IsUltrametricDist.norm_natCast_le_one ℚ_[l] c, mul_one]

namespace PadicInt

variable {l N : ℕ} [Fact l.Prime] {x : ℤ_[l]}

theorem natCast_dvd_iff (hN : N ≠ 0) : (N : ℤ_[l]) ∣ x ↔ toZModPow (N.factorization l) x = 0 := by
  have unit : IsUnit ((ordCompl[l] N : ℕ) : ℤ_[l]) :=
    isUnit_iff.2 (norm_natCast_eq_one_iff.2 (Nat.coprime_ordCompl Fact.out hN))
  conv_lhs => rw [← Nat.ordProj_mul_ordCompl_eq_self N l]
  rw [Nat.cast_mul, unit.mul_right_dvd, ← RingHom.mem_ker, ker_toZModPow, Ideal.mem_span_singleton,
    Nat.cast_pow]

theorem dvd_iff_norm_le {a : ℤ_[l]} : a ∣ x ↔ ‖x‖ ≤ ‖a‖ :=
  (Valuation.integer.integers (NormedField.valuation (K := ℚ_[l]))).dvd_iff_le

end PadicInt

instance Nat.Primes.fact_prime (l : Nat.Primes) : Fact l.1.Prime := ⟨l.2⟩

def ProfiniteInt : Type := ∀ l : Nat.Primes, ℤ_[l]
deriving CommRing, CharZero, TopologicalSpace, IsTopologicalRing, CompactSpace, T2Space

namespace ProfiniteInt

instance : Module.IsTorsionFree ℤ ProfiniteInt :=
  inferInstanceAs (Module.IsTorsionFree ℤ (∀ l : Nat.Primes, ℤ_[l]))

variable {N N' : ℕ} [NeZero N] [NeZero N'] {x y : ProfiniteInt}

def toPadicInt (l : ℕ) [prime : Fact l.Prime] : ProfiniteInt →+* ℤ_[l] :=
  Pi.evalRingHom (fun l : Nat.Primes ↦ ℤ_[l]) ⟨l, prime.out⟩

theorem ext_toPadicInt (eq : ∀ (l : ℕ) [Fact l.Prime], toPadicInt l x = toPadicInt l y) : x = y :=
  funext fun l ↦ eq l.1

theorem dvd_iff_forall_dvd : x ∣ y ↔ ∀ (l : ℕ) [Fact l.Prime], toPadicInt l x ∣ toPadicInt l y :=
  ⟨fun dvd _ _ ↦ map_dvd _ dvd, fun dvd ↦ pi_dvd_iff.2 fun l ↦ dvd l.1⟩

@[irreducible] def reduce (N : ℕ) [NeZero N] : ProfiniteInt →+* ZMod N :=
  (ZMod.equivPi N (NeZero.ne N)).symm.toRingHom.comp <| RingHom.pi fun l : N.primeFactors ↦
    haveI : Fact l.1.Prime := ⟨Nat.prime_of_mem_primeFactors l.2⟩
    (PadicInt.toZModPow (N.factorization l)).comp (toPadicInt l)

theorem reduce_eq_zero_iff_dvd : reduce N x = 0 ↔ (N : ProfiniteInt) ∣ x := by
  simp only [dvd_iff_forall_dvd, map_natCast, PadicInt.natCast_dvd_iff (NeZero.ne N)]
  rw [reduce, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
    EmbeddingLike.map_eq_zero_iff]
  refine ⟨fun zero l _ ↦ ?_, fun zero ↦ funext fun l ↦ ?_⟩
  · by_cases mem : l ∈ N.primeFactors
    · exact congrFun zero ⟨l, mem⟩
    ·
      rw [Finsupp.notMem_support_iff.1 mem]
      exact Subsingleton.elim (α := ZMod 1) _ _
  · have : Fact l.1.Prime := ⟨Nat.prime_of_mem_primeFactors l.2⟩
    exact zero l

theorem reduce_eq_iff_exists_add : reduce N x = reduce N y ↔ ∃ w, x = y + N • w := by
  rw [← sub_eq_zero, ← map_sub, reduce_eq_zero_iff_dvd]
  simp only [dvd_def, sub_eq_iff_eq_add', nsmul_eq_mul]

theorem reduce_eq_iff_forall_norm_le : reduce N x = reduce N y ↔
    ∀ (l : ℕ) [Fact l.Prime], ‖(toPadicInt l x - toPadicInt l y : ℚ_[l])‖ ≤ ‖(N : ℚ_[l])‖ := by
  rw [← sub_eq_zero, ← map_sub, reduce_eq_zero_iff_dvd]
  simp only [dvd_iff_forall_dvd, PadicInt.dvd_iff_norm_le, map_sub, map_natCast]
  rfl

theorem intCast_dvd_iff {n m : ℤ} : (n : ProfiniteInt) ∣ m ↔ n ∣ m := by
  refine ⟨fun dvd ↦ ?_, Int.cast_dvd_cast n m⟩
  obtain rfl | hn := eq_or_ne n 0
  · simpa using dvd
  have : NeZero n.natAbs := ⟨by omega⟩
  have zero : (n : ZMod n.natAbs) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd ..).2 Int.natAbs_dvd_self
  rw [← Int.natAbs_dvd, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  simpa [zero] using map_dvd (reduce n.natAbs) dvd

theorem exists_eq_intCast_add (N : ℕ) [NeZero N] (x : ProfiniteInt) :
    ∃ (z : ℤ) (w : ProfiniteInt), x = z + N • w :=
  ⟨(reduce N x).val, reduce_eq_iff_exists_add.1 (by simp)⟩

theorem apply_eq_reduce (f : ProfiniteInt →+* ZMod N) (x : ProfiniteInt) : f x = reduce N x := by
  obtain ⟨z, w, rfl⟩ := exists_eq_intCast_add N x
  simp

theorem castHom_reduce (dvd : N ∣ N') (x : ProfiniteInt) :
    ZMod.castHom dvd (ZMod N) (reduce N' x) = reduce N x :=
  apply_eq_reduce ((ZMod.castHom dvd _).comp (reduce N')) x

theorem natCast_val_reduce (dvd : N ∣ N') (x : ProfiniteInt) :
    ((reduce N' x).val : ZMod N) = reduce N x :=
  (ZMod.natCast_val _).trans (castHom_reduce dvd x)

theorem toZModPow_toPadicInt (l : ℕ) [Fact l.Prime] (k : ℕ) (x : ProfiniteInt) :
    (toPadicInt l x).toZModPow k = reduce (l ^ k) x :=
  apply_eq_reduce ((PadicInt.toZModPow k).comp (toPadicInt l)) x

theorem ext_reduce (h : ∀ (N : ℕ) [NeZero N], reduce N x = reduce N y) : x = y :=
  ext_toPadicInt fun l _ ↦ PadicInt.ext_of_toZModPow.1 fun k ↦ by
    rw [toZModPow_toPadicInt, toZModPow_toPadicInt, h]

theorem continuous_reduce (N : ℕ) [NeZero N] : Continuous (reduce N) := by
  have closed : IsClosed ((reduce N).toAddMonoidHom.ker : Set ProfiniteInt) := by
    convert (isCompact_range (continuous_const_mul (N : ProfiniteInt))).isClosed
    exact Set.ext fun _ ↦ reduce_eq_zero_iff_dvd.trans (exists_congr fun _ ↦ eq_comm)
  refine continuous_of_continuousAt_zero (reduce N) ?_
  simpa [ContinuousAt] using!
    (AddSubgroup.isOpen_of_isClosed_of_finiteIndex _ closed).mem_nhds (zero_mem _)

end ProfiniteInt
