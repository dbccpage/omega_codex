import Mathlib
import Gln.AnabelianGeometry.GrothendieckTeichmuller.Statements.GaloisAction.Topology
import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.GrothendieckTeichmuller.Part05

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory.GaloisActionOnCovers
open PadicSections.GrothendieckTeichmullerTheory

theorem exists_oddPow_eq_mul_pow_of_congr {m w : ProfiniteInt₃} {k k' N d : ℕ} {j : ℤ} (hm : lp one m = one ^ k' * w ^ (N * d))
    (hj : (k : ℤ) = k' + N * j) : ∃ w' : ProfiniteInt₃, lp one m = one ^ k * w' ^ N := by
  let _ : CommGroup ProfiniteInt₃ := { (inferInstance : Group ProfiniteInt₃) with mul_comm := fun a b => (K.profiniteInt_commute a b).eq }
  refine ⟨(one ^ j)⁻¹ * w ^ d, ?_⟩
  have e : (one ^ k : ProfiniteInt₃) = one ^ k' * (one ^ j) ^ N := by
    rw [← zpow_natCast one k, hj, zpow_add, zpow_natCast, ← zpow_natCast (one ^ j), ← zpow_mul,
      mul_comm j]
  rw [hm, e, mul_pow, inv_pow, ← pow_mul, mul_comm d N]
  group

theorem circleExp_inv_eq_exp (N : ℕ) : ex (1 / N) = Complex.exp (2 * Real.pi * Complex.I / N) := by
  unfold ex; congr 1; push_cast; ring

theorem isPrimitiveRoot_circleExp_one_div {N : ℕ} (h : 0 < N) : IsPrimitiveRoot (ex (1 / N)) N := by
  rw [circleExp_inv_eq_exp]; exact Complex.isPrimitiveRoot_exp N h.ne'

theorem ex_one_div_eq_pow {N d : ℕ} (hN : 0 < N) (hd : 0 < d) : ex (1 / N) = ex (1 / (N * d : ℕ)) ^ d := by
  rw [circleExp_inv_eq_exp, circleExp_inv_eq_exp, ← Complex.exp_nat_mul]
  congr 1
  have : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  push_cast
  field_simp

theorem exists_ringEquiv_circleExp_eq_pow (τ : ℂ ≃+* ℂ) {N : ℕ} (h : 0 < N) : ∃ k : ℕ, τ (ex (1 / N)) = ex (1 / N) ^ k := by
  have : NeZero N := ⟨h.ne'⟩
  obtain ⟨i, -, hi⟩ := (isPrimitiveRoot_circleExp_one_div h).eq_pow_of_pow_eq_one (ξ := τ (ex (1 / N)))
    (by rw [← map_pow, (isPrimitiveRoot_circleExp_one_div h).pow_eq_one, map_one])
  exact ⟨i, hi.symm⟩

theorem exists_eq_add_mul_of_circleExp_pow_eq {N k k' : ℕ} (h : 0 < N) (e : ex (1 / N) ^ k = ex (1 / N) ^ k') :
    ∃ j : ℤ, (k : ℤ) = k' + N * j := by
  have h0 : ex (1 / N) ≠ 0 := (isPrimitiveRoot_circleExp_one_div h).ne_zero h.ne'
  have : ex (1 / N) ^ ((k : ℤ) - k') = 1 := by
    rw [zpow_sub₀ h0, zpow_natCast, zpow_natCast, e, div_self (pow_ne_zero _ h0)]
  obtain ⟨j, hj⟩ := ((isPrimitiveRoot_circleExp_one_div h).zpow_eq_one_iff_dvd _).1 this
  exact ⟨j, by linarith⟩

def CyclotomicCharacterLevelSet (τ : ℂ ≃+* ℂ) (L : ℕ) : Set ProfiniteInt₃ :=
  {m | ∀ k : ℕ, τ (ex (1 / L)) = ex (1 / L) ^ k → ∃ w : ProfiniteInt₃, lp one m = one ^ k * w ^ L}

theorem isClosed_cyclotomicCharacterLevelSet (τ : ℂ ≃+* ℂ) (L : ℕ) : IsClosed (CyclotomicCharacterLevelSet τ L) := by
  have hc : Continuous (lp one : ProfiniteInt₃ → ProfiniteInt₃) := by
    unfold lp; exact ((K.continuous_profinitePow one).mul (K.continuous_profinitePow one)).mul continuous_const
  have e : CyclotomicCharacterLevelSet τ L = ⋂ k : ℕ, ⋂ (_ : τ (ex (1 / L)) = ex (1 / L) ^ k),
      lp one ⁻¹' ((fun w : ProfiniteInt₃ => one ^ k * w ^ L) '' Set.univ) := by
    ext m; simp [CyclotomicCharacterLevelSet, eq_comm]
  rw [e]
  refine isClosed_iInter fun k => isClosed_iInter fun _ => IsClosed.preimage hc ?_
  exact (isCompact_univ.image (continuous_const.mul (continuous_pow L))).isClosed

theorem cyclotomicCharacterLevelSet_mul_subset (τ : ℂ ≃+* ℂ) {N d : ℕ} (hN : 0 < N) (hd : 0 < d) :
    CyclotomicCharacterLevelSet τ (N * d) ⊆ CyclotomicCharacterLevelSet τ N := by
  intro m hm k hk
  have hL : 0 < N * d := Nat.mul_pos hN hd
  obtain ⟨k', hk'⟩ := exists_ringEquiv_circleExp_eq_pow τ hL
  obtain ⟨w, hw⟩ := hm k' hk'
  have e : ex (1 / N) ^ k = ex (1 / N) ^ k' := by
    rw [← hk, ex_one_div_eq_pow hN hd, map_pow, hk', ← pow_mul, ← pow_mul, mul_comm k' d]
  obtain ⟨j, hj⟩ := exists_eq_add_mul_of_circleExp_pow_eq hN e
  exact exists_oddPow_eq_mul_pow_of_congr hw hj

theorem cyclotomicCharacterLevelSet_nonempty (τ : ℂ ≃+* ℂ) {e : ℕ} (he : 0 < e) : (CyclotomicCharacterLevelSet τ (2 * e)).Nonempty := by
  have hL : 0 < 2 * e := by omega
  obtain ⟨k', hk'⟩ := exists_ringEquiv_circleExp_eq_pow τ hL
  have hp : IsPrimitiveRoot (ex (1 / (2 * e : ℕ)) ^ k') (2 * e) := by
    rw [← hk']; exact (isPrimitiveRoot_circleExp_one_div hL).map_of_injective τ.injective
  have hc : k'.Coprime (2 * e) := ((isPrimitiveRoot_circleExp_one_div hL).pow_iff_coprime hL k').1 hp
  have ho : k' % 2 = 1 := by
    rcases Nat.even_or_odd k' with ⟨a, ha⟩ | ⟨a, ha⟩
    · exfalso
      have : 2 ∣ Nat.gcd k' (2 * e) := Nat.dvd_gcd ⟨a, by omega⟩ ⟨e, rfl⟩
      rw [hc] at this; omega
    · omega
  refine ⟨one ^ (k' / 2), fun k hk => ?_⟩
  have h1 : one = K.o := rfl
  have hm : lp one (one ^ (k' / 2)) = one ^ k' * (1 : ProfiniteInt₃) ^ (2 * e * 1) := by
    rw [one_pow, mul_one, lp, h1, K.generator_profinitePow, ← pow_add, ← pow_succ]
    congr 1; omega
  have e2 : ex (1 / (2 * e : ℕ)) ^ k = ex (1 / (2 * e : ℕ)) ^ k' := by rw [← hk, hk']
  obtain ⟨j, hj⟩ := exists_eq_add_mul_of_circleExp_pow_eq hL e2
  exact exists_oddPow_eq_mul_pow_of_congr hm hj

theorem exists_cyclotomicCharacter (τ : ℂ ≃+* ℂ) : ∃ m, Chi τ m := by
  let t : ℕ → Set ProfiniteInt₃ := fun n => CyclotomicCharacterLevelSet τ (n + 2).factorial
  have ht : Antitone t := by
    intro a b hab
    obtain ⟨d, hd⟩ := Nat.factorial_dvd_factorial (Nat.add_le_add_right hab 2)
    show CyclotomicCharacterLevelSet τ (b + 2).factorial ⊆ CyclotomicCharacterLevelSet τ (a + 2).factorial
    have hd0 : 0 < d := by
      rcases Nat.eq_zero_or_pos d with h | h
      · rw [h, mul_zero] at hd; exact absurd hd (Nat.factorial_ne_zero _)
      · exact h
    rw [hd]; exact cyclotomicCharacterLevelSet_mul_subset τ (Nat.factorial_pos _) hd0
  have hn : ∀ n, (t n).Nonempty := by
    intro n
    obtain ⟨e, he⟩ : 2 ∣ (n + 2).factorial := Nat.dvd_factorial (by norm_num) (by omega)
    show (CyclotomicCharacterLevelSet τ (n + 2).factorial).Nonempty
    rw [he]
    refine cyclotomicCharacterLevelSet_nonempty τ (Nat.pos_of_ne_zero fun h => ?_)
    rw [h, mul_zero] at he; exact Nat.factorial_ne_zero _ he
  obtain ⟨m, hm⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed t
    ht.directed_ge hn (fun n => (isClosed_cyclotomicCharacterLevelSet τ _).isCompact) (fun n => isClosed_cyclotomicCharacterLevelSet τ _)
  refine ⟨m, fun N k hN hk => ?_⟩
  have hmN : m ∈ t N := Set.mem_iInter.1 hm N
  obtain ⟨d, hd⟩ := Nat.dvd_factorial hN (by omega : N ≤ N + 2)
  have hd0 : 0 < d := by
    rcases Nat.eq_zero_or_pos d with h | h
    · rw [h, mul_zero] at hd; exact absurd hd (Nat.factorial_ne_zero _)
    · exact h
  have : m ∈ CyclotomicCharacterLevelSet τ (N * d) := by rw [← hd]; exact hmN
  exact cyclotomicCharacterLevelSet_mul_subset τ hN hd0 this k hk

end PadicSections.GrothendieckTeichmullerTheory.GaloisActionOnCovers
