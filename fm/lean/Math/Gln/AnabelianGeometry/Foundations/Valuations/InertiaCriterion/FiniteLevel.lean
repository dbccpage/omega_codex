import Gln.AnabelianGeometry.Foundations.Valuations.InertiaCriterion.Statements
import Gln.AnabelianGeometry.Foundations.Valuations.InertiaCriterion.InertiaSubgroup

namespace PadicSections
namespace G

variable {E A : Type} [Field E] [Field A] [Algebra E A]

section Quot
variable {N : Subgroup (GaloisClosureAutGroup E A)} [N.Normal]

theorem dvd_of_zpow_quotient_eq_one {r : ℕ} (hr : r.Prime) {x : GaloisClosureAutGroup E A} (hxN : x ∉ N) {M : ℕ}
    (hM : x ^ (r ^ M) ∈ N) {k : ℤ}
    (hk : ((x : GaloisClosureAutGroup E A ⧸ N)) ^ k = 1) : (r : ℤ) ∣ k := by
  have h1 : orderOf (x : GaloisClosureAutGroup E A ⧸ N) ∣ r ^ M := by
    apply orderOf_dvd_of_pow_eq_one
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
    exact hM
  obtain ⟨e, -, he⟩ := (Nat.dvd_prime_pow hr).mp h1
  have h2 : (orderOf (x : GaloisClosureAutGroup E A ⧸ N) : ℤ) ∣ k := orderOf_dvd_iff_zpow_eq_one.mpr hk
  rcases e with _ | e
  · exfalso
    rw [pow_zero, orderOf_eq_one_iff, QuotientGroup.eq_one_iff] at he
    exact hxN he
  · rw [he] at h2
    exact dvd_trans (by exact_mod_cast dvd_pow_self r (Nat.succ_ne_zero e)) h2

theorem intCast_eq_of_zpow_quotient_eq {r : ℕ} (hr : r.Prime) {x : GaloisClosureAutGroup E A} (hxN : x ∉ N) {M : ℕ}
    (hM : x ^ (r ^ M) ∈ N) {k k' : ℤ}
    (h : ((x : GaloisClosureAutGroup E A ⧸ N)) ^ k = ((x : GaloisClosureAutGroup E A ⧸ N)) ^ k') :
    ((k : ZMod r)) = (k' : ZMod r) := by
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub]
  apply dvd_of_zpow_quotient_eq_one hr hxN hM
  rw [zpow_sub, h, mul_inv_cancel]

variable (p : ℕ)

theorem geometricSpanWith_le_comap_zpowers (x : GaloisClosureAutGroup E A) :
    GeometricSpanWith p N x ≤ (Subgroup.zpowers (x : GaloisClosureAutGroup E A ⧸ N)).comap (QuotientGroup.mk' N) := by
  apply Subgroup.closure_le _ |>.mpr
  intro g hg
  rcases hg with rfl | hg
  · exact Subgroup.mem_zpowers _
  · have hgN : g ∈ N := hg.1
    rw [SetLike.mem_coe, Subgroup.mem_comap, QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff g).mpr hgN]
    exact one_mem _

theorem exists_zpow_eq_of_geometricSpanWith (x : GaloisClosureAutGroup E A) (h : GeometricSpanWith p N x) :
    ∃ k : ℤ, ((x : GaloisClosureAutGroup E A ⧸ N)) ^ k = ((h : GaloisClosureAutGroup E A) : GaloisClosureAutGroup E A ⧸ N) :=
  Subgroup.mem_zpowers_iff.mp (geometricSpanWith_le_comap_zpowers p x h.2)

noncomputable def CyclicQuotientChar (r : ℕ) (x : GaloisClosureAutGroup E A) :
    GeometricSpanWith p N x → Multiplicative (ZMod r) :=
  fun h => Multiplicative.ofAdd (((Classical.choose (exists_zpow_eq_of_geometricSpanWith p x h)) : ℤ) : ZMod r)

theorem cyclicQuotientChar_spec {r : ℕ} (hr : r.Prime) {x : GaloisClosureAutGroup E A} (hxN : x ∉ N) {M : ℕ}
    (hM : x ^ (r ^ M) ∈ N) (h : GeometricSpanWith p N x) {k : ℤ}
    (hk : ((x : GaloisClosureAutGroup E A ⧸ N)) ^ k = ((h : GaloisClosureAutGroup E A) : GaloisClosureAutGroup E A ⧸ N)) :
    CyclicQuotientChar p r x h = Multiplicative.ofAdd ((k : ZMod r)) := by
  unfold CyclicQuotientChar
  congr 1
  apply intCast_eq_of_zpow_quotient_eq hr hxN hM
  rw [Classical.choose_spec (exists_zpow_eq_of_geometricSpanWith p x h), hk]

noncomputable def CyclicQuotientCharHom {r : ℕ} (hr : r.Prime) {x : GaloisClosureAutGroup E A} (hxN : x ∉ N) {M : ℕ}
    (hM : x ^ (r ^ M) ∈ N) : GeometricSpanWith p N x →* Multiplicative (ZMod r) :=
  MonoidHom.mk' (CyclicQuotientChar p r x) (by
    intro a b
    obtain ⟨k1, h1⟩ := exists_zpow_eq_of_geometricSpanWith p x a
    obtain ⟨k2, h2⟩ := exists_zpow_eq_of_geometricSpanWith p x b
    rw [cyclicQuotientChar_spec p hr hxN hM a h1, cyclicQuotientChar_spec p hr hxN hM b h2,
      cyclicQuotientChar_spec p hr hxN hM (a * b) (k := k1 + k2)]
    · rw [Int.cast_add, ofAdd_add]
    · rw [zpow_add, h1, h2, Subgroup.coe_mul, QuotientGroup.mk_mul])

end Quot

variable (p : ℕ)

theorem exists_inertia_congr_mod_openNormal {r : ℕ} (hr : r.Prime) {x : GaloisClosureAutGroup E A} {N : Subgroup (GaloisClosureAutGroup E A)}
    (hNo : IsOpenNormalGalois N) (hxN : x ∉ N) {M : ℕ} (hM : x ^ (r ^ M) ∈ N) (hK : KilledByUnramifiedChars p r x) :
    ∃ W : ValuationSubring A, ∃ i : GaloisClosureAutGroup E A, IsInertiaElement i W ∧ x⁻¹ * i ∈ N := by
  have : N.Normal := hNo.1
  have : Fact r.Prime := ⟨hr⟩
  set χ := CyclicQuotientCharHom p hr hxN hM with hχ
  have hχx : χ ⟨x, geometricSpanWith_mem p N x⟩ ≠ 1 := by
    show CyclicQuotientChar p r x _ ≠ 1
    rw [cyclicQuotientChar_spec p hr hxN hM _ (k := 1) (by simp)]
    simp
  by_contra hno
  push Not at hno
  apply hχx
  apply hK N hNo χ
  refine ⟨fun h hN => ?_, fun h W _ hI => ?_⟩
  · show CyclicQuotientChar p r x h = 1
    rw [cyclicQuotientChar_spec p hr hxN hM h (k := 0)]
    · simp
    · rw [zpow_zero, eq_comm, QuotientGroup.eq_one_iff]; exact hN
  · by_contra hne
    obtain ⟨k, hk⟩ := exists_zpow_eq_of_geometricSpanWith p x h
    have hne' : ¬ (r : ℤ) ∣ k := by
      intro hd
      apply hne
      show CyclicQuotientChar p r x h = 1
      rw [cyclicQuotientChar_spec p hr hxN hM h hk, (ZMod.intCast_zmod_eq_zero_iff_dvd k r).mpr hd]
      rfl
    have hcop : IsCoprime k ((r : ℤ) ^ M) := by
      apply IsCoprime.pow_right
      exact (((Nat.prime_iff_prime_int.mp hr).irreducible.coprime_iff_not_dvd).mpr hne').symm
    obtain ⟨u, v, huv⟩ := hcop
    apply hno W (((h : GaloisClosureAutGroup E A)) ^ u)
    · exact (ClosureInertiaSubgroup W).zpow_mem (mem_IGrp.mpr hI) u
    · rw [← QuotientGroup.eq]
      have hxM : ((x : GaloisClosureAutGroup E A ⧸ N)) ^ ((r : ℤ) ^ M) = 1 := by
        rw [show ((r : ℤ) ^ M) = ((r ^ M : ℕ) : ℤ) by push_cast; rfl, zpow_natCast,
          ← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
        exact hM
      rw [QuotientGroup.mk_zpow, ← hk, ← zpow_mul]
      have : k * u = 1 - v * (r : ℤ) ^ M := by linarith
      rw [this, zpow_sub, zpow_one, zpow_mul', hxM, one_zpow, inv_one, mul_one]

end G
end PadicSections
