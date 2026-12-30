import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.TameInertia.RootsOfUnity
import Gln.AnabelianGeometry.Foundations.Valuations.TameInertia.FiniteOrbits

noncomputable section

namespace PadicSections
namespace G

variable {K : Type} [Field K]

open Classical in
def FrobeniusExponent (p : ℕ) (h : HE.GK K) (a k : ℕ) : ℕ :=
  if H : ∃ i : ℕ, ∀ y : HE.Cl K, y ^ (p ^ a) ^ k = y → h y = y ^ (p ^ a) ^ i then Classical.choose H else 0

variable {p : ℕ} [Fact p.Prime] [CharP K p]

def OrbitPeriod (g : HE.GK K) (x : HE.Cl K) : ℕ := Classical.choose (exists_pos_pow_apply_eq_self g x)

theorem orbitPeriod_spec (g : HE.GK K) (x : HE.Cl K) :
    1 ≤ OrbitPeriod g x ∧ (g ^ OrbitPeriod g x) x = x :=
  Classical.choose_spec (exists_pos_pow_apply_eq_self g x)

theorem frobeniusExponent_spec (h : HE.GK K) (a : ℕ) (ha : 1 ≤ a) (Hh : ∀ x : HE.Cl K, x ^ p ^ a = x → h x = x) {k : ℕ}
    (hk : 1 ≤ k) : ∀ y : HE.Cl K, y ^ (p ^ a) ^ k = y → h y = y ^ (p ^ a) ^ FrobeniusExponent p h a k := by
  have H := exists_forall_apply_eq_frobenius_pow h a ha Hh hk
  unfold FrobeniusExponent
  rw [dif_pos H]
  exact Classical.choose_spec H

theorem mul_per {g : HE.GK K} {x : HE.Cl K} {k : ℕ} (h : (g ^ k) x = x) (s : ℕ) : (g ^ (k * s)) x = x := by
  induction s with
  | zero => simp
  | succ s ih => rw [Nat.mul_succ, pow_add, AlgEquiv.mul_apply, h, ih]

theorem dvd_per {g : HE.GK K} {x : HE.Cl K} {k n : ℕ} (h : (g ^ k) x = x) (hkn : k ∣ n) : (g ^ n) x = x := by
  obtain ⟨s, rfl⟩ := hkn
  exact mul_per h s

theorem pow_apply_eq_of_dvd_sub {g : HE.GK K} {x : HE.Cl K} {k i i' : ℕ} (h : (g ^ k) x = x) (hd : (k : ℤ) ∣ (i : ℤ) - i') :
    (g ^ i) x = (g ^ i') x := by
  obtain ⟨c, hc⟩ := hd
  have hst : g ^ k ∈ MulAction.stabilizer (HE.GK K) x := by
    rw [MulAction.mem_stabilizer_iff, AlgEquiv.smul_def]; exact h
  have hst2 : (g ^ k) ^ c ∈ MulAction.stabilizer (HE.GK K) x := zpow_mem hst c
  rw [MulAction.mem_stabilizer_iff, AlgEquiv.smul_def] at hst2
  have e : g ^ i = g ^ i' * (g ^ k) ^ c := by
    rw [← zpow_natCast, ← zpow_natCast g i', ← zpow_natCast g k, ← zpow_mul, ← zpow_add]
    congr 1
    linarith
  rw [e, AlgEquiv.mul_apply, hst2]

theorem galois_pow_apply_of_mem_kSet {g₀ : HE.GK K} {a : ℕ} (Hg : ∀ x ∈ HE.kSet (K := K) p, g₀ x = x ^ p ^ a) {x : HE.Cl K}
    (hx : x ∈ HE.kSet (K := K) p) (i : ℕ) : (g₀ ^ i) x = x ^ (p ^ a) ^ i := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ', AlgEquiv.mul_apply, Hg _ (apply_mem_constants _ hx), ih, ← pow_mul, pow_succ]

theorem pow_frobeniusExponent_period_apply_eq (g₀ h : HE.GK K) (a : ℕ) (ha : 1 ≤ a) (Hh : ∀ x : HE.Cl K, x ^ p ^ a = x → h x = x)
    (x : HE.Cl K) {k : ℕ} (hk : 1 ≤ k) (hx : (g₀ ^ k) x = x) :
    (g₀ ^ FrobeniusExponent p h a (OrbitPeriod g₀ x)) x = (g₀ ^ FrobeniusExponent p h a k) x := by
  obtain ⟨hk0, hx0⟩ := orbitPeriod_spec g₀ x
  have hk' : 1 ≤ k * OrbitPeriod g₀ x := Nat.mul_pos hk hk0
  have S' := frobeniusExponent_spec (p := p) h a ha Hh hk'
  obtain ⟨ζ, hζ, -, hdiv⟩ := exists_finiteField_generator (K := K) (p := p) a ha hk
  obtain ⟨ζ₀, hζ₀, -, hdiv₀⟩ := exists_finiteField_generator (K := K) (p := p) a ha hk0
  have e1 : ζ ^ (p ^ a) ^ (FrobeniusExponent p h a (k * OrbitPeriod g₀ x)) = ζ ^ (p ^ a) ^ (FrobeniusExponent p h a k) := by
    rw [← S' ζ (pow_pow_mul_eq_self_of_base hζ _), frobeniusExponent_spec (p := p) h a ha Hh hk ζ hζ]
  have e2 : ζ₀ ^ (p ^ a) ^ (FrobeniusExponent p h a (k * OrbitPeriod g₀ x)) =
      ζ₀ ^ (p ^ a) ^ (FrobeniusExponent p h a (OrbitPeriod g₀ x)) := by
    rw [← S' ζ₀ (by rw [Nat.mul_comm k]; exact pow_pow_mul_eq_self_of_base hζ₀ k),
      frobeniusExponent_spec (p := p) h a ha Hh hk0 ζ₀ hζ₀]
  rw [← pow_apply_eq_of_dvd_sub hx0 (dvd_sub_of_frobenius_pow_eq hdiv₀ e2), pow_apply_eq_of_dvd_sub hx (dvd_sub_of_frobenius_pow_eq hdiv e1)]

def PowLimitMap (p : ℕ) (g₀ h : HE.GK K) (a : ℕ) (x : HE.Cl K) : HE.Cl K :=
  (g₀ ^ FrobeniusExponent p h a (OrbitPeriod g₀ x)) x

theorem powLimit_lim (g₀ h : HE.GK K) (a : ℕ) (ha : 1 ≤ a) (Hg : ∀ x ∈ HE.kSet (K := K) p, g₀ x = x ^ p ^ a)
    (Hh : ∀ x : HE.Cl K, x ^ p ^ a = x → h x = x) :
    ∃ ρ : HE.GK K, (∀ x, ∃ i : ℕ, ρ x = (g₀ ^ i) x) ∧ ∀ x ∈ HE.kSet (K := K) p, ρ x = h x := by
  have key : ∀ (x : HE.Cl K) {k : ℕ}, 1 ≤ k → OrbitPeriod g₀ x ∣ k →
      PowLimitMap p g₀ h a x = (g₀ ^ FrobeniusExponent p h a k) x := fun x k hk hd =>
    pow_frobeniusExponent_period_apply_eq g₀ h a ha Hh x hk (dvd_per (orbitPeriod_spec g₀ x).2 hd)
  have P := fun x => (orbitPeriod_spec g₀ x).1
  let φ : HE.Cl K →ₐ[K] HE.Cl K :=
    { toFun := PowLimitMap p g₀ h a
      map_one' := by simp [PowLimitMap]
      map_zero' := by simp [PowLimitMap]
      map_mul' := fun x y => by
        have hk := Nat.mul_pos (Nat.mul_pos (P x) (P y)) (P (x * y))
        rw [key (x * y) hk (dvd_mul_left _ _), key x hk (dvd_mul_of_dvd_left (dvd_mul_right _ _) _),
          key y hk (dvd_mul_of_dvd_left (dvd_mul_left _ _) _), map_mul]
      map_add' := fun x y => by
        have hk := Nat.mul_pos (Nat.mul_pos (P x) (P y)) (P (x + y))
        rw [key (x + y) hk (dvd_mul_left _ _), key x hk (dvd_mul_of_dvd_left (dvd_mul_right _ _) _),
          key y hk (dvd_mul_of_dvd_left (dvd_mul_left _ _) _), map_add]
      commutes' := fun c => AlgEquiv.commutes _ c }
  have hinj : Function.Injective φ := by
    intro x y hxy
    change PowLimitMap p g₀ h a x = PowLimitMap p g₀ h a y at hxy
    have hk := Nat.mul_pos (P x) (P y)
    rw [key x hk (dvd_mul_right _ _), key y hk (dvd_mul_left _ _)] at hxy
    exact (g₀ ^ _).injective hxy
  have hsurj : Function.Surjective φ := by
    intro y
    refine ⟨((g₀ ^ FrobeniusExponent p h a (OrbitPeriod g₀ y))⁻¹) y, ?_⟩
    change PowLimitMap p g₀ h a _ = y
    have hfix : (g₀ ^ OrbitPeriod g₀ y) (((g₀ ^ FrobeniusExponent p h a (OrbitPeriod g₀ y))⁻¹) y) =
        ((g₀ ^ FrobeniusExponent p h a (OrbitPeriod g₀ y))⁻¹) y := by
      rw [← AlgEquiv.mul_apply, ((Commute.pow_pow_self g₀ _ _).inv_right).eq, AlgEquiv.mul_apply,
        (orbitPeriod_spec g₀ y).2]
    unfold PowLimitMap
    rw [pow_frobeniusExponent_period_apply_eq g₀ h a ha Hh _ (P y) hfix, ← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply]
  refine ⟨AlgEquiv.ofBijective φ ⟨hinj, hsurj⟩, fun x => ⟨_, rfl⟩, ?_⟩
  intro x hx
  obtain ⟨n, hn, hxn⟩ := hx
  have hxC : x ^ (p ^ a) ^ n = x := by rw [← pow_mul, Nat.mul_comm a n]; exact pow_prime_pow_mul_eq_self₄ hxn a
  have hfx : (g₀ ^ n) x = x := by rw [galois_pow_apply_of_mem_kSet Hg ⟨n, hn, hxn⟩ n, hxC]
  change PowLimitMap p g₀ h a x = h x
  unfold PowLimitMap
  rw [pow_frobeniusExponent_period_apply_eq g₀ h a ha Hh x hn hfx, galois_pow_apply_of_mem_kSet Hg ⟨n, hn, hxn⟩ _, frobeniusExponent_spec h a ha Hh hn x hxC]

end G
end PadicSections
