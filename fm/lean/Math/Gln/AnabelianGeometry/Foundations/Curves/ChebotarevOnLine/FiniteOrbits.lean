import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.RationalFunctionFieldPlaces.ConjugatePlaces
import Gln.AnabelianGeometry.Foundations.Valuations.PlacesOfLine.ChebotarevStepStatement

noncomputable section

namespace PadicSections
namespace G
namespace FrobeniusOrbitFinite

open Polynomial HE LineArithmeticStep ConstantResidueUnique ChebotarevFiniteFieldSplit

variable (p : ℕ) [Fact p.Prime]

theorem frob_inj {x y : RatFuncZModClosure p} (j : ℕ) (h : x ^ (p ^ j) = y ^ (p ^ j)) : x = y := by
  have h2 : (x - y) ^ (p ^ j) = 0 := by rw [sub_pow_char_pow, h, sub_self]
  exact sub_eq_zero.mp (pow_eq_zero_iff (pow_ne_zero _ (Fact.out : p.Prime).ne_zero) |>.mp h2)

theorem orb_of_prim {n : ℕ} (hn : 1 ≤ n) {ω : RatFuncZModClosure p} (hω : IsPrimitiveRoot ω (p ^ n - 1)) :
    Orb p n ω := by
  have hp := (Fact.out : p.Prime)
  have h1 : 1 ≤ p ^ n := Nat.one_le_pow _ _ hp.pos
  refine ⟨hn, ?_, ?_⟩
  · have : ω ^ (p ^ n) = ω ^ (p ^ n - 1) * ω := by
      rw [← pow_succ, Nat.sub_add_cancel h1]
    rw [this, hω.pow_eq_one, one_mul]
  · intro i hi0 hin heq
    have hω0 : ω ≠ 0 := hω.ne_zero (by
      have : p ≤ p ^ n := Nat.le_self_pow (by omega) p
      have := hp.two_le
      omega)
    have h1i : 1 ≤ p ^ i := Nat.one_le_pow _ _ hp.pos
    have hpow : ω ^ (p ^ i - 1) = 1 := by
      have : ω ^ (p ^ i) = ω ^ (p ^ i - 1) * ω := by rw [← pow_succ, Nat.sub_add_cancel h1i]
      rw [this] at heq
      exact mul_eq_right₀ hω0 |>.mp heq
    have hd := hω.pow_eq_one_iff_dvd _ |>.mp hpow
    have hlt : p ^ i < p ^ n := Nat.pow_lt_pow_right hp.one_lt hin
    have hpos : 0 < p ^ i - 1 := by
      have : p ^ 1 ≤ p ^ i := Nat.pow_le_pow_right hp.pos hi0
      have : 2 ≤ p := hp.two_le
      simp at *; omega
    have := Nat.le_of_dvd hpos hd
    omega

theorem exists_prim {n : ℕ} (hn : 1 ≤ n) : ∃ ω : RatFuncZModClosure p, IsPrimitiveRoot ω (p ^ n - 1) := by
  have hp := (Fact.out : p.Prime)
  have hpn : p ≤ p ^ n := Nat.le_self_pow (by omega) p
  have h2 := hp.two_le
  have hpos : 0 < p ^ n - 1 := by omega
  haveI : NeZero ((p ^ n - 1 : ℕ) : RatFuncZModClosure p) := ⟨by
    intro h
    rw [CharP.cast_eq_zero_iff (RatFuncZModClosure p) p] at h
    have h3 : p ∣ p ^ n := dvd_pow_self p (by omega)
    have h4 : p ∣ p ^ n - (p ^ n - 1) := Nat.dvd_sub h3 h
    have h5 : p ^ n - (p ^ n - 1) = 1 := by omega
    rw [h5] at h4
    exact hp.one_lt.ne' (Nat.dvd_one.mp h4)⟩
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root (cyclotomic (p ^ n - 1) (RatFuncZModClosure p))
    (degree_cyclotomic_pos _ _ hpos).ne'
  exact ⟨z, (isRoot_cyclotomic_iff).mp hz⟩

theorem exists_orb {n : ℕ} (hn : 1 ≤ n) : ∃ ω : RatFuncZModClosure p, Orb p n ω := by
  obtain ⟨ω, hω⟩ := exists_prim p hn
  exact ⟨ω, orb_of_prim p hn hω⟩

theorem dvd_of_orb {n m : ℕ} {ω : RatFuncZModClosure p} (h : Orb p n ω) (hm : ω ^ (p ^ m) = ω) : n ∣ m := by
  have hmod := FrobeniusConjugatePoints.pow_mod p ω n h.2.1 m
  apply Nat.dvd_of_mod_eq_zero
  by_contra h0
  exact h.2.2 (m % n) (Nat.pos_of_ne_zero h0) (Nat.mod_lt _ (by have := h.1; omega))
    (hmod ▸ hm)

theorem orb_div {m f : ℕ} {a : RatFuncZModClosure p} (h : Orb p m a) (hf : 1 ≤ f) (hfm : f ∣ m) :
    Orb (p ^ f) (m / f) a := by
  obtain ⟨k, rfl⟩ := hfm
  have hk : f * k / f = k := Nat.mul_div_cancel_left k (by omega)
  rw [hk]
  refine ⟨?_, ?_, ?_⟩
  · rcases Nat.eq_zero_or_pos k with h0 | h0
    · subst h0; have := h.1; simp at this
    · exact h0
  · rw [← pow_mul]; exact h.2.1
  · intro i hi hik
    rw [← pow_mul]
    exact h.2.2 (f * i) (Nat.mul_pos (by omega) hi) (Nat.mul_lt_mul_of_pos_left hik (by omega))

theorem orbit_fin {w : RatFuncZModClosure p} (hw : w ∈ kF p) : {x : RatFuncZModClosure p | ∃ j, x ^ (p ^ j) = w}.Finite := by
  obtain ⟨n, hn, hwn⟩ := hw
  refine Set.Finite.subset ((Finset.range n).finite_toSet.image (fun k => w ^ (p ^ k))) ?_
  rintro x ⟨j, hj⟩
  have hx : x = w ^ (p ^ ((n - 1) * j)) := by
    apply frob_inj p j
    rw [hj, ← pow_mul, ← pow_add]
    have : (n - 1) * j + j = n * j := by
      rcases Nat.eq_zero_or_pos j with h0 | h0
      · subst h0; simp
      · have : n = (n - 1) + 1 := by omega
        conv_rhs => rw [this]
        ring
    rw [this]
    exact (FrobeniusPeriodicSubfield.pow_dvd (F := RatFuncZModClosure p) p hwn (dvd_mul_right n j)).symm
  refine ⟨(n - 1) * j % n, by simp [Nat.mod_lt _ (by omega : 0 < n)], ?_⟩
  rw [hx]
  exact (FrobeniusConjugatePoints.pow_mod p w n hwn _).symm

theorem roots_fin (D : Polynomial (ZMod p)) (hD : D ≠ 0) :
    {a : RatFuncZModClosure p | aeval a D = 0}.Finite := by
  classical
  have hm : D.map (algebraMap (ZMod p) (RatFuncZModClosure p)) ≠ 0 :=
    Polynomial.map_ne_zero hD
  refine Set.Finite.subset (D.map (algebraMap (ZMod p) (RatFuncZModClosure p))).roots.toFinset.finite_toSet ?_
  intro a ha
  simp only [Set.mem_setOf_eq] at ha
  simp only [Finset.mem_coe, Multiset.mem_toFinset]
  rw [mem_roots hm, IsRoot, eval_map, ← aeval_def, ha]

end FrobeniusOrbitFinite
end G
end PadicSections
