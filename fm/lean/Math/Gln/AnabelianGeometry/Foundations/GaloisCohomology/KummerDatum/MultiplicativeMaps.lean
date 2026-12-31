import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.KummerDatum.FamilyMaps

noncomputable section

namespace PadicSections
namespace G
namespace KummerTwistRatio

open KummerCharacterFamilies

variable {K : Type} [Field K]

def IsMultiplicativeOnConstants (p : ℕ) (φ : HE.Cl K → HE.Cl K) : Prop :=
  (∀ x ∈ HE.kSet (K := K) p, ∀ y ∈ HE.kSet (K := K) p, φ (x * y) = φ x * φ y) ∧ φ 1 = 1

theorem constants_mul_mem (p : ℕ) {x y : HE.Cl K} (hx : x ∈ HE.kSet (K := K) p) (hy : y ∈ HE.kSet (K := K) p) :
    x * y ∈ HE.kSet (K := K) p := by
  obtain ⟨n, hn, hxn⟩ := hx
  obtain ⟨m, hm, hym⟩ := hy
  refine ⟨n * m, Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega)), ?_⟩
  rw [mul_pow, monoid_pow_pow_mul_eq_self₃ p n x hxn m, mul_comm n m, monoid_pow_pow_mul_eq_self₃ p m y hym n]

theorem constants_pow_mem₂ (p : ℕ) (hp : p.Prime) {x : HE.Cl K} (hx : x ∈ HE.kSet (K := K) p) (n : ℕ) :
    x ^ n ∈ HE.kSet (K := K) p := by
  induction n with
  | zero => exact ⟨1, le_rfl, by simp⟩
  | succ n ih => rw [pow_succ]; exact constants_mul_mem p ih hx

theorem mk_pow (p : ℕ) (hp : p.Prime) {φ : HE.Cl K → HE.Cl K} (hφ : IsMultiplicativeOnConstants p φ) {x : HE.Cl K}
    (hx : x ∈ HE.kSet (K := K) p) (n : ℕ) : φ (x ^ n) = φ x ^ n := by
  induction n with
  | zero => simpa using hφ.2
  | succ n ih => rw [pow_succ, hφ.1 _ (constants_pow_mem₂ p hp hx n) _ hx, ih, pow_succ]

theorem mk_of_aut (p : ℕ) {a a' : HE.Cl K → HE.Cl K} (hau : HE.IsInverseConstantAutPair p a a') : IsMultiplicativeOnConstants p a' := by
  obtain ⟨hm, hm', hinv, h1, hhom⟩ := hau
  have h1k : (1 : HE.Cl K) ∈ HE.kSet (K := K) p := ⟨1, le_rfl, by simp⟩
  refine ⟨fun x hx y hy => ?_, ?_⟩
  · have hs := (hhom _ (hm' hx) _ (hm' hy)).2
    rw [(hinv _ hx).1, (hinv _ hy).1] at hs
    rw [← hs, (hinv _ (constants_mul_mem p (hm' hx) (hm' hy))).2]
  · have := (hinv _ h1k).2; rwa [h1] at this

theorem mk_of_aut' (p : ℕ) {a a' : HE.Cl K → HE.Cl K} (hau : HE.IsInverseConstantAutPair p a a') : IsMultiplicativeOnConstants p a :=
  ⟨fun x hx y hy => (hau.2.2.2.2 x hx y hy).2, hau.2.2.2.1⟩

theorem mk_of_g (p : ℕ) (s : HE.GK K) : IsMultiplicativeOnConstants p (fun x => s x) :=
  ⟨fun x _ y _ => map_mul s x y, map_one s⟩

def rootsOfUnityHomOfConstants (p l : ℕ) (hp : p.Prime) (hl : l.Prime) (hpl : p ≠ l) (j : ℕ) (φ : HE.Cl K → HE.Cl K)
    (hφ : IsMultiplicativeOnConstants p φ) : rootsOfUnity (l ^ j) (HE.Cl K) →* rootsOfUnity (l ^ j) (HE.Cl K) where
  toFun ζ := ⟨Units.mk0 (φ (ζ : (HE.Cl K)ˣ)) (by
      intro h0
      have hz : ((ζ : (HE.Cl K)ˣ) : HE.Cl K) ^ (l ^ j) = 1 := by
        rw [← Units.val_pow_eq_pow_val, (mem_rootsOfUnity _ _).1 ζ.2, Units.val_one]
      have := mk_pow p hp hφ (mem_kSet_of_pow_prime_pow_eq_one₃ p l hp hl hpl j hz) (l ^ j)
      rw [hz, hφ.2, h0, zero_pow (pow_ne_zero _ hl.ne_zero)] at this
      exact one_ne_zero this), by
      rw [mem_rootsOfUnity]
      have hz : ((ζ : (HE.Cl K)ˣ) : HE.Cl K) ^ (l ^ j) = 1 := by
        rw [← Units.val_pow_eq_pow_val, (mem_rootsOfUnity _ _).1 ζ.2, Units.val_one]
      ext
      simp only [Units.val_pow_eq_pow_val, Units.val_mk0, Units.val_one]
      rw [← mk_pow p hp hφ (mem_kSet_of_pow_prime_pow_eq_one₃ p l hp hl hpl j hz), hz, hφ.2]⟩
  map_one' := by ext; simp [hφ.2]
  map_mul' a c := by
    have ha : ((a : (HE.Cl K)ˣ) : HE.Cl K) ^ (l ^ j) = 1 := by
      rw [← Units.val_pow_eq_pow_val, (mem_rootsOfUnity _ _).1 a.2, Units.val_one]
    have hc : ((c : (HE.Cl K)ˣ) : HE.Cl K) ^ (l ^ j) = 1 := by
      rw [← Units.val_pow_eq_pow_val, (mem_rootsOfUnity _ _).1 c.2, Units.val_one]
    ext
    simp [hφ.1 _ (mem_kSet_of_pow_prime_pow_eq_one₃ p l hp hl hpl j ha) _ (mem_kSet_of_pow_prime_pow_eq_one₃ p l hp hl hpl j hc)]

theorem mk_comm (p l : ℕ) (hp : p.Prime) (hl : l.Prime) (hpl : p ≠ l) {φ ψ : HE.Cl K → HE.Cl K}
    (hφ : IsMultiplicativeOnConstants p φ) (hψ : IsMultiplicativeOnConstants p ψ) {x : HE.Cl K} (j : ℕ) (hx : x ^ (l ^ j) = 1) :
    φ (ψ x) = ψ (φ x) := by
  have hx0 : x ≠ 0 := by rintro rfl; rw [zero_pow (pow_ne_zero _ hl.ne_zero)] at hx; simp at hx
  let ζ : rootsOfUnity (l ^ j) (HE.Cl K) :=
    ⟨Units.mk0 x hx0, by rw [mem_rootsOfUnity]; ext; simp [hx]⟩
  haveI : NeZero (l ^ j) := ⟨pow_ne_zero _ hl.ne_zero⟩
  haveI : IsCyclic (rootsOfUnity (l ^ j) (HE.Cl K)) := rootsOfUnity.isCyclic _ _
  obtain ⟨m, hm⟩ := MonoidHom.map_cyclic (rootsOfUnityHomOfConstants p l hp hl hpl j φ hφ)
  obtain ⟨m', hm'⟩ := MonoidHom.map_cyclic (rootsOfUnityHomOfConstants p l hp hl hpl j ψ hψ)
  have e3 : rootsOfUnityHomOfConstants p l hp hl hpl j φ hφ (rootsOfUnityHomOfConstants p l hp hl hpl j ψ hψ ζ) =
      rootsOfUnityHomOfConstants p l hp hl hpl j ψ hψ (rootsOfUnityHomOfConstants p l hp hl hpl j φ hφ ζ) := by
    rw [hm (rootsOfUnityHomOfConstants p l hp hl hpl j ψ hψ ζ), hm' (rootsOfUnityHomOfConstants p l hp hl hpl j φ hφ ζ), hm' ζ, hm ζ,
      ← zpow_mul, ← zpow_mul, mul_comm]
  have := congrArg (fun z : rootsOfUnity (l ^ j) (HE.Cl K) => ((z : (HE.Cl K)ˣ) : HE.Cl K)) e3
  simpa [rootsOfUnityHomOfConstants, ζ] using this

end KummerTwistRatio
end G
end PadicSections
