import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.KummerDatum.Defs
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.CompatibleCharacters.Statements
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.FrobeniusCharacters.FiniteLevel
import Gln.AnabelianGeometry.Foundations.FieldTheory.RootsOfUnityDegrees.FiniteRootsField

noncomputable section

namespace PadicSections
namespace G

theorem exists_pow_pow_eq_self_of_pow_eq_one {A : Type} [Field A] (p N : ℕ) (hN : 1 ≤ N)
    (hc : Nat.Coprime p N) (x : A) (hx : x ^ N = 1) : ∃ n : ℕ, 1 ≤ n ∧ x ^ (p ^ n) = x := by
  refine ⟨Nat.totient N, Nat.totient_pos.2 hN, ?_⟩
  have hm := Nat.ModEq.pow_totient hc
  have key : ∀ a : ℕ, x ^ a = x ^ (a % N) := fun a => by
    conv_lhs => rw [← Nat.div_add_mod a N, pow_add, pow_mul, hx, one_pow, one_mul]
  rw [key, hm, ← key, pow_one]

theorem exists_pow_pow_eq_self_of_pow {A : Type} [Field A] (p : ℕ) [CharP A p] (hp : p.Prime) (y : A) (n : ℕ)
    (hn : 1 ≤ n) (h : ∃ m : ℕ, 1 ≤ m ∧ (y ^ n) ^ (p ^ m) = y ^ n) :
    ∃ m : ℕ, 1 ≤ m ∧ y ^ (p ^ m) = y := by
  have : Fact p.Prime := ⟨hp⟩
  by_cases hy : y = 0
  · exact ⟨1, le_rfl, by rw [hy, zero_pow (pow_ne_zero _ hp.ne_zero)]⟩
  obtain ⟨m, hm, hym⟩ := h
  have hpm : 1 ≤ p ^ m := Nat.one_le_pow _ _ hp.pos
  have hp2 : 2 ≤ p ^ m := le_trans hp.two_le (Nat.le_self_pow (by omega) p)
  have h1 : y ^ (n * (p ^ m - 1)) = 1 := by
    have hyn : y ^ n ≠ 0 := pow_ne_zero _ hy
    have : (y ^ n) ^ (p ^ m - 1) * y ^ n = 1 * y ^ n := by
      rw [← pow_succ, Nat.sub_add_cancel hpm, hym, one_mul]
    rw [pow_mul]; exact mul_right_cancel₀ hyn this
  have hN0 : n * (p ^ m - 1) ≠ 0 := Nat.mul_ne_zero (by omega) (by omega)
  obtain ⟨e, N', hnd, hN⟩ := Nat.exists_eq_pow_mul_and_not_dvd hN0 p hp.ne_one
  have hN'0 : N' ≠ 0 := by rintro rfl; rw [mul_zero] at hN; exact hN0 hN
  have h2 : y ^ N' = 1 := by
    apply (iterateFrobenius A p e).injective
    simp only [iterateFrobenius_def, one_pow]
    rw [← pow_mul, mul_comm, ← hN, h1]
  exact exists_pow_pow_eq_self_of_pow_eq_one p N' (Nat.one_le_iff_ne_zero.2 hN'0)
    ((Nat.Prime.coprime_iff_not_dvd hp).2 hnd) y h2

open KummerCharacterFamilies in
theorem constantOfTrivialKummerFamily_of_fixedRoots (h3 : FixedRootsImpliesConstant) : ConstantOfTrivialKummerFamily := by
  intro p l hp hl hpl ka K _ _ _ _ _ hK D hR y hy0 hNt
  have : Fact p.Prime := ⟨hp⟩
  have : CharP (HE.Cl K) p := HE.charP_algClosure_of_algebra (ka := ka) p
  have : CharP D.Om p := HE.charP_of_evaluation hp hR.1 hR.2.2.1
  obtain ⟨n, hn, U, hU, h1U, hf⟩ := hNt
  obtain ⟨E, hEfin, hEU⟩ := (krullTopology_mem_nhds_one_iff K (HE.Cl K) U).1 (hU.mem_nhds h1U)
  let S : Subgroup (HE.GK K) := E.fixingSubgroup ⊓ MulAction.stabilizer (HE.GK K) y
  have hS : IsOpen (S : Set (HE.GK K)) :=
    E.fixingSubgroup_isOpen.inter (stabilizer_isOpen_of_isIntegral y)
  refine exists_pow_pow_eq_self_of_pow p hp y n hn (h3 p l hp hl hpl ka K hK (y ^ n) S hS ?_)
  intro c g hg hgb w hw
  have hgU : g ∈ U := hEU hg.1
  have hgy : g y = y := hg.2
  set b := max c 1 with hbdef
  have hb1 : 1 ≤ b := le_max_right _ _
  have hcb : c ≤ b := le_max_left _ _
  obtain ⟨z, hz⟩ := hR.2.1.1 b
  obtain ⟨N0, hN01, hQ, hdvd⟩ := card_rootsField_eq_pow_and_dvd_sub_one D.Om p l b hl hpl z hz
  have hQb : HE.Qb l D b = p ^ N0 := hQ
  have hp2 : 2 ≤ p ^ N0 := le_trans hp.two_le (Nat.le_self_pow (by omega) p)
  set Q1 := HE.Qb l D b - 1 with hQ1
  have hQ1pos : 0 < Q1 := by rw [hQ1, hQb]; omega
  have hdvd' : l ^ b ∣ Q1 := by rw [hQ1, hQb]; exact hdvd
  have : Fact l.Prime := ⟨hl⟩
  set v := padicValNat l Q1 with hv
  have hbv : b ≤ v := (padicValNat_dvd_iff_le hQ1pos.ne').1 hdvd'
  have hcv : c ≤ v := le_trans hcb hbv
  have hev : lpE l D b * l ^ v = Q1 := Nat.div_mul_cancel pow_padicValNat_dvd
  set e := lpE l D b with he
  set r := rt l D b y with hr
  have hrQ : r ^ Q1 = y := by
    rw [hr, rt, dif_pos hQ1pos]
    exact (Classical.choose_spec (IsAlgClosed.exists_pow_nat_eq y hQ1pos))
  have hr0 : r ≠ 0 := by rintro h0; rw [h0, zero_pow hQ1pos.ne'] at hrQ; exact hy0 hrQ.symm
  set q := g r / r with hq
  have hgr : g r = q * r := by rw [hq, div_mul_cancel₀ _ hr0]
  have hqQ : q ^ Q1 = 1 := by
    have h1 : (g r) ^ Q1 = r ^ Q1 := by rw [← map_pow, hrQ, hgy]
    rw [hgr, mul_pow] at h1
    exact mul_right_cancel₀ (pow_ne_zero _ hr0) (by rw [one_mul]; exact h1)
  set V := q ^ e with hV
  have hVl : V ^ (l ^ v) = 1 := by rw [hV, ← pow_mul, hev, hqQ]
  have hV0 : V ≠ 0 := by rintro h0; rw [h0, zero_pow (pow_ne_zero _ hl.ne_zero)] at hVl; simp at hVl
  have hVn : V ^ n = 1 := by
    have h := hf b hb1 g hgU hgb
    have hbr : brF l D y b g = guard l V := rfl
    rw [hbr, KummerCharacterFamilies.guard, dif_pos ⟨hV0, v, hVl⟩] at h
    have h' := congrArg (fun x : LR K l => ((x : (HE.Cl K)ˣ) : HE.Cl K)) h
    simpa using h'
  set u := r ^ e with hu
  have hgu : g u = V * u := by rw [hu, map_pow, hgr, mul_pow]
  set w0 := (u ^ (l ^ (v - c))) ^ n with hw0
  have hgw0 : g w0 = w0 := by
    rw [hw0, map_pow, map_pow, hgu, mul_pow, mul_pow, ← pow_mul, mul_comm (l ^ (v - c)) n, pow_mul,
      hVn, one_pow, one_mul]
  have hw0l : w0 ^ (l ^ c) = y ^ n := by
    rw [hw0, ← pow_mul, ← pow_mul, mul_comm n, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hcv,
      hu, pow_mul, ← pow_mul r, hev, hrQ]
  have hw00 : w0 ≠ 0 := by
    rintro h0; rw [h0, zero_pow (pow_ne_zero _ hl.ne_zero)] at hw0l
    exact hy0 (pow_eq_zero_iff (by omega) |>.1 hw0l.symm)
  set ζ := w / w0 with hζ
  have hζl : ζ ^ (l ^ c) = 1 := by rw [hζ, div_pow, hw, ← hw0l, div_self (pow_ne_zero _ hw00)]
  have hζk : ζ ∈ HE.kSet (K := K) p :=
    exists_pow_pow_eq_self_of_pow_eq_one p (l ^ c) (Nat.one_le_pow _ _ hl.pos)
      (Nat.Coprime.pow_right _ ((Nat.coprime_primes hp hl).2 hpl)) ζ hζl
  have hwζ : w = ζ * w0 := by rw [hζ, div_mul_cancel₀ _ hw00]
  rw [hwζ, map_mul, hgw0, hgb.2 ζ hζk]

end G
end PadicSections
