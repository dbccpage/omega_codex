import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.AxisChebotarev.RadicalStatements
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.DihedralInduction.OutsideRadical

set_option autoImplicit false
open Polynomial
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.PowerSumRadical

lemma not_dvd_pow {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p] {ι : Type} [Fintype ι] [Nonempty ι]
    (a : ι → ℕ) (m0 k n : ℕ) (hn : m0 + k ≤ n) (ha : Function.Injective fun i => (a i : ZMod (p ^ m0))) :
    ¬ (X ^ p ^ n - 1 : K[X]) ∣ (∑ i, X ^ a i) ^ k := by
  set g : K[X] := ∑ i, X ^ a i with hg
  have hp : p.Prime := Fact.out
  have hq : 0 < p ^ m0 := pow_pos hp.pos _
  have hF : ∀ j, (X ^ p ^ j - 1 : K[X]) = (X - C 1) ^ p ^ j := fun j => by
    rw [map_one, sub_pow_char_pow, one_pow]
  have hlow : ¬ (X ^ p ^ m0 - 1 : K[X]) ∣ g := by
    intro h
    set r : K[X] := ∑ i, X ^ (a i % p ^ m0) with hr
    have h1 : (X ^ p ^ m0 - 1 : K[X]) ∣ g - r := by
      rw [hg, hr, ← Finset.sum_sub_distrib]
      refine Finset.dvd_sum fun i _ => ?_
      conv => arg 2; arg 1; rw [← Nat.mod_add_div (a i) (p ^ m0), pow_add, pow_mul]
      rw [show (X : K[X]) ^ (a i % p ^ m0) * ((X : K[X]) ^ p ^ m0) ^ (a i / p ^ m0) - X ^ (a i % p ^ m0)
        = X ^ (a i % p ^ m0) * (((X : K[X]) ^ p ^ m0) ^ (a i / p ^ m0) - 1 ^ (a i / p ^ m0)) by ring]
      exact dvd_mul_of_dvd_right (sub_dvd_pow_sub_pow _ _ _) _
    have hrd : (X ^ p ^ m0 - 1 : K[X]) ∣ r := by
      have := dvd_sub h h1
      rwa [sub_sub_cancel] at this
    obtain ⟨i0⟩ := (inferInstance : Nonempty ι)
    have hcoef : r.coeff (a i0 % p ^ m0) = 1 := by
      rw [hr, finsetSum_coeff, Finset.sum_eq_single i0]
      · simp
      · intro b _ hb
        rw [coeff_X_pow, if_neg]
        intro e
        apply hb
        apply ha
        exact (ZMod.natCast_eq_natCast_iff' _ _ _).2 e.symm
      · simp
    have hr0 : r ≠ 0 := fun e => by simp [e] at hcoef
    refine (monic_X_pow_sub_C (1 : K) hq.ne').not_dvd_of_natDegree_lt hr0 ?_ (by rwa [map_one])
    rw [natDegree_X_pow_sub_C]
    refine lt_of_le_of_lt (natDegree_sum_le_of_forall_le _ _ fun i _ => ?_) (Nat.sub_lt hq one_pos)
    rw [natDegree_X_pow]
    exact Nat.le_sub_one_of_lt (Nat.mod_lt _ hq)
  intro h
  have hg0 : g ≠ 0 := fun e => hlow (e ▸ dvd_zero _)
  have hc : g.rootMultiplicity 1 < p ^ m0 := by
    rw [hF, ← le_rootMultiplicity_iff hg0] at hlow
    omega
  rw [hF, ← le_rootMultiplicity_iff (pow_ne_zero _ hg0), ← count_roots, roots_pow, Multiset.count_nsmul, count_roots] at h
  have h1 : k * g.rootMultiplicity 1 ≤ p ^ k * g.rootMultiplicity 1 :=
    Nat.mul_le_mul_right _ (Nat.lt_pow_self hp.one_lt).le
  have h2 : p ^ k * g.rootMultiplicity 1 < p ^ k * p ^ m0 := Nat.mul_lt_mul_of_pos_left hc (pow_pos hp.pos _)
  have h3 : p ^ k * p ^ m0 ≤ p ^ n := by
    rw [← pow_add]
    exact Nat.pow_le_pow_right hp.pos (by omega)
  omega

open ArtinGalois.Fam ArtinGaloisProofs.F8E_8b in
lemma rad_main {p : ℕ} [Fact p.Prime] {d : ℕ} {O : Type} [CommRing O] (m : Ideal O) (hm : m.IsMaximal)
    (hp : (p : O) ∈ m) {ι : Type} [Fintype ι] [Nonempty ι] (i0 : Fin d) (m0 : ℕ) (c : ℕ → ι → O)
    (w : ℕ → ι → Multiplicative (Fin d → ℤ_[p])) (τ : ArtinSoluble.Iwasawa O (Multiplicative (Fin d → ℤ_[p])))
    (hc : ∀ n i, c n i - 1 ∈ m)
    (hi : ∀ᶠ n in NatHyperfilter₂, Function.Injective fun i => PadicInt.toZModPow m0 (Multiplicative.toAdd (w n i) i0))
    (hl : IsIwasawaUltralimit p (fun n => ∑ i, algebraMap O _ (c n i) * ArtinSoluble.Iwasawa.of O (w n i)) τ) :
    τ ∉ (Ideal.span {(p : ArtinSoluble.Iwasawa O (Multiplicative (Fin d → ℤ_[p])))}).radical := by
  rintro ⟨k, hk⟩
  set n := m0 + k with hn
  haveI : NeZero (p ^ n) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  haveI := hm
  letI : Field (O ⧸ m) := Ideal.Quotient.field m
  have hK : (p : O ⧸ m) = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk m), Ideal.Quotient.eq_zero_iff_mem]
    exact hp
  haveI : CharP (O ⧸ m) p := by
    have h1 : ringChar (O ⧸ m) = p :=
      ((Nat.dvd_prime Fact.out).1 (ringChar.dvd hK)).resolve_left CharP.ringChar_ne_one
    exact h1 ▸ ringChar.charP _
  let F : (O ⧸ m)[X] := X ^ p ^ n - 1
  let A := AdjoinRoot F
  have hu : AdjoinRoot.root F ^ p ^ n = 1 := by
    have := AdjoinRoot.mk_self (f := F)
    simp only [F, map_sub, map_pow, AdjoinRoot.mk_X, map_one] at this
    exact sub_eq_zero.1 this
  let u : Aˣ := Units.ofPowEqOne (AdjoinRoot.root F) (p ^ n) hu (NeZero.ne _)
  have huu : u ^ p ^ n = 1 := Units.pow_ofPowEqOne hu (NeZero.ne _)
  let z : Multiplicative (Fin d → ℤ_[p]) → ZMod (p ^ n) := fun g => PadicInt.toZModPow n (Multiplicative.toAdd g i0)
  let χ : Multiplicative (Fin d → ℤ_[p]) →* Aˣ := MonoidHom.mk' (fun g => u ^ (z g).val) fun g h => by
    rw [← pow_val u huu]
    congr 2
    exact map_add (PadicInt.toZModPow n) _ _
  let U : OpenSubgroup (Multiplicative (Fin d → ℤ_[p])) :=
    { carrier := {g | z g = 0}
      mul_mem' := fun {a b} (ha : z a = 0) (hb : z b = 0) => by
        show PadicInt.toZModPow n (Multiplicative.toAdd a i0 + Multiplicative.toAdd b i0) = 0
        rw [map_add]
        exact (congrArg₂ (· + ·) ha hb).trans (add_zero _)
      one_mem' := map_zero (PadicInt.toZModPow n)
      inv_mem' := fun {a} (ha : z a = 0) => by
        show PadicInt.toZModPow n (-Multiplicative.toAdd a i0) = 0
        rw [map_neg]
        exact neg_eq_zero.2 ha
      isOpen' := by
        show IsOpen (z ⁻¹' {0})
        have hcn : Continuous fun g : Multiplicative (Fin d → ℤ_[p]) => Multiplicative.toAdd g i0 :=
          (continuous_apply i0).comp continuous_toAdd
        have he : (z ⁻¹' {0}) = (fun g : Multiplicative (Fin d → ℤ_[p]) => Multiplicative.toAdd g i0) ⁻¹' Metric.ball 0 ((p : ℝ) ^ (-(n : ℤ) + 1)) := by
          ext g
          show PadicInt.toZModPow n _ = 0 ↔ _ ∈ Metric.ball (0 : ℤ_[p]) _
          rw [← RingHom.mem_ker, PadicInt.ker_toZModPow, ← PadicInt.norm_le_pow_iff_mem_span_pow,
            Metric.mem_ball, dist_zero_right, PadicInt.norm_le_pow_iff_norm_lt_pow_add_one]
        rw [he]
        exact Metric.isOpen_ball.preimage hcn }
  have hU : ∀ g ∈ U, χ g = 1 := fun g (hg : z g = 0) => by
    show u ^ (z g).val = 1
    rw [hg, ZMod.val_zero, pow_zero]
  let f : O →+* A := (AdjoinRoot.of F).comp (Ideal.Quotient.mk m)
  let E : ArtinSoluble.Iwasawa.Level O U →+* A := ArtinSoluble.Iwasawa.evalLevel f χ U hU
  let Φ : ArtinSoluble.Iwasawa O (Multiplicative (Fin d → ℤ_[p])) →+* A := E.comp (ArtinSoluble.Iwasawa.proj U).toRingHom
  have hA : (p : A) = 0 := by
    rw [← map_natCast (AdjoinRoot.of F), hK, map_zero]
  obtain ⟨j, hj, hij⟩ := ((hl U 1).and hi).exists
  obtain ⟨y, hy⟩ := Ideal.mem_span_singleton.1 hk
  obtain ⟨y', hy'⟩ := Ideal.mem_span_singleton.1 hj
  have h0 := congrArg Φ hy
  rw [map_pow, map_mul, map_natCast, hA, zero_mul] at h0
  have hval : Φ τ = AdjoinRoot.mk F (∑ i, X ^ (z (w j i)).val) := by
    have h1 : Φ ((∑ i, algebraMap O _ (c j i) * ArtinSoluble.Iwasawa.of O (w j i)) - τ) = 0 := by
      show E (ArtinSoluble.Iwasawa.proj U _) = 0
      rw [hy', map_mul, map_pow, map_natCast, hA, pow_one, zero_mul]
    rw [map_sub, sub_eq_zero] at h1
    rw [← h1, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, map_pow, AdjoinRoot.mk_X]
    have e1 : Φ (algebraMap O _ (c j i)) = 1 := by
      show ArtinSoluble.Iwasawa.evalLevel f χ U hU (ArtinSoluble.Iwasawa.proj U (algebraMap O _ (c j i))) = 1
      rw [ArtinSoluble.Iwasawa.proj_algebraMap, ArtinSoluble.Iwasawa.evalLevel_single, map_one, Units.val_one, mul_one]
      show AdjoinRoot.of F (Ideal.Quotient.mk m (c j i)) = 1
      rw [(Ideal.Quotient.eq (y := 1)).2 (hc j i), map_one, map_one]
    rw [e1, one_mul]
    show ArtinSoluble.Iwasawa.evalLevel f χ U hU (ArtinSoluble.Iwasawa.proj U _) = _
    rw [ArtinSoluble.Iwasawa.proj_of, ArtinSoluble.Iwasawa.evalLevel_single, map_one, one_mul]
    rfl
  rw [hval, ← map_pow, AdjoinRoot.mk_eq_zero] at h0
  refine not_dvd_pow (p := p) _ m0 k n le_rfl ?_ h0
  intro a b hab
  apply hij
  have key : ∀ x : ℤ_[p], ((PadicInt.toZModPow n x).val : ZMod (p ^ m0)) = PadicInt.toZModPow m0 x := fun x => by
    rw [← PadicInt.cast_toZModPow m0 n (by omega) x, ZMod.cast_eq_val]
  simpa only [z, key] using hab

end ArtinGaloisProofs.PowerSumRadical

theorem ArtinGalois.Fam.AugmentationLimit.radSeq_holds : ArtinGalois.Fam.AugmentationLimit.RadSeq := by
  unfold ArtinGalois.Fam.AugmentationLimit.RadSeq
  intro p _ d O _ m hm hp ι _ _ i0 m0 u w τ hu hi hl
  exact ArtinGaloisProofs.PowerSumRadical.rad_main m hm hp i0 m0 u w τ hu hi hl
