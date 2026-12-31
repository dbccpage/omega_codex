import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ChebotarevOnLine.PointChoice
import Gln.AnabelianGeometry.Foundations.FieldTheory.FiniteConstantFields.MinimalPolynomialCoefficients
import Gln.AnabelianGeometry.Foundations.Valuations.RationalFunctionFieldPlaces.LiftingTheExponent
import Gln.AnabelianGeometry.Foundations.FieldTheory.LinearFactorRoots.CyclicExtension
import Gln.AnabelianGeometry.Foundations.FieldTheory.FiniteConstantFields.FieldChoice
import Gln.AnabelianGeometry.Foundations.FieldTheory.KummerAutomorphism.Main

noncomputable section

namespace PadicSections
namespace G
namespace ChebotarevTwoPointsProof

open Polynomial HE LineArithmeticStep ConstantResidueUnique ChebotarevFiniteFieldSplit ChebotarevPoints SeparableGeneratorBezout

theorem pow_eq_pow_of_pow_eq_one_of_modEq₂ {R : Type} [Monoid R] {ξ : R} {k : ℕ} (hξ : ξ ^ k = 1) {n m : ℕ}
    (h : n ≡ m [MOD k]) : ξ ^ n = ξ ^ m := by
  rw [← Nat.mod_add_div n k, ← Nat.mod_add_div m k, show n % k = m % k from h, pow_add, pow_add,
    pow_mul, pow_mul, hξ, one_pow, one_pow]

theorem modEq_of_primitiveRoot_pow_eq {R : Type} [CommMonoid R] {ξ : R} {k : ℕ} (hξ : IsPrimitiveRoot ξ k)
    (hk : 0 < k) {n m : ℕ} (h : ξ ^ n = ξ ^ m) : n ≡ m [MOD k] := by
  have e1 : ξ ^ n = ξ ^ (n % k) := pow_eq_pow_of_pow_eq_one_of_modEq₂ hξ.pow_eq_one (Nat.mod_modEq n k).symm
  have e2 : ξ ^ m = ξ ^ (m % k) := pow_eq_pow_of_pow_eq_one_of_modEq₂ hξ.pow_eq_one (Nat.mod_modEq m k).symm
  exact hξ.pow_inj (Nat.mod_lt _ hk) (Nat.mod_lt _ hk) (e1.symm.trans (h.trans e2))

theorem fix_one {R : Type} [Monoid R] {ξ : R} {k N : ℕ} (hξ : ξ ^ k = 1) (h : k ∣ N - 1)
    (hN : 1 ≤ N) : ξ ^ N = ξ := by
  obtain ⟨c, hc⟩ := h
  have : N = k * c + 1 := by omega
  rw [this, pow_succ, pow_mul, hξ, one_pow, one_mul]

theorem chebotarevTwoPoints_of_inputs (hF : ChebotarevStepInputs.ExistsFiniteFieldExactPower) (hT : ChebotarevStepInputs.ExistsAutomorphismMovingRadical) : ChebotarevTwoPoints := by
  intro hC p l _ hl hpl k' hk' hμ N hN Si hSi w₀ hw₀ w₁ hw₁
  classical
  have hp := (Fact.out : p.Prime)
  have hw₀k : w₀ ∈ kF p := hw₀
  have hw₁k : ∀ w ∈ w₁, w ∈ kF p := fun w hw => (hw₁ w hw).1
  obtain ⟨n, dd, hdN⟩ := SeparableGeneratorBezout.gen_N p N hN
  set S₀ : Finset (RatFuncZModClosure p) := Finset.univ.biUnion (fun i => (dd i).R.toFinset) with hS₀
  have hmS₀ : ∀ i, ∀ ρ ∈ (dd i).R, ρ ∈ S₀ := fun i ρ hρ => by
    rw [hS₀, Finset.mem_biUnion]; exact ⟨i, Finset.mem_univ _, Multiset.mem_toFinset.mpr hρ⟩
  have hsepS₀ : ∀ x ∈ S₀, x ∈ separableClosure (RatFunc (ZMod p)) (RatFuncZModClosure p) := by
    intro x hx
    rw [hS₀, Finset.mem_biUnion] at hx
    obtain ⟨i, _, hi⟩ := hx
    exact SeparableRootExtension.root_sep p (dd i) (Multiset.mem_toFinset.mp hi)
  obtain ⟨L₀, hL₀f, _, hL₀S⟩ := SeparableRootExtension.mk_L p S₀ hsepS₀
  obtain ⟨f, b, s, hf1, hfk, hb, hb', hb1, hb2, hn₀, hs1, hls, hfact, hq0, hq1, hne⟩ :=
    hF p l hl hpl k' hk' hμ w₀ hw₀ w₁ hw₁ (Module.finrank (RatFunc (ZMod p)) L₀)
  have hlb0 : l ^ b ≠ 0 := pow_ne_zero _ hl.ne_zero
  have hfs : 1 ≤ f * s := FrobeniusPeriodicSubfield.one_le_mul hf1 hs1
  have hqs : (p ^ f) ^ s = p ^ (f * s) := by rw [pow_mul]
  have hph0 : FrobeniusConjugateProduct (p ^ f) s w₀ w₁ (cX p) ≠ 0 :=
    ConjugateProductFixed.conjugateProduct_ne_zero p (p ^ f) s w₀ (cX p) w₁ (fun j _ => (cX_ne_of_mem_kF p (pow_mem hw₀k _)).symm)
      (fun j _ w hw => (cX_ne_of_mem_kF p (pow_mem (hw₁k w hw) _)).symm)
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (FrobeniusConjugateProduct (p ^ f) s w₀ w₁ (cX p))
    (Nat.pos_of_ne_zero hlb0)
  have hy0 : y ≠ 0 := by rintro rfl; rw [zero_pow hlb0] at hy; exact hph0 hy.symm
  have hpl' : ¬ p ∣ l ^ b := fun h =>
    hpl ((Nat.prime_dvd_prime_iff_eq hp hl).mp (hp.dvd_of_dvd_pow h))
  have hysep := SeparableRootExtension.sep_of_pow p (l ^ b) hpl' (ConstantFixingAutomorphism.Ph_cX_mem_separableClosure p (p ^ f) s hw₀k hw₁k) hph0 hy
  obtain ⟨ξ, hξk', hξ⟩ := hμ (2 * b)
  have hξk : ξ ∈ kF p := hk' hξk'
  obtain ⟨ω, hω⟩ := FrobeniusOrbitFinite.exists_orb p hfs
  have hωk : ω ∈ kF p := (FrobeniusPeriodicSubfield.mem_sub (F := RatFuncZModClosure p) p).mpr ⟨f * s, hω.1, hω.2.1⟩
  obtain ⟨L, hLf, hLg, hLS⟩ := SeparableRootExtension.mk_L p (insert y (insert ξ (insert ω S₀))) (by
    intro x hx
    simp only [Finset.mem_insert] at hx
    rcases hx with rfl | rfl | rfl | hx
    · exact hysep
    · exact SeparableRootExtension.mem_separableClosure_of_mem_kF p hξk
    · exact SeparableRootExtension.mem_separableClosure_of_mem_kF p hωk
    · exact hsepS₀ x hx)
  have hyL : y ∈ L := hLS y (by simp)
  have hξL : ξ ∈ L := hLS ξ (by simp)
  have hωL : ω ∈ L := hLS ω (by simp)
  have hRL : ∀ i, ∀ ρ ∈ (dd i).R, ρ ∈ L := fun i ρ hρ => hLS ρ (by simp [hmS₀ i ρ hρ])
  have hM1 : 1 ≤ f * s * Nat.totient (l ^ (2 * b)) :=
    Nat.mul_pos hfs (Nat.totient_pos.mpr (pow_pos hl.pos _))
  have hfsM : f * s ∣ f * s * Nat.totient (l ^ (2 * b)) := dvd_mul_right _ _
  obtain ⟨σ₁, hσ₁L₀, hσ₁⟩ := FrobeniusAutomorphismLift.existsFrobeniusLiftFixingField_holds p L₀ (f * s) _ hM1
    (fun x hxL hxk => ConstantFixingAutomorphism.const_fix p L₀ hxL hxk hfact)
  obtain ⟨τ, hτL₀, hτk, hτy⟩ :=
    ConstantFixingAutomorphism.tau_ex p hT hl hpl L₀ hn₀ hs1 hls hw₀k hw₁k hq0 hq1 hne hy
  set σ₂ : RatFuncZModGaloisGroup p := σ₁ * τ with hσ₂d
  have hσ₂ : ∀ x, σ₂ x = σ₁ (τ x) := fun x => rfl
  have hfc₁ : ∀ c : RatFuncZModClosure p, c ^ (p ^ (f * s)) = c → σ₁ c = c := fun c hc =>
    ConstantFixingAutomorphism.fix_pow p hσ₁ hfsM hc
  have hfc₂ : ∀ c, c ∈ kF p → c ^ (p ^ (f * s)) = c → σ₂ c = c := fun c hck hc => by
    rw [hσ₂, hτk c hck, hfc₁ c hc]
  have hfix₁ : ∀ i, ∀ ρ ∈ (dd i).R, σ₁ ρ = ρ := fun i ρ hρ => hσ₁L₀ ρ (hL₀S ρ (hmS₀ i ρ hρ))
  have hfix₂ : ∀ i, ∀ ρ ∈ (dd i).R, σ₂ ρ = ρ := fun i ρ hρ => by
    rw [hσ₂, hτL₀ ρ (hL₀S ρ (hmS₀ i ρ hρ)), hfix₁ i ρ hρ]
  have hωfs : ω ^ (p ^ (f * s)) = ω := hω.2.1
  have hw₀fs : w₀ ^ (p ^ (f * s)) = w₀ := by rw [← hqs]; exact hq0
  have hw₁fs : ∀ w ∈ w₁, w ^ (p ^ (f * s)) = w := fun w hw => by rw [← hqs]; exact hq1 w hw
  have hpj : ∀ c : RatFuncZModClosure p, c ^ (p ^ (f * s)) = c → ∀ j,
      (c ^ ((p ^ f) ^ j)) ^ (p ^ (f * s)) = c ^ ((p ^ f) ^ j) := fun c hc j => by
    rw [← pow_mul, mul_comm, pow_mul, hc]
  have hphσ : ∀ σ : RatFuncZModGaloisGroup p, (∀ c, c ∈ kF p → c ^ (p ^ (f * s)) = c → σ c = c) →
      σ (FrobeniusConjugateProduct (p ^ f) s w₀ w₁ (cX p)) = FrobeniusConjugateProduct (p ^ f) s w₀ w₁ (cX p) := fun σ hσ =>
    ConjugateProductFixed.conjugateProduct_fixed p σ (p ^ f) s w₀ w₁ (fun j _ => hσ _ (pow_mem hw₀k _) (hpj _ hw₀fs j))
      (fun j _ w hw => hσ _ (pow_mem (hw₁k w hw) _) (hpj _ (hw₁fs w hw) j))
  have hζ : ∀ σ : RatFuncZModGaloisGroup p, σ (FrobeniusConjugateProduct (p ^ f) s w₀ w₁ (cX p)) = FrobeniusConjugateProduct (p ^ f) s w₀ w₁ (cX p) →
      σ y / y ∈ kF p ∧ σ y = (σ y / y) * y := fun σ hσ => by
    refine ⟨(mem_kF_iff_mem_kA p).mpr ?_, (div_mul_cancel₀ _ hy0).symm⟩
    apply LinearFactorKummerExtension.kSet_of_pow_one _ (l ^ b) (Nat.pos_of_ne_zero hlb0)
    rw [div_pow, ← map_pow, hy, hσ, div_self hph0]
  obtain ⟨hζ₁k, hζ₁⟩ := hζ σ₁ (hphσ σ₁ (fun c _ hc => hfc₁ c hc))
  obtain ⟨hζ₂k, hζ₂⟩ := hζ σ₂ (hphσ σ₂ hfc₂)
  obtain ⟨a, d, hO, hsd, hAv, hPa, hSp, hfr⟩ := ChebotarevPointChoice.pick p hC dd N hdN Si hSi L σ₁ hRL hfix₁
    hf1 hlb0 hb hω hωL (hfc₁ ω hωfs) hw₀k hw₁k hyL hy hζ₁k hζ₁
  obtain ⟨a', d', hO', hsd', hAv', hPa', hSp', hfr'⟩ := ChebotarevPointChoice.pick p hC dd N hdN Si hSi L σ₂
    hRL hfix₂ hf1 hlb0 hb hω hωL (hfc₂ ω hωk hωfs) hw₀k hw₁k hyL hy hζ₂k hζ₂
  have hq1' : 1 < p ^ f := Nat.one_lt_pow (by omega) hp.one_lt
  have hξ₂ : σ₂ ξ = σ₁ ξ := by rw [hσ₂, hτk ξ hξk]
  have hξe : ξ ^ ((p ^ f) ^ d) = ξ ^ ((p ^ f) ^ d') := by
    rw [← hfr ξ hξL hξk, ← hfr' ξ hξL hξk, hξ₂]
  have hmod := ChebotarevTwoPointsProof.modEq_of_primitiveRoot_pow_eq hξ (pow_pos hl.pos _) hξe
  have hdd : d ≡ d' [MOD l ^ b] := LiftingExponentPowSubOne.modEq_of hl hq1' hb1 hb2 hb hb' hmod
  have : Fact l.Prime := ⟨hl⟩
  have hξM : ξ ^ (p ^ (f * s * Nat.totient (l ^ (2 * b)))) = ξ := by
    have hc : Nat.Coprime (p ^ (f * s)) (l ^ (2 * b)) :=
      Nat.Coprime.pow _ _ ((Nat.coprime_primes hp hl).mpr hpl)
    have hm := Nat.ModEq.pow_totient hc
    rw [← pow_mul] at hm
    rw [ChebotarevTwoPointsProof.pow_eq_pow_of_pow_eq_one_of_modEq₂ hξ.pow_eq_one hm, pow_one]
  have hb1' : b - 1 + (b + 1) = 2 * b := by omega
  have hξ₁ : IsPrimitiveRoot (ξ ^ (l ^ (b - 1))) (l ^ (b + 1)) := by
    have := hξ.pow_of_dvd (pow_ne_zero (b - 1) hl.ne_zero) (pow_dvd_pow l (by omega))
    rwa [← hb1', pow_add, Nat.mul_div_cancel_left _ (pow_pos hl.pos _)] at this
  have hξ₁k : ξ ^ (l ^ (b - 1)) ∈ kF p := pow_mem hξk _
  have hξ₁L : ξ ^ (l ^ (b - 1)) ∈ L := pow_mem hξL _
  have hnv : ¬ l ^ (b + 1) ∣ p ^ (f * s) - 1 := by
    intro hdv
    have h0 : p ^ (f * s) - 1 ≠ 0 := by
      have : 1 < p ^ (f * s) := Nat.one_lt_pow (by omega) hp.one_lt
      omega
    have hle := (padicValNat_dvd_iff_le h0).mp hdv
    have h4 : l = 2 → 4 ∣ p ^ f - 1 := fun h2 => by
      subst h2
      exact dvd_trans (pow_dvd_pow 2 (hb2 rfl)) hb
    have hv := LiftingExponentPowSubOne.val_pow_sub_one hl hq1' (dvd_trans (dvd_pow_self l (by omega)) hb) h4
      (by omega : s ≠ 0)
    rw [LiftingExponentPowSubOne.val_eq hl hq1' hb hb', padicValNat.eq_zero_of_not_dvd hls, hqs] at hv
    omega
  have hnd : ¬ l ^ (b + 1) ∣ (p ^ f) ^ d' - 1 := by
    intro hdv
    have e1 := hfr' _ hξ₁L hξ₁k
    have e2 : (ξ ^ (l ^ (b - 1))) ^ ((p ^ f) ^ d') = ξ ^ (l ^ (b - 1)) :=
      ChebotarevTwoPointsProof.fix_one hξ₁.pow_eq_one hdv (Nat.one_le_pow _ _ (by omega))
    have e3 : σ₂ (ξ ^ (l ^ (b - 1))) = σ₁ (ξ ^ (l ^ (b - 1))) := by rw [hσ₂, hτk _ hξ₁k]
    have e4 : σ₁ (ξ ^ (l ^ (b - 1))) = (ξ ^ (l ^ (b - 1))) ^ (p ^ (f * s)) := by
      apply hσ₁
      rw [← pow_mul, mul_comm, pow_mul, hξM]
    have e5 : (ξ ^ (l ^ (b - 1))) ^ (p ^ (f * s)) = (ξ ^ (l ^ (b - 1))) ^ 1 := by
      rw [pow_one, ← e4, ← e3, e1, e2]
    have := ChebotarevTwoPointsProof.modEq_of_primitiveRoot_pow_eq hξ₁ (pow_pos hl.pos _) e5
    exact hnv ((Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ hp.pos)).mp this.symm)
  have hnd' : ¬ l ∣ d' := LiftingExponentPowSubOne.not_dvd_of hl hq1' hb1 hb2 hb hb' (by have := hO'.1; omega) hnd
  refine ⟨f, b, s, d, d', a, a', hf1, hfk, hb, hs1, hq0, hq1, hO, hO', hsd, hsd', hnd', hdd,
    hAv, hAv', ?_, hSp, hSp'⟩
  rw [hPa, hPa']
  intro h
  apply hτy
  apply σ₁.injective
  exact (hσ₂ y).symm.trans ((div_left_inj' hy0).mp h).symm

theorem chebotarevTwoPoints_holds : ChebotarevTwoPoints := chebotarevTwoPoints_of_inputs FiniteFieldChoiceCoeffs.fCh_holds PadicSections.G.tau_holds

end ChebotarevTwoPointsProof
end G
end PadicSections
