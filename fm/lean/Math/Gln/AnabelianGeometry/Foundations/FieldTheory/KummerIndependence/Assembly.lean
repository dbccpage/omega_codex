import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.Foundations.FieldTheory.KummerIndependence.KummerCocycle

noncomputable section

namespace PadicSections
namespace G
namespace SUnitExceptionalSet

open KummerReductionSourceData HE

theorem exceptionalSetUniformlyBounded_of (hP : PicardSUnitPowerIsConstantMulPower) (hI : GeometricImageFiniteIndex) (hK : KummerRootsIndependent) (hR : TameCoverOfLine.RootsMemTameExtension) :
    ExceptionalSetUniformlyBounded := by
  intro p _ F _ _ _ c hc ka K' _ _ _ _ _ hKf th j hIn K'' X hX hk
  have hX' := hX
  obtain ⟨hfin, hch, hfun, -, -, hSf, -, hSP, hh, -, -, -⟩ := hX'
  haveI := hfin
  haveI := hch
  have hp : p.Prime := Fact.out
  have hcp : c ^ p ≠ c := by simpa using hc 1 le_rfl hp.one_lt
  have hc0 : c ≠ 0 := by rintro rfl; exact hcp (zero_pow hp.ne_zero)
  have hc1 : c ≠ 1 := by rintro rfl; exact hcp (one_pow _)
  obtain ⟨h, hh1, hPh⟩ := hP X.k K'' hfun X.S hSf hSP
  obtain ⟨m, hm1, hIm⟩ := hI p F c ka K' hKf th j hIn K'' hk.1
  refine ⟨(m.factorial * h) ^ 3, fun n hn => ?_⟩
  have hq2 : 2 ≤ qq X := Finite.one_lt_card (α := X.k)
  have hqn : qq X ≤ qq X ^ n := Nat.le_self_pow (by omega) _
  have hN1 : 1 ≤ qq X ^ n - 1 := by omega
  haveI : NeZero (qq X ^ n - 1) := ⟨by omega⟩
  have hcop : Nat.Coprime (qq X ^ n - 1) p :=
    coprime_pow_sub_one_of_prime_dvd p (qq X) n (by omega) (char_dvd_natCard_finite_field p X.k) hn
  have hcop1 : Nat.Coprime (qq X ^ 1 - 1) p :=
    coprime_pow_sub_one_of_prime_dvd p (qq X) 1 (by omega) (char_dvd_natCard_finite_field p X.k) le_rfl
  rw [pow_one] at hcop1
  have hndvd : ¬ p ∣ qq X ^ n - 1 := (Nat.Prime.coprime_iff_not_dvd hp).1 hcop.symm
  refine le_trans (Set.ncard_le_ncard (fun a ha => ?_) (Set.toFinite _))
    (ncard_torsion_pi_three_zmod_le (qq X ^ n - 1) (m.factorial * h) (Nat.mul_pos (Nat.factorial_pos m) (by omega)))
  show (m.factorial * h) • a = 0
  rcases ha with rfl | hS
  · exact smul_zero _
  have hpos : 0 < qq X ^ n - 1 := by omega
  choose yC hyC using fun w => IsAlgClosed.exists_pow_nat_eq (fF c w) hpos
  let Y : Fin 3 → MaximalSolvablePrimeToPExtension₂ p c := fun w => ⟨yC w, hR p hp F c hc0 hc1 _ hN1 hndvd w (yC w) (hyC w)⟩
  have hY : ∀ w, (Y w : Cl (RatFunc F)) ^ (qq X ^ n - 1) = fF c w := hyC
  have hYf : ∀ w, (Y w : Cl (RatFunc F)) ^ (qq X ^ n - 1) =
      algebraMap _ _ (BranchRationalFunctions c w) := fun w => (hY w).trans (branchRationalFunctions_eq c w)
  have hY0 : ∀ w, (Y w : Cl (RatFunc F)) ≠ 0 := fun w h0 => by
    have := hYf w
    rw [h0, zero_pow (by omega)] at this
    exact branchRationalFunctions_ne c w ((map_eq_zero _).1 this.symm)
  let Bw : Fin 3 → K'' := fun w => algebraMap X.k K'' (X.cw w) *
      (∏ jj : Fin X.J, X.h (Sum.inl (jj, w)) ^ (qq X ^ (X.la jj n).val)) *
        ∏ i : Fin X.t, X.h (Sum.inr i) ^ (X.s i w n).val
  choose y' hy' using fun w => IsAlgClosed.exists_pow_nat_eq (((Bw w : K'') : Cl K')) hpos
  have hkum := fun w => hk.2.2.2 n hn w (Y w) (hY w) (y' w) (hy' w)
  choose ze hze1 hze2 using hkum
  obtain ⟨R, hR0, hRe⟩ := prod_pow_eq_ba_mul_pow X n (fun i => (hh i).1) a
  obtain ⟨hb0, hbS⟩ := baUnit_holds p K'' X hX n a
  obtain ⟨u, κ, hu⟩ := hPh (qq X ^ n - 1) hN1 (ba X n a) hb0 hbS hS
  have hbh0 : ba X n a ^ h ≠ 0 := pow_ne_zero _ hb0
  have hu0 : u ≠ 0 := by
    rintro rfl; rw [zero_pow (by omega), mul_zero] at hu; exact hbh0 hu
  have hκ0 : κ ≠ 0 := by
    rintro rfl; rw [map_zero, zero_mul] at hu; exact hbh0 hu
  let e : Fin 3 → ℕ := fun w => (a w).val
  let Yp : Cl K' := ∏ w, y' w ^ e w
  have hYpB : Yp ^ (qq X ^ n - 1) = ((∏ w, Bw w ^ e w : K'') : Cl K') := by
    simp only [Yp]
    rw [← Finset.prod_pow]
    simp_rw [← pow_mul, mul_comm _ (qq X ^ n - 1), pow_mul, hy']
    push_cast
    rfl
  have hYpN : Yp ^ (qq X ^ n - 1) =
      ((ba X n a : K'') : Cl K') * ((R : K'') : Cl K') ^ (qq X ^ n - 1) := by
    rw [hYpB, hRe]; push_cast; rfl
  have hu0' : ((u : K'') : Cl K') ≠ 0 := by simpa using hu0
  have hR0' : ((R : K'') : Cl K') ≠ 0 := by simpa using hR0
  have hb0' : ((ba X n a : K'') : Cl K') ≠ 0 := by simpa using hb0
  have hu' : ((ba X n a : K'') : Cl K') ^ h =
      ((algebraMap X.k K'' κ : K'') : Cl K') * ((u : K'') : Cl K') ^ (qq X ^ n - 1) := by
    have := congrArg (fun x : K'' => (x : Cl K')) hu
    simpa using this
  let Zv : Cl K' := Yp ^ h / (((u : K'') : Cl K') * ((R : K'') : Cl K') ^ h)
  have hZN : Zv ^ (qq X ^ n - 1) = ((algebraMap X.k K'' κ : K'') : Cl K') := by
    simp only [Zv]
    rw [div_pow, div_eq_iff (pow_ne_zero _ (mul_ne_zero hu0' (pow_ne_zero _ hR0')))]
    calc (Yp ^ h) ^ (qq X ^ n - 1) = (Yp ^ (qq X ^ n - 1)) ^ h := by ring
      _ = (((ba X n a : K'') : Cl K') * ((R : K'') : Cl K') ^ (qq X ^ n - 1)) ^ h := by rw [hYpN]
      _ = ((ba X n a : K'') : Cl K') ^ h * (((R : K'') : Cl K') ^ (qq X ^ n - 1)) ^ h := mul_pow _ _ _
      _ = _ := by rw [hu']; ring
  have hκq : κ ^ (qq X - 1) = 1 := by
    letI := Fintype.ofFinite X.k
    have := FiniteField.pow_card_sub_one_eq_one κ hκ0
    rwa [← Nat.card_eq_fintype_card] at this
  have hZ1 : Zv ^ ((qq X ^ n - 1) * (qq X - 1)) = 1 := by
    rw [pow_mul, hZN]
    norm_cast
    rw [hκq]
    simp
  have hZk : Zv ∈ kSet (K := K') p :=
    mem_kSet_of_pow_eq_one_of_coprime (Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega)))
      (Nat.Coprime.mul_left hcop hcop1) hZ1
  have hYp0 : Yp ≠ 0 := by
    intro h0
    have := hYpN
    rw [h0, zero_pow (by omega)] at this
    exact mul_ne_zero hb0' (pow_ne_zero _ hR0') this.symm
  let rr : (MaximalSolvablePrimeToPExtension₂ p c ≃ₐ[RatFunc F] MaximalSolvablePrimeToPExtension₂ p c) → Fin 3 → Cl (RatFunc F) :=
    fun s w => (s (Y w) : Cl (RatFunc F)) / Y w
  have hjI := hIn.2.1
  have hroot : ∀ s w, rr s w ^ (qq X ^ n - 1) = 1 := fun s w =>
    aut_div_root_pow_eq_one (Y w) _ (hYf w) (hY0 w) s
  have hks : ∀ x : Cl (RatFunc F), x ^ (qq X ^ n - 1) = 1 → x ∈ kSet (K := RatFunc F) p :=
    fun x hx => mem_kSet_of_pow_eq_one_of_coprime hN1 hcop hx
  have hpw : ∀ (x : Cl (RatFunc F)) (k : ℕ), x ^ (qq X ^ n - 1) = 1 → (x ^ k) ^ (qq X ^ n - 1) = 1 :=
    fun x k hx => by rw [← pow_mul, mul_comm, pow_mul, hx, one_pow]
  have hj3 : ∀ (x : Fin 3 → Cl (RatFunc F)) (k : Fin 3 → ℕ), (∀ w, x w ^ (qq X ^ n - 1) = 1) →
      j (∏ w, x w ^ k w) = ∏ w, j (x w) ^ k w := by
    intro x k hx
    rw [Fin.prod_univ_three, Fin.prod_univ_three]
    have h01 : (x 0 ^ k 0 * x 1 ^ k 1) ^ (qq X ^ n - 1) = 1 := by
      rw [mul_pow, hpw _ _ (hx 0), hpw _ _ (hx 1), one_mul]
    rw [(hjI.2.2 _ (hks _ h01) _ (hks _ (hpw _ _ (hx 2)))).2,
      (hjI.2.2 _ (hks _ (hpw _ _ (hx 0))) _ (hks _ (hpw _ _ (hx 1)))).2,
      constIso_map_pow_of_pow_eq_one hN1 hcop hjI (hx 0), constIso_map_pow_of_pow_eq_one hN1 hcop hjI (hx 1),
      constIso_map_pow_of_pow_eq_one hN1 hcop hjI (hx 2)]
  have hchi : ∀ g ∈ barPart (K := K') p ⊤, g ∈ K''.fixingSubgroup →
      ∏ w, rr (th g) w ^ (e w * h) = 1 := by
    intro g hg hgK
    have hfix : ∀ x : K'', g (x : Cl K') = x := fun x =>
      (IntermediateField.mem_fixingSubgroup_iff _ _).1 hgK _ x.2
    have hgY : g (Yp ^ h) = Yp ^ h := by
      have hYh : Yp ^ h = Zv * (((u : K'') : Cl K') * ((R : K'') : Cl K') ^ h) := by
        simp only [Zv]
        rw [div_mul_cancel₀ _ (mul_ne_zero hu0' (pow_ne_zero _ hR0'))]
      rw [hYh, map_mul, map_mul, map_pow, hg.2 _ hZk, hfix, hfix]
    have hprod : ∏ w, (g (y' w) / y' w) ^ (e w * h) = 1 := by
      have : ∏ w, (g (y' w) / y' w) ^ (e w * h) = g (Yp ^ h) / Yp ^ h := by
        simp only [Yp, map_pow, map_prod, pow_mul, Finset.prod_pow, Finset.prod_div_distrib, div_pow]
      rw [this, hgY, div_self (pow_ne_zero _ hYp0)]
    have hρ : ∀ w, j (rr (th g) w) = g (y' w) / y' w := by
      intro w
      have hzk : ze w ∈ kSet (K := K') p := mem_kSet_of_pow_eq_one_of_coprime hN1 hcop (hze1 w)
      have hz0 : ze w ≠ 0 := fun h0 => by
        have := hze1 w
        rw [h0, zero_pow (by omega)] at this
        exact zero_ne_one this
      show j (((th g) (Y w) : Cl (RatFunc F)) / Y w) = _
      rw [hze2 w g hgK, map_mul, hg.2 _ hzk, mul_div_mul_left _ _ hz0]
    have hmem : ∏ w, rr (th g) w ^ (e w * h) ∈ kSet (K := RatFunc F) p := by
      apply hks
      rw [← Finset.prod_pow]
      exact Finset.prod_eq_one fun w _ => hpw _ _ (hroot _ w)
    have hone : (1 : Cl (RatFunc F)) ∈ kSet (K := RatFunc F) p := hks 1 (one_pow _)
    refine hjI.1.injOn hmem hone ?_
    rw [hj3 _ _ (hroot _), hjI.2.1]
    simp only [hρ]
    exact hprod
  have hrm : ∀ s t : MaximalSolvablePrimeToPExtension₂ p c ≃ₐ[RatFunc F] MaximalSolvablePrimeToPExtension₂ p c,
      (∀ x : MaximalSolvablePrimeToPExtension₂ p c, (x : Cl (RatFunc F)) ∈ kSet (K := RatFunc F) p → s x = x) →
      ∀ w, rr (s * t) w = rr s w * rr t w := fun s t hs w =>
    kummer_ratio_mul hN1 hcop (Y w) _ (hYf w) (hY0 w) s t hs
  let chi : (MaximalSolvablePrimeToPExtension₂ p c ≃ₐ[RatFunc F] MaximalSolvablePrimeToPExtension₂ p c) → Cl (RatFunc F) := fun s => ∏ w, rr s w ^ (e w * h)
  have hpowi : ∀ s : MaximalSolvablePrimeToPExtension₂ p c ≃ₐ[RatFunc F] MaximalSolvablePrimeToPExtension₂ p c,
      (∀ x : MaximalSolvablePrimeToPExtension₂ p c, (x : Cl (RatFunc F)) ∈ kSet (K := RatFunc F) p → s x = x) →
      ∀ i : ℕ, chi (s ^ i) = chi s ^ i := by
    intro s hs i
    induction i with
    | zero =>
      simp only [chi, rr, pow_zero, AlgEquiv.one_apply]
      exact Finset.prod_eq_one fun w _ => by rw [div_self (hY0 w), one_pow]
    | succ i ih =>
      rw [pow_succ', pow_succ', ← ih]
      simp only [chi]
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun w _ => by rw [hrm s _ hs w, mul_pow]
  have hall : ∀ s : MaximalSolvablePrimeToPExtension₂ p c ≃ₐ[RatFunc F] MaximalSolvablePrimeToPExtension₂ p c,
      (∀ x : MaximalSolvablePrimeToPExtension₂ p c, (x : Cl (RatFunc F)) ∈ kSet (K := RatFunc F) p → s x = x) →
      ∏ w, ((s (Y w) : Cl (RatFunc F)) / Y w) ^ (e w * h * m.factorial) = 1 := by
    intro s hs
    obtain ⟨i, hi1, him, g, hg, hgK, hgs⟩ := hIm s hs
    have h1 : chi s ^ i = 1 := by
      rw [← hpowi s hs i, ← hgs]
      exact hchi g hg hgK
    have h2 : chi s ^ m.factorial = 1 := by
      obtain ⟨d, hd⟩ := Nat.dvd_factorial hi1 him
      rw [hd, pow_mul, h1, one_pow]
    calc ∏ w, ((s (Y w) : Cl (RatFunc F)) / Y w) ^ (e w * h * m.factorial)
        = chi s ^ m.factorial := by
          simp only [chi, rr, ← Finset.prod_pow, ← pow_mul]
      _ = 1 := h2
  have hdv := hK p F c hc0 hc1 (qq X ^ n - 1) hN1 hcop Y hY (fun w => e w * h * m.factorial) hall
  funext w
  rw [Pi.smul_apply, Pi.zero_apply, nsmul_eq_mul, ← ZMod.natCast_zmod_val (a w), ← Nat.cast_mul,
    ZMod.natCast_eq_zero_iff]
  exact Nat.dvd_trans (hdv w) (dvd_of_eq (by simp only [e]; ring))

end SUnitExceptionalSet
end G
end PadicSections
