import Mathlib
import Gln.Functoriality.SmallRank.PadicGroups.DepthZeroTypes.DivisionAlgebraLayers
import Gln.Functoriality.SmallRank.PadicGroups.DivisionAlgebraRepresentations.SupercuspidalConjugation
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.UnitaryGroupDefs
import Gln.Functoriality.SmallRank.PadicGroups.TameDivisionAlgebra.ReducedNormTwist
import Gln.Functoriality.SmallRank.PadicGroups.DivisionAlgebraRepresentations.TameCharacters
import Gln.Functoriality.SmallRank.Statements.SimpleTraceFormula.SmoothRepresentations
section
namespace BaseChangeAndInduction.SelfTwistMultiplicities
theorem totient_small {N c : ℕ} (h : Nat.totient N = c) (hc : c = 1 ∨ Odd c) : N ≤ 2 := by
  by_contra l
  have := Nat.totient_even (not_le.1 l)
  rcases hc with rfl | hc
  · rw [h] at this; exact absurd this (by decide)
  · rw [h] at this; exact (Nat.not_even_iff_odd.2 hc) this
theorem order_dvd {N t m q : ℕ} (hN : 0 < N) (hm : m.Prime) (h2 : m ≠ 2) (ht : t.Prime) (big : m + 1 < t)
    (hq : q.Coprime N) (hqm : q ^ m ≡ 1 [MOD N])
    (H : ∀ e : ℕ, e.Coprime (N * t) → e ≡ 1 [MOD t] → ∃ i : ℕ, e ≡ q ^ i [MOD N]) : N ∣ 2 * t := by
  have := NeZero.mk hN.ne'
  have odd := hm.odd_of_ne_two h2
  set g := Nat.gcd N t with hg
  have g1 : g ∣ N := Nat.gcd_dvd_left _ _
  have g0 : 0 < g := Nat.gcd_pos_of_pos_left _ hN
  have := NeZero.mk g0.ne'
  let qu : (ZMod N)ˣ := ZMod.unitOfCoprime q hq
  let f : (ZMod N)ˣ →* (ZMod g)ˣ := ZMod.unitsMap g1
  have fs : Function.Surjective f := ZMod.unitsMap_surjective g1
  have hK : f.ker ≤ Subgroup.zpowers qu := fun u hu => by
    have c1 : ((u : ZMod N).val) ≡ 1 [MOD Nat.gcd N t] := by
      have e := congrArg Units.val (MonoidHom.mem_ker.1 hu)
      rw [ZMod.unitsMap_val, Units.val_one, ← ZMod.natCast_val] at e
      exact (ZMod.natCast_eq_natCast_iff _ _ _).1 (by rw [e]; simp)
    let e := Nat.chineseRemainder' c1
    have e1 : (e : ℕ) ≡ (u : ZMod N).val [MOD N] := e.2.1
    have e2 : (e : ℕ) ≡ 1 [MOD t] := e.2.2
    have cN : (e : ℕ).Coprime N := by
      have := e1.gcd_eq
      exact this.trans (ZMod.val_coe_unit_coprime u)
    have ct : (e : ℕ).Coprime t := by
      have := e2.gcd_eq
      rwa [Nat.gcd_one_left] at this
    obtain ⟨i, hi⟩ := H e (Nat.Coprime.mul_right cN ct) e2
    refine ⟨i, ?_⟩
    refine Units.ext ?_
    have := (ZMod.natCast_eq_natCast_iff _ _ _).2 (e1.symm.trans hi)
    simp only [ZMod.natCast_val, ZMod.cast_id', id_eq] at this
    simp [qu, this]
  have hH : Nat.card (Subgroup.zpowers qu) ∣ m := by
    rw [Nat.card_zpowers]
    refine orderOf_dvd_of_pow_eq_one (Units.ext ?_)
    have := (ZMod.natCast_eq_natCast_iff _ _ _).2 hqm
    simpa [qu] using this
  have hc : Nat.card f.ker ∣ m := (Subgroup.card_dvd_of_le hK).trans hH
  have tot : Nat.totient N = Nat.card f.ker * Nat.totient g := by
    have a := Subgroup.card_mul_index f.ker
    have cN : ∀ k [NeZero k], Nat.card (ZMod k)ˣ = k.totient := fun k _ => by
      rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
    rw [Subgroup.index_ker, MonoidHom.range_eq_top.2 fs, Subgroup.card_top, cN, cN] at a
    exact a.symm
  set c := Nat.card f.ker
  have co : c = 1 ∨ Odd c := by
    rcases (Nat.dvd_prime hm).1 hc with e | e
    · exact .inl e
    · exact .inr (e ▸ odd)
  rcases (Nat.dvd_prime ht).1 (Nat.gcd_dvd_right N t) with e | e
  · rw [← hg] at e
    rw [e, Nat.totient_one, mul_one] at tot
    have := totient_small tot co
    rcases (by omega : N = 1 ∨ N = 2) with h | h <;> rw [h]
    · exact one_dvd _
    · exact dvd_mul_right _ _
  · rw [← hg] at e
    rw [e] at tot g1
    obtain ⟨N₁, hN₁⟩ := g1
    rw [hN₁] at tot
    by_cases d : t ∣ N₁
    · rw [Nat.totient_mul_of_prime_of_dvd ht d, Nat.totient_prime ht] at tot
      have : t ∣ c * (t - 1) := ⟨_, tot.symm⟩
      rcases (Nat.Prime.dvd_mul ht).1 this with a | a
      · have := Nat.le_of_dvd (Nat.pos_of_dvd_of_pos hc hm.pos) a
        have := Nat.le_of_dvd hm.pos hc
        omega
      · have := Nat.le_of_dvd (by have := ht.two_le; omega) a
        have := ht.two_le; omega
    · rw [Nat.totient_mul_of_prime_of_not_dvd ht d, Nat.totient_prime ht, mul_comm c] at tot
      have := totient_small (Nat.eq_of_mul_eq_mul_left (by have := ht.two_le; omega) tot) co
      rw [hN₁, mul_comm 2 t]
      refine Nat.mul_dvd_mul_left t ?_
      have n0 : 0 < N₁ := Nat.pos_of_ne_zero fun c => by simp [c] at hN₁; omega
      rcases (by omega : N₁ = 1 ∨ N₁ = 2) with h | h <;> simp [h]
end BaseChangeAndInduction.SelfTwistMultiplicities
end
section
open scoped Classical
namespace BaseChangeAndInduction.SelfTwistMultiplicities
section
variable {κ : Type} [Field κ] [Fintype κ] {p n e a : ℕ} {c : κ} (f : κ → ℂ)
  (add_pow_frobenius : ∀ x y, f (x + y) = f x * f y) (f0 : f 0 = 1) (fp : ∀ x, f x ^ p = 1)
include add_pow_frobenius f0
theorem f_smul (k : ℕ) (y : κ) : f ((k : κ) * y) = f y ^ k := by
  induction k with
  | zero => simp [f0]
  | succ k ih => rw [Nat.cast_succ, add_mul, one_mul, add_pow_frobenius, ih, pow_succ]
theorem f_iter {Q : ℕ} (hT : ∀ y, f (c * y ^ Q) = f y ^ a) (i : ℕ) (y : κ) :
    f (c ^ (∑ l ∈ Finset.range i, Q ^ l) * y ^ Q ^ i) = f y ^ a ^ i := by
  induction i generalizing y with
  | zero => simp
  | succ i ih =>
    have h := ih (c * y ^ Q)
    rw [hT] at h
    have e : c ^ (∑ l ∈ Finset.range (i + 1), Q ^ l) * y ^ Q ^ (i + 1) =
        c ^ (∑ l ∈ Finset.range i, Q ^ l) * (c * y ^ Q) ^ Q ^ i := by
      rw [Finset.sum_range_succ, pow_add, mul_pow, ← pow_mul, ← pow_succ', mul_assoc]
    rw [e, h, ← pow_mul, ← pow_succ']
include fp
omit add_pow_frobenius f0 fp f in
theorem char_of_card (hp : p.Prime) (card : Fintype.card κ = p ^ n) : CharP κ p := by
  obtain ⟨r, hr⟩ := CharP.exists κ
  obtain ⟨m, hm, hc'⟩ := FiniteField.card κ r
  have := Fact.mk hm
  have : r ∣ p ^ n := by rw [← card, hc']; exact dvd_pow_self _ (PNat.ne_zero m)
  have := (Nat.prime_dvd_prime_iff_eq hm hp).1 (hm.dvd_of_dvd_pow this)
  exact this ▸ hr
theorem layer (hp : p.Prime) (card : Fintype.card κ = p ^ n) (hn : n.Prime) (hc : c ^ NormExponent₂ p n = 1)
    (hne : ∃ y, f y ≠ 1) (hT : ∀ y, f (c * y ^ p ^ e) = f y ^ a) : a ^ n ≡ 1 [MOD p] := by
  have := Fact.mk hp
  have hchar : CharP κ p := char_of_card hp card
  have fne : ∀ y, f y ≠ 0 := fun y c => by
    have := fp y
    rw [c, zero_pow hp.ne_zero] at this
    exact zero_ne_one this
  have yq : ∀ (y : κ) b, y ^ (p ^ n) ^ b = y := fun y b => iter_pow (by rw [← card]; exact FiniteField.pow_card y) b
  by_cases h : n ∣ e
  · obtain ⟨b, rfl⟩ := h
    have hT' : ∀ y, f (c * y) = f y ^ a := fun y => by
      have := hT y
      rwa [pow_mul, yq] at this
    have ca : c = (a : κ) := by
      by_contra ne
      have z0 : c - a ≠ 0 := sub_ne_zero.2 ne
      obtain ⟨y, hy⟩ := hne
      refine hy ?_
      have e1 := hT' (y / (c - a))
      have e2 : c * (y / (c - a)) = (a : κ) * (y / (c - a)) + y := by field_simp; ring
      rw [e2, add_pow_frobenius, f_smul f add_pow_frobenius f0] at e1
      exact mul_left_cancel₀ (pow_ne_zero _ (fne _)) (by rw [mul_one]; exact e1)
    have ap : (a : κ) ^ p = a := by
      have := map_natCast (frobenius κ p) a
      rwa [frobenius_def] at this
    have : (a : κ) ^ NormExponent₂ p n = (a : κ) ^ n := by
      rw [NormExponent₂, ← Finset.prod_pow_eq_pow_sum]
      simp [iter_pow ap]
    rw [ca, this] at hc
    exact (CharP.natCast_eq_natCast κ p).1 (by push_cast; exact hc)
  · have cop : e.Coprime n := ((hn.coprime_iff_not_dvd).2 h).symm
    have hc1 : c ^ (∑ l ∈ Finset.range n, (p ^ e) ^ l) = 1 := by
      have per : ∀ i, c ^ p ^ (i % n) = c ^ p ^ i := fun i => by
        have : p ^ i = (p ^ n) ^ (i / n) * p ^ (i % n) := by rw [← pow_mul, ← pow_add, Nat.div_add_mod]
        rw [this, pow_mul, yq]
      have h1 := DefiniteUnitaryGroup.sum_reidx (M := Additive κ) hn.pos cop 0 (fun i => Additive.ofMul (c ^ p ^ i))
        (fun i => by simp only [per])
      have h2 : ∏ j : Fin n, c ^ p ^ (e * j.val) = ∏ j : Fin n, c ^ p ^ j.val := by
        simpa using congrArg Additive.toMul h1
      rw [← Finset.prod_pow_eq_pow_sum, Finset.prod_range]
      simp_rw [← pow_mul]
      rw [h2, Finset.prod_range (fun j => c ^ p ^ j) |>.symm, Finset.prod_pow_eq_pow_sum]
      exact hc
    obtain ⟨y, hy⟩ := hne
    have := f_iter f add_pow_frobenius f0 (Q := p ^ e) hT n y
    rw [hc1, one_mul, ← pow_mul, mul_comm e, pow_mul, yq] at this
    let ζ : ℂˣ := Units.mk0 _ (fne y)
    have o : orderOf ζ = p := orderOf_eq_prime (Units.ext (by simp [ζ, fp]))
      (fun c => hy (by simpa [ζ] using congrArg Units.val c))
    have := (pow_eq_pow_iff_modEq (x := ζ) (n := a ^ n) (m := 1)).1
      (Units.ext (by simpa [ζ] using this.symm))
    rwa [o] at this
end
end BaseChangeAndInduction.SelfTwistMultiplicities
end
section
open scoped NumberField TensorProduct Matrix Topology Classical Pointwise
open IsDedekindDomain NumberField AutomorphyLiftingStatement CharactersWithLocalConditions Polynomial DefiniteUnitaryGroup
open WeilDeligneTheory (Mat Irred)
set_option linter.unusedSectionVars false
namespace BaseChangeAndInduction.SelfTwistMultiplicities
variable {n : ℕ} {E : Type} [Field E] [NumberField E] [IsCMField E]
  {B : Type} [DivisionRing B] [Algebra E B] [StarRing B] [StarModule E B] [FiniteDimensional E B]
  {w : Pl E} (N : ReducedNormProperties n E B) (L : LocDiv n B w)
variable {d : ℕ}
include N L
theorem normal_UU_of_prime (hn : n.Prime) {j : ℕ} (hj : 0 < j) : (HigherUnitGroup₄ N L hn.pos j hj).Normal := ⟨fun g hg x => by
  obtain ⟨o, ho⟩ := mem_form N L hn.pos hj hg
  obtain ⟨c, e, -, -, C, -⟩ := exists_Cj_dvd_iff_of_prime N L hn j x
  obtain ⟨o', a, -⟩ := C o
  obtain ⟨g', b, m⟩ := exists_mem_higherUnitGroup_one_add N L hn.pos hj o'
  rwa [IsLayerConjugation.conj L a ho b]⟩
theorem commute_on_higherUnitGroup (r : (LocalAlgebraAt B w)ˣ →* Mat d ℂ) {hn : 0 < n} {j : ℕ} (hj : 0 < j) (h1 : ∀ g ∈ HigherUnitGroup₄ N L hn (j + 1) (by omega), r g = 1)
    (a b : (LocalAlgebraAt B w)ˣ) (ha : a ∈ HigherUnitGroup₄ N L hn j hj) (hb : b ∈ HigherUnitGroup₄ N L hn j hj) : Commute (r a) (r b) := by
  have := h1 _ (comm_mem N L hn hj ha hb)
  have e : a * b = a * b * a⁻¹ * b⁻¹ * (b * a) := by group
  rw [Commute, SemiconjBy, ← map_mul, e, map_mul, this, one_mul, map_mul]
theorem ex_f (r : (LocalAlgebraAt B w)ˣ →* Mat d ℂ) (hn : n.Prime) {j : ℕ} (hj : 0 < j) (h1 : ∀ g ∈ HigherUnitGroup₄ N L hn.pos (j + 1) (by omega), r g = 1)
    {v : Fin d → ℂ} {Θ : (LocalAlgebraAt B w)ˣ → ℂ} (h0 : v ≠ 0) (h : ∀ a ∈ HigherUnitGroup₄ N L hn.pos j hj, r a *ᵥ v = Θ a • v) :
    ∃ f : L.κ → ℂ, (∀ x y, f (x + y) = f x * f y) ∧ f 0 = 1 ∧
      ∀ (o : L.O) (g : (LocalAlgebraAt B w)ˣ), (g : (LocalAlgebraAt B w)) = 1 + ((L.P ^ j : (LocalAlgebraAt B w)ˣ) : (LocalAlgebraAt B w)) * o → Θ g = f (L.red o) := by
  set A := HigherUnitGroup₄ N L hn.pos j hj
  have ex1 : ∀ y : L.κ, ∃ (o : L.O) (g : (LocalAlgebraAt B w)ˣ), L.red o = y ∧ (g : (LocalAlgebraAt B w)) = 1 + ((L.P ^ j : (LocalAlgebraAt B w)ˣ) : (LocalAlgebraAt B w)) * o ∧ g ∈ A :=
    fun y => by
      obtain ⟨o, ho⟩ := L.surj y
      obtain ⟨g, a, b⟩ := exists_mem_higherUnitGroup_one_add N L hn.pos hj o
      exact ⟨o, g, ho, a, b⟩
  choose lo lg hr hv hm using ex1
  have gA : ∀ (o : L.O) (g : (LocalAlgebraAt B w)ˣ), (g : (LocalAlgebraAt B w)) = 1 + ((L.P ^ j : (LocalAlgebraAt B w)ˣ) : (LocalAlgebraAt B w)) * o → g ∈ A := fun o g e => by
    show (Valued.v (reducedNorm₂ n (Ew E w) (((g : (LocalAlgebraAt B w)) - 1) : LocalAlgebraAt B w))) ≤ WithZero.exp (-(j : ℤ))
    rw [e, add_sub_cancel_left]
    exact (I_iff N L j _).2 ⟨o, rfl⟩
  have F1 : ∀ (o : L.O) (g : (LocalAlgebraAt B w)ˣ), (g : (LocalAlgebraAt B w)) = 1 + ((L.P ^ j : (LocalAlgebraAt B w)ˣ) : (LocalAlgebraAt B w)) * o → Θ g = Θ (lg (L.red o)) := fun o g e => by
    refine BaseChangeAndInduction.T.th_congr r h0 h (gA o g e) (hm _) ?_
    have hz : L.red (lo (L.red o) - o) = 0 := by rw [map_sub, hr, sub_self]
    have w1 : (Valued.v (reducedNorm₂ n (Ew E w) (((lo (L.red o) - o : L.O) : (LocalAlgebraAt B w)) : LocalAlgebraAt B w))) ≤ WithZero.exp (-((1 : ℕ) : ℤ)) := by
      have := le_pred (k := 0) (by simpa using (L.ker _).1 hz)
      simpa using this
    have := near_mem N L hn.pos (j := j + 1) (by omega) (a := g) (b := lg (L.red o)) (dv_eq_zero_of_mem_UU N L hn.pos hj (gA o g e)) (by
      have e2 : ((lg (L.red o) : (LocalAlgebraAt B w)ˣ) : (LocalAlgebraAt B w)) - g = ((L.P ^ j : (LocalAlgebraAt B w)ˣ) : (LocalAlgebraAt B w)) * ((lo (L.red o) - o : L.O) : (LocalAlgebraAt B w)) := by
        rw [hv, e]; push_cast; noncomm_ring
      rw [e2]
      exact I_mul N L ((I_iff N L j _).2 ⟨1, by simp⟩) w1)
    have h3 := h1 _ this
    calc r g = r g * r (g⁻¹ * lg (L.red o)) := by rw [h3, mul_one]
      _ = r (lg (L.red o)) := by rw [← map_mul]; congr 1; group
  refine ⟨fun y => Θ (lg y), fun x y => ?_, ?_, F1⟩
  · have hQ : ((L.P ^ j : (LocalAlgebraAt B w)ˣ) : (LocalAlgebraAt B w)) ∈ L.O := P_mem N L j
    have rQ : L.red ⟨_, hQ⟩ = 0 := (L.ker _).2 (by
      show (Valued.v (reducedNorm₂ n (Ew E w) (((L.P ^ j : (LocalAlgebraAt B w)ˣ) : (LocalAlgebraAt B w)) : LocalAlgebraAt B w))) < 1
      rw [valuation_reducedNorm_eq_exp_neg_order N, reducedNormOrder_uniformiser_pow N L, ← WithZero.exp_zero]; exact WithZero.exp_lt_exp.2 (by omega))
    have e : ((lg x * lg y : (LocalAlgebraAt B w)ˣ) : (LocalAlgebraAt B w)) = 1 + ((L.P ^ j : (LocalAlgebraAt B w)ˣ) : (LocalAlgebraAt B w)) * (lo x + lo y + lo x * ⟨_, hQ⟩ * lo y : L.O) := by
      rw [Units.val_mul, hv, hv]; push_cast; noncomm_ring
    have := F1 _ _ e
    rw [map_add, map_add, map_mul, map_mul, rQ, hr, hr, mul_zero, zero_mul, add_zero,
      BaseChangeAndInduction.T.th_mul r h0 h (hm x) (hm y)] at this
    exact this.symm
  · have := F1 0 1 (by simp)
    rw [BaseChangeAndInduction.T.th_one r h0 h, map_zero] at this
    exact this.symm
end BaseChangeAndInduction.SelfTwistMultiplicities
end
section
open scoped NumberField TensorProduct Matrix Topology Classical Pointwise
open IsDedekindDomain NumberField AutomorphyLiftingStatement CharactersWithLocalConditions Polynomial DefiniteUnitaryGroup
open WeilDeligneTheory (Mat Irred)
set_option linter.unusedSectionVars false
namespace BaseChangeAndInduction.SelfTwistMultiplicities
variable {n : ℕ} {E : Type} [Field E] [NumberField E] [IsCMField E]
  {B : Type} [DivisionRing B] [Algebra E B] [StarRing B] [StarModule E B] [FiniteDimensional E B]
  {w : Pl E} (N : ReducedNormProperties n E B) (L : LocDiv n B w)
variable {d : ℕ}
include N L
theorem scal (r : (LocalAlgebraAt B w)ˣ →* Mat d ℂ) (hnp : n.Prime) (hq : Nat.Prime (Ideal.absNorm w.asIdeal)) {t : ℕ} (ht : t.Coprime (Ideal.absNorm w.asIdeal)) (ht0 : 0 < t)
    (hi : Irred r) (Hs : ∀ s : ℂ ≃+* ℂ, (∀ z : ℂ, z ^ t = 1 → s z = z) → ∀ g : (LocalAlgebraAt B w)ˣ, dv n g = 0 →
      s (r g).trace = (r g).trace) {j : ℕ} (hj : 0 < j)
    (h1 : ∀ g ∈ HigherUnitGroup₄ N L hnp.pos (j + 1) (by omega), r g = 1) (h2 : ¬ ∀ g ∈ HigherUnitGroup₄ N L hnp.pos j hj, r g = 1)
    (a : ℕ) (ha : a.Coprime (Ideal.absNorm w.asIdeal)) : a ^ n ≡ 1 [MOD (Ideal.absNorm w.asIdeal)] := by
  have hn := hnp.pos
  have hA := normal_UU_of_prime N L hnp hj
  set A := HigherUnitGroup₄ N L hn j hj with hAd
  obtain ⟨v, Θ, h0, h⟩ := BaseChangeAndInduction.T.exists_eig r hi.1 A fun a ha b hb => commute_on_higherUnitGroup N L r hj h1 a b ha hb
  obtain ⟨f, add_pow_frobenius, f0, F⟩ := ex_f N L r hnp hj h1 h0 h
  have hchar : CharP L.κ (Ideal.absNorm w.asIdeal) := char_of_card hq L.card
  have fp : ∀ x, f x ^ (Ideal.absNorm w.asIdeal) = 1 := fun x => by
    rw [← f_smul f add_pow_frobenius f0 (Ideal.absNorm w.asIdeal) x, CharP.cast_eq_zero, zero_mul, f0]
  have Θp : ∀ b ∈ A, Θ b ^ (Ideal.absNorm w.asIdeal) = 1 := fun b hb => by
    obtain ⟨o, ho⟩ := mem_form N L hn hj hb
    rw [F o b ho, fp]
  have hne : ∃ y, f y ≠ 1 := by
    by_contra c
    push Not at c
    refine h2 fun b hb => ?_
    have := BaseChangeAndInduction.T.scalar_of r hi h0 h b hb 1 fun x => by
      obtain ⟨o, ho⟩ := mem_form N L hn hj (hA.conj_mem b hb x)
      rw [F o _ ho, c]
    simpa using this
  obtain ⟨x, hx⟩ := tr_sum r hi h0 h
  obtain ⟨e, he1, he2⟩ : ∃ e, e ≡ 1 [MOD t] ∧ e ≡ a [MOD (Ideal.absNorm w.asIdeal)] :=
    let c := Nat.chineseRemainder ht 1 a; ⟨c, c.2.1, c.2.2⟩
  have ecop : e.Coprime (t * (Ideal.absNorm w.asIdeal)) := Nat.Coprime.mul_right (by
    have := he1.gcd_eq; rw [Nat.gcd_one_left] at this; exact this) (by
    have := he2.gcd_eq; exact this.trans ha)
  obtain ⟨s, hs⟩ := DefiniteUnitaryGroup.ex_aut (Nat.mul_pos ht0 hq.pos) ecop
  have sfix : ∀ z : ℂ, z ^ t = 1 → s z = z := fun z hz => by
    rw [hs z (by rw [pow_mul, hz, one_pow]), DefiniteUnitaryGroup.root_pow (b := 1) hz
      ((ZMod.natCast_eq_natCast_iff _ _ _).2 he1), pow_one]
  have sp : ∀ z : ℂ, z ^ (Ideal.absNorm w.asIdeal) = 1 → s z = z ^ a := fun z hz => by
    rw [hs z (by rw [mul_comm, pow_mul, hz, one_pow]), DefiniteUnitaryGroup.root_pow hz
      ((ZMod.natCast_eq_natCast_iff _ _ _).2 he2)]
  have cm : ∀ (y : (LocalAlgebraAt B w)ˣ) (b : A), y * (b : (LocalAlgebraAt B w)ˣ) * y⁻¹ ∈ A := fun y b => hA.conj_mem _ b.2 y
  let θ : Fin d → (A →* ℂ) := fun i =>
    { toFun := fun b => Θ (x i * b * (x i)⁻¹)
      map_one' := by simpa using BaseChangeAndInduction.T.th_one r h0 h
      map_mul' := fun b c => by
        rw [← BaseChangeAndInduction.T.th_mul r h0 h (cm _ b) (cm _ c)]
        congr 1
        simp only [Subgroup.coe_mul]; group }
  let α : Fin d → (A →* ℂˣ) := fun i => (θ i).toHomUnits
  let β : Fin d → (A →* ℂˣ) := fun i => α i ^ a
  have av : ∀ i (b : A), ((α i b : ℂˣ) : ℂ) = Θ (x i * b * (x i)⁻¹) := fun i b => rfl
  have bv : ∀ i (b : A), ((β i b : ℂˣ) : ℂ) = Θ (x i * b * (x i)⁻¹) ^ a := fun i b => by
    simp only [β, MonoidHom.pow_apply, Units.val_pow_eq_pow_val, av]
  have sum : ∀ b : A, ∑ i, ((β i b : ℂˣ) : ℂ) = ∑ i, ((α i b : ℂˣ) : ℂ) := fun b => by
    simp only [av, bv]
    rw [← hx b b.2, ← Hs s sfix b (dv_eq_zero_of_mem_UU N L hn hj b.2), hx b b.2, map_sum]
    exact Finset.sum_congr rfl fun i _ => (sp _ (Θp _ (cm _ b))).symm
  obtain ⟨k, hk⟩ := DefiniteUnitaryGroup.char_mem β α sum ⟨0, hi.1⟩
  set x₀ := x ⟨0, hi.1⟩ with hx₀
  have C : ∀ b ∈ A, Θ ((x k * x₀⁻¹) * b * (x k * x₀⁻¹)⁻¹) = Θ b ^ a := fun b hb => by
    have m : x₀⁻¹ * b * x₀⁻¹⁻¹ ∈ A := hA.conj_mem b hb _
    have := congrArg Units.val (DFunLike.congr_fun hk ⟨_, m⟩)
    rw [bv, av] at this
    simp only [← hx₀] at this
    rw [show x₀ * (x₀⁻¹ * b * x₀⁻¹⁻¹) * x₀⁻¹ = b by group] at this
    rw [this]
    congr 1; group
  obtain ⟨c, e', c0, c1, Cy, -⟩ := exists_Cj_dvd_iff_of_prime N L hnp j (x k * x₀⁻¹)
  refine layer f add_pow_frobenius f0 fp hq L.card hnp c1 hne (e := e') fun z => ?_
  obtain ⟨o, rfl⟩ := L.surj z
  obtain ⟨o', a1, a2⟩ := Cy o
  obtain ⟨g, b1, b2⟩ := exists_mem_higherUnitGroup_one_add N L hn hj o
  obtain ⟨g', b3, -⟩ := exists_mem_higherUnitGroup_one_add N L hn hj o'
  rw [← a2, ← F o' g' b3, ← F o g b1, ← IsLayerConjugation.conj L a1 b1 b3]
  exact C g b2

theorem no_layer (r : (LocalAlgebraAt B w)ˣ →* Mat d ℂ) (hnp : n.Prime) (hq : Nat.Prime (Ideal.absNorm w.asIdeal)) {t : ℕ} (ht : t.Coprime (Ideal.absNorm w.asIdeal)) (ht0 : 0 < t)
    (big : n + 1 < (Ideal.absNorm w.asIdeal)) (hi : Irred r) (Hs : ∀ s : ℂ ≃+* ℂ, (∀ z : ℂ, z ^ t = 1 → s z = z) → ∀ g : (LocalAlgebraAt B w)ˣ, dv n g = 0 →
      s (r g).trace = (r g).trace) {j : ℕ} (hj : 0 < j)
    (h1 : ∀ g ∈ HigherUnitGroup₄ N L hnp.pos (j + 1) (by omega), r g = 1) : ∀ g ∈ HigherUnitGroup₄ N L hnp.pos j hj, r g = 1 := by
  by_contra h2
  have := Fact.mk hq
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod (Ideal.absNorm w.asIdeal))ˣ)
  have m := scal N L r hnp hq ht ht0 hi Hs hj h1 h2 (g : ZMod (Ideal.absNorm w.asIdeal)).val (ZMod.val_coe_unit_coprime g)
  have e : g ^ n = 1 := Units.ext (by
    have := (ZMod.natCast_eq_natCast_iff _ _ _).2 m
    simpa [ZMod.natCast_zmod_val] using this)
  have o := orderOf_dvd_of_pow_eq_one e
  rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, ZMod.card_units (Ideal.absNorm w.asIdeal)] at o
  have := Nat.le_of_dvd hnp.pos o
  omega

theorem trivial_U1 (r : (LocalAlgebraAt B w)ˣ →* Mat d ℂ) (hnp : n.Prime) (hq : Nat.Prime (Ideal.absNorm w.asIdeal)) {t : ℕ} (ht : t.Coprime (Ideal.absNorm w.asIdeal)) (ht0 : 0 < t)
    (big : n + 1 < (Ideal.absNorm w.asIdeal)) (hi : Irred r) (ho : IsOpen {g | r g = 1}) (hD : ∀ x : (LocalAlgebraAt B w), x ≠ 0 → IsUnit x)
    (Hs : ∀ s : ℂ ≃+* ℂ, (∀ z : ℂ, z ^ t = 1 → s z = z) → ∀ g : (LocalAlgebraAt B w)ˣ, dv n g = 0 →
      s (r g).trace = (r g).trace) : ∀ g ∈ HigherUnitGroup₄ N L hnp.pos 1 one_pos, r g = 1 := by
  obtain ⟨j, hj, h⟩ := level N L hnp.pos hD ho (by simp)
  induction j with
  | zero => exact absurd hj (lt_irrefl 0)
  | succ j ih =>
    rcases Nat.eq_zero_or_pos j with rfl | j0
    · exact h
    · exact ih j0 (no_layer N L r hnp hq ht ht0 big hi Hs j0 h)
end BaseChangeAndInduction.SelfTwistMultiplicities
end
section
open scoped NumberField TensorProduct Matrix Topology Classical Pointwise
open IsDedekindDomain NumberField AutomorphyLiftingStatement CharactersWithLocalConditions Polynomial DefiniteUnitaryGroup
open WeilDeligneTheory (Mat Irred)
set_option linter.unusedSectionVars false
namespace BaseChangeAndInduction.SelfTwistMultiplicities
variable {n : ℕ} {E : Type} [Field E] [NumberField E] [IsCMField E]
  {B : Type} [DivisionRing B] [Algebra E B] [StarRing B] [StarModule E B] [FiniteDimensional E B]
  {w : Pl E} (N : ReducedNormProperties n E B) (L : LocDiv n B w)
variable {d : ℕ}
def MaximalOrderUnits : Subgroup (LocalAlgebraAt B w)ˣ where
  carrier := {g | dv n g = 0}
  one_mem' := reducedNormOrder_one N
  mul_mem' {a b} ha hb := by
    show dv n (a * b) = 0
    rw [reducedNormOrder_mul N, show dv n a = 0 from ha, show dv n b = 0 from hb]; rfl
  inv_mem' {a} ha := by
    show dv n a⁻¹ = 0
    rw [reducedNormOrder_inv N, show dv n a = 0 from ha]; rfl
instance MaximalOrderUnits_normal : (MaximalOrderUnits N (w := w)).Normal := ⟨fun g hg x => by
  show dv n (x * g * x⁻¹) = 0
  rw [reducedNormOrder_mul N, reducedNormOrder_mul N, reducedNormOrder_inv N, show dv n g = 0 from hg]; ring⟩
include N L
noncomputable def rd (g : MaximalOrderUnits N (w := w)) : L.κ := L.red ⟨g.1, unit_mem N L g.2⟩
theorem residue_ne_zero₂ (g : MaximalOrderUnits N (w := w)) : rd N L g ≠ 0 := red_unit N L g.2
theorem residue_mul₂ (g h : MaximalOrderUnits N (w := w)) : rd N L (g * h) = rd N L g * rd N L h := by
  rw [rd, rd, rd, ← map_mul]; rfl
theorem residue_surjective₂ (u : L.κ) (hu : u ≠ 0) : ∃ g : MaximalOrderUnits N (w := w), rd N L g = u := by
  obtain ⟨x, rfl⟩ := L.surj u
  obtain ⟨g, hg⟩ := ex_unit N x hu
  have h0 := dv_eq_zero_of_red_ne_zero N L hg hu
  exact ⟨⟨g, h0⟩, by simp only [rd]; congr 1; exact Subtype.ext hg⟩
theorem mem_principalUnits_of_residue_eq (hn : 0 < n) {g h : MaximalOrderUnits N (w := w)} (e : rd N L g = rd N L h) :
    (g : (LocalAlgebraAt B w)ˣ)⁻¹ * h ∈ HigherUnitGroup₄ N L hn 1 one_pos := by
  refine near_mem N L hn one_pos g.2 ?_
  have hz : L.red (⟨h.1, unit_mem N L h.2⟩ - ⟨g.1, unit_mem N L g.2⟩ : L.O) = 0 := by
    rw [map_sub]; exact sub_eq_zero.2 e.symm
  have := le_pred (k := 0) (by simpa using (L.ker _).1 hz)
  simpa using this
theorem same_reduction_maximalOrderUnits (hn : 0 < n) {g h : MaximalOrderUnits N (w := w)} (e : rd N L g = rd N L h) :
    (h : (LocalAlgebraAt B w)ˣ) * (g : (LocalAlgebraAt B w)ˣ)⁻¹ ∈ HigherUnitGroup₄ N L hn 1 one_pos := by
  refine near_mem_r N L hn one_pos g.2 ?_
  have hz : L.red (⟨h.1, unit_mem N L h.2⟩ - ⟨g.1, unit_mem N L g.2⟩ : L.O) = 0 := by
    rw [map_sub]; exact sub_eq_zero.2 e.symm
  have := le_pred (k := 0) (by simpa using (L.ker _).1 hz)
  simpa using this
theorem comm_on_OU_of_trivial_on_UU (r : (LocalAlgebraAt B w)ˣ →* Mat d ℂ) (hn : 0 < n) (h1 : ∀ g ∈ HigherUnitGroup₄ N L hn 1 one_pos, r g = 1)
    (a b : (LocalAlgebraAt B w)ˣ) (ha : a ∈ MaximalOrderUnits N (w := w)) (hb : b ∈ MaximalOrderUnits N (w := w)) : Commute (r a) (r b) := by
  have e : rd N L (⟨b, hb⟩ * ⟨a, ha⟩) = rd N L (⟨a, ha⟩ * ⟨b, hb⟩) := by rw [residue_mul₂, residue_mul₂, mul_comm]
  have := h1 _ (same_reduction_maximalOrderUnits N L hn e)
  have e2 : a * b = (a * b) * (b * a)⁻¹ * (b * a) := by group
  simp only [Subgroup.coe_mul] at this
  rw [Commute, SemiconjBy, ← map_mul, e2, map_mul, this, one_mul, map_mul]
theorem ex_xi (r : (LocalAlgebraAt B w)ˣ →* Mat d ℂ) (hn : 0 < n) (h1 : ∀ g ∈ HigherUnitGroup₄ N L hn 1 one_pos, r g = 1)
    {v : Fin d → ℂ} {Θ : (LocalAlgebraAt B w)ˣ → ℂ} (h0 : v ≠ 0) (h : ∀ a ∈ MaximalOrderUnits N (w := w), r a *ᵥ v = Θ a • v) :
    ∃ Ξ : L.κˣ →* ℂˣ, ∀ g : MaximalOrderUnits N (w := w), Θ g = (Ξ (Units.mk0 _ (residue_ne_zero₂ N L g)) : ℂ) := by
  have ex1 : ∀ u : L.κˣ, ∃ g : MaximalOrderUnits N (w := w), rd N L g = u := fun u => residue_surjective₂ N L _ u.ne_zero
  choose lg hl using ex1
  have F1 : ∀ (g g' : MaximalOrderUnits N (w := w)), rd N L g = rd N L g' → Θ g = Θ g' := fun g g' e =>
    BaseChangeAndInduction.T.th_congr r h0 h g.2 g'.2 (by
      have h3 := h1 _ (mem_principalUnits_of_residue_eq N L hn e)
      calc r g = r g * r ((g : (LocalAlgebraAt B w)ˣ)⁻¹ * g') := by rw [h3, mul_one]
        _ = r g' := by rw [← map_mul]; congr 1; group)
  let F : L.κˣ →* ℂ :=
    { toFun := fun u => Θ (lg u)
      map_one' := by
        rw [F1 (lg 1) 1 (by rw [hl, Units.val_one]; exact (map_one L.red).symm)]
        exact BaseChangeAndInduction.T.th_one r h0 h
      map_mul' := fun a b => by
        rw [F1 (lg (a * b)) (lg a * lg b) (by rw [hl, residue_mul₂, hl, hl]; simp)]
        exact BaseChangeAndInduction.T.th_mul r h0 h (lg a).2 (lg b).2 }
  refine ⟨F.toHomUnits, fun g => ?_⟩
  rw [MonoidHom.coe_toHomUnits]
  exact F1 _ _ (by rw [hl]; simp)
end BaseChangeAndInduction.SelfTwistMultiplicities
end
section
open scoped NumberField TensorProduct Matrix Topology Classical Pointwise
open IsDedekindDomain NumberField AutomorphyLiftingStatement CharactersWithLocalConditions Polynomial DefiniteUnitaryGroup
open WeilDeligneTheory (Mat Irred)
set_option linter.unusedSectionVars false
namespace BaseChangeAndInduction.SelfTwistMultiplicities
theorem normExponent_mod_two {Q : ℕ} (hQ : Odd Q) (n : ℕ) : NormExponent₂ Q n % 2 = n % 2 := by
  induction n with
  | zero => simp [NormExponent₂]
  | succ n ih =>
    have : NormExponent₂ Q (n + 1) = NormExponent₂ Q n + Q ^ n := Finset.sum_range_succ _ _
    have o : Q ^ n % 2 = 1 := Nat.odd_iff.1 hQ.pow
    omega
theorem pow_t {z : ℂˣ} {t k : ℕ} (h1 : z ^ (2 * t) = 1) (h2 : z ^ k = 1) (hk : Odd k) : z ^ t = 1 := by
  obtain ⟨l, rfl⟩ := hk
  have a : (z ^ t) ^ 2 = 1 := by rw [← pow_mul, mul_comm, h1]
  have b : (z ^ t) ^ (2 * l + 1) = 1 := by rw [← pow_mul, mul_comm, pow_mul, h2, one_pow]
  rwa [pow_succ, pow_mul, a, one_pow, one_mul] at b
variable {n : ℕ} {E : Type} [Field E] [NumberField E] [IsCMField E]
  {B : Type} [DivisionRing B] [Algebra E B] [StarRing B] [StarModule E B] [FiniteDimensional E B]
  {w : Pl E} (N : ReducedNormProperties n E B) (L : LocDiv n B w)
variable {d : ℕ}
include N L
theorem frob_conj (hnp : n.Prime) (x : (LocalAlgebraAt B w)ˣ) : ∃ e : ℕ, ∀ g : MaximalOrderUnits N (w := w), ∃ h : MaximalOrderUnits N (w := w),
    (h : (LocalAlgebraAt B w)ˣ) = x * g * x⁻¹ ∧ rd N L h = rd N L g ^ (Ideal.absNorm w.asIdeal) ^ e := by
  obtain ⟨c, e, -, -, C, -⟩ := exists_Cj_dvd_iff_of_prime N L hnp 0 x
  have c1 : c = 1 := by
    obtain ⟨o, a, b⟩ := C 1
    have : o = 1 := by
      have : (x : (LocalAlgebraAt B w)) = (o : (LocalAlgebraAt B w)) * x := by simpa using a
      exact Subtype.ext (by
        have h2 := congrArg (· * ((x⁻¹ : (LocalAlgebraAt B w)ˣ) : (LocalAlgebraAt B w))) this
        simpa [mul_assoc] using h2.symm)
    rw [this] at b
    simpa using b.symm
  refine ⟨e, fun g => ?_⟩
  obtain ⟨o, a, b⟩ := C ⟨g.1, unit_mem N L g.2⟩
  have e1 : ((x * g * x⁻¹ : (LocalAlgebraAt B w)ˣ) : (LocalAlgebraAt B w)) = o := by
    have : (x : (LocalAlgebraAt B w)) * ((g : (LocalAlgebraAt B w)ˣ) : (LocalAlgebraAt B w)) = (o : (LocalAlgebraAt B w)) * x := by simpa using a
    rw [Units.val_mul, Units.val_mul, this, mul_assoc, Units.mul_inv, mul_one]
  refine ⟨⟨_, (MaximalOrderUnits_normal N).conj_mem _ g.2 x⟩, rfl, ?_⟩
  rw [c1, one_mul] at b
  have : rd N L ⟨_, (MaximalOrderUnits_normal N).conj_mem _ g.2 x⟩ = L.red o := by
    simp only [rd]; congr 1; exact Subtype.ext e1
  rw [this, b]; rfl

def IsFrobeniusTwistSumOnUnits (r : (LocalAlgebraAt B w)ˣ →* Mat d ℂ) (Ξ : L.κˣ →* ℂˣ) (e : Fin d → ℕ) (vec : Fin d → Fin d → ℂ) : Prop :=
  (∀ i, vec i ≠ 0) ∧ (∀ i (g : MaximalOrderUnits N (w := w)) (u : L.κˣ), rd N L g = u →
    r g *ᵥ vec i = ((Ξ u ^ (Ideal.absNorm w.asIdeal) ^ e i : ℂˣ) : ℂ) • vec i) ∧
  ∀ (g : MaximalOrderUnits N (w := w)) (u : L.κˣ), rd N L g = u → (r g).trace = ∑ i, ((Ξ u ^ (Ideal.absNorm w.asIdeal) ^ e i : ℂˣ) : ℂ)

theorem exists_isFrobeniusTwistSumOnUnits (r : (LocalAlgebraAt B w)ˣ →* Mat d ℂ) (hnp : n.Prime) (hi : Irred r) (h1 : ∀ g ∈ HigherUnitGroup₄ N L hnp.pos 1 one_pos, r g = 1) :
    ∃ Ξ e vec, IsFrobeniusTwistSumOnUnits N L r Ξ e vec := by
  have hn := hnp.pos
  obtain ⟨v, Θ, h0, h⟩ := BaseChangeAndInduction.T.exists_eig r hi.1 (MaximalOrderUnits N (w := w)) fun a ha b hb => comm_on_OU_of_trivial_on_UU N L r hn h1 a b ha hb
  obtain ⟨Ξ, hΞ⟩ := ex_xi N L r hn h1 h0 h
  obtain ⟨x, hx⟩ := tr_sum r hi h0 h
  choose ee he using fun i => frob_conj N L hnp (x i)
  have val : ∀ i (g : MaximalOrderUnits N (w := w)) (u : L.κˣ), rd N L g = u →
      Θ (x i * g * (x i)⁻¹) = ((Ξ u ^ (Ideal.absNorm w.asIdeal) ^ ee i : ℂˣ) : ℂ) := fun i g u e => by
    obtain ⟨k, a, b⟩ := he i g
    rw [← a, hΞ k, ← map_pow]
    congr 2
    exact Units.ext (by simp [b, e])
  refine ⟨Ξ, ee, fun i => r (x i)⁻¹ *ᵥ v, fun i c => h0 ?_, fun i g u e => ?_, fun g u e => ?_⟩
  · have := congrArg (r (x i) *ᵥ ·) c
    simpa [Matrix.mulVec_mulVec, ← map_mul] using this
  · rw [BaseChangeAndInduction.T.eig_tr r h (x i) g g.2, val i g u e]
  · rw [hx g g.2]
    exact Finset.sum_congr rfl fun i _ => val i g u e

theorem char_t (r : (LocalAlgebraAt B w)ˣ →* Mat d ℂ) (hnp : n.Prime) (h2 : n ≠ 2) (hq : Nat.Prime (Ideal.absNorm w.asIdeal)) {t : ℕ} (ht : t.Prime)
    (tbig : n + 1 < t) (big : n + 1 < (Ideal.absNorm w.asIdeal)) (hi : Irred r)
    (Hs : ∀ s : ℂ ≃+* ℂ, (∀ z : ℂ, z ^ t = 1 → s z = z) → ∀ g : (LocalAlgebraAt B w)ˣ, dv n g = 0 → s (r g).trace = (r g).trace)
    (Hc : ∀ c : L.κ, c ≠ 0 → c ^ (Ideal.absNorm w.asIdeal) = c → ∃ g : MaximalOrderUnits N (w := w), rd N L g = c ∧ r g ^ n = 1)
    {Ξ : L.κˣ →* ℂˣ} {ee : Fin d → ℕ} {vec : Fin d → Fin d → ℂ} (U : IsFrobeniusTwistSumOnUnits N L r Ξ ee vec) :
    ∀ u, Ξ u ^ t = 1 := by
  have hn := hnp.pos
  obtain ⟨U0, U1, U2⟩ := U
  have uq : ∀ (u : L.κˣ), u ^ (Ideal.absNorm w.asIdeal) ^ n = u := fun u => Units.ext (by simpa using pow_card L (u : L.κ))
  have pw : ∀ a b, (∀ g, Ξ g ^ a = Ξ g ^ b) ↔ a ≡ b [MOD orderOf Ξ] := fun a b =>
    DFunLike.ext_iff (f := Ξ ^ a) (g := Ξ ^ b).symm.trans (pow_eq_pow_iff_modEq (x := Ξ))
  have Xq : ∀ u, Ξ u ^ (Ideal.absNorm w.asIdeal) ^ n = Ξ u ^ 1 := fun u => by rw [← map_pow, uq, pow_one]
  have q1 : 1 < (Ideal.absNorm w.asIdeal) ^ n := Nat.one_lt_pow hn.ne' hq.one_lt
  have fo : IsOfFinOrder Ξ := isOfFinOrder_iff_pow_eq_one.2 ⟨(Ideal.absNorm w.asIdeal) ^ n - 1, by omega, MonoidHom.ext fun u => by
    show Ξ u ^ ((Ideal.absNorm w.asIdeal) ^ n - 1) = 1
    have : Ξ u ^ ((Ideal.absNorm w.asIdeal) ^ n - 1) * Ξ u ^ 1 = 1 * Ξ u ^ 1 := by
      rw [← pow_add, Nat.sub_add_cancel q1.le, Xq, one_mul]
    exact mul_right_cancel this⟩
  have N0 := fo.orderOf_pos
  have hqm : (Ideal.absNorm w.asIdeal) ^ n ≡ 1 [MOD orderOf Ξ] := (pw _ _).1 Xq
  have hqc : Nat.Coprime (Ideal.absNorm w.asIdeal) (orderOf Ξ) := by
    have := hqm.gcd_eq
    rw [Nat.gcd_one_left] at this
    exact Nat.Coprime.coprime_dvd_left (dvd_pow_self _ hn.ne') this
  have H : ∀ e : ℕ, e.Coprime (orderOf Ξ * t) → e ≡ 1 [MOD t] → ∃ i : ℕ, e ≡ (Ideal.absNorm w.asIdeal) ^ i [MOD orderOf Ξ] := fun e ce e1 => by
    obtain ⟨s, hs⟩ := DefiniteUnitaryGroup.ex_aut (Nat.mul_pos N0 ht.pos) ce
    have sfix : ∀ z : ℂ, z ^ t = 1 → s z = z := fun z hz => by
      rw [hs z (by rw [mul_comm, pow_mul, hz, one_pow]), DefiniteUnitaryGroup.root_pow (b := 1) hz
        ((ZMod.natCast_eq_natCast_iff _ _ _).2 e1), pow_one]
    have Xo : ∀ u, Ξ u ^ orderOf Ξ = 1 := fun u =>
      DFunLike.congr_fun (pow_orderOf_eq_one Ξ) u
    let χ : Fin d → (L.κˣ →* ℂˣ) := fun i => Ξ ^ (Ideal.absNorm w.asIdeal) ^ ee i
    let β : Fin d → (L.κˣ →* ℂˣ) := fun i => χ i ^ e
    have sum : ∀ u, ∑ i, ((β i u : ℂˣ) : ℂ) = ∑ i, ((χ i u : ℂˣ) : ℂ) := fun u => by
      obtain ⟨g, hg⟩ := residue_surjective₂ N L (u : L.κ) u.ne_zero
      have := Hs s sfix g g.2
      rw [U2 g u hg, map_sum] at this
      refine Eq.trans ?_ this
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [β, χ, MonoidHom.pow_apply]
      rw [hs _ (by
        rw [← Units.val_pow_eq_pow_val, show (Ξ u ^ (Ideal.absNorm w.asIdeal) ^ ee i) ^ (orderOf Ξ * t) =
          (Ξ u ^ orderOf Ξ) ^ ((Ideal.absNorm w.asIdeal) ^ ee i * t) by rw [← pow_mul, ← pow_mul]; congr 1; ring, Xo]
        simp)]
      simp
    obtain ⟨j, hj⟩ := DefiniteUnitaryGroup.char_mem β χ sum ⟨0, hi.1⟩
    set a := ee ⟨0, hi.1⟩
    have m1 : (Ideal.absNorm w.asIdeal) ^ a * e ≡ (Ideal.absNorm w.asIdeal) ^ ee j [MOD orderOf Ξ] := (pw _ _).1 fun u => by
      have := DFunLike.congr_fun hj u
      simp only [β, χ, MonoidHom.pow_apply] at this
      rwa [← pow_mul] at this
    refine ⟨a * (n - 1) + ee j, ?_⟩
    have m2 : (Ideal.absNorm w.asIdeal) ^ (a * n) ≡ 1 [MOD orderOf Ξ] := by
      have := hqm.pow a
      rwa [← pow_mul, mul_comm n, one_pow] at this
    have m3 := (m1.mul_left ((Ideal.absNorm w.asIdeal) ^ (a * (n - 1))))
    rw [← mul_assoc, ← pow_add, ← pow_add,
      show a * (n - 1) + a = a * n by
        obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'; simp; ring] at m3
    have m4 := (m2.mul_right e).symm.trans m3
    rwa [one_mul] at m4
  have nd := order_dvd N0 hnp h2 ht tbig hqc hqm H
  have X2 : Ξ ^ (2 * t) = 1 := orderOf_dvd_iff_pow_eq_one.1 nd
  have qo : Odd (Ideal.absNorm w.asIdeal) := hq.odd_of_ne_two (by have := hnp.two_le; omega)
  have no : Odd n := hnp.odd_of_ne_two h2
  have So : Odd (NormExponent₂ (Ideal.absNorm w.asIdeal) n * n) := Odd.mul (Nat.odd_iff.2 (by rw [normExponent_mod_two qo]; exact Nat.odd_iff.1 no)) no
  intro u
  refine pow_t (DFunLike.congr_fun X2 u) ?_ So
  have c0 : (u : L.κ) ^ NormExponent₂ (Ideal.absNorm w.asIdeal) n ≠ 0 := pow_ne_zero _ u.ne_zero
  have cq := norm_fix (pow_card L (u : L.κ)) u.ne_zero
  obtain ⟨g, g1, g2⟩ := Hc _ c0 cq
  set i₀ : Fin d := ⟨0, hi.1⟩
  have e0 : ∀ k : ℕ, (r g ^ k) *ᵥ vec i₀ = (((Ξ (u ^ NormExponent₂ (Ideal.absNorm w.asIdeal) n) ^ (Ideal.absNorm w.asIdeal) ^ ee i₀ : ℂˣ) : ℂ) ^ k) • vec i₀ := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, ← Matrix.mulVec_mulVec, U1 i₀ g (u ^ NormExponent₂ (Ideal.absNorm w.asIdeal) n) (by simpa using g1), Matrix.mulVec_smul, ih,
        smul_smul, pow_succ, mul_comm]
  have e1 := e0 n
  rw [g2, Matrix.one_mulVec] at e1
  have e2 : ((Ξ (u ^ NormExponent₂ (Ideal.absNorm w.asIdeal) n) ^ (Ideal.absNorm w.asIdeal) ^ ee i₀ : ℂˣ) : ℂ) ^ n = 1 := smul_left_injective ℂ (U0 i₀) (by simpa using e1.symm)
  have e3 : (u ^ NormExponent₂ (Ideal.absNorm w.asIdeal) n) ^ (Ideal.absNorm w.asIdeal) ^ ee i₀ = u ^ NormExponent₂ (Ideal.absNorm w.asIdeal) n :=
    Units.ext (by simpa using iter_pow cq (ee i₀))
  rw [← map_pow, e3, map_pow] at e2
  refine Units.ext ?_
  rw [pow_mul]
  simpa using e2
end BaseChangeAndInduction.SelfTwistMultiplicities
end
section
open scoped NumberField TensorProduct Matrix Topology Classical Pointwise
open IsDedekindDomain NumberField AutomorphyLiftingStatement CharactersWithLocalConditions Polynomial DefiniteUnitaryGroup
open WeilDeligneTheory (Mat Irred)
set_option linter.unusedSectionVars false
namespace BaseChangeAndInduction.SelfTwistMultiplicities
theorem fixed_image {R κ : Type} [CommRing R] [Field κ] (I : Ideal R) [hI : I.IsMaximal] [Finite (R ⧸ I)]
    (φ : R →+* κ) (h : I ≤ RingHom.ker φ) (c : κ) (hc : c ^ Nat.card (R ⧸ I) = c) : ∃ b, φ b = c := by
  letI : Field (R ⧸ I) := Ideal.Quotient.field I
  letI : Fintype (R ⧸ I) := Fintype.ofFinite _
  set Q := Nat.card (R ⧸ I) with hQ
  have cq : Fintype.card (R ⧸ I) = Q := (Nat.card_eq_fintype_card).symm
  let ψ : (R ⧸ I) →+* κ := Ideal.Quotient.lift I φ fun b hb => h hb
  have ψi : Function.Injective ψ := ψ.injective
  have q1 : 1 < Q := by rw [← cq]; exact Fintype.one_lt_card
  have p0 : (X ^ Q - X : κ[X]) ≠ 0 := by
    intro e
    have := congrArg natDegree e
    rw [natDegree_sub_eq_left_of_natDegree_lt (by simpa using q1)] at this
    simp at this; omega
  have ψr : ∀ z, ψ z ∈ (X ^ Q - X : κ[X]).roots.toFinset := fun z => by
    rw [Multiset.mem_toFinset, mem_roots p0, IsRoot.def]
    simp only [eval_sub, eval_pow, eval_X]
    rw [← map_pow, ← cq, FiniteField.pow_card, sub_self]
  have e : Finset.univ.image ψ = (X ^ Q - X : κ[X]).roots.toFinset := by
    refine Finset.eq_of_subset_of_card_le (fun y hy => ?_) ?_
    · obtain ⟨z, -, rfl⟩ := Finset.mem_image.1 hy
      exact ψr z
    · rw [Finset.card_image_of_injective _ ψi, Finset.card_univ, cq]
      refine (Multiset.toFinset_card_le _).trans ((card_roots' _).trans ?_)
      rw [natDegree_sub_eq_left_of_natDegree_lt (by simpa using q1)]
      simp
  have cm : c ∈ (X ^ Q - X : κ[X]).roots.toFinset := by
    rw [Multiset.mem_toFinset, mem_roots p0, IsRoot.def]
    simp [hc]
  rw [← e] at cm
  obtain ⟨z, -, rfl⟩ := Finset.mem_image.1 cm
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective z
  exact ⟨b, rfl⟩
variable {n : ℕ} {E : Type} [Field E] [NumberField E] [IsCMField E]
  {B : Type} [DivisionRing B] [Algebra E B] [StarRing B] [StarModule E B] [FiniteDimensional E B]
  {w : Pl E} (N : ReducedNormProperties n E B) (L : LocDiv n B w)
variable {d : ℕ}
noncomputable def f0 : 𝓞 E →+* (LocalAlgebraAt B w) := (algebraMap (Ew E w) (LocalAlgebraAt B w)).comp ((algebraMap E (Ew E w)).comp (algebraMap (𝓞 E) E))
theorem f0_apply (b : 𝓞 E) : (f0 b : (LocalAlgebraAt B w)) = algebraMap (Ew E w) (LocalAlgebraAt B w) (algebraMap E (Ew E w) (algebraMap (𝓞 E) E b)) := rfl
include N in
theorem vf (b : 𝓞 E) : (Valued.v (reducedNorm₂ n (Ew E w) ((f0 b : (LocalAlgebraAt B w)) : LocalAlgebraAt B w))) = (w.valuation E (algebraMap (𝓞 E) E b)) ^ n := by
  rw [f0_apply, N.scal, map_pow, v_alg]
include N in
theorem f0_mem (b : 𝓞 E) : (f0 b : (LocalAlgebraAt B w)) ∈ L.O := (L.mem _).2 (by
  rw [vf N]; exact pow_le_one' (w.valuation_le_one b) n)
noncomputable def f1 (N : ReducedNormProperties n E B) : 𝓞 E →+* L.O := (f0 (B := B) (w := w)).codRestrict L.O (f0_mem N L)
theorem f1_val (b : 𝓞 E) : ((f1 L N b : L.O) : (LocalAlgebraAt B w)) = f0 b := rfl
include N L
theorem fixed_scalar (hn : 0 < n) (c : L.κ) (h0 : c ≠ 0) (hc : c ^ (Ideal.absNorm w.asIdeal) = c) : ∃ (a : Ew E w) (g : MaximalOrderUnits N (w := w)),
    Valued.v a = 1 ∧ ((g : (LocalAlgebraAt B w)ˣ) : (LocalAlgebraAt B w)) = algebraMap (Ew E w) (LocalAlgebraAt B w) a ∧ rd N L g = c := by
  have hle : w.asIdeal ≤ RingHom.ker (L.red.comp (f1 L N)) := fun b hb => by
    refine (L.ker _).2 ?_
    rw [f1_val, vf N]
    exact pow_lt_one₀ zero_le ((w.valuation_lt_one_iff_mem b).2 hb) hn.ne'
  have := w.isMaximal
  have fin : Finite (𝓞 E ⧸ w.asIdeal) := Ideal.finiteQuotientOfFreeOfNeBot _ w.ne_bot
  have cq : Nat.card (𝓞 E ⧸ w.asIdeal) = (Ideal.absNorm w.asIdeal) := by
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]
  obtain ⟨b, rfl⟩ := fixed_image w.asIdeal _ hle c (by rw [cq]; exact hc)
  have hb : L.red (f1 L N b) ≠ 0 := h0
  obtain ⟨g, hg⟩ := ex_unit N (L := L) (f1 L N b) hb
  have g0 := dv_eq_zero_of_red_ne_zero N L hg hb
  have w1 := (red_ne L).1 hb
  rw [f1_val, vf N] at w1
  refine ⟨algebraMap E _ (algebraMap (𝓞 E) E b), ⟨g, g0⟩, ?_, hg.trans (f1_val _ _ b), ?_⟩
  · rw [v_alg]
    by_contra ne
    exact absurd w1 (pow_lt_one₀ zero_le (lt_of_le_of_ne (w.valuation_le_one b) ne) hn.ne').ne
  · simp only [rd]
    exact congrArg L.red (Subtype.ext hg)
end BaseChangeAndInduction.SelfTwistMultiplicities
end
section
open scoped NumberField TensorProduct Matrix Topology Classical Pointwise
open IsDedekindDomain NumberField AutomorphyLiftingStatement CharactersWithLocalConditions Polynomial DefiniteUnitaryGroup
open WeilDeligneTheory (Mat Irred)
set_option linter.unusedSectionVars false
namespace BaseChangeAndInduction.SelfTwistMultiplicities
variable {n : ℕ} {E : Type} [Field E] [NumberField E] [IsCMField E]
  {B : Type} [DivisionRing B] [Algebra E B] [StarRing B] [StarModule E B] [FiniteDimensional E B]
  {w : Pl E} (N : ReducedNormProperties n E B) (L : LocDiv n B w)
variable {d : ℕ}
include N L
theorem exists_residueChar_eigenvector (hnp : n.Prime) (h2 : n ≠ 2) (hq : Nat.Prime (Ideal.absNorm w.asIdeal)) {t : ℕ} (ht : t.Prime)
    (htq : t.Coprime (Ideal.absNorm w.asIdeal)) (tbig : n + 1 < t) (big : n + 1 < (Ideal.absNorm w.asIdeal)) (hD : ∀ x : (LocalAlgebraAt B w), x ≠ 0 → IsUnit x)
    (r : (LocalAlgebraAt B w)ˣ →* Mat d ℂ) (hi : Irred r) (ho : IsOpen {g | r g = 1})
    (Hs : ∀ s : ℂ ≃+* ℂ, (∀ z : ℂ, z ^ t = 1 → s z = z) → ∀ g : (LocalAlgebraAt B w)ˣ, dv n g = 0 → s (r g).trace = (r g).trace)
    (HC : ∀ (a : Ew E w) (g : (LocalAlgebraAt B w)ˣ), Valued.v a = 1 → (g : (LocalAlgebraAt B w)) = algebraMap (Ew E w) (LocalAlgebraAt B w) a → r g ^ n = 1) :
    ∃ η : L.κ →* ℂ, (∀ u, u ≠ 0 → η u ^ t = 1) ∧ ∀ (d' : ℕ) (r' : (LocalAlgebraAt B w)ˣ →* Mat d' ℂ), Irred r' → IsOpen {g | r' g = 1} →
      (∀ g : (LocalAlgebraAt B w)ˣ, dv n g = 0 → (r' g).trace = (r g).trace) → ∃ y : Fin d' → ℂ, y ≠ 0 ∧ ∀ (g : (LocalAlgebraAt B w)ˣ) (x : L.O),
        (g : (LocalAlgebraAt B w)) = x → L.red x ≠ 0 → r' g *ᵥ y = η (L.red x) • y := by
  have hn := hnp.pos
  have h1 := trivial_U1 N L r hnp hq htq ht.pos big hi ho hD Hs
  obtain ⟨Ξ, ee, vec, U⟩ := exists_isFrobeniusTwistSumOnUnits N L r hnp hi h1
  have Xt := char_t N L r hnp h2 hq ht tbig big hi Hs (fun c c0 cq => by
    obtain ⟨a, g, a1, a2, a3⟩ := fixed_scalar N L hn c c0 cq
    exact ⟨g, a3, HC a g a1 a2⟩) U
  set i₀ : Fin d := ⟨0, hi.1⟩
  let χ : L.κˣ →* ℂˣ := Ξ ^ (Ideal.absNorm w.asIdeal) ^ ee i₀
  refine ⟨(MulChar.ofUnitHom χ).toMonoidHom, fun u hu => ?_, fun d' r' hi' ho' tr => ?_⟩
  · show (MulChar.ofUnitHom χ) u ^ t = 1
    rw [show u = ((Units.mk0 u hu : L.κˣ) : L.κ) from rfl, MulChar.ofUnitHom_coe]
    have : χ (Units.mk0 u hu) ^ t = 1 := by
      show (Ξ (Units.mk0 u hu) ^ (Ideal.absNorm w.asIdeal) ^ ee i₀) ^ t = 1
      rw [pow_right_comm, Xt, one_pow]
    exact congrArg Units.val this
  · obtain rfl : d' = d := by
      have := tr 1 (reducedNormOrder_one N)
      simpa using this
    have Hs' : ∀ s : ℂ ≃+* ℂ, (∀ z : ℂ, z ^ t = 1 → s z = z) → ∀ g : (LocalAlgebraAt B w)ˣ, dv n g = 0 →
        s (r' g).trace = (r' g).trace := fun s hs g hg => by rw [tr g hg, Hs s hs g hg]
    have h1' := trivial_U1 N L r' hnp hq htq ht.pos big hi' ho' hD Hs'
    obtain ⟨Ξ', ee', vec', U'⟩ := exists_isFrobeniusTwistSumOnUnits N L r' hnp hi' h1'
    let β : Fin d' → (L.κˣ →* ℂˣ) := fun i => Ξ ^ (Ideal.absNorm w.asIdeal) ^ ee i
    let β' : Fin d' → (L.κˣ →* ℂˣ) := fun i => Ξ' ^ (Ideal.absNorm w.asIdeal) ^ ee' i
    have sum : ∀ u, ∑ i, ((β i u : ℂˣ) : ℂ) = ∑ i, ((β' i u : ℂˣ) : ℂ) := fun u => by
      obtain ⟨g, hg⟩ := residue_surjective₂ N L (u : L.κ) u.ne_zero
      have := tr g g.2
      rw [U.2.2 g u hg, U'.2.2 g u hg] at this
      exact this.symm
    obtain ⟨j, hj⟩ := DefiniteUnitaryGroup.char_mem β β' sum i₀
    refine ⟨vec' j, U'.1 j, fun g x e hx => ?_⟩
    have g0 := dv_eq_zero_of_red_ne_zero N L e hx
    have e2 : L.red x = ((Units.mk0 _ (residue_ne_zero₂ N L ⟨g, g0⟩) : L.κˣ) : L.κ) := by
      simp only [rd, Units.val_mk0]; congr 1; exact Subtype.ext e.symm
    show _ = (MulChar.ofUnitHom χ) (L.red x) • vec' j
    rw [e2, MulChar.ofUnitHom_coe, U'.2.1 j ⟨g, g0⟩ (Units.mk0 _ (residue_ne_zero₂ N L ⟨g, g0⟩)) rfl]
    congr 2
    exact (DFunLike.congr_fun hj _).symm
end BaseChangeAndInduction.SelfTwistMultiplicities
end
section
open scoped NumberField TensorProduct Matrix Topology Classical Pointwise WithZeroTopology
open IsDedekindDomain NumberField AutomorphyLiftingStatement CharactersWithLocalConditions Polynomial DefiniteUnitaryGroup
open WeilDeligneTheory (Mat Irred)
open AutomorphicComparison (Rp)
set_option linter.unusedSectionVars false
namespace BaseChangeAndInduction.SelfTwistMultiplicities
section
variable {G : Type} [Group G] {d : ℕ}
def rT (r : G →* Mat d ℂ) (μ : G →* ℂˣ) : G →* Mat d ℂ where
  toFun g := (μ g : ℂ) • r g
  map_one' := by simp
  map_mul' a b := by simp only [map_mul, Units.val_mul]; rw [smul_mul_smul_comm]
theorem repTwist_apply (r : G →* Mat d ℂ) (μ : G →* ℂˣ) (g : G) : rT r μ g = (μ g : ℂ) • r g := rfl
theorem irreducible_repTwist {r : G →* Mat d ℂ} (hi : Irred r) (μ : G →* ℂˣ) : Irred (rT r μ) :=
  ⟨hi.1, fun W hW => hi.2 W fun g u hu => by
    have := W.smul_mem ((μ g : ℂ)⁻¹) (hW g u hu)
    rw [repTwist_apply, Matrix.smul_mulVec, smul_smul, inv_mul_cancel₀ (μ g).ne_zero, one_smul] at this
    exact this⟩
def rS (s : ℂ ≃+* ℂ) (r : G →* Mat d ℂ) : G →* Mat d ℂ := (RingHom.mapMatrix s.toRingHom).toMonoidHom.comp r
theorem trace_repConj (s : ℂ ≃+* ℂ) (r : G →* Mat d ℂ) (g : G) : (rS s r g).trace = s (r g).trace := by
  simp [rS, Matrix.trace, map_sum]
theorem irreducible_repConj (s : ℂ ≃+* ℂ) {r : G →* Mat d ℂ} (hi : Irred r) : Irred (rS s r) := by
  refine ⟨hi.1, fun W hW => ?_⟩
  let W' : Submodule ℂ (Fin d → ℂ) :=
    { carrier := {u | (fun i => s (u i)) ∈ W}
      zero_mem' := by
        show (fun i => s ((0 : Fin d → ℂ) i)) ∈ W
        rw [show (fun i => s ((0 : Fin d → ℂ) i)) = 0 by ext i; simp]
        exact W.zero_mem
      add_mem' := fun {a b} ha hb => by
        show (fun i => s ((a + b) i)) ∈ W
        rw [show (fun i => s ((a + b) i)) = (fun i => s (a i)) + fun i => s (b i) by ext i; simp]
        exact W.add_mem ha hb
      smul_mem' := fun c u hu => by
        show (fun i => s ((c • u) i)) ∈ W
        rw [show (fun i => s ((c • u) i)) = s c • fun i => s (u i) by ext i; simp]
        exact W.smul_mem (s c) hu }
  have m : ∀ (g : G) (u : Fin d → ℂ), (fun i => s ((r g *ᵥ u) i)) = rS s r g *ᵥ fun i => s (u i) := fun g u => by
    ext i
    exact RingHom.map_mulVec s.toRingHom _ _ i
  have inv : ∀ u : Fin d → ℂ, (fun i => s ((fun i => s.symm (u i)) i)) = u := fun u => by simp
  rcases hi.2 W' fun g u hu => by
    show (fun i => s ((r g *ᵥ u) i)) ∈ W
    rw [m]; exact hW g _ hu with e | e
  · refine .inl ((Submodule.eq_bot_iff _).2 fun u hu => ?_)
    have : (fun i => s.symm (u i)) ∈ W' := by show _ ∈ W; rwa [inv]
    rw [e, Submodule.mem_bot] at this
    rw [← inv u, this]; ext i; simp
  · refine .inr ((Submodule.eq_top_iff').2 fun u => ?_)
    have : (fun i => s.symm (u i)) ∈ W' := e ▸ Submodule.mem_top
    rwa [show _ ∈ W' ↔ _ ∈ W from Iff.rfl, inv] at this
end
variable {n : ℕ} {E : Type} [Field E] [NumberField E] [IsCMField E]
  {B : Type} [DivisionRing B] [Algebra E B] [StarRing B] [StarModule E B] [FiniteDimensional E B]
  {w : Pl E} (N : ReducedNormProperties n E B) (L : LocDiv n B w)
variable {d : ℕ}
noncomputable def reducedNormUnits : (LocalAlgebraAt B w)ˣ →* (Ew E w)ˣ := Units.map
  { toFun := reducedNorm₂ n (Ew E w), map_one' := N.one _, map_mul' := N.mul _ }
theorem reducedNormUnits_val (g : (LocalAlgebraAt B w)ˣ) : (reducedNormUnits N g : Ew E w) = reducedNorm₂ n (Ew E w) (g : (LocalAlgebraAt B w)) := rfl
noncomputable def twD (χ : (Ew E w)ˣ →* ℂˣ) : (LocalAlgebraAt B w)ˣ →* ℂˣ := χ.comp (reducedNormUnits N)
theorem unramified_charCompReducedNorm_unit {χ : (Ew E w)ˣ →* ℂˣ} (hu : ∀ u : (Ew E w)ˣ, Valued.v (u : Ew E w) = 1 → χ u = 1) {g : (LocalAlgebraAt B w)ˣ}
    (h : dv n g = 0) : twD N χ g = 1 := hu _ (by rw [reducedNormUnits_val, valuation_reducedNorm_eq_exp_neg_order N, h]; simp)
include N L
theorem isOpen_ker_repTwist_unramified {r : (LocalAlgebraAt B w)ˣ →* Mat d ℂ} (ho : IsOpen {g | r g = 1}) (hn : 0 < n) {χ : (Ew E w)ˣ →* ℂˣ}
    (hu : ∀ u : (Ew E w)ˣ, Valued.v (u : Ew E w) = 1 → χ u = 1) : IsOpen {g | rT r (twD N χ) g = 1} := by
  have : IsModuleTopology (Ew E w) (LocalAlgebraAt B w) := ⟨rfl⟩
  have : IsTopologicalRing (LocalAlgebraAt B w) := IsModuleTopology.isTopologicalRing (Ew E w) _
  have e : {g | rT r (twD N χ) g = 1} = ((rT r (twD N χ)).toHomUnits.ker : Set (LocalAlgebraAt B w)ˣ) := by
    ext g
    simp only [Set.mem_setOf_eq, SetLike.mem_coe, MonoidHom.mem_ker]
    exact ⟨fun h => Units.ext h, fun h => congrArg Units.val h⟩
  rw [e]
  have o : IsOpen {g : (LocalAlgebraAt B w)ˣ | (Valued.v (reducedNorm₂ n (Ew E w) (((g : (LocalAlgebraAt B w)) - 1) : LocalAlgebraAt B w))) < 1} := (isOpen_Iio (a := (1 : WithZero (Multiplicative ℤ)))).preimage
    ((Valued.continuous_valuation_of_surjective (w.valuedAdicCompletion_surjective E)).comp
      ((N.cont _).comp (Units.continuous_val.sub continuous_const)))
  refine Subgroup.isOpen_of_mem_nhds _ (g := 1) (Filter.mem_of_superset
    ((ho.inter o).mem_nhds ⟨by simp, by simp [reducedNorm_zero N hn]⟩) fun g hg => ?_)
  have h2 : dv n g = 0 := valuation_eq_zero_of_near_one N L (j := 1) one_pos (by simpa using le_pred (k := 0) (by simpa using hg.2))
  show _ = _
  refine Units.ext ?_
  show rT r (twD N χ) g = 1
  rw [repTwist_apply, unramified_charCompReducedNorm_unit N hu h2]
  simpa using hg.1
end BaseChangeAndInduction.SelfTwistMultiplicities
end
section
open scoped NumberField TensorProduct Matrix Topology Classical Pointwise WithZeroTopology
open IsDedekindDomain NumberField AutomorphyLiftingStatement CharactersWithLocalConditions Polynomial DefiniteUnitaryGroup
open WeilDeligneTheory (Mat Irred)
open AutomorphicComparison (Rp)
set_option linter.unusedSectionVars false
namespace BaseChangeAndInduction.SelfTwistMultiplicities
variable {n : ℕ} {E : Fld} [NumberField E] [IsCMField E]
  {B : Type} [DivisionRing B] [Algebra E B] [StarRing B] [StarModule E B] [FiniteDimensional E B]
  {w : Pl E} (N : ReducedNormProperties n E B) (L : LocDiv n B w)
variable {d : ℕ}
theorem charCompReducedNorm_eq_det_of_match {g : AutomorphicComparison.GLv (Fin n) w} {g' : (LocalAlgebraAt B w)ˣ} (m : Match g g') (hu : IsUnit (n : Ew E w))
    (χ : (Ew E w)ˣ →* ℂˣ) : twD N χ g' = χ (Matrix.GeneralLinearGroup.det g) := by
  show χ (reducedNormUnits N g') = _
  congr 1
  refine Units.ext ?_
  rw [reducedNormUnits_val]
  exact (BaseChangeAndInduction.LocalFieldAuxiliary.det_eq_reducedNorm_of_match m hu).symm
theorem hasChar_twist_of_match {σ σ' : Rp (AutomorphicComparison.GLv (Fin n) w)} {r : (LocalAlgebraAt B w)ˣ →* Mat d ℂ} {χ : (Ew E w)ˣ →* ℂˣ} (hc : Continuous χ)
    (hu : IsUnit (n : Ew E w)) (iso : AutomorphicRepresentationsGL.IsIsomorphicRep (AutomorphicRepresentationsGL.twC σ (χ.comp Matrix.GeneralLinearGroup.det)) σ') {a : ℂ} {g : AutomorphicComparison.GLv (Fin n) w} {g' : (LocalAlgebraAt B w)ˣ}
    (m : Match g g') (h : HasChar σ g (a * (r g').trace)) : HasChar σ' g (a * (rT r (twD N χ) g').trace) := by
  have h2 := BaseChangeAndInduction.LocalFieldAuxiliary.hc_tw σ (χ.comp Matrix.GeneralLinearGroup.det) (AutomorphicRepresentationsGL.twC σ (χ.comp Matrix.GeneralLinearGroup.det)).π (fun _ _ => rfl)
    ((AutomorphicRepresentationsGL.ZelevinskyClassification.chi_nhds (x := WeilDeligneTheory.ptV E w) (ι := Fin n) hc).mono fun _ h => h) h
  have h3 := HasChar.iso iso h2
  convert h3 using 1
  rw [repTwist_apply, Matrix.trace_smul, smul_eq_mul, charCompReducedNorm_eq_det_of_match N m hu]
  simp only [MonoidHom.comp_apply]
  ring
end BaseChangeAndInduction.SelfTwistMultiplicities
end
section
open scoped NumberField TensorProduct Matrix Topology Classical Pointwise WithZeroTopology
open IsDedekindDomain NumberField AutomorphyLiftingStatement CharactersWithLocalConditions Polynomial DefiniteUnitaryGroup
open WeilDeligneTheory (Mat Irred)
open AutomorphicComparison (Rp)
set_option linter.unusedSectionVars false
namespace BaseChangeAndInduction.SelfTwistMultiplicities
variable {n : ℕ} {E : Fld} [NumberField E] [IsCMField E]
  {B : Type} [DivisionRing B] [Algebra E B] [StarRing B] [StarModule E B] [FiniteDimensional E B]
  {w : Pl E} (N : ReducedNormProperties n E B) (L : LocDiv n B w)
variable {d : ℕ}
def EllipticCharactersLinearIndependent (n : ℕ) (B : Type) [DivisionRing B] [Algebra E B] (w : Pl E) : Prop :=
  ∀ (ι : Type) [Fintype ι] (d : ι → ℕ) (r : ∀ k, (LocalAlgebraAt B w)ˣ →* Mat (d k) ℂ) (c : ι → ℂ), (∀ k, SimpleTraceFormula.IsIrreducibleSmoothDivisionRep (r k)) →
    (∀ k k', (∀ g, (r k g).trace = (r k' g).trace) → k = k') →
    (∀ g, SimpleTraceFormula.IsEllipticRegularDivision w n g → ∑ k, c k * (r k g).trace = 0) → c = 0
variable (ind : EllipticCharactersLinearIndependent n B w) (hex : ∀ g' : (LocalAlgebraAt B w)ˣ, SimpleTraceFormula.IsEllipticRegularDivision w n g' → ∃ g : AutomorphicComparison.GLv (Fin n) w, Match g g')
include N L ind hex
theorem tr_conj (hn : 0 < n) (hu : IsUnit (n : Ew E w)) {σ σ' : Rp (AutomorphicComparison.GLv (Fin n) w)} {r : (LocalAlgebraAt B w)ˣ →* Mat d ℂ}
    (hr : SimpleTraceFormula.IsIrreducibleSmoothDivisionRep r) (J : SimpleTraceFormula.JLs (v := w) (fun g => (r g).trace) σ) (sm : SymplecticTransfer.Smooth σ'.π) {s : ℂ ≃+* ℂ}
    (hs : IsConjugateRep s σ σ') {χ : (Ew E w)ˣ →* ℂˣ} (hc : Continuous χ)
    (hun : ∀ u : (Ew E w)ˣ, Valued.v (u : Ew E w) = 1 → χ u = 1) (iso : AutomorphicRepresentationsGL.IsIsomorphicRep (AutomorphicRepresentationsGL.twC σ (χ.comp Matrix.GeneralLinearGroup.det)) σ') (g : (LocalAlgebraAt B w)ˣ) :
    s (r g).trace = (rT r (twD N χ) g).trace := by
  by_contra ne
  obtain ⟨a, a1, ha⟩ := J
  have key : ∀ g', SimpleTraceFormula.IsEllipticRegularDivision w n g' → s a * (rS s r g').trace + -a * (rT r (twD N χ) g').trace = 0 := fun g' e => by
    obtain ⟨g, m⟩ := hex g' e
    have h1 := (ha g g' m).aut hs
    have h2 := hasChar_twist_of_match N hc hu iso m (ha g g' m)
    have := HasChar.uniq sm h1 h2
    rw [map_mul] at this
    rw [trace_repConj]
    linear_combination this
  have c0 := ind Bool (fun _ => d) (fun b => cond b (rS s r) (rT r (twD N χ))) (fun b => cond b (s a) (-a))
    (fun b => by
      cases b
      · exact ⟨isOpen_ker_repTwist_unramified N L hr.1 hn hun, irreducible_repTwist hr.2 _⟩
      · refine ⟨?_, irreducible_repConj s hr.2⟩
        have inj : Function.Injective (RingHom.mapMatrix s.toRingHom : Mat d ℂ → Mat d ℂ) :=
          Matrix.map_injective s.injective
        have : {g | rS s r g = 1} = {g | r g = 1} := by
          ext x
          exact inj.eq_iff' (map_one _)
        show IsOpen {g | rS s r g = 1}
        rw [this]; exact hr.1)
    (fun k k' h => by
      cases k <;> cases k' <;> try rfl
      · exact absurd (by simpa [trace_repConj] using (h g).symm) ne
      · exact absurd (by simpa [trace_repConj] using h g) ne)
    (fun g' e => by rw [Fintype.sum_bool]; exact key g' e)
  have : a = 0 := by simpa using congrFun c0 false
  rw [this] at a1
  simp at a1
end BaseChangeAndInduction.SelfTwistMultiplicities
end
section
open scoped NumberField TensorProduct Matrix Topology Classical Pointwise WithZeroTopology
open IsDedekindDomain NumberField AutomorphyLiftingStatement CharactersWithLocalConditions Polynomial DefiniteUnitaryGroup
open WeilDeligneTheory (Mat Irred)
open AutomorphicComparison (Rp)
set_option linter.unusedSectionVars false
namespace BaseChangeAndInduction.SelfTwistMultiplicities
variable {n : ℕ} {E : Fld} [NumberField E] [IsCMField E]
  {B : Type} [DivisionRing B] [Algebra E B] [StarRing B] [StarModule E B] [FiniteDimensional E B]
  {w : Pl E} (N : ReducedNormProperties n E B) (L : LocDiv n B w)
variable {d : ℕ} (ind : EllipticCharactersLinearIndependent n B w) (hex : ∀ g' : (LocalAlgebraAt B w)ˣ, SimpleTraceFormula.IsEllipticRegularDivision w n g' → ∃ g : AutomorphicComparison.GLv (Fin n) w, Match g g')
include N ind hex
theorem central_r (hn : n.Prime) (hd : Module.finrank E B = n ^ 2) (hD : ∀ x : (LocalAlgebraAt B w), x ≠ 0 → IsUnit x)
    {σ : Rp (AutomorphicComparison.GLv (Fin n) w)} {r : (LocalAlgebraAt B w)ˣ →* Mat d ℂ}
    (hr : SimpleTraceFormula.IsIrreducibleSmoothDivisionRep r) (J : SimpleTraceFormula.JLs (v := w) (fun g => (r g).trace) σ) (sm : SymplecticTransfer.Smooth σ.π)
    {ω : (Ew E w)ˣ →* ℂˣ} (hω : AutomorphicRepresentationsGL.IsLocalCentralCharacter σ ω) (u : (Ew E w)ˣ) : r (sc B u) = ((ω u : ℂˣ) : ℂ) • 1 := by
  have cen : sc B u ∈ Subgroup.center (LocalAlgebraAt B w)ˣ := Subgroup.mem_center_iff.2 fun x => Units.ext (by
    simpa using (Algebra.commutes (u : Ew E w) (x : (LocalAlgebraAt B w))).symm)
  obtain ⟨v, Θ, h0, h⟩ := BaseChangeAndInduction.T.exists_eig r hr.2.1 (Subgroup.center (LocalAlgebraAt B w)ˣ) fun a ha b hb => by
    rw [Commute, SemiconjBy, ← map_mul, ← map_mul, (Subgroup.mem_center_iff.1 hb a)]
  have e1 := BaseChangeAndInduction.T.scalar_of r hr.2 h0 h (sc B u) cen (Θ (sc B u)) fun x => by
    rw [(Subgroup.mem_center_iff.1 cen x)]; simp
  obtain ⟨g', eg, tg⟩ : ∃ g', SimpleTraceFormula.IsEllipticRegularDivision w n g' ∧ (r g').trace ≠ 0 := by
    by_contra c
    push Not at c
    have := ind Unit (fun _ => d) (fun _ => r) (fun _ => 1) (fun _ => hr) (fun _ _ _ => rfl)
      (fun g e => by simp [c g e])
    exact one_ne_zero (congrFun this ())
  have nc : IsNonScalar (g' : (LocalAlgebraAt B w)) := fun a c => by
    rw [SimpleTraceFormula.IsEllipticRegularDivision, c, minpoly.eq_X_sub_C, natDegree_X_sub_C] at eg
    exact hn.ne_one eg.symm
  obtain ⟨g, m⟩ := hex g' eg
  have m₂ := IsNonScalar.smul N hn hd hD nc m u
  obtain ⟨a, a1, ha⟩ := J
  have c1 := ha _ _ m₂
  have c2 := HasChar.cc hω u (ha g g' m)
  have e2 := HasChar.uniq sm c1 c2
  simp only [map_mul, e1, smul_mul_assoc, one_mul, Matrix.trace_smul, smul_eq_mul] at e2
  have a0 : a ≠ 0 := fun c => by simp [c] at a1
  have : Θ (sc B u) = (ω u : ℂ) := by
    have e3 : (a * (r g').trace) * Θ (sc B u) = (a * (r g').trace) * (ω u : ℂ) := by linear_combination e2
    exact mul_left_cancel₀ (mul_ne_zero a0 tg) e3
  rw [e1, this]
include L
theorem levelZero_of_jacquetLanglands (hn : n.Prime) (h2 : n ≠ 2) (hq : Nat.Prime (Ideal.absNorm w.asIdeal)) {t : ℕ} (ht : t.Prime)
    (htq : t.Coprime (Ideal.absNorm w.asIdeal)) (tbig : n + 1 < t) (big : n + 1 < (Ideal.absNorm w.asIdeal)) (hd : Module.finrank E B = n ^ 2)
    (hD : ∀ x : (LocalAlgebraAt B w), x ≠ 0 → IsUnit x)
    (JL : ∀ σ' : Rp (AutomorphicComparison.GLv (Fin n) w), AutomorphicRepresentationsGL.SC σ' → ∃ (d : ℕ) (r : (LocalAlgebraAt B w)ˣ →* Mat d ℂ), SimpleTraceFormula.IsIrreducibleSmoothDivisionRep r ∧
      SimpleTraceFormula.JLs (v := w) (fun g => (r g).trace) σ' ∧ ∀ (d' : ℕ) (r' : (LocalAlgebraAt B w)ˣ →* Mat d' ℂ), SimpleTraceFormula.IsIrreducibleSmoothDivisionRep r' →
        SimpleTraceFormula.JLs (v := w) (fun g => (r' g).trace) σ' → ∀ g, (r' g).trace = (r g).trace)
    {σ : Rp (AutomorphicComparison.GLv (Fin n) w)} (sc : AutomorphicRepresentationsGL.SC σ)
    (Hconj : ∀ s : ℂ ≃+* ℂ, (∀ z : ℂ, z ^ t = 1 → s z = z) → ∃ (σ' : Rp (AutomorphicComparison.GLv (Fin n) w)) (χ : (Ew E w)ˣ →* ℂˣ),
      SymplecticTransfer.Smooth σ'.π ∧ IsConjugateRep s σ σ' ∧ Continuous χ ∧ (∀ u : (Ew E w)ˣ, Valued.v (u : Ew E w) = 1 → χ u = 1) ∧
      AutomorphicRepresentationsGL.IsIsomorphicRep (AutomorphicRepresentationsGL.twC σ (χ.comp Matrix.GeneralLinearGroup.det)) σ')
    {ω : (Ew E w)ˣ →* ℂˣ} (hω : AutomorphicRepresentationsGL.IsLocalCentralCharacter σ ω) (hω1 : ∀ u : (Ew E w)ˣ, Valued.v (u : Ew E w) = 1 → ω u ^ n = 1) :
    ∃ η : L.κ →* ℂ, (∀ u, u ≠ 0 → η u ^ t = 1) ∧ ∀ (χ : (Ew E w)ˣ →* ℂˣ), Continuous χ →
      (∀ u : (Ew E w)ˣ, Valued.v (u : Ew E w) = 1 → χ u = 1) → ∀ σ'' : Rp (AutomorphicComparison.GLv (Fin n) w),
      AutomorphicRepresentationsGL.IsIsomorphicRep (AutomorphicRepresentationsGL.twC σ (χ.comp Matrix.GeneralLinearGroup.det)) σ'' → AutomorphicRepresentationsGL.SC σ'' → ∀ (d' : ℕ) (r' : (LocalAlgebraAt B w)ˣ →* Mat d' ℂ), SimpleTraceFormula.IsIrreducibleSmoothDivisionRep r' →
      SimpleTraceFormula.JLs (v := w) (fun g => (r' g).trace) σ'' → ∃ y : Fin d' → ℂ, y ≠ 0 ∧ ∀ (g : (LocalAlgebraAt B w)ˣ) (x : L.O),
        (g : (LocalAlgebraAt B w)) = x → L.red x ≠ 0 → r' g *ᵥ y = η (L.red x) • y := by
  have hu : IsUnit (n : Ew E w) := IsUnit.mk0 _ (Nat.cast_ne_zero.2 hn.ne_zero)
  obtain ⟨d, r, hr, J, -⟩ := JL σ sc
  have tw1 : ∀ {χ : (Ew E w)ˣ →* ℂˣ}, (∀ u : (Ew E w)ˣ, Valued.v (u : Ew E w) = 1 → χ u = 1) → ∀ g : (LocalAlgebraAt B w)ˣ, dv n g = 0 →
      (rT r (twD N χ) g).trace = (r g).trace := fun hun g g0 => by
    rw [repTwist_apply, unramified_charCompReducedNorm_unit N hun g0]; simp
  obtain ⟨η, h1, h2'⟩ := exists_residueChar_eigenvector N L hn h2 hq ht htq tbig big hD r hr.2 hr.1 (fun s hs g g0 => by
      obtain ⟨σ', χ, sm, cj, hc, hun, iso⟩ := Hconj s hs
      rw [tr_conj N L ind hex hn.pos hu hr J sm cj hc hun iso g, tw1 hun g g0])
    (fun a g a1 a2 => by
      have a0 : a ≠ 0 := fun c => by simp [c] at a1
      have e : g = DefiniteUnitaryGroup.sc B (Units.mk0 a a0) := Units.ext a2
      rw [e, central_r N ind hex hn hd hD hr J sc.2.1.1 hω, _root_.smul_pow, one_pow]
      have := congrArg Units.val (hω1 (Units.mk0 a a0) a1)
      simp only [Units.val_pow_eq_pow_val, Units.val_one] at this
      rw [this, one_smul])
  refine ⟨η, h1, fun χ hc hun σ'' iso sc'' d' r' ir J' => h2' d' r' ir.2 ir.1 fun g g0 => ?_⟩
  obtain ⟨d₃, r₃, -, -, uq⟩ := JL σ'' sc''
  obtain ⟨a, a1, ha⟩ := J
  have J₂ : SimpleTraceFormula.JLs (v := w) (fun g => (rT r (twD N χ) g).trace) σ'' :=
    ⟨a, a1, fun g g' m => hasChar_twist_of_match N hc hu iso m (ha g g' m)⟩
  rw [uq d' r' ir J' g, ← uq d (rT r (twD N χ)) ⟨isOpen_ker_repTwist_unramified N L hr.1 hn.pos hun, irreducible_repTwist hr.2 _⟩ J₂ g, tw1 hun g g0]
end BaseChangeAndInduction.SelfTwistMultiplicities
end
