import Gln.Functoriality.SmallRank.Parts.Part03
import Gln.Functoriality.SmallRank.GaloisRepresentations.TensorProductLifting.IrreducibleFactors
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.AbstractDatum
import Gln.Functoriality.SmallRank.NumberFields.Towers.CyclotomicTotallyRamified
import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.SmoothPoints
import Gln.Functoriality.SmallRank.GaloisRepresentations.HarrisTrick.Statement
import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingEveryRank.HarrisTrickStatement
section

open scoped NumberField Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement

noncomputable section
namespace AutomorphyLifting.OddAbelianExtensionTower
open PolarisedDeformation PolarisedDeformation.mh1 PolarisedDeformation.hf PolarisedDeformation.hg

theorem tow {Y : Fld} : ∀ (n : ℕ) (A : Type) [CommGroup A] [Finite A] (F N : Fld) (Θ : G → A),
    Nat.card A = n → Odd n → FiniteDimensional ℚ F → FiniteDimensional ℚ N → F ≤ N → IsHom (Gal F) Θ →
    (∀ g ∈ Gal F, Θ g = 1 ↔ g ∈ Gal N) → (∀ a, ∃ g ∈ Gal F ⊓ Gal Y, Θ g = a) →
    Relation.ReflTransGen (OddPrimeCyclicStep Y) F N := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro A _ _ F N Θ cA on fF fN FN hom ker sur
  by_cases n1 : n = 1
  · have : Subsingleton A := (Nat.card_eq_one_iff_unique.1 (cA.trans n1)).1
    have e : N = F := le_antisymm (le_of_gal_le_gal fun g hg => (ker g hg).1 (Subsingleton.elim _ _)) FN
    rw [e]
  obtain ⟨d, dp, dn⟩ := Nat.exists_prime_and_dvd n1
  have := Fact.mk dp
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := A) d (cA ▸ dn)
  let S : Subgroup A := Subgroup.zpowers x
  have cS : Nat.card S = d := by rw [Nat.card_zpowers, hx]
  let Θ' : G → A ⧸ S := fun g => ((Θ g : A) : A ⧸ S)
  have hom' : IsHom (Gal F) Θ' := fun a ha b hb => by
    simp only [Θ', hom a ha b hb, QuotientGroup.mk_mul]
  obtain ⟨N', fN', FN', mN'⟩ := exists_field_cut_out_by_character fF fN hom' (fun g hg m => by
    show ((Θ g : A) : A ⧸ S) = 1
    rw [(ker g hg).2 m]; rfl)
  have cq : Nat.card (A ⧸ S) * d = n := by
    rw [← cS, ← Subgroup.card_eq_card_quotient_mul_card_subgroup, cA]
  have odd_d : Odd d := on.of_dvd_nat dn
  have N'N : N' ≤ N := le_of_gal_le_gal fun g hg => (mN' g).2 ⟨Gal_anti FN hg, by
    show ((Θ g : A) : A ⧸ S) = 1
    rw [(ker g (Gal_anti FN hg)).2 hg]; rfl⟩
  have up : Relation.ReflTransGen (OddPrimeCyclicStep Y) F N' := ih (Nat.card (A ⧸ S))
    (by have := dp.two_le; have : 0 < n := on.pos; nlinarith [Nat.card_pos (α := A ⧸ S)]) (A ⧸ S) F N' Θ' rfl
    (on.of_dvd_nat ⟨d, cq.symm⟩) fF fN' FN' hom' (fun g hg => by
      rw [mN' g]; exact ⟨fun z => ⟨hg, z⟩, fun z => z.2⟩)
    (fun a => by
      obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective a
      obtain ⟨g, hg, e⟩ := sur b
      exact ⟨g, hg, by simp only [Θ', e]⟩)
  refine up.tail ?_
  let φ : S ≃* Multiplicative (ZMod d) := mulEquivOfPrimeCardEq cS (by simp)
  have inS : ∀ g ∈ Gal N', Θ g ∈ S := fun g hg =>
    (QuotientGroup.eq_one_iff _).1 ((mN' g).1 hg).2
  let ξ : G → Multiplicative (ZMod d) := fun g => if z : Θ g ∈ S then φ ⟨Θ g, z⟩ else 1
  have gF : Gal N' ≤ Gal F := Gal_anti FN'
  refine ⟨d, odd_d, dp, N'N, ξ, fun a ha b hb => ?_, fun g hg => ?_, ?_⟩
  · simp only [ξ, dif_pos (inS a ha), dif_pos (inS b hb), dif_pos (inS _ (mul_mem ha hb))]
    rw [← map_mul]
    congr 1
    exact Subtype.ext (hom a (gF ha) b (gF hb))
  · simp only [ξ, dif_pos (inS g hg)]
    rw [map_eq_one_iff _ φ.injective, ← ker g (gF hg)]
    exact ⟨fun z => congrArg Subtype.val z, fun z => Subtype.ext z⟩
  · obtain ⟨g, hg, e⟩ := sur (φ.symm (Multiplicative.ofAdd 1) : S)
    have mS : Θ g ∈ S := e ▸ (φ.symm (Multiplicative.ofAdd 1)).2
    have gN : g ∈ Gal N' := (mN' g).2 ⟨hg.1, (QuotientGroup.eq_one_iff _).2 mS⟩
    refine ⟨g, ⟨gN, hg.2⟩, ?_⟩
    simp only [ξ, dif_pos mS]
    rw [show (⟨Θ g, mS⟩ : S) = φ.symm (Multiplicative.ofAdd 1) from Subtype.ext e]
    exact φ.apply_symm_apply _

theorem algEquiv_apply_eq_pow_char_pow_of_isIntegral {l : ℕ} [Fact l.Prime] {R : Type} [Field R] [Algebra (ZMod l) R] (τ : R ≃ₐ[ZMod l] R) (y : R)
    (hy : IsIntegral (ZMod l) y) : ∃ i : ℕ, τ y = y ^ l ^ i := by
  let F := IntermediateField.adjoin (ZMod l) {y}
  have : FiniteDimensional (ZMod l) F := IntermediateField.adjoin.finiteDimensional hy
  have : Finite F := Module.finite_of_finite (ZMod l)
  let τ' := τ.restrictNormal F
  obtain ⟨i, hi⟩ := (FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow (ZMod l) F).2 τ'
  let y' : F := ⟨y, IntermediateField.mem_adjoin_simple_self _ y⟩
  have h1 : ((τ' y' : F) : R) = τ y := AlgEquiv.restrictNormal_commutes τ F y'
  refine ⟨i.1, ?_⟩
  rw [← h1, ← hi]
  have key : ∀ n : ℕ, (((FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod l) F) ^ n) y' : F) = y' ^ l ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', AlgEquiv.mul_apply, ih, FiniteField.coe_frobeniusAlgEquivOfAlgebraic]
      simp [pow_succ, ← pow_mul]
  have := congrArg (fun x : F => (x : R)) (key i.1)
  simpa using this

section chi
variable (q : ℕ) [Fact q.Prime]

theorem card_q : Nat.card {x // x ∈ rootsOfUnity q Qb} = q :=
  HasEnoughRootsOfUnity.natCard_rootsOfUnity Qb q

def chi : G →* (ZMod q)ˣ :=
  (modularCyclotomicCharacter Qb (card_q q)).comp
    { toFun := fun s => (s : Qb ≃+* Qb), map_one' := rfl, map_mul' := fun _ _ => rfl }

variable {q}
theorem chi_spec (g : G) {z : Qb} (hz : z ^ q = 1) : g z = z ^ (chi q g : ZMod q).val := by
  have h0 : z ≠ 0 := fun h => by
    rw [h, zero_pow (Fact.out : q.Prime).ne_zero] at hz
    exact zero_ne_one hz
  have ht : Units.mk0 z h0 ∈ rootsOfUnity q Qb := by
    rw [mem_rootsOfUnity]
    ext
    simpa using hz
  exact modularCyclotomicCharacter.spec Qb (card_q q) (g : Qb ≃+* Qb) ht

theorem chi_eq {g : G} {z : Qb} (hz : IsPrimitiveRoot z q) {b : ℕ} (h : g z = z ^ b) :
    (chi q g : ZMod q) = b := by
  have e := (chi_spec g hz.pow_eq_one).symm.trans h
  have := hz.pow_inj (ZMod.val_lt _) (Nat.mod_lt b (Fact.out : q.Prime).pos)
    (e.trans (pow_eq_pow_mod b hz.pow_eq_one))
  rw [← ZMod.natCast_zmod_val (chi q g : ZMod q), this, ZMod.natCast_mod]

theorem chi_surj (u : (ZMod q)ˣ) : ∃ g : G, chi q g = u := by
  have qp : q.Prime := Fact.out
  obtain ⟨z, hz⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Qb q
  have cop : (u : ZMod q).val.Coprime q := ZMod.val_coe_unit_coprime u
  have hz' : IsPrimitiveRoot (z ^ (u : ZMod q).val) q := hz.pow_of_coprime _ cop
  have cj : IsConjRoot ℚ (z ^ (u : ZMod q).val) z := by
    rw [IsConjRoot, ← Polynomial.cyclotomic_eq_minpoly_rat hz qp.pos,
      ← Polynomial.cyclotomic_eq_minpoly_rat hz' qp.pos]
  obtain ⟨g, hg⟩ := isConjRoot_iff_exists_algEquiv.1 cj
  refine ⟨g, Units.ext ?_⟩
  rw [chi_eq hz hg, ZMod.natCast_zmod_val]

theorem chi_one_iff {g : G} : chi q g = 1 ↔ g ∈ Gal (cyc q) := by
  have qp : q.Prime := Fact.out
  have : Fact (1 < q) := ⟨qp.one_lt⟩
  refine ⟨fun h => mem_Gal_cyc.2 fun z hz => ?_, fun h => ?_⟩
  · rw [chi_spec g hz, h]; simp [ZMod.val_one]
  · obtain ⟨z, hz⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Qb q
    refine Units.ext ?_
    rw [chi_eq hz (b := 1) (by rw [pow_one]; exact mem_Gal_cyc.1 h z hz.pow_eq_one)]
    simp
end chi

end AutomorphyLifting.OddAbelianExtensionTower
end
end
section

open scoped NumberField Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement

noncomputable section
namespace AutomorphyLifting.OddAbelianExtensionTower
open PolarisedDeformation PolarisedDeformation.mh1 PolarisedDeformation.hf PolarisedDeformation.hg

lemma nat_mem {P : Ideal Zb} (hP : P.IsMaximal) {p n : ℕ} (hp : p.Prime) (hpP : (p : Zb) ∈ P)
    (hn : (n : Zb) ∈ P) : p ∣ n := by
  by_contra h
  have c : Nat.Coprime p n := (Nat.Prime.coprime_iff_not_dvd hp).2 h
  obtain ⟨u, v, e⟩ := (Nat.isCoprime_iff_coprime.2 c).map (Int.castRingHom Zb)
  apply hP.ne_top
  rw [Ideal.eq_top_iff_one, ← e]
  simp only [eq_intCast, Int.cast_natCast]
  exact add_mem (P.mul_mem_left _ hpP) (P.mul_mem_left _ hn)

theorem chi_dec {l p : ℕ} [Fact l.Prime] [Fact p.Prime] (ne : p ≠ l) {P : Ideal Zb} (hP : P.IsMaximal)
    (lP : (l : Zb) ∈ P) {g : G} (hg : g ∈ Dec P) : ∃ i : ℕ, (chi p g : ZMod p) = (l : ZMod p) ^ i := by
  have lp : l.Prime := Fact.out
  have pp : p.Prime := Fact.out
  have := hP
  let _ : Field (Zb ⧸ P) := Ideal.Quotient.field P
  have h0 : ((l : ℕ) : Zb ⧸ P) = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk P), Ideal.Quotient.eq_zero_iff_mem]; exact lP
  have : CharP (Zb ⧸ P) l := (CharP.charP_iff_prime_eq_zero lp).2 h0
  let _ : Algebra (ZMod l) (Zb ⧸ P) := ZMod.algebra _ l
  have pP : (p : Zb) ∉ P := fun z => ne ((Nat.prime_dvd_prime_iff_eq lp pp).1 (nat_mem hP lp lP z)).symm
  have hgP : g • P = P := hg
  let τ : (Zb ⧸ P) ≃+* (Zb ⧸ P) := Ideal.quotientEquiv P P (MulSemiringAction.toRingEquiv G Zb g)
    (by
      conv_lhs => rw [← hgP]
      rfl)
  let τ' : (Zb ⧸ P) ≃ₐ[ZMod l] (Zb ⧸ P) := AlgEquiv.ofRingEquiv (f := τ) fun r =>
    RingHom.congr_fun (Subsingleton.elim ((τ : (Zb ⧸ P) →+* (Zb ⧸ P)).comp (algebraMap (ZMod l) _))
      (algebraMap (ZMod l) (Zb ⧸ P))) r
  obtain ⟨z, hz⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Qb p
  let y : Zb := ⟨z, hz.isIntegral pp.pos⟩
  have yp : y ^ p = 1 := NumberField.RingOfIntegers.ext hz.pow_eq_one
  have yP : ∀ n, y ^ n ∉ P := fun n a => hP.ne_top (by
    rw [Ideal.eq_top_iff_one, ← one_pow n, ← yp, ← pow_mul, mul_comm, pow_mul]
    exact P.pow_mem_of_mem a _ pp.pos)
  obtain ⟨i, hi⟩ := algEquiv_apply_eq_pow_char_pow_of_isIntegral τ' (Ideal.Quotient.mk P y) (IsIntegral.of_pow pp.pos (by
    rw [← map_pow, yp, map_one]; exact isIntegral_one))
  have e1 : τ' (Ideal.Quotient.mk P y) = Ideal.Quotient.mk P (g • y) := rfl
  rw [e1, ← map_pow] at hi
  have hd : g • y - y ^ l ^ i ∈ P := Ideal.Quotient.eq.1 hi
  have key : g • y = y ^ l ^ i := kummer_eq pP (yP _)
    (by rw [← smul_pow', yp, smul_one, ← pow_mul, mul_comm, pow_mul, yp, one_pow]) hd
  have e2 : g z = z ^ l ^ i := congrArg (fun x : Zb => (x : Qb)) key
  exact ⟨i, by rw [chi_eq hz e2]; simp⟩

theorem place_ex (l c : ℕ) [Fact l.Prime] (K X : Fld) (hc : 0 < c) [FiniteDimensional ℚ K]
    [FiniteDimensional ℚ X] : ∃ p m : ℕ, p.Prime ∧ p ≠ l ∧ ¬ p ∣ c ∧ p - 1 = c * m ∧ (l : ZMod p) ^ m = 1 ∧
      ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → Dec P ≤ Gal (K ⊔ X) := by
  have lp : l.Prime := Fact.out
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq (l : Qb) hc
  have ia : IsIntegral ℤ a := IsIntegral.of_pow hc (by rw [ha]; exact isIntegral_natCast l)
  have fc := fd_cyc (n := c) hc
  have fT : FiniteDimensional ℚ (IntermediateField.adjoin ℚ {a}) :=
    IntermediateField.adjoin.finiteDimensional (ia.tower_top)
  obtain ⟨N', f', le', n⟩ := exists_normal (K ⊔ X ⊔ cyc c ⊔ IntermediateField.adjoin ℚ {a})
  obtain ⟨Q, hQ, hB, hD⟩ := TameTaylorWilesSystems.UnitaryFormTowers.split_place N' (insert l c.primeFactors) (by
    intro q hq
    rcases Finset.mem_insert.1 hq with rfl | h
    exacts [lp, Nat.prime_of_mem_primeFactors h])
  have := hQ
  obtain ⟨p, hp, pQ⟩ := exists_prime_under Q
  have lQ : (l : Zb) ∉ Q := hB l (by simp)
  have pl : p ≠ l := fun e => lQ (e ▸ pQ)
  have pc : ¬ p ∣ c := fun d =>
    hB p (Finset.mem_insert_of_mem (Nat.mem_primeFactors.2 ⟨hp, d, hc.ne'⟩)) pQ
  have cQ : (c : Zb) ∉ Q := fun z => pc (nat_mem hQ hp pQ z)
  have : NumberField (⊥ : Fld) := CharactersWithLocalConditions.nf ⊥
  have qp := mk2.qq_eq_of_dec_le_gal (F := ⊥) hQ hp pQ (fun g _ => Gal_bot g)
  have le1 : cyc c ≤ N' := (le_sup_right.trans le_sup_left).trans le'
  have hmod := mk2.qq_modEq_one_of_loc_le_gal_cyc (F := ⊥) hQ cQ fun g hg => Gal_anti le1 (hD hg.1)
  rw [qp] at hmod
  have one_le : 1 ≤ p := hp.pos
  obtain ⟨m, hm⟩ := (Nat.modEq_iff_dvd' one_le).1 hmod.symm
  refine ⟨p, m, hp, pl, pc, hm, ?_, fun P hP pP => ?_⟩
  · obtain ⟨φ, hφ⟩ := exists_frob (⊥ : Fld) Q
    have φa : φ a = a := mem_Gal.1 (Gal_anti (le_sup_right.trans le') (hD (frob_Dec hφ)))
      a (IntermediateField.mem_adjoin_simple_self ℚ a)
    let y : Zb := ⟨a, ia⟩
    have yc : y ^ c = (l : Zb) := NumberField.RingOfIntegers.ext (ha.trans (by simp))
    have fy : φ • y = y := NumberField.RingOfIntegers.ext φa
    have hd := hφ.2 y
    rw [fy, show Nat.card (𝓞 (⊥ : Fld) ⧸ Q.under (𝓞 (⊥ : Fld))) = p from qp] at hd
    have yQ : y ∉ Q := fun z => lQ (yc ▸ Q.pow_mem_of_mem z _ hc)
    have e : y - y ^ p = y * (1 - (l : Zb) ^ m) := by
      rw [← yc, ← pow_mul, ← hm, mul_sub, mul_one, ← pow_succ', Nat.sub_add_cancel one_le]
    rw [e] at hd
    have h1 := (hQ.isPrime.mem_or_mem hd).resolve_left yQ
    have h2 : (((l ^ m - 1 : ℕ)) : Zb) ∈ Q := by
      have := Q.neg_mem_iff.2 h1
      rw [Nat.cast_sub (Nat.one_le_pow _ _ lp.pos)]
      simpa using this
    have h3 := nat_mem hQ hp pQ h2
    have := Fact.mk hp
    have h4 := (ZMod.natCast_eq_zero_iff _ _).2 h3
    rw [Nat.cast_sub (Nat.one_le_pow _ _ lp.pos)] at h4
    simpa [sub_eq_zero] using h4
  · obtain ⟨g, rfl⟩ := same_bot hp hQ hP pQ pP
    intro x hx
    have h0 : g⁻¹ * x * g ∈ Dec Q := by
      show (g⁻¹ * x * g) • Q = Q
      have : x • g • Q = g • Q := hx
      rw [mul_smul, mul_smul, this, inv_smul_smul]
    have h1 := hD h0
    have h2 := n g _ h1
    have : g * (g⁻¹ * x * g) * g⁻¹ = x := by group
    rw [this] at h2
    exact Gal_anti ((le_sup_left.trans le_sup_left).trans le') h2

end AutomorphyLifting.OddAbelianExtensionTower
end
end
section

open scoped NumberField Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement

noncomputable section
namespace AutomorphyLifting
namespace OddAbelianExtensionTower
open PolarisedDeformation PolarisedDeformation.mh1 PolarisedDeformation.hf PolarisedDeformation.hg

def PowerSubgroupUnitsZMod (p m : ℕ) [Fact p.Prime] : Subgroup (ZMod p)ˣ := (powMonoidHom m : (ZMod p)ˣ →* (ZMod p)ˣ).range
def Th (p m : ℕ) [Fact p.Prime] : G →* PowerSubgroupUnitsZMod p m :=
  (powMonoidHom m : (ZMod p)ˣ →* (ZMod p)ˣ).rangeRestrict.comp (chi p)

variable {p m c : ℕ} [Fact p.Prime]

lemma Th_one {g : G} : Th p m g = 1 ↔ chi p g ^ m = 1 := Subtype.ext_iff

lemma card_powerSubgroupUnitsZMod (hm : p - 1 = c * m) (hc : 0 < c) : Nat.card (PowerSubgroupUnitsZMod p m) = c := by
  have hp : p.Prime := Fact.out
  have m0 : 0 < m := by
    rcases Nat.eq_zero_or_pos m with rfl | h
    · have := hp.two_le; omega
    · exact h
  rw [PowerSubgroupUnitsZMod, IsCyclic.card_powMonoidHom_range, Nat.card_eq_fintype_card, ZMod.card_units p, hm,
    Nat.gcd_eq_right (Dvd.intro_left c rfl), Nat.mul_div_cancel _ m0]

lemma conj_sq {s : G} (h : GreenbergWilesCohomology.Conj s) : s * s = 1 := by
  obtain ⟨φ, hφ⟩ := h
  refine AlgEquiv.ext fun x => φ.injective ?_
  show φ (s (s x)) = φ x
  rw [hφ, hφ]; simp

lemma Th_conj (hm : p - 1 = c * m) (oc : Odd c) {s : G} (h : GreenbergWilesCohomology.Conj s) : Th p m s = 1 := by
  have h2 : Th p m s ^ 2 = 1 := by rw [pow_two, ← map_mul, conj_sq h, map_one]
  have h3 : Th p m s ^ c = 1 := by
    have := pow_card_eq_one' (x := Th p m s)
    rwa [card_powerSubgroupUnitsZMod hm oc.pos] at this
  have d := Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one h2) (orderOf_dvd_of_pow_eq_one h3)
  rwa [Nat.Coprime.gcd_eq_one oc.coprime_two_left, Nat.dvd_one, orderOf_eq_one_iff] at d

end OddAbelianExtensionTower
open PolarisedDeformation PolarisedDeformation.mh1 PolarisedDeformation.hf PolarisedDeformation.hg OddAbelianExtensionTower

theorem T.abelianExtensionOddDegreeExists_holds : AutomorphyLifting.T.AbelianExtensionOddDegreeExists := by
  intro l c _ K X oc hK fX gX
  have fK := hK.1.fd
  have lp : l.Prime := Fact.out
  have hc := oc.pos
  obtain ⟨p, m, hp, pl, pc, hm, lm, dec⟩ := place_ex l c K X hc
  have := Fact.mk hp
  have fF : FiniteDimensional ℚ (kp K) := fd_le inf_le_left
  have fcp := fd_cyc (n := p) hp.pos
  have KF : Gal K ≤ Gal (kp K) := Gal_anti inf_le_left
  have hom : IsHom (Gal (kp K)) (fun g => Th p m g) := fun a _ b _ => map_mul _ a b
  obtain ⟨N, fN, FN, mN⟩ := exists_field_cut_out_by_character fF fcp hom (fun g _ hg => by
    rw [Th_one, chi_one_iff.2 hg, one_pow])
  have ker : ∀ g ∈ Gal (kp K), Th p m g = 1 ↔ g ∈ Gal N := fun g hg => by
    rw [mN g]; exact ⟨fun z => ⟨hg, z⟩, fun z => z.2⟩
  have inN : ∀ g ∈ Gal K, chi p g ^ m = 1 → g ∈ Gal (N ⊔ K) := fun g hg e =>
    mem_Gal_sup.2 ⟨(ker g (KF hg)).1 (Th_one.2 e), hg⟩
  have ineY : ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → ∀ h ∈ Ine P, h ∈ Gal (K ⊔ X) := fun P hP pP h hh =>
    dec P hP pP (Ine_le_Dec P hh)
  have chi_eq' : ∀ {h g : G}, h⁻¹ * g ∈ Gal (cyc p) → chi p h = chi p g := fun {h g} z => by
    have := chi_one_iff.2 z
    rwa [map_mul, map_inv, inv_mul_eq_one] at this
  obtain ⟨Q₀, hQ₀, pQ₀⟩ := exists_over hp
  have sur : ∀ a : PowerSubgroupUnitsZMod p m, ∃ g ∈ Gal (kp K) ⊓ Gal (K ⊔ X), Th p m g = a := fun a => by
    obtain ⟨u, hu⟩ := a.2
    obtain ⟨g, hg⟩ := chi_surj u
    obtain ⟨h, hh, hz⟩ := ha.cycTot p hp Q₀ hQ₀ pQ₀ g
    have hY := ineY Q₀ hQ₀ pQ₀ h hh
    refine ⟨h, ⟨KF (Gal_sup_le_left hY), hY⟩, Subtype.ext ?_⟩
    show chi p h ^ m = a
    rw [chi_eq' hz, hg]; exact hu
  have cA := card_powerSubgroupUnitsZMod hm hc
  have pre : Pre (kp K) (K ⊔ X) (kp K) N N (fun g => Th p m g) :=
    ⟨tr_of fN fun s hs => (mN s).2 ⟨hu.conj_mem hs, Th_conj hm oc hs⟩,
      ⟨FN, fun g hg h hh => (mN _).2 ⟨mul_mem (mul_mem hg ((mN h).1 hh).1) (inv_mem hg), by
        have e := ((mN h).1 hh).2
        rw [map_mul, map_mul, e, mul_one, map_inv, mul_inv_cancel]⟩⟩,
      le_rfl, FN, le_rfl, FN, hom, ker, sur,
      OddAbelianExtensionTower.tow _ (PowerSubgroupUnitsZMod p m) _ _ _ rfl (cA ▸ oc) fF fN FN hom ker sur,
      (inf_eq_left.2 (Gal_anti FN)).symm, .inl ⟨rfl, rfl⟩⟩
  have out : ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∉ P → Ine P ⊓ Gal K ≤ Gal (N ⊔ K) := fun P hP pP g hg =>
    inN g hg.2 (by rw [chi_one_iff.2 (ha.x_cyc hP pP hg.1), one_pow])
  have C : Cx K K (kp K) (K ⊔ X) (kp K) N N (fun g => Th p m g) :=
    ⟨hK, inf_le_left, pre, le_sup_left, le_rfl, hK, fun g hg => ⟨g, hg, by simp [one_mem]⟩, fun P hP => by
      by_cases pP : (p : Zb) ∈ P
      · exact .inl fun g hg => Gal_sup_le_left (dec P hP pP hg.1)
      · exact .inr fun g hg => Gal_sup_le_left (out P hP pP hg)⟩
  obtain ⟨σ, har, hσ⟩ := C.har oc (Finite.equivFinOfCardEq cA).symm
  have E : kp K ⊔ K = K := sup_eq_right.2 inf_le_left
  rw [E] at har
  have lP : ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → (l : Zb) ∉ P := fun P hP pP z =>
    pl ((Nat.prime_dvd_prime_iff_eq hp lp).1 (nat_mem hP hp pP z))
  refine ⟨{P | P.IsMaximal ∧ (p : Zb) ∈ P}, N ⊔ K, σ, ⟨fun P h => h.1,
    fun P h g hg => Gal_sup_le_left (dec P h.1 h.2 hg.1), fun P h => lP P h.1 h.2,
    ⟨{p}, fun P h o => o p (by simp) hp h.2⟩,
    fun P h g hg => ⟨WeilDeligneTheory.A.max_smul h.1 g, Same.nat ⟨g, hg, rfl⟩ h.2⟩⟩, ⟨Q₀, hQ₀, pQ₀⟩,
    fun P h => ⟨fun z => pc (nat_mem h.1 hp h.2 z), dec P h.1 h.2, fun j => ?_⟩, fun g hg => ?_, har,
    fun P hP lQ g hg => ?_, fun P hP nD => out P hP fun z => nD ⟨hP, z⟩⟩
  · obtain ⟨i, hi, hz⟩ := ha.cycTot p hp P h.1 h.2 (σ j)
    have iK := Gal_sup_le_left (ineY P h.1 h.2 i hi)
    refine ⟨i, hi, inN _ (mul_mem (inv_mem (hσ j).2.1) iK) ?_⟩
    rw [map_mul, map_inv, chi_eq' hz, inv_mul_cancel, one_pow]
  · obtain ⟨g', hg', e⟩ := sur (Th p m g)
    have gK : g' ∈ Gal K := Gal_sup_le_left hg'.2
    refine ⟨g * g'⁻¹, mem_Gal_sup.2 ⟨(ker _ (KF (mul_mem hg (inv_mem gK)))).1 ?_, mul_mem hg (inv_mem gK)⟩, ?_⟩
    · rw [map_mul, map_inv, e, mul_inv_cancel]
    · simpa using Gal_sup_le_right hg'.2
  · have := Fact.mk lp
    obtain ⟨i, hi⟩ := chi_dec pl hP lQ hg.1
    refine inN g hg.2 (Units.ext ?_)
    rw [Units.val_pow_eq_pow_val, hi, ← pow_mul, mul_comm, pow_mul, lm, one_pow, Units.val_one]
end AutomorphyLifting
end
end
section

open scoped NumberField Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement

noncomputable section
namespace AutomorphyLifting.E.HarrisFieldConjugatePlaces
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HarrisFields Fil
open PolarisedDeformation.mh1 PolarisedDeformation.hf PolarisedDeformation.hg AutomorphyLifting.OddAbelianExtensionTower

def IsPrimeCyclicStepWithGenerator (Y a b : Fld) : Prop := ∃ d : ℕ, d.Prime ∧ a ≤ b ∧ ∃ ξ : G → Multiplicative (ZMod d),
  IsHom (Gal a) ξ ∧ (∀ g ∈ Gal a, ξ g = 1 ↔ g ∈ Gal b) ∧ ∃ s ∈ Gal a ⊓ Gal Y, ξ s = Multiplicative.ofAdd 1

lemma cs2_le {Y a b : Fld} (h : Relation.ReflTransGen (IsPrimeCyclicStepWithGenerator Y) a b) : a ≤ b := by
  induction h with
  | refl => exact le_rfl
  | tail _ s ih => obtain ⟨d, -, l, -⟩ := s; exact ih.trans l

theorem tow {Y : Fld} : ∀ (n : ℕ) (A : Type) [CommGroup A] [Finite A] (F N : Fld) (Θ : G → A),
    Nat.card A = n → FiniteDimensional ℚ F → FiniteDimensional ℚ N → F ≤ N → IsHom (Gal F) Θ →
    (∀ g ∈ Gal F, Θ g = 1 ↔ g ∈ Gal N) → (∀ a, ∃ g ∈ Gal F ⊓ Gal Y, Θ g = a) →
    Relation.ReflTransGen (IsPrimeCyclicStepWithGenerator Y) F N := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro A _ _ F N Θ cA fF fN FN hom ker sur
  by_cases n1 : n = 1
  · have : Subsingleton A := (Nat.card_eq_one_iff_unique.1 (cA.trans n1)).1
    have e : N = F := le_antisymm (le_of_gal_le_gal fun g hg => (ker g hg).1 (Subsingleton.elim _ _)) FN
    rw [e]
  obtain ⟨d, dp, dn⟩ := Nat.exists_prime_and_dvd n1
  have := Fact.mk dp
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := A) d (cA ▸ dn)
  let S : Subgroup A := Subgroup.zpowers x
  have cS : Nat.card S = d := by rw [Nat.card_zpowers, hx]
  let Θ' : G → A ⧸ S := fun g => ((Θ g : A) : A ⧸ S)
  have hom' : IsHom (Gal F) Θ' := fun a ha b hb => by
    simp only [Θ', hom a ha b hb, QuotientGroup.mk_mul]
  obtain ⟨N', fN', FN', mN'⟩ := exists_field_cut_out_by_character fF fN hom' (fun g hg m => by
    show ((Θ g : A) : A ⧸ S) = 1
    rw [(ker g hg).2 m]; rfl)
  have cq : Nat.card (A ⧸ S) * d = n := by
    rw [← cS, ← Subgroup.card_eq_card_quotient_mul_card_subgroup, cA]
  have N'N : N' ≤ N := le_of_gal_le_gal fun g hg => (mN' g).2 ⟨Gal_anti FN hg, by
    show ((Θ g : A) : A ⧸ S) = 1
    rw [(ker g (Gal_anti FN hg)).2 hg]; rfl⟩
  have up : Relation.ReflTransGen (IsPrimeCyclicStepWithGenerator Y) F N' := ih (Nat.card (A ⧸ S))
    (by have := dp.two_le; have : 0 < n := cA ▸ Nat.card_pos; nlinarith [Nat.card_pos (α := A ⧸ S)]) (A ⧸ S) F N' Θ' rfl fF fN' FN' hom' (fun g hg => by
      rw [mN' g]; exact ⟨fun z => ⟨hg, z⟩, fun z => z.2⟩)
    (fun a => by
      obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective a
      obtain ⟨g, hg, e⟩ := sur b
      exact ⟨g, hg, by simp only [Θ', e]⟩)
  refine up.tail ?_
  let φ : S ≃* Multiplicative (ZMod d) := mulEquivOfPrimeCardEq cS (by simp)
  have inS : ∀ g ∈ Gal N', Θ g ∈ S := fun g hg =>
    (QuotientGroup.eq_one_iff _).1 ((mN' g).1 hg).2
  let ξ : G → Multiplicative (ZMod d) := fun g => if z : Θ g ∈ S then φ ⟨Θ g, z⟩ else 1
  have gF : Gal N' ≤ Gal F := Gal_anti FN'
  refine ⟨d, dp, N'N, ξ, fun a ha b hb => ?_, fun g hg => ?_, ?_⟩
  · simp only [ξ, dif_pos (inS a ha), dif_pos (inS b hb), dif_pos (inS _ (mul_mem ha hb))]
    rw [← map_mul]
    congr 1
    exact Subtype.ext (hom a (gF ha) b (gF hb))
  · simp only [ξ, dif_pos (inS g hg)]
    rw [map_eq_one_iff _ φ.injective, ← ker g (gF hg)]
    exact ⟨fun z => congrArg Subtype.val z, fun z => Subtype.ext z⟩
  · obtain ⟨g, hg, e⟩ := sur (φ.symm (Multiplicative.ofAdd 1) : S)
    have mS : Θ g ∈ S := e ▸ (φ.symm (Multiplicative.ofAdd 1)).2
    have gN : g ∈ Gal N' := (mN' g).2 ⟨hg.1, (QuotientGroup.eq_one_iff _).2 mS⟩
    refine ⟨g, ⟨gN, hg.2⟩, ?_⟩
    simp only [ξ, dif_pos mS]
    rw [show (⟨Θ g, mS⟩ : S) = φ.symm (Multiplicative.ofAdd 1) from Subtype.ext e]
    exact φ.apply_symm_apply _


structure TotallyRealAbelianGaloisData (F Y E N M₀ : Fld) {A : Type} [CommGroup A] (Θ : G → A) : Prop where
  trN : TR N
  gal : GalOver F N
  FE : F ≤ E
  EN : E ≤ N
  MN : M₀ ≤ N
  FM : F ≤ M₀
  hom : IsHom (Gal E) Θ
  ker : ∀ g ∈ Gal E, Θ g = 1 ↔ g ∈ Gal N
  sur : ∀ a, ∃ g ∈ Gal E ⊓ Gal Y, Θ g = a
  tow : Relation.ReflTransGen (IsPrimeCyclicStepWithGenerator Y) E N
  cap : Gal N = Gal M₀ ⊓ Gal E
  two : (E = F ∧ M₀ = N) ∨ ∃ r ∈ Gal M₀ ⊓ Gal Y, r ∉ Gal E ∧
    ∀ g ∈ Gal F, ∀ h ∈ Gal F, g ∉ Gal E → h ∉ Gal E → g * h ∈ Gal E

structure HarrisFieldSetting (K L F Y E N M₀ : Fld) {A : Type} [CommGroup A] (Θ : G → A) : Prop where
  hL : Fd L
  FLeL : F ≤ L
  pre : TotallyRealAbelianGaloisData F Y E N M₀ Θ
  KLeY : K ≤ Y
  KL : K ≤ L
  hK : Fd K
  d : LinearlyDisjointFromGalois K L (Y ⊔ N)
  ram : ∀ P : Ideal Zb, P.IsMaximal → Spl K P ∨ Ine P ⊓ Gal L ≤ Gal N

namespace HarrisFieldSetting
variable {K L F Y E N M₀ : Fld} {A : Type} [CommGroup A] {Θ : G → A} (C : HarrisFieldSetting K L F Y E N M₀ Θ)
include C
lemma lift {g : G} (hg : g ∈ Gal Y) : ∃ h ∈ Gal L, h ∈ Gal Y ∧ h⁻¹ * g ∈ Gal N := by
  obtain ⟨h, hh, e⟩ := C.d g (Gal_anti C.KLeY hg)
  rw [Gal_sup] at e
  exact ⟨h, hh, by simpa using mul_mem hg (inv_mem e.1), e.2⟩

theorem step {a b : Fld} (hs : IsPrimeCyclicStepWithGenerator Y a b) (hb : b ≤ N) : ∃ e, Step e (a ⊔ L) (b ⊔ L) := by
  obtain ⟨d', dp, ab, ξ, hξ, hk, s, hs', hs1⟩ := hs
  have fa := fd_tr C.hL (tr_le (ab.trans hb) C.pre.trN)
  have fb := fd_tr C.hL (tr_le hb C.pre.trN)
  have ga : Gal (a ⊔ L) ≤ Gal a := Gal_anti le_sup_left
  have gl : Gal (a ⊔ L) ≤ Gal L := Gal_anti le_sup_right
  have gb : Gal N ≤ Gal a := Gal_anti (ab.trans hb)
  refine ⟨d', fa, fb, dp, sup_le_sup_right ab _, ⟨ξ, fun x hx y hy => hξ x (ga hx) y (ga hy),
    fun g hg => ?_, ?_⟩, fun P hP => ?_⟩
  · rw [hk g (ga hg), Gal_sup]
    exact ⟨fun z => ⟨z, gl hg⟩, fun z => z.1⟩
  · obtain ⟨h, hL', hY, hN⟩ := C.lift hs'.2
    have s1 : s ∈ Gal a := hs'.1
    have ha : h ∈ Gal a := by simpa using mul_mem s1 (inv_mem (gb hN))
    refine ⟨h, by rw [Gal_sup]; exact ⟨ha, hL'⟩, ?_⟩
    have e := hξ h ha _ (gb hN)
    rw [mul_inv_cancel_left, (hk _ (gb hN)).2 (Gal_anti hb hN), mul_one] at e
    exact e.symm.trans hs1
  · rcases C.ram P hP with h | h
    · exact .inl (hu.spl_mono C.hK fa (C.KL.trans le_sup_right) h)
    · refine .inr fun g hg => ?_
      rw [Gal_sup]
      exact ⟨Gal_anti hb (h ⟨hg.1, gl hg.2⟩), gl hg.2⟩

theorem twr : FieldTower₃ (E ⊔ L) (N ⊔ L) := by
  have aux : ∀ a, Relation.ReflTransGen (IsPrimeCyclicStepWithGenerator Y) a N → FieldTower₃ (a ⊔ L) (N ⊔ L) := fun a t => by
    induction t using Relation.ReflTransGen.head_induction_on with
    | refl => exact Relation.ReflTransGen.refl
    | @head a b s rest ih =>
      obtain ⟨e, st⟩ := C.step s (cs2_le rest)
      exact Relation.ReflTransGen.head ⟨e, st⟩ ih
  exact aux E C.pre.tow

lemma ex_sig (a : A) : ∃ h ∈ Gal E ⊓ Gal L, h ∈ Gal Y ∧ Θ h = a := by
  obtain ⟨g, hg, e⟩ := C.pre.sur a
  obtain ⟨h, hL', hY, hN⟩ := C.lift hg.2
  have gE : Gal N ≤ Gal E := Gal_anti C.pre.EN
  have g1 : g ∈ Gal E := hg.1
  have hE : h ∈ Gal E := by simpa using mul_mem g1 (inv_mem (gE hN))
  refine ⟨h, ⟨hE, hL'⟩, hY, ?_⟩
  have e2 := C.pre.hom h hE _ (gE hN)
  rw [mul_inv_cancel_left, (C.pre.ker _ (gE hN)).2 hN, mul_one] at e2
  exact e2.symm.trans e

lemma dec {g : G} (hg : g ∈ Gal L) : ∃ h ∈ Gal E ⊓ Gal L, h⁻¹ * g ∈ Gal M₀ ⊓ Gal L := by
  have gF : Gal L ≤ Gal F := Gal_anti C.FLeL
  rcases C.pre.two with ⟨e, -⟩ | ⟨r, hr, rn, two⟩
  · exact ⟨g, ⟨e ▸ gF hg, hg⟩, by simp [one_mem]⟩
  by_cases m : g ∈ Gal E
  · exact ⟨g, ⟨m, hg⟩, by simp [one_mem]⟩
  obtain ⟨h, hL', hY, hN⟩ := C.lift hr.2
  have r1 : r ∈ Gal M₀ := hr.1
  have gM : Gal N ≤ Gal M₀ := Gal_anti C.pre.MN
  have gE : Gal N ≤ Gal E := Gal_anti C.pre.EN
  have hM : h ∈ Gal M₀ := by simpa using mul_mem r1 (inv_mem (gM hN))
  have hn : h ∉ Gal E := fun z => rn (by simpa using mul_mem z (gE hN))
  have hi : h⁻¹ ∉ Gal E := fun z => hn (by simpa using inv_mem z)
  have := two g (gF hg) h⁻¹ (gF (inv_mem hL')) m hi
  have m2 : g * h⁻¹ ∈ Gal L := mul_mem hg (inv_mem hL')
  exact ⟨g * h⁻¹, ⟨this, m2⟩, by simpa using (⟨hM, hL'⟩ : h ∈ Gal M₀ ⊓ Gal L)⟩

theorem har {c : ℕ} (hc : 0 < c) (ε : Fin c ≃ A) : ∃ σ : Fin c → G,
    HarrisFieldsEveryRank c L (M₀ ⊔ L) (N ⊔ L) (E ⊔ L) σ ∧ ∀ j, σ j ∈ Gal E ∧ σ j ∈ Gal L ∧ σ j ∈ Gal Y ∧ Θ (σ j) = ε j := by
  choose σ h1 h2 h3 using fun j => C.ex_sig (ε j)
  have hL := C.hL
  have trN := C.pre.trN
  have gF : Gal L ≤ Gal F := Gal_anti C.FLeL
  have gEF : Gal E ≤ Gal F := Gal_anti C.pre.FE
  have trF : TR F := tr_le (C.pre.FE.trans C.pre.EN) trN
  have kF : F ≤ kp L := totallyReal_le_maximalRealSubfield trF C.FLeL
  have fM := fd_tr hL (tr_le C.pre.MN trN)
  have fN := fd_tr hL trN
  have fE := fd_tr hL (tr_le C.pre.EN trN)
  have s1 : ∀ j, σ j ∈ Gal E := fun j => (h1 j).1
  have s2 : ∀ j, σ j ∈ Gal L := fun j => (h1 j).2
  have cap : Gal (N ⊔ L) = Gal (M₀ ⊔ L) ⊓ Gal (E ⊔ L) := by
    rw [Gal_sup, Gal_sup, Gal_sup, C.pre.cap]
    exact inf_inf_distrib_right _ _ _
  refine ⟨σ, ⟨hc, hL, fM, le_sup_right, ?_, C.twr, cap, fun j => ?_, fun j c' hc' => ?_, fun g hg => ?_,
    fun g hg h hh => ?_, fun a ha b hb => ?_⟩, fun j => ⟨s1 j, s2 j, h2 j, h3 j⟩⟩
  · rcases C.pre.two with ⟨e, e'⟩ | ⟨r, hr, rn, two⟩
    · exact .inl ⟨by rw [e]; exact sup_eq_right.2 C.FLeL, by rw [e']⟩
    obtain ⟨h, hL', hY, hN⟩ := C.lift hr.2
    have r1 : r ∈ Gal M₀ := hr.1
    have gM : Gal N ≤ Gal M₀ := Gal_anti C.pre.MN
    have gE : Gal N ≤ Gal E := Gal_anti C.pre.EN
    have hM : h ∈ Gal M₀ := by simpa using mul_mem r1 (inv_mem (gM hN))
    have hn : h ∉ Gal E := fun z => rn (by simpa using mul_mem z (gE hN))
    have gl : Gal (M₀ ⊔ L) ≤ Gal L := Gal_anti le_sup_right
    refine .inr ⟨st2 hL fE le_sup_right C.pre.FE gF two (fun g hg => ?_) hL' hn fun P hP => ?_,
      st2 fM fN (sup_le_sup_right C.pre.MN _) C.pre.FE (gl.trans gF) two (fun g hg => ?_)
        (by rw [Gal_sup]; exact ⟨hM, hL'⟩) hn fun P hP => ?_⟩
    · rw [Gal_sup]; exact ⟨fun z => ⟨z, hg⟩, fun z => z.1⟩
    · rcases C.ram P hP with q | q
      · exact .inl (hu.spl_mono C.hK hL C.KL q)
      · refine .inr fun g hg => ?_
        rw [Gal_sup]
        exact ⟨gE (q hg), hg.2⟩
    · rw [cap]
      have a := hg
      exact ⟨fun z => ⟨a, by rw [Gal_sup]; exact ⟨z, gl a⟩⟩, fun z => (by
        have := z.2; rw [Gal_sup] at this; exact this.1)⟩
    · rcases C.ram P hP with q | q
      · exact .inl (hu.spl_mono C.hK fM (C.KL.trans le_sup_right) q)
      · refine .inr fun g hg => ?_
        rw [Gal_sup]
        exact ⟨q ⟨hg.1, gl hg.2⟩, gl hg.2⟩
  · have m : σ j ∈ Gal (E ⊔ L) := by rw [Gal_sup]; exact h1 j
    exact ⟨m, Gal_anti inf_le_left m⟩
  · have cN : c' ∈ Gal N := tr_conj trN hc'
    have cK : c' ∈ Gal (kp L) := hu.conj_mem hc'
    have kl : Gal L ≤ Gal (kp L) := Gal_anti inf_le_left
    have sk := kl (s2 j)
    rw [Gal_sup]
    refine ⟨mul_mem ?_ cN, hL.1.two _ (mul_mem (mul_mem (inv_mem sk) cK) sk) _ cK (fun z => hL.1.cx c' hc' ?_)
      (hL.1.cx c' hc')⟩
    · simpa using C.pre.gal.2 _ (inv_mem (gEF (s1 j))) c' cN
    · simpa [mul_assoc] using mul_mem (mul_mem (s2 j) z) (inv_mem (s2 j))
  · obtain ⟨h, hh, hm⟩ := C.dec hg
    have gM : Gal N ≤ Gal M₀ := Gal_anti C.pre.MN
    have inM : ∀ x, x ∈ Gal M₀ ⊓ Gal L → x ∈ Gal (M₀ ⊔ L) := fun x hx => by rw [Gal_sup]; exact hx
    have key : ∀ j, Θ (σ j) = Θ h → (σ j)⁻¹ * g ∈ Gal (M₀ ⊔ L) := fun j e => by
      have a1 : (σ j)⁻¹ * h ∈ Gal N := (C.pre.ker _ (mul_mem (inv_mem (s1 j)) hh.1)).1 (by
        rw [th_div C.pre.hom (s1 j) hh.1, e, inv_mul_cancel])
      have h2' : h ∈ Gal L := hh.2
      have a2 : (σ j)⁻¹ * h ∈ Gal M₀ ⊓ Gal L := Subgroup.mem_inf.2 ⟨gM a1, mul_mem (inv_mem (s2 j)) h2'⟩
      have := inM _ (mul_mem a2 hm)
      simpa [mul_assoc] using this
    refine ⟨ε.symm (Θ h), key _ (by rw [h3, ε.apply_symm_apply]), fun i hi => ε.injective ?_⟩
    have hj := key (ε.symm (Θ h)) (by rw [h3, ε.apply_symm_apply])
    have a1 : (σ i)⁻¹ * σ (ε.symm (Θ h)) ∈ Gal (M₀ ⊔ L) := by
      simpa [mul_assoc] using mul_mem hi (inv_mem hj)
    have a2 : (σ i)⁻¹ * σ (ε.symm (Θ h)) ∈ Gal (E ⊔ L) := by
      rw [Gal_sup]
      exact Subgroup.mem_inf.2 ⟨mul_mem (inv_mem (s1 i)) (s1 _), mul_mem (inv_mem (s2 i)) (s2 _)⟩
    have a3 : (σ i)⁻¹ * σ (ε.symm (Θ h)) ∈ Gal (N ⊔ L) := cap ▸ ⟨a1, a2⟩
    rw [Gal_sup] at a3
    have a4 := (C.pre.ker _ (mul_mem (inv_mem (s1 i)) (s1 _))).2 a3.1
    rw [th_div C.pre.hom (s1 i) (s1 _), inv_mul_eq_one] at a4
    rw [← h3, ← h3, a4]
  · rw [Gal_sup] at hh ⊢
    exact ⟨C.pre.gal.2 g (Gal_anti kF hg) h hh.1, conj_mem_gal_of_cm_kp hL.1 hg hh.2⟩
  · rw [Gal_sup] at ha hb ⊢
    have a1 : a ∈ Gal E := ha.1
    have b1 : b ∈ Gal E := hb.1
    have a2 : a ∈ Gal L := ha.2
    have b2 : b ∈ Gal L := hb.2
    refine Subgroup.mem_inf.2 ⟨(C.pre.ker _ (mul_mem (mul_mem (mul_mem a1 b1) (inv_mem a1)) (inv_mem b1))).1 ?_,
      mul_mem (mul_mem (mul_mem a2 b2) (inv_mem a2)) (inv_mem b2)⟩
    have hom := C.pre.hom
    rw [hom _ (mul_mem (mul_mem a1 b1) (inv_mem a1)) _ (inv_mem b1), hom _ (mul_mem a1 b1) _ (inv_mem a1),
      hom _ a1 _ b1, th_inv hom a1, th_inv hom b1]
    simp
end HarrisFieldSetting
end AutomorphyLifting.E.HarrisFieldConjugatePlaces
end
end
section

open scoped NumberField Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement

noncomputable section
namespace AutomorphyLifting.E
namespace HarrisFieldConjugatePlaces
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HarrisFields Fil
open PolarisedDeformation.mh1 PolarisedDeformation.hf PolarisedDeformation.hg AutomorphyLifting.OddAbelianExtensionTower

theorem place2 (l c : ℕ) [Fact l.Prime] (K X : Fld) (hc : 0 < c) [FiniteDimensional ℚ K]
    [FiniteDimensional ℚ X] : ∃ p m : ℕ, p.Prime ∧ p ≠ l ∧ ¬ p ∣ c ∧ p - 1 = c * m ∧ Even m ∧
      (l : ZMod p) ^ m = 1 ∧ ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → Dec P ≤ Gal (K ⊔ X) := by
  obtain ⟨p, m, hp, pl, pc, hm, lm, dec⟩ := place_ex l (2 * c) K X (by omega)
  refine ⟨p, 2 * m, hp, pl, fun d => pc (d.mul_left 2), by rw [hm]; ring, even_two_mul m, ?_, dec⟩
  rw [mul_comm, pow_mul, lm, one_pow]

lemma cyclotomic_even_pow_complexConj_eq_one {p m : ℕ} [Fact p.Prime] (em : Even m) {s : G} (h : GreenbergWilesCohomology.Conj s) : Th p m s = 1 := by
  obtain ⟨k, rfl⟩ := em
  rw [Th_one, pow_add, ← mul_pow, ← map_mul, AutomorphyLifting.OddAbelianExtensionTower.conj_sq h, map_one, one_pow]

end HarrisFieldConjugatePlaces
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HarrisFields Fil
open PolarisedDeformation.mh1 PolarisedDeformation.hf PolarisedDeformation.hg AutomorphyLifting.OddAbelianExtensionTower HarrisFieldConjugatePlaces

theorem T.abelianExtensionOfDegreeExists_holds : AutomorphyLifting.E.T.AbelianExtensionOfDegreeExists := by
  intro l c _ K X hc hK fX gX
  have fK := hK.1.fd
  have lp : l.Prime := Fact.out
  obtain ⟨p, m, hp, pl, pc, hm, em, lm, dec⟩ := place2 l c K X hc
  have := Fact.mk hp
  have fF : FiniteDimensional ℚ (kp K) := fd_le inf_le_left
  have fcp := fd_cyc (n := p) hp.pos
  have KF : Gal K ≤ Gal (kp K) := Gal_anti inf_le_left
  have hom : IsHom (Gal (kp K)) (fun g => Th p m g) := fun a _ b _ => map_mul _ a b
  obtain ⟨N, fN, FN, mN⟩ := exists_field_cut_out_by_character fF fcp hom (fun g _ hg => by
    rw [Th_one, chi_one_iff.2 hg, one_pow])
  have ker : ∀ g ∈ Gal (kp K), Th p m g = 1 ↔ g ∈ Gal N := fun g hg => by
    rw [mN g]; exact ⟨fun z => ⟨hg, z⟩, fun z => z.2⟩
  have inN : ∀ g ∈ Gal K, chi p g ^ m = 1 → g ∈ Gal (N ⊔ K) := fun g hg e =>
    mem_Gal_sup.2 ⟨(ker g (KF hg)).1 (Th_one.2 e), hg⟩
  have ineY : ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → ∀ h ∈ Ine P, h ∈ Gal (K ⊔ X) := fun P hP pP h hh =>
    dec P hP pP (Ine_le_Dec P hh)
  have chi_eq' : ∀ {h g : G}, h⁻¹ * g ∈ Gal (cyc p) → chi p h = chi p g := fun {h g} z => by
    have := chi_one_iff.2 z
    rwa [map_mul, map_inv, inv_mul_eq_one] at this
  obtain ⟨Q₀, hQ₀, pQ₀⟩ := exists_over hp
  have sur : ∀ a : PowerSubgroupUnitsZMod p m, ∃ g ∈ Gal (kp K) ⊓ Gal (K ⊔ X), Th p m g = a := fun a => by
    obtain ⟨u, hu⟩ := a.2
    obtain ⟨g, hg⟩ := chi_surj u
    obtain ⟨h, hh, hz⟩ := ha.cycTot p hp Q₀ hQ₀ pQ₀ g
    have hY := ineY Q₀ hQ₀ pQ₀ h hh
    refine ⟨h, ⟨KF (Gal_sup_le_left hY), hY⟩, Subtype.ext ?_⟩
    show chi p h ^ m = a
    rw [chi_eq' hz, hg]; exact hu
  have cA := card_powerSubgroupUnitsZMod hm hc
  have pre : TotallyRealAbelianGaloisData (kp K) (K ⊔ X) (kp K) N N (fun g => Th p m g) :=
    ⟨tr_of fN fun s hs => (mN s).2 ⟨hu.conj_mem hs, cyclotomic_even_pow_complexConj_eq_one em hs⟩,
      ⟨FN, fun g hg h hh => (mN _).2 ⟨mul_mem (mul_mem hg ((mN h).1 hh).1) (inv_mem hg), by
        have e := ((mN h).1 hh).2
        rw [map_mul, map_mul, e, mul_one, map_inv, mul_inv_cancel]⟩⟩,
      le_rfl, FN, le_rfl, FN, hom, ker, sur,
      tow _ (PowerSubgroupUnitsZMod p m) _ _ _ rfl fF fN FN hom ker sur,
      (inf_eq_left.2 (Gal_anti FN)).symm, .inl ⟨rfl, rfl⟩⟩
  have out : ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∉ P → Ine P ⊓ Gal K ≤ Gal (N ⊔ K) := fun P hP pP g hg =>
    inN g hg.2 (by rw [chi_one_iff.2 (ha.x_cyc hP pP hg.1), one_pow])
  have C : HarrisFieldSetting K K (kp K) (K ⊔ X) (kp K) N N (fun g => Th p m g) :=
    ⟨hK, inf_le_left, pre, le_sup_left, le_rfl, hK, fun g hg => ⟨g, hg, by simp [one_mem]⟩, fun P hP => by
      by_cases pP : (p : Zb) ∈ P
      · exact .inl fun g hg => Gal_sup_le_left (dec P hP pP hg.1)
      · exact .inr fun g hg => Gal_sup_le_left (out P hP pP hg)⟩
  obtain ⟨σ, har, hσ⟩ := C.har hc (Finite.equivFinOfCardEq cA).symm
  have E : kp K ⊔ K = K := sup_eq_right.2 inf_le_left
  rw [E] at har
  have lP : ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → (l : Zb) ∉ P := fun P hP pP z =>
    pl ((Nat.prime_dvd_prime_iff_eq hp lp).1 (nat_mem hP hp pP z))
  refine ⟨{P | P.IsMaximal ∧ (p : Zb) ∈ P}, N ⊔ K, σ, ⟨fun P h => h.1,
    fun P h g hg => Gal_sup_le_left (dec P h.1 h.2 hg.1), fun P h => lP P h.1 h.2,
    ⟨{p}, fun P h o => o p (by simp) hp h.2⟩,
    fun P h g hg => ⟨WeilDeligneTheory.A.max_smul h.1 g, Same.nat ⟨g, hg, rfl⟩ h.2⟩⟩, ⟨Q₀, hQ₀, pQ₀⟩,
    fun P h => ⟨fun z => pc (nat_mem h.1 hp h.2 z), dec P h.1 h.2, fun j => ?_⟩, fun g hg => ?_, har,
    fun P hP lQ g hg => ?_, fun P hP nD => out P hP fun z => nD ⟨hP, z⟩⟩
  · obtain ⟨i, hi, hz⟩ := ha.cycTot p hp P h.1 h.2 (σ j)
    have iK := Gal_sup_le_left (ineY P h.1 h.2 i hi)
    refine ⟨i, hi, inN _ (mul_mem (inv_mem (hσ j).2.1) iK) ?_⟩
    rw [map_mul, map_inv, chi_eq' hz, inv_mul_cancel, one_pow]
  · obtain ⟨g', hg', e⟩ := sur (Th p m g)
    have gK : g' ∈ Gal K := Gal_sup_le_left hg'.2
    refine ⟨g * g'⁻¹, mem_Gal_sup.2 ⟨(ker _ (KF (mul_mem hg (inv_mem gK)))).1 ?_, mul_mem hg (inv_mem gK)⟩, ?_⟩
    · rw [map_mul, map_inv, e, mul_inv_cancel]
    · simpa using Gal_sup_le_right hg'.2
  · have := Fact.mk lp
    obtain ⟨i, hi⟩ := chi_dec pl hP lQ hg.1
    refine inN g hg.2 (Units.ext ?_)
    rw [Units.val_pow_eq_pow_val, hi, ← pow_mul, mul_comm, pow_mul, lm, one_pow, Units.val_one]
end AutomorphyLifting.E
end
end
