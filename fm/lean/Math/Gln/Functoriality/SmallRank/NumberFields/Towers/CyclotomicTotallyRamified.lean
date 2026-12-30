import Gln.Functoriality.SmallRank.GaloisRepresentations.HarrisTrick.Statement
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.AbstractDatum

open scoped NumberField Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IntermediateField

noncomputable section
namespace PolarisedDeformation
namespace hp
lemma root_one {l : ℕ} (hl : l.Prime) {Q : Ideal Zb} (hQ : Q.IsMaximal) (lQ : (l : Zb) ∈ Q) {y : Zb}
    (hy : y ^ l = 1) : y - 1 ∈ Q := by
  haveI := hQ
  letI : Field (Zb ⧸ Q) := Ideal.Quotient.field Q
  haveI : Fact l.Prime := ⟨hl⟩
  have h0 : ((l : ℕ) : Zb ⧸ Q) = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk Q), Ideal.Quotient.eq_zero_iff_mem]; exact lQ
  haveI : CharP (Zb ⧸ Q) l := (CharP.charP_iff_prime_eq_zero hl).2 h0
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_one]
  have : (Ideal.Quotient.mk Q y - 1) ^ l = 0 := by
    rw [sub_pow_char, one_pow, ← map_pow, hy, map_one, sub_self]
  exact pow_eq_zero_iff hl.ne_zero |>.1 this
end hp

theorem ha.cycTot : ha.CycTot := by
  intro l hl Q hQ lQ g
  haveI : Fact l.Prime := ⟨hl⟩
  haveI := hQ
  haveI : NeZero l := ⟨hl.ne_zero⟩
  haveI : NeZero (l : Qb) := ⟨by exact_mod_cast hl.ne_zero⟩
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root (Polynomial.cyclotomic l Qb)
    (Polynomial.degree_cyclotomic_pos l Qb hl.pos).ne.symm
  have hz' : IsPrimitiveRoot z l := (Polynomial.isRoot_cyclotomic_iff).1 hz
  let k : Fld := ℚ⟮z⟯
  haveI : IsCyclotomicExtension {l} ℚ k := hz'.intermediateField_adjoin_isCyclotomicExtension ℚ
  haveI : NumberField k := IsCyclotomicExtension.numberField {l} ℚ k
  let zk : k := ⟨z, mem_adjoin_simple_self ℚ z⟩
  have hzk : IsPrimitiveRoot zk l := IsPrimitiveRoot.of_map_of_injective (f := k.val) (by
    simpa [zk] using hz') (k.val.toRingHom.injective)
  have top := IsCyclotomicExtension.Rat.adjoin_singleton_eq_top hzk
  obtain ⟨h, hh, hi⟩ := exists_mul_mem_inertia₄ k Q g (fun a => by
    have ha : a ∈ Algebra.adjoin ℤ {hzk.toInteger} := by rw [top]; trivial
    induction ha using Algebra.adjoin_induction with
    | mem x hx =>
      obtain rfl := Set.mem_singleton_iff.1 hx
      set y : Zb := algebraMap (𝓞 k) Zb hzk.toInteger
      have y1 : y ^ l = 1 := by
        rw [← map_pow, hzk.toInteger_isPrimitiveRoot.pow_eq_one, map_one]
      have e := sub_mem (hp.root_one hl hQ lQ (y := g • y) (by rw [← smul_pow', y1, smul_one]))
        (hp.root_one hl hQ lQ y1)
      simpa using e
    | algebraMap r =>
      have : algebraMap (𝓞 k) Zb (algebraMap ℤ (𝓞 k) r) = (r : Zb) := by simp
      rw [this]
      show (MulSemiringAction.toRingHom G Zb g) (r : Zb) - r ∈ Q
      rw [map_intCast, sub_self]
      exact zero_mem _
    | add x y _ _ hx hy =>
      have := add_mem hx hy
      rw [map_add, smul_add]
      convert this using 1
      ring
    | mul x y _ _ hx hy =>
      have := add_mem (Q.mul_mem_left (g • algebraMap (𝓞 k) Zb x) hy) (Q.mul_mem_right (algebraMap (𝓞 k) Zb y) hx)
      rw [map_mul, smul_mul']
      convert this using 1
      ring)
  refine ⟨g * h, hi, ?_⟩
  have hh' : h ∈ Gal (cyc l) := mem_Gal_cyc.2 fun y hy => by
    obtain ⟨i, -, rfl⟩ := hz'.eq_pow_of_pow_eq_one hy
    rw [map_pow]
    exact congrArg (· ^ i) (mem_Gal.1 hh z (mem_adjoin_simple_self ℚ z))
  simpa using inv_mem hh'
end PolarisedDeformation
