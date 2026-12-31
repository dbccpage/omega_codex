import Gln.Functoriality.SmallRank.NumberFields.CharactersWithLocalConditions.InertiaLifting
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.FieldTheory.PrimitiveElement
import Gln.Functoriality.SmallRank.ClassFieldTheory.CyclicExtensions.GrunwaldPrimeDegree
import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.CMCompositum
import Gln.Functoriality.SmallRank.GaloisRepresentations.PotentialAutomorphy.PolarizationCharacters
import Gln.Functoriality.SmallRank.GaloisRepresentations.WeilDeligne.LocalParameters
import Gln.Functoriality.SmallRank.NumberFields.QuadraticCMExtensions.SplitAndUnramifiedPlaces
section
open scoped Classical
noncomputable section
namespace UnitarySimilitudeShimura.ImaginaryQuadraticFields₂
open CharactersWithLocalConditions

theorem conj_neg {z : ℂ} {n : ℕ} (hn : 0 < n) (h : z ^ 2 = -(n : ℂ)) : (starRingEnd ℂ) z = -z := by
  have h1 := congrArg Complex.re h
  have h2 := congrArg Complex.im h
  simp only [pow_two, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im,
    Complex.natCast_re, Complex.natCast_im, neg_zero] at h1 h2
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have : z.re = 0 := by
    rcases mul_eq_zero.1 (show z.re * z.im = 0 by linarith) with h | h
    · exact h
    · rw [h] at h1; nlinarith [sq_nonneg z.re]
  apply Complex.ext <;> simp [this]

theorem galois_apply_sqrt_neg_eq_or_eq_neg (g : G) {y : Qb} {n : ℕ} (hy : y ^ 2 = -(n : Qb)) : g y = y ∨ g y = -y := by
  apply sq_eq_sq_iff_eq_or_eq_neg.1
  rw [← map_pow, hy, map_neg, map_natCast]

theorem ne_zero_of_sq {y : Qb} {n : ℕ} (hn : n ≠ 0) (hy : y ^ 2 = -(n : Qb)) : y ≠ 0 := by
  rintro rfl
  have : ((n : ℕ) : Qb) = 0 := by simpa using hy.symm
  exact hn (by exact_mod_cast this)

theorem eq_of_neg {y : Qb} (h : y = -y) : y = 0 := by
  have : (2 : Qb) * y = 0 := by linear_combination h
  exact (mul_eq_zero.1 this).resolve_left two_ne_zero

theorem not_sq {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (r : ℚ) : r ^ 2 ≠ ((p * q : ℕ) : ℚ) := by
  intro h
  have := Fact.mk hp
  have r0 : r ≠ 0 := by
    rintro rfl
    have : ((p * q : ℕ) : ℚ) = 0 := by simpa using h.symm
    exact Nat.mul_ne_zero hp.ne_zero hq.ne_zero (by exact_mod_cast this)
  have e := congrArg (padicValRat p) h
  rw [padicValRat.pow r, padicValRat.of_nat, padicValNat.mul hp.ne_zero hq.ne_zero, padicValNat_self,
    padicValNat.eq_zero_of_not_dvd (fun c => hpq ((Nat.prime_dvd_prime_iff_eq hp hq).1 c))] at e
  omega

theorem adjoin_ne {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) {x y : Qb}
    (hx : x ^ 2 = -(p : Qb)) (hy : y ^ 2 = -(q : Qb)) :
    IntermediateField.adjoin ℚ {x} ≠ IntermediateField.adjoin ℚ {y} := by
  intro e
  have x0 := ne_zero_of_sq hp.ne_zero hx
  have y0 := ne_zero_of_sq hq.ne_zero hy
  have key : ∀ g : G, g (x * y) = x * y := by
    intro g
    have ex : g x = x ↔ g y = y := by rw [← mem_Gal_adjoin, ← mem_Gal_adjoin, e]
    rw [map_mul]
    rcases galois_apply_sqrt_neg_eq_or_eq_neg g hx with h1 | h1 <;> rcases galois_apply_sqrt_neg_eq_or_eq_neg g hy with h2 | h2
    · rw [h1, h2]
    · exact absurd (eq_of_neg ((ex.1 h1).symm.trans h2)) y0
    · exact absurd (eq_of_neg ((ex.2 h2).symm.trans h1)) x0
    · rw [h1, h2]; ring
  have hm : x * y ∈ (⊥ : Fld) := mem_of_fixed fun g _ => key g
  obtain ⟨r, hr⟩ := IntermediateField.mem_bot.1 hm
  apply not_sq hp hq hpq r
  apply (algebraMap ℚ Qb).injective
  rw [map_pow, hr, mul_pow, hx, hy, map_natCast]
  push_cast; ring

theorem finite_sub (k : Fld) [FiniteDimensional ℚ k] : {L : Fld | L ≤ k}.Finite := by
  have : Finite (IntermediateField ℚ k) :=
    Field.finite_intermediateField_of_exists_primitive_element ℚ k (Field.exists_primitive_element ℚ k)
  refine (Set.finite_range (fun E : IntermediateField ℚ k => IntermediateField.lift E)).subset ?_
  rintro L (hL : L ≤ k)
  exact ⟨IntermediateField.restrict hL, IntermediateField.lift_restrict hL⟩

theorem exists_dp (k : Fld) [FiniteDimensional ℚ k] (M : ℕ) (hM : 2 ≤ M) :
    ∃ p : ℕ, p.Prime ∧ M ∣ p + 1 ∧ ∃ y : Qb, y ^ 2 = -(p : Qb) ∧ y ∉ k := by
  let S := {p : ℕ | p.Prime ∧ M ∣ p + 1}
  have cop : Nat.Coprime (M - 1) M := by
    have : Nat.Coprime (M - 1) (M - 1 + 1) := by simp
    rwa [Nat.sub_add_cancel (by omega)] at this
  have hS : S.Infinite := by
    refine Set.infinite_of_forall_exists_gt fun n => ?_
    obtain ⟨p, hp, pp, pm⟩ := Nat.forall_exists_prime_gt_and_modEq n (q := M) (a := M - 1) (by omega) cop
    refine ⟨p, ⟨pp, Nat.dvd_of_mod_eq_zero ?_⟩, hp⟩
    unfold Nat.ModEq at pm
    rw [Nat.mod_eq_of_lt (show M - 1 < M by omega)] at pm
    rw [Nat.add_mod, pm, Nat.mod_eq_of_lt (show 1 < M by omega), Nat.sub_add_cancel (by omega), Nat.mod_self]
  by_contra hcon
  push Not at hcon
  let r : ℕ → Qb := fun p => Classical.choose (IsAlgClosed.exists_pow_nat_eq (-(p : Qb)) two_pos)
  have hr : ∀ p, r p ^ 2 = -(p : Qb) := fun p => Classical.choose_spec (IsAlgClosed.exists_pow_nat_eq (-(p : Qb)) two_pos)
  obtain ⟨p, hp, q, hq, hpq, e⟩ := hS.exists_ne_map_eq_of_mapsTo
    (f := fun p => IntermediateField.adjoin ℚ {r p}) (t := {L : Fld | L ≤ k})
    (fun p hp => IntermediateField.adjoin_simple_le_iff.2 (hcon p hp.1 hp.2 _ (hr p))) (finite_sub k)
  exact adjoin_ne hp.1 hq.1 hpq (hr p) (hr q) e

end UnitarySimilitudeShimura.ImaginaryQuadraticFields₂
end
end
section
open NumberField
open scoped Classical
noncomputable section
namespace UnitarySimilitudeShimura.ImaginaryQuadraticFields₂
open CharactersWithLocalConditions AutomorphyLiftingStatement

theorem imag {c : G} (hc : AutomorphicRepresentationsGL.IsCx c) {y : Qb} {n : ℕ} (hn : 0 < n) (hy : y ^ 2 = -(n : Qb)) : c y = -y := by
  obtain ⟨φ, hφ⟩ := hc
  apply φ.injective
  rw [hφ, map_neg, conj_neg hn (by rw [← map_pow, hy]; simp)]

theorem tr_adj {a b : Qb} {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (ha : a ^ 2 = -(m : Qb)) (hb : b ^ 2 = -(n : Qb)) :
    TR (IntermediateField.adjoin ℚ {a * b}) := by
  refine ⟨fd_adjoin _, ?_⟩
  have e : NumberField.IsTotallyReal (IntermediateField.adjoin ℚ {a * b}) ↔
      (IntermediateField.adjoin ℚ {a * b}).toSubfield ≤ NumberField.maximalRealSubfield Qb :=
    NumberField.isTotallyReal_iff_le_maximalRealSubfield (E := (IntermediateField.adjoin ℚ {a * b}).toSubfield)
  rw [e]
  let R : Fld := (NumberField.maximalRealSubfield Qb).toIntermediateField fun x φ => by simp
  have : IntermediateField.adjoin ℚ {a * b} ≤ R := IntermediateField.adjoin_simple_le_iff.2 (fun φ => by
    show star (φ (a * b)) = φ (a * b)
    rw [map_mul, Complex.star_def, map_mul, conj_neg hm (by rw [← map_pow, ha]; simp),
      conj_neg hn (by rw [← map_pow, hb]; simp)]
    ring)
  exact fun x hx => this hx

section
variable (k E₀ : Fld) [NumberField k] [IsCMField k] (δ δ' : Qb)
def RealSubfieldAdjoinProduct : Fld := AutomorphicTensorProduct.GrunwaldSplitAuxiliaryPlaces.kp k ⊔ IntermediateField.adjoin ℚ {δ * δ'}
def RealAdjoinCompositum : Fld := RealSubfieldAdjoinProduct k δ δ' ⊔ E₀
variable {k E₀ δ δ'} {d d' : ℕ} (hE : ImaginaryQuadratic E₀) (hle : E₀ ≤ k) (hδ : δ ∈ E₀) (hd : δ ^ 2 = -(d : Qb)) (d0 : 0 < d)
  (hδ' : δ' ^ 2 = -(d' : Qb)) (d0' : 0 < d')
include d0 hd d0' hδ'
omit [IsCMField k] in
theorem trF : TR (RealSubfieldAdjoinProduct k δ δ') := TR.sup ⟨inferInstance, inferInstance⟩ (tr_adj d0 d0' hd hδ')
include hE in
omit [IsCMField k] in
theorem cmK : FiniteDimensional ℚ (RealAdjoinCompositum k E₀ δ δ') ∧ IsCMField (RealAdjoinCompositum k E₀ δ δ') := AutomorphyLiftingStatement.isCMField_sup_of_totallyReal_imaginaryQuadratic (trF hd d0 hδ' d0') hE
omit d0' hδ' in
include hle hδ in
theorem le_K : k ≤ RealAdjoinCompositum k E₀ δ δ' := fun x hx => mem_of_fixed fun g hg => by
  rw [RealAdjoinCompositum, RealSubfieldAdjoinProduct, mem_Gal_sup, mem_Gal_sup] at hg
  by_cases gk : g ∈ Gal k
  · exact mem_Gal.1 gk x hx
  · exfalso
    obtain ⟨c, hc⟩ := AutomorphicRepresentationsGL.La.exists_complexConjugation₂
    have e1 := (AutomorphicTensorProduct.GrunwaldSplitAuxiliaryPlaces.conj_eq k hg.1.1 gk ⟨δ, hle hδ⟩).trans (AutomorphicRepresentationsGL.La.cc_eq hc _)
    rw [mem_Gal.1 hg.2 δ hδ] at e1
    change δ = c δ at e1
    rw [imag hc d0 hd] at e1
    exact ne_zero_of_sq d0.ne' hd (eq_of_neg e1)
omit d0' hδ' in
include hle hδ in
theorem mem_K {g : G} (hg : g ∈ Gal k) : g ∈ Gal (RealAdjoinCompositum k E₀ δ δ') ↔ g δ' = δ' := by
  rw [RealAdjoinCompositum, RealSubfieldAdjoinProduct, mem_Gal_sup, mem_Gal_sup, mem_Gal_adjoin]
  have h1 : g ∈ Gal (AutomorphicTensorProduct.GrunwaldSplitAuxiliaryPlaces.kp k) := Gal_anti (AutomorphicTensorProduct.GrunwaldSplitAuxiliaryPlaces.maximalRealSubfield_le₃ k) hg
  have h2 : g ∈ Gal E₀ := Gal_anti hle hg
  have h3 : g δ = δ := mem_Gal.1 hg δ (hle hδ)
  simp only [h1, h2, true_and, and_true, map_mul, h3]
  exact ⟨fun e => mul_left_cancel₀ (ne_zero_of_sq d0.ne' hd) e, fun e => by rw [e]⟩
include hle hδ in
theorem idx (hout : δ' ∉ k) : (Gal (RealAdjoinCompositum k E₀ δ δ')).relIndex (Gal k) = 2 := by
  obtain ⟨s, hs, hs'⟩ : ∃ s ∈ Gal k, s δ' ≠ δ' := by
    by_contra! c; exact hout (mem_of_fixed c)
  have hs2 : s δ' = -δ' := (galois_apply_sqrt_neg_eq_or_eq_neg s hδ').resolve_left hs'
  have y0 := ne_zero_of_sq d0'.ne' hδ'
  have hn : -δ' ≠ δ' := fun e => y0 (eq_of_neg e.symm)
  unfold Subgroup.relIndex
  rw [Subgroup.index_eq_two_iff]
  refine ⟨⟨s, hs⟩, fun b => ?_⟩
  rw [Subgroup.mem_subgroupOf, Subgroup.mem_subgroupOf, Subgroup.coe_mul,
    mem_K hle hδ hd d0 (mul_mem b.2 hs), mem_K hle hδ hd d0 b.2, AlgEquiv.mul_apply, hs2, map_neg]
  rcases galois_apply_sqrt_neg_eq_or_eq_neg (b : G) hδ' with h | h <;> rw [h] <;> simp [Xor, hn]
omit [NumberField k] [IsCMField k] d0' hδ' in
include hδ in
theorem le_E : IntermediateField.adjoin ℚ {δ'} ≤ RealAdjoinCompositum k E₀ δ δ' := by
  refine IntermediateField.adjoin_simple_le_iff.2 ?_
  have a : δ * δ' ∈ RealAdjoinCompositum k E₀ δ δ' :=
    (le_sup_left : RealSubfieldAdjoinProduct k δ δ' ≤ _) ((le_sup_right : _ ≤ RealSubfieldAdjoinProduct k δ δ') (IntermediateField.mem_adjoin_simple_self ℚ _))
  have b : δ ∈ RealAdjoinCompositum k E₀ δ δ' := (le_sup_right : E₀ ≤ RealAdjoinCompositum k E₀ δ δ') hδ
  have hd0' : (d : Qb) ≠ 0 := by exact_mod_cast d0.ne'
  have e : δ' = (δ * δ') * δ * (-(d : Qb))⁻¹ := by
    rw [show (δ * δ') * δ = δ ^ 2 * δ' by ring, hd]; field_simp
  have := mul_mem (mul_mem a b) (inv_mem (neg_mem (IntermediateField.natCast_mem (RealAdjoinCompositum k E₀ δ δ') d)))
  rwa [← e] at this
omit hδ in
include hle in
theorem unramifiedCM_compositum [NumberField (RealAdjoinCompositum k E₀ δ δ')] [IsCMField (RealAdjoinCompositum k E₀ δ δ')] (hu : AutomorphicTensorProduct.IsUnramifiedCMField k) :
    AutomorphicTensorProduct.IsUnramifiedCMField (RealAdjoinCompositum k E₀ δ δ') := by
  have t := trF (k := k) hd d0 hδ' d0'
  have := t.1; have := nf (RealSubfieldAdjoinProduct k δ δ'); have := t.2
  rw [AutomorphicTensorProduct.GrunwaldSplitAuxiliaryPlaces.isUnramifiedCMField_iff_inertia_le k] at hu
  rw [AutomorphicTensorProduct.GrunwaldSplitAuxiliaryPlaces.isUnramifiedCMField_iff_inertia_le (RealAdjoinCompositum k E₀ δ δ')]
  intro P hP g ⟨gi, gp⟩
  have gF : g ∈ Gal (RealSubfieldAdjoinProduct k δ δ') := Gal_anti (AutomorphicTensorProduct.GrunwaldSplitAuxiliaryPlaces.le_realSubfield_of_isTotallyReal (RealAdjoinCompositum k E₀ δ δ') (F := RealSubfieldAdjoinProduct k δ δ') le_sup_left) gp
  have gk : g ∈ Gal k := hu P hP ⟨gi, Gal_anti le_sup_left gF⟩
  exact mem_Gal_sup.2 ⟨gF, Gal_anti hle gk⟩
end
end UnitarySimilitudeShimura.ImaginaryQuadraticFields₂
end
end
section
open NumberField Polynomial
open scoped Classical
noncomputable section
namespace UnitarySimilitudeShimura.ImaginaryQuadraticFields₂
open CharactersWithLocalConditions AutomorphyLiftingStatement

theorem int_of {z : Qb} (t m : ℤ) (h : z ^ 2 - t * z + m = 0) : IsIntegral ℤ z :=
  ⟨X ^ 2 - Polynomial.C t * X + Polynomial.C m, by monicity!, by
    rw [eval₂_add, eval₂_sub, eval₂_mul, eval₂_C, eval₂_C, eval₂_X, eval₂_X_pow, eq_intCast, eq_intCast]
    linear_combination h⟩

def mkZ (x : Qb) (h : IsIntegral ℤ x) : Zb := ⟨x, (mem_integralClosure_iff ℤ Qb).2 h⟩
@[simp] theorem coe_mk_algebraicInteger (x : Qb) (h : IsIntegral ℤ x) : ((mkZ x h : Zb) : Qb) = x := rfl

theorem coe_mul' (x y : Zb) : ((x * y : Zb) : Qb) = x * y := rfl
theorem coe_add' (x y : Zb) : ((x + y : Zb) : Qb) = x + y := rfl
theorem coe_nat' (n : ℕ) : ((n : Zb) : Qb) = n := by simp
theorem coe_one' : ((1 : Zb) : Qb) = 1 := rfl

theorem core {P : Ideal Zb} [hP : P.IsPrime] (y₀ y₁ : Zb) (g : G) (h01 : g • y₀ = y₁) (h10 : g • y₁ = y₀)
    (hprod : y₀ * y₁ ∈ P) (hsum : y₀ + y₁ ∉ P) : ∃ y, (y = y₀ ∨ y = y₁) ∧ y ∈ P ∧ g • y ∉ P := by
  rcases hP.mem_or_mem hprod with h | h
  · exact ⟨y₀, .inl rfl, h, fun c => hsum (P.add_mem h (h01 ▸ c))⟩
  · exact ⟨y₁, .inr rfl, h, fun c => hsum (P.add_mem (h10 ▸ c) h)⟩

theorem key {P : Ideal Zb} [hP : P.IsMaximal] {r d' : ℕ} (hr : r.Prime) (hrP : (r : Zb) ∈ P)
    (h8 : 8 ∣ d' + 1) (hrd : r ∣ d' + 1) {δ' : Qb} (hδ' : δ' ^ 2 = -(d' : Qb)) (g : G) (hg : g δ' = -δ') :
    ∃ y : Zb, (y : Qb) ∈ IntermediateField.adjoin ℚ {δ'} ∧ y ∈ P ∧ g • y ∉ P := by
  have hA : ∀ a b : ℚ, (a : Qb) + b * δ' ∈ IntermediateField.adjoin ℚ {δ'} := fun a b =>
    add_mem (IntermediateField.algebraMap_mem _ a)
      (mul_mem (IntermediateField.algebraMap_mem _ b) (IntermediateField.mem_adjoin_simple_self ℚ δ'))
  have gA : ∀ a b : ℚ, g ((a : Qb) + b * δ') = (a : Qb) + b * -δ' := fun a b => by
    rw [map_add, map_mul, hg, map_ratCast, map_ratCast]
  obtain ⟨j, hj⟩ := h8
  by_cases r2 : r = 2
  ·
    let z : ℚ → Qb := fun s => ((1 / 2 : ℚ) : Qb) + (s / 2 : ℚ) * δ'
    have zi : ∀ s : ℚ, s = 1 ∨ s = -1 → IsIntegral ℤ (z s) := fun s hs =>
      int_of 1 (2 * j) (by
        have e : (d' : Qb) = 8 * j - 1 := by
          have : ((d' + 1 : ℕ) : Qb) = ((8 * j : ℕ) : Qb) := by rw [hj]
          push_cast at this; linear_combination this
        rcases hs with rfl | rfl <;> simp only [z] <;> push_cast <;>
          linear_combination (1 / 4 : Qb) * hδ' - (1 / 4 : Qb) * e)
    obtain ⟨y, hy, h1, h2⟩ := core (P := P) (mkZ (z 1) (zi 1 (.inl rfl))) (mkZ (z (-1)) (zi (-1) (.inr rfl))) g
      (RingOfIntegers.ext (by rw [CharactersWithLocalConditions.coe_smul, coe_mk_algebraicInteger, coe_mk_algebraicInteger]; simp only [z]; rw [gA]; push_cast; ring))
      (RingOfIntegers.ext (by rw [CharactersWithLocalConditions.coe_smul, coe_mk_algebraicInteger, coe_mk_algebraicInteger]; simp only [z]; rw [gA]; push_cast; ring))
      (by
        have : (mkZ (z 1) (zi 1 (.inl rfl)) : Zb) * mkZ (z (-1)) (zi (-1) (.inr rfl)) = ((2 * j : ℕ) : Zb) := by
          apply RingOfIntegers.ext
          have e : (d' : Qb) = 8 * j - 1 := by
            have : ((d' + 1 : ℕ) : Qb) = ((8 * j : ℕ) : Qb) := by rw [hj]
            push_cast at this; linear_combination this
          simp only [coe_mul', coe_nat', coe_mk_algebraicInteger, z]; push_cast
          linear_combination (-1 / 4 : Qb) * hδ' + (1 / 4 : Qb) * e
        rw [this, Nat.cast_mul]; exact P.mul_mem_right _ (r2 ▸ hrP))
      (by
        have : (mkZ (z 1) (zi 1 (.inl rfl)) : Zb) + mkZ (z (-1)) (zi (-1) (.inr rfl)) = 1 := by
          apply RingOfIntegers.ext; simp only [coe_add', coe_one', coe_mk_algebraicInteger, z]; push_cast; ring
        rw [this]; exact (Ideal.ne_top_iff_one P).1 hP.ne_top)
    refine ⟨y, ?_, h1, h2⟩
    rcases hy with rfl | rfl
    · exact hA _ _
    · exact hA _ _
  ·
    have zi : ∀ s : ℚ, s = 1 ∨ s = -1 → IsIntegral ℤ (((1 : ℚ) : Qb) + (s : ℚ) * δ') := fun s hs =>
      int_of 2 (d' + 1) (by rcases hs with rfl | rfl <;> push_cast <;> linear_combination hδ')
    obtain ⟨y, hy, h1, h2⟩ := core (P := P) (mkZ _ (zi 1 (.inl rfl))) (mkZ _ (zi (-1) (.inr rfl))) g
      (RingOfIntegers.ext (by rw [CharactersWithLocalConditions.coe_smul, coe_mk_algebraicInteger, coe_mk_algebraicInteger]; rw [gA]; push_cast; ring))
      (RingOfIntegers.ext (by rw [CharactersWithLocalConditions.coe_smul, coe_mk_algebraicInteger, coe_mk_algebraicInteger]; rw [gA]; push_cast; ring))
      (by
        have : (mkZ _ (zi 1 (.inl rfl)) : Zb) * mkZ _ (zi (-1) (.inr rfl)) = ((d' + 1 : ℕ) : Zb) := by
          apply RingOfIntegers.ext
          simp only [coe_mul', coe_nat', coe_mk_algebraicInteger]; push_cast; linear_combination -hδ'
        obtain ⟨i, hi⟩ := hrd
        rw [this, hi, Nat.cast_mul]; exact P.mul_mem_right _ hrP)
      (by
        have : (mkZ _ (zi 1 (.inl rfl)) : Zb) + mkZ _ (zi (-1) (.inr rfl)) = ((2 : ℕ) : Zb) := by
          apply RingOfIntegers.ext; simp only [coe_add', coe_nat', coe_mk_algebraicInteger]; push_cast; ring
        rw [this]; intro c
        exact r2 (prime_unique hP.ne_top hr Nat.prime_two hrP c))
    refine ⟨y, ?_, h1, h2⟩
    rcases hy with rfl | rfl
    · exact hA _ _
    · exact hA _ _

end UnitarySimilitudeShimura.ImaginaryQuadraticFields₂
end
end
