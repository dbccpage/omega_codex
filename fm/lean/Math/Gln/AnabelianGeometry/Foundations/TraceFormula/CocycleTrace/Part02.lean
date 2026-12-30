import Gln.AnabelianGeometry.Foundations.Statements.ProductFormula.CoefficientRings
import Gln.AnabelianGeometry.Foundations.LocalFields.CyclotomicIntegers.DiscreteValuationRing
noncomputable section
open Classical Polynomial
namespace PadicSections.G
namespace UnramifiedFrobeniusLift
variable {l : ℕ} [Fact l.Prime]

theorem fr {O : Type} [CommRing O] [Algebra ℤ_[l] O] (x : O) (Q : ℤ_[l][X]) : (l : O) ∣ aeval (x ^ l) Q - aeval x Q ^ l := by
  induction Q using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨r, hr⟩ := exists_add_pow_prime_eq (Fact.out : l.Prime) (aeval x p) (aeval x q)
    obtain ⟨a, ha⟩ := hp
    obtain ⟨b, hb⟩ := hq
    rw [map_add, map_add, hr]
    exact ⟨a + b - aeval x p * aeval x q * r, by linear_combination ha + hb⟩
  | monomial n c =>
    have h : c - c ^ l ∈ Ideal.span {(l : ℤ_[l])} := by
      rw [← PadicInt.maximalIdeal_eq_span_p, ← PadicInt.ker_toZMod, RingHom.mem_ker, map_sub, map_pow, ZMod.pow_card, sub_self]
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.1 h
    have := congrArg (algebraMap ℤ_[l] O) hr
    rw [map_sub, map_pow, map_mul, map_natCast] at this
    rw [aeval_monomial, aeval_monomial, mul_pow, ← pow_mul, ← pow_mul, mul_comm n l]
    exact ⟨algebraMap ℤ_[l] O r * x ^ (l * n), by linear_combination x ^ (l * n) * this⟩

theorem un {O : Type} [CommRing O] [IsDomain O] [Algebra ℤ_[l] O] [Module.IsTorsionFree ℤ_[l] O] (pb : PowerBasis ℤ_[l] O) {a : ℕ} (ha : ¬ l ∣ a)
    (hz : pb.gen ^ a = 1) (hm : (Ideal.span {(l : O)}).IsMaximal) : ∃ si : O ≃+* O, FunctionFieldLanglands.GroupRingUnramifiedFrobenius.IsUnramifiedWithFrobenius l O si := by
  have hc : l.Coprime a := (Nat.Prime.coprime_iff_not_dvd Fact.out).2 ha
  have a0 : 0 < a := Nat.pos_of_ne_zero fun h => ha (h ▸ dvd_zero _)
  obtain ⟨Q, hQ⟩ : minpoly ℤ_[l] pb.gen ∣ X ^ a - 1 := minpoly.isIntegrallyClosed_dvd pb.isIntegral_gen (by simp [hz])
  have hr : aeval (pb.gen ^ l) (minpoly ℤ_[l] pb.gen) = 0 := by
    have e := congrArg (aeval (pb.gen ^ l)) hQ
    simp only [map_sub, map_pow, aeval_X, map_one, map_mul] at e
    rw [← pow_mul, mul_comm l a, pow_mul, hz, one_pow, sub_self] at e
    refine (mul_eq_zero.1 e.symm).resolve_right fun h => ?_
    have h1 := fr pb.gen Q
    rw [h, zero_sub, dvd_neg] at h1
    have h2 := hm.isPrime.mem_of_pow_mem _ (Ideal.mem_span_singleton.2 h1)
    have e2 := congrArg (fun P => aeval pb.gen (derivative P)) hQ
    simp only [derivative_sub, derivative_X_pow, derivative_one, sub_zero, derivative_mul, map_mul, map_add, minpoly.aeval, zero_mul, add_zero,
      map_pow, aeval_X, map_natCast] at e2
    have h3 : (a : O) ∈ Ideal.span {(l : O)} := by
      have : (a : O) = (a * pb.gen ^ (a - 1)) * pb.gen := by rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel a0, hz, mul_one]
      rw [this, e2]
      exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ h2)
    obtain ⟨x, y, hxy⟩ := Nat.Coprime.cast (R := O) hc
    refine hm.ne_top ((Ideal.eq_top_iff_one _).2 ?_)
    rw [← hxy]
    exact add_mem (Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)) (Ideal.mul_mem_left _ _ h3)
  set φ := pb.lift _ hr with hφ
  have hg : φ pb.gen = pb.gen ^ l := pb.lift_gen _ _
  have hn : ∀ n, (φ ^ n) pb.gen = pb.gen ^ l ^ n := fun n => by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, AlgHom.mul_apply, hg, map_pow, ih, ← pow_mul, pow_succ]
  have h1 : φ ^ a.totient = 1 := pb.algHom_ext (by
    rw [hn, pow_eq_pow_mod _ hz, Nat.ModEq.pow_totient hc, ← pow_eq_pow_mod _ hz, pow_one]; rfl)
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.totient_pos.2 a0).ne'
  rw [hk] at h1
  have hb : Function.Bijective φ := Function.bijective_iff_has_inverse.2 ⟨⇑(φ ^ k),
    fun x => by rw [← AlgHom.mul_apply, ← pow_succ, h1]; rfl, fun x => by rw [← AlgHom.mul_apply, ← pow_succ', h1]; rfl⟩
  refine ⟨RingEquiv.ofBijective φ hb, inferInstance, pb.finite, Module.Free.of_basis pb.basis, hm, fun c => φ.commutes c, fun x => ?_⟩
  obtain ⟨P, rfl⟩ := pb.exists_eq_aeval' x
  show (l : O) ∣ φ _ - _
  rw [hφ, pb.lift_aeval]
  exact fr _ _
end UnramifiedFrobeniusLift

open FunctionFieldLanglands.ProductFormulaTraceTheory in
theorem uo_holds : PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory.UnramifiedRingWithRootsOfUnity := by
  intro l a _ ha
  have hc : l.Coprime a := (Nat.Prime.coprime_iff_not_dvd Fact.out).2 ha
  have a0 : 1 ≤ a := Nat.pos_of_ne_zero fun h => ha (h ▸ dvd_zero _)
  obtain ⟨ζ, hζ⟩ := CyclotomicIntegersFinite.exists_prim l a a0
  have hi : IsIntegral ℤ_[l] ζ := CyclotomicIntegersNorm.isIntegral l a0 (CyclotomicUniformizerCandidate.root_mem l hζ.pow_eq_one)
  let z : PadicAlgClosureIntegers₅ l := ⟨ζ, hi⟩
  have hz : IsIntegral ℤ_[l] z := integralClosure.isIntegral z
  have mem : ∀ x : PadicAlgClosureIntegers₅ l, x ∈ Algebra.adjoin ℤ_[l] {z} ↔ x.1 ∈ VirtualEigenvalueFunctions₂.PadicCyclotomicIntegers l a := fun x => by
    rw [CyclotomicIntegersFinite.cyclotomicIntegers_eq_adjoin l a0 hζ]
    have e : Algebra.adjoin ℤ_[l] {ζ} = (Algebra.adjoin ℤ_[l] {z}).map (PadicAlgClosureIntegers₅ l).val := by
      rw [AlgHom.map_adjoin, Set.image_singleton]; rfl
    rw [Subalgebra.mem_toSubring, e, Subalgebra.mem_map]
    exact ⟨fun h => ⟨x, h, rfl⟩, fun ⟨y, hy, e⟩ => (Subtype.ext e : y = x) ▸ hy⟩
  have lift : ∀ y ∈ VirtualEigenvalueFunctions₂.PadicCyclotomicIntegers l a, ∃ x : Algebra.adjoin ℤ_[l] {z}, x.1.1 = y := fun y hy =>
    ⟨⟨⟨y, CyclotomicIntegersNorm.isIntegral l a0 hy⟩, (mem _).2 hy⟩, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t, l ^ a.totient = 1 + a * t := by
    obtain ⟨t, ht⟩ := (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (Fact.out : l.Prime).pos)).1 (Nat.ModEq.pow_totient hc).symm
    have := Nat.one_le_pow a.totient _ (Fact.out : l.Prime).pos
    exact ⟨t, by omega⟩
  have hf := CyclotomicFrobeniusFixed.frob_fix l a0 (CyclotomicUniformizerCandidate.natCast_mem l a l) ⟨1, one_mem _, (mul_one _).symm⟩ hζ ht ⟨0, zero_mem _, by simp [hζ.pow_eq_one]⟩
  have hq : 2 ≤ l ^ a.totient := Nat.one_lt_pow (Nat.totient_pos.2 a0).ne' (Fact.out : l.Prime).one_lt
  have hm : (Ideal.span {(l : Algebra.adjoin ℤ_[l] {z})}).IsMaximal := by
    rw [Ideal.isMaximal_iff]
    refine ⟨fun h => ?_, fun J x _ hx hJ => ?_⟩
    · obtain ⟨y, hy⟩ := Ideal.mem_span_singleton.1 h
      have e : (1 : PadicAlgCl l) = l * y.1.1 := by simpa using congrArg (fun x => x.1.1) hy
      have e2 := congrArg norm e
      rw [norm_one, norm_mul] at e2
      have := CyclotomicIntegersNorm.norm_le_one l a0 ((mem _).1 y.2)
      have := CyclotomicUniformizerCandidate.norm_l_lt l
      nlinarith [norm_nonneg (l : PadicAlgCl l)]
    · have hxm := (mem _).1 x.2
      rcases (CyclotomicIntegersNorm.norm_le_one l a0 hxm).eq_or_lt with h | h
      · obtain ⟨y, hy⟩ := lift _ (CyclotomicIntegersUnits.inv_mem l a0 hxm h)
        have x0 : x.1.1 ≠ 0 := fun e => by simp [e] at h
        have : y * x = 1 := Subtype.ext (Subtype.ext (by
          show y.1.1 * x.1.1 = 1
          rw [hy, inv_mul_cancel₀ x0]))
        exact this ▸ J.mul_mem_left _ hJ
      · obtain ⟨y, hy, e⟩ := CyclotomicIntegersUniformizer.dvd_of_fix l a0 hq hf hxm h
        obtain ⟨y, rfl⟩ := lift y hy
        exact absurd (Ideal.mem_span_singleton.2 ⟨y, Subtype.ext (Subtype.ext (by simpa using e))⟩) hx
  have inj : Function.Injective (algebraMap ℤ_[l] (PadicAlgCl l)) := (algebraMap ℚ_[l] (PadicAlgCl l)).injective.comp Subtype.val_injective
  have t1 : Module.IsTorsionFree ℤ_[l] (PadicAlgClosureIntegers₅ l) := Module.isTorsionFree_iff_algebraMap_injective.2 fun x y e => inj (congrArg Subtype.val e)
  have t2 : Module.IsTorsionFree ℤ_[l] (Algebra.adjoin ℤ_[l] {z}) :=
    Module.isTorsionFree_iff_algebraMap_injective.2 fun x y e => inj (congrArg (fun x => x.1.1) e)
  obtain ⟨si, hs⟩ := UnramifiedFrobeniusLift.un (Algebra.adjoin.powerBasis' hz) ha (by
    rw [Algebra.adjoin.powerBasis'_gen]
    exact Subtype.ext (Subtype.ext hζ.pow_eq_one)) hm
  exact ⟨_, si, hs, fun x hx => (mem x).2 (CyclotomicUniformizerCandidate.root_mem l (congrArg Subtype.val hx))⟩
end PadicSections.G
