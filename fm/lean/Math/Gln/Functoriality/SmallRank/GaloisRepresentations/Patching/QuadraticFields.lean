import Gln.Functoriality.SmallRank.GaloisRepresentations.ConjugateSelfDual.ImaginaryQuadraticFields
import Gln.Functoriality.SmallRank.NumberFields.BiquadraticExtensions.DisjointQuadraticSteps
import Gln.Functoriality.SmallRank.GaloisRepresentations.Patching.Statement
import Gln.Functoriality.SmallRank.AutomorphicForms.GeneralLinearGroups.QuadraticExtensions
import Gln.Functoriality.SmallRank.ClassFieldTheory.HeckeCharacters.ArtinCharacters
import Gln.Functoriality.SmallRank.ClassFieldTheory.Reciprocity.Chebotarev
import Gln.Functoriality.SmallRank.NumberFields.BiquadraticExtensions.Existence
import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.CMCompositum
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.PrescribedCompletion
import Gln.Functoriality.SmallRank.AutomorphicForms.QuadraticBaseChange.RationalFieldTower
section
open NumberField Polynomial
open scoped Classical
noncomputable section
namespace UnitaryTraceFormula.SquareRootSplitting
open CharactersWithLocalConditions AutomorphyLiftingStatement UnitarySimilitudeShimura.ImaginaryQuadraticFields₂

theorem coe_int' (n : ℤ) : ((n : Zb) : Qb) = n := by simp

theorem keyG {P : Ideal Zb} [hP : P.IsMaximal] {r : ℕ} (c : ℤ) (hr : r.Prime) (hrP : (r : Zb) ∈ P)
    (h8 : (8 : ℤ) ∣ 1 - c) (hrd : (r : ℤ) ∣ 1 - c) {δ : Qb} (hδ : δ ^ 2 = (c : Qb)) (g : G) (hg : g δ = -δ) :
    ∃ y : Zb, y ∈ P ∧ g • y ∉ P := by
  have gA : ∀ a b : ℚ, g ((a : Qb) + b * δ) = (a : Qb) + b * -δ := fun a b => by
    rw [map_add, map_mul, hg, map_ratCast, map_ratCast]
  obtain ⟨j, hj⟩ := h8
  have e : (c : Qb) = 1 - 8 * j := by
    have : ((1 - c : ℤ) : Qb) = ((8 * j : ℤ) : Qb) := by rw [hj]
    push_cast at this; linear_combination -this
  by_cases r2 : r = 2
  · let z : ℚ → Qb := fun s => ((1 / 2 : ℚ) : Qb) + (s / 2 : ℚ) * δ
    have zi : ∀ s : ℚ, s = 1 ∨ s = -1 → IsIntegral ℤ (z s) := fun s hs =>
      int_of 1 (2 * j) (by
        rcases hs with rfl | rfl <;> simp only [z] <;> push_cast <;>
          linear_combination (1 / 4 : Qb) * hδ + (1 / 4 : Qb) * e)
    obtain ⟨y, hy, h1, h2⟩ := core (P := P) (mkZ (z 1) (zi 1 (.inl rfl))) (mkZ (z (-1)) (zi (-1) (.inr rfl))) g
      (RingOfIntegers.ext (by rw [CharactersWithLocalConditions.coe_smul, coe_mk_algebraicInteger, coe_mk_algebraicInteger]; simp only [z]; rw [gA]; push_cast; ring))
      (RingOfIntegers.ext (by rw [CharactersWithLocalConditions.coe_smul, coe_mk_algebraicInteger, coe_mk_algebraicInteger]; simp only [z]; rw [gA]; push_cast; ring))
      (by
        have : (mkZ (z 1) (zi 1 (.inl rfl)) : Zb) * mkZ (z (-1)) (zi (-1) (.inr rfl)) = (2 : Zb) * (j : Zb) := by
          apply RingOfIntegers.ext
          rw [coe_mul', coe_mul', coe_int', coe_mk_algebraicInteger, coe_mk_algebraicInteger]
          simp only [z]; push_cast
          have h2 : (((2 : Zb)) : Qb) = 2 := by simpa using coe_nat' 2
          rw [h2]
          linear_combination (-1 / 4 : Qb) * hδ - (1 / 4 : Qb) * e
        rw [this]; exact P.mul_mem_right _ (by simpa [r2] using hrP))
      (by
        have : (mkZ (z 1) (zi 1 (.inl rfl)) : Zb) + mkZ (z (-1)) (zi (-1) (.inr rfl)) = 1 := by
          apply RingOfIntegers.ext; simp only [coe_add', coe_one', coe_mk_algebraicInteger, z]; push_cast; ring
        rw [this]; exact (Ideal.ne_top_iff_one P).1 hP.ne_top)
    exact ⟨y, h1, h2⟩
  · have zi : ∀ s : ℚ, s = 1 ∨ s = -1 → IsIntegral ℤ (((1 : ℚ) : Qb) + (s : ℚ) * δ) := fun s hs =>
      int_of 2 (1 - c) (by rcases hs with rfl | rfl <;> push_cast <;> linear_combination hδ)
    obtain ⟨y, hy, h1, h2⟩ := core (P := P) (mkZ _ (zi 1 (.inl rfl))) (mkZ _ (zi (-1) (.inr rfl))) g
      (RingOfIntegers.ext (by rw [CharactersWithLocalConditions.coe_smul, coe_mk_algebraicInteger, coe_mk_algebraicInteger]; rw [gA]; push_cast; ring))
      (RingOfIntegers.ext (by rw [CharactersWithLocalConditions.coe_smul, coe_mk_algebraicInteger, coe_mk_algebraicInteger]; rw [gA]; push_cast; ring))
      (by
        have : (mkZ _ (zi 1 (.inl rfl)) : Zb) * mkZ _ (zi (-1) (.inr rfl)) = ((1 - c : ℤ) : Zb) := by
          apply RingOfIntegers.ext
          rw [coe_mul', coe_int', coe_mk_algebraicInteger, coe_mk_algebraicInteger]; push_cast; linear_combination -hδ
        obtain ⟨i, hi⟩ := hrd
        rw [this, hi]; push_cast; exact P.mul_mem_right _ hrP)
      (by
        have : (mkZ _ (zi 1 (.inl rfl)) : Zb) + mkZ _ (zi (-1) (.inr rfl)) = ((2 : ℕ) : Zb) := by
          apply RingOfIntegers.ext; simp only [coe_add', coe_nat', coe_mk_algebraicInteger]; push_cast; ring
        rw [this]; intro c'
        exact r2 (prime_unique hP.ne_top hr Nat.prime_two hrP c'))
    exact ⟨y, h1, h2⟩

theorem map_eq_or_eq_neg_of_sq_eq (g : G) {y : Qb} {c : Qb} (hc : g c = c) (hy : y ^ 2 = c) : g y = y ∨ g y = -y := by
  apply sq_eq_sq_iff_eq_or_eq_neg.1
  rw [← map_pow, hy, hc]

theorem g_int (g : G) (e : ℤ) (m : ℕ) : g ((e : Qb) * m) = (e : Qb) * m := by
  rw [map_mul, map_intCast, map_natCast]

theorem decomposition_le_gal_adjoin_sqrt {P : Ideal Zb} [P.IsMaximal] {r : ℕ} (c : ℤ) (hr : r.Prime) (hrP : (r : Zb) ∈ P)
    (h8 : (8 : ℤ) ∣ 1 - c) (hrd : (r : ℤ) ∣ 1 - c) {δ : Qb} (hδ : δ ^ 2 = (c : Qb)) :
    Dec P ≤ Gal (IntermediateField.adjoin ℚ {δ}) := fun g hg => by
  rw [mem_Gal_adjoin]
  by_contra hne
  obtain ⟨y, h1, h2⟩ := keyG c hr hrP h8 hrd hδ g
    ((map_eq_or_eq_neg_of_sq_eq g (by rw [map_intCast]) hδ).resolve_left hne)
  exact h2 ((smul_mem_iff_of_Dec hg y).2 h1)

theorem e_sq {e : ℤ} (he : e = 1 ∨ e = -1) : (e : Qb) ^ 2 = 1 := by
  rcases he with rfl | rfl <;> simp

theorem ne_zero_E {y : Qb} {e : ℤ} {n : ℕ} (he : e = 1 ∨ e = -1) (hn : n ≠ 0) (hy : y ^ 2 = (e : Qb) * n) : y ≠ 0 := by
  rintro rfl
  have h1 : (e : Qb) * (n : Qb) = 0 := by simpa using hy.symm
  rcases mul_eq_zero.1 h1 with h | h
  · have := e_sq he; rw [h] at this; simp at this
  · exact hn (by exact_mod_cast h)

theorem adjoin_sqrt_ne_of_prime_ne {p q : ℕ} {e : ℤ} (he : e = 1 ∨ e = -1) (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) {x y : Qb}
    (hx : x ^ 2 = (e : Qb) * p) (hy : y ^ 2 = (e : Qb) * q) :
    IntermediateField.adjoin ℚ {x} ≠ IntermediateField.adjoin ℚ {y} := by
  intro eq
  have x0 := ne_zero_E he hp.ne_zero hx
  have y0 := ne_zero_E he hq.ne_zero hy
  have key : ∀ g : G, g (x * y) = x * y := by
    intro g
    have ex : g x = x ↔ g y = y := by rw [← mem_Gal_adjoin, ← mem_Gal_adjoin, eq]
    rw [map_mul]
    rcases map_eq_or_eq_neg_of_sq_eq g (g_int g e p) hx with h1 | h1 <;> rcases map_eq_or_eq_neg_of_sq_eq g (g_int g e q) hy with h2 | h2
    · rw [h1, h2]
    · exact absurd (eq_of_neg ((ex.1 h1).symm.trans h2)) y0
    · exact absurd (eq_of_neg ((ex.2 h2).symm.trans h1)) x0
    · rw [h1, h2]; ring
  have hm : x * y ∈ (⊥ : Fld) := mem_of_fixed fun g _ => key g
  obtain ⟨r, hr⟩ := IntermediateField.mem_bot.1 hm
  apply not_sq hp hq hpq r
  apply (algebraMap ℚ Qb).injective
  rw [map_pow, hr, mul_pow, hx, hy, map_natCast]
  push_cast
  linear_combination ((p : Qb) * q) * e_sq he

theorem inf_primes (M n : ℕ) (hM : 2 ≤ M) (e : ℤ) (he : e = 1 ∨ e = -1) :
    {m : ℕ | m.Prime ∧ n < m ∧ (M : ℤ) ∣ 1 - e * m}.Infinite := by
  refine Set.infinite_of_forall_exists_gt fun n' => ?_
  rcases he with rfl | rfl
  · obtain ⟨p, hp, pp, pm⟩ := Nat.forall_exists_prime_gt_and_modEq (max n n') (q := M) (a := 1) (by omega)
      (Nat.coprime_one_left M)
    refine ⟨p, ⟨pp, by omega, ?_⟩, by omega⟩
    have := (Nat.modEq_iff_dvd.1 pm)
    simpa using this
  · have cop : Nat.Coprime (M - 1) M := by
      have : Nat.Coprime (M - 1) (M - 1 + 1) := by simp
      rwa [Nat.sub_add_cancel (by omega)] at this
    obtain ⟨p, hp, pp, pm⟩ := Nat.forall_exists_prime_gt_and_modEq (max n n') (q := M) (a := M - 1) (by omega) cop
    refine ⟨p, ⟨pp, by omega, ?_⟩, by omega⟩
    obtain ⟨t, ht⟩ := Nat.modEq_iff_dvd.1 pm
    rw [Nat.cast_sub (by omega)] at ht
    refine ⟨1 - t, ?_⟩
    push_cast at ht ⊢
    linear_combination -ht

theorem exists_m (X : Fld) [FiniteDimensional ℚ X] (M n : ℕ) (hM : 2 ≤ M) (e : ℤ) (he : e = 1 ∨ e = -1) :
    ∃ m : ℕ, m.Prime ∧ n < m ∧ (M : ℤ) ∣ 1 - e * m ∧ ∃ y : Qb, y ^ 2 = (e : Qb) * m ∧ y ∉ X := by
  by_contra hcon
  push Not at hcon
  let r : ℕ → Qb := fun p => Classical.choose (IsAlgClosed.exists_pow_nat_eq ((e : Qb) * p) two_pos)
  have hr : ∀ p, r p ^ 2 = (e : Qb) * p := fun p =>
    Classical.choose_spec (IsAlgClosed.exists_pow_nat_eq ((e : Qb) * p) two_pos)
  obtain ⟨p, hp, q, hq, hpq, eq⟩ := (inf_primes M n hM e he).exists_ne_map_eq_of_mapsTo
    (f := fun p => IntermediateField.adjoin ℚ {r p}) (t := {L : Fld | L ≤ X})
    (fun p hp => IntermediateField.adjoin_simple_le_iff.2 (hcon p hp.1 hp.2.1 hp.2.2 _ (hr p))) (finite_sub X)
  exact adjoin_sqrt_ne_of_prime_ne he hp.1 hq.1 hpq (hr p) (hr q) eq

theorem over_m {P : Ideal Zb} [hP : P.IsMaximal] {m t : ℕ} {δ : Qb} (hm : m + 1 = 4 * t) (hδ : δ ^ 2 = -(m : Qb))
    {g : G} (hg : g ∈ Ine P) (hn : g δ ≠ δ) : (m : Zb) ∈ P := by
  have gd : g δ = -δ := (galois_apply_sqrt_neg_eq_or_eq_neg g hδ).resolve_left hn
  have hq : (m : Qb) + 1 = 4 * t := by exact_mod_cast hm
  let z : Qb := ((1 / 2 : ℚ) : Qb) + (1 / 2 : ℚ) * δ
  have zi : IsIntegral ℤ z := int_of 1 t (by
    simp only [z]; push_cast; linear_combination (1 / 4 : Qb) * hδ - (1 / 4 : Qb) * hq)
  have di : IsIntegral ℤ δ := int_of 0 m (by push_cast; linear_combination hδ)
  have h1 : g • mkZ z zi - mkZ z zi ∈ P := hg _
  have h2 : g • mkZ z zi - mkZ z zi = -mkZ δ di := RingOfIntegers.ext (by
    have c1 : ((g • mkZ z zi : Zb) : Qb) = g z := by rw [CharactersWithLocalConditions.coe_smul, coe_mk_algebraicInteger]
    have c2 : ((g • mkZ z zi - mkZ z zi : Zb) : Qb) = ((g • mkZ z zi : Zb) : Qb) - ((mkZ z zi : Zb) : Qb) := rfl
    have c3 : ((-mkZ δ di : Zb) : Qb) = -δ := rfl
    rw [c2, c3, c1, coe_mk_algebraicInteger]
    simp only [z]
    rw [map_add, map_mul, gd, map_ratCast]; push_cast; ring)
  rw [h2] at h1
  have h3 : mkZ δ di ∈ P := by simpa using h1
  have h4 : mkZ δ di * mkZ δ di = -(m : Zb) := RingOfIntegers.ext (by
    rw [coe_mul', coe_mk_algebraicInteger]
    show δ * δ = -(((m : Zb)) : Qb)
    rw [coe_nat']; linear_combination hδ)
  have := P.mul_mem_left (mkZ δ di) h3
  rw [h4] at this
  simpa using this

end UnitaryTraceFormula.SquareRootSplitting
end
end
section
open NumberField IsDedekindDomain Polynomial
open scoped Classical
noncomputable section
namespace UnitaryTraceFormula.SquareRootSplitting
open CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicRepresentationsGL UnitarySimilitudeShimura.ImaginaryQuadraticFields₂

def Kd (k : Fld) (δ : Qb) : Fld := IntermediateField.adjoin ℚ {δ} ⊔ k

variable {k : Fld} {δ : Qb}

theorem le_quadraticCompositum : k ≤ Kd k δ := le_sup_right
theorem mem_Kd' : δ ∈ Kd k δ :=
  (le_sup_left : IntermediateField.adjoin ℚ {δ} ≤ Kd k δ) (IntermediateField.mem_adjoin_simple_self ℚ δ)

theorem mem_K {g : G} (hg : g ∈ Gal k) : g ∈ Gal (Kd k δ) ↔ g δ = δ := by
  rw [Kd, mem_Gal_sup, mem_Gal_adjoin]; simp [hg]

section
variable {e : ℤ} {m : ℕ} (he : e = 1 ∨ e = -1) (mp : m.Prime) (hδ : δ ^ 2 = (e : Qb) * m)
include he mp hδ

theorem idxK (hout : δ ∉ k) : (Gal (Kd k δ)).relIndex (Gal k) = 2 := by
  obtain ⟨s, hs, hs'⟩ : ∃ s ∈ Gal k, s δ ≠ δ := by
    by_contra! c; exact hout (mem_of_fixed c)
  have hs2 : s δ = -δ := (SquareRootSplitting.map_eq_or_eq_neg_of_sq_eq s (g_int s e m) hδ).resolve_left hs'
  have y0 := ne_zero_E he mp.ne_zero hδ
  have hn : -δ ≠ δ := fun e => y0 (eq_of_neg e.symm)
  unfold Subgroup.relIndex
  rw [Subgroup.index_eq_two_iff]
  refine ⟨⟨s, hs⟩, fun b => ?_⟩
  rw [Subgroup.mem_subgroupOf, Subgroup.mem_subgroupOf, Subgroup.coe_mul,
    mem_K (mul_mem b.2 hs), mem_K b.2, AlgEquiv.mul_apply, hs2, map_neg]
  rcases SquareRootSplitting.map_eq_or_eq_neg_of_sq_eq (b : G) (g_int _ e m) hδ with h | h <;> rw [h] <;> simp [Xor, hn]

theorem disjoint_compositum {X : Fld} (hkX : k ≤ X) (hout : δ ∉ X) : LinearlyDisjointFromGalois k (Kd k δ) X := by
  obtain ⟨s, hs, hs'⟩ : ∃ s ∈ Gal X, s δ ≠ δ := by
    by_contra! c; exact hout (mem_of_fixed c)
  have hs2 : s δ = -δ := (SquareRootSplitting.map_eq_or_eq_neg_of_sq_eq s (g_int s e m) hδ).resolve_left hs'
  have hsk : s ∈ Gal k := Gal_anti hkX hs
  intro g hg
  by_cases h : g δ = δ
  · exact ⟨g, (mem_K hg).2 h, by simpa using one_mem (Gal X)⟩
  · have hg2 : g δ = -δ := (SquareRootSplitting.map_eq_or_eq_neg_of_sq_eq g (g_int g e m) hδ).resolve_left h
    refine ⟨g * s⁻¹, (mem_K (mul_mem hg (inv_mem hsk))).2 ?_, by simpa using hs⟩
    have : s⁻¹ δ = -δ := by
      have h1 : s⁻¹ (s δ) = δ := by simp
      rw [hs2, map_neg] at h1
      linear_combination -h1
    rw [AlgEquiv.mul_apply, this, map_neg, hg2, neg_neg]

theorem exists_inertia_smul_sqrt_ne {P : Ideal Zb} [P.IsMaximal] (hm : (m : Zb) ∈ P) : ∃ g ∈ Ine P, g δ ≠ δ := by
  by_contra! H
  have := fd_adjoin δ
  have nN := nf (IntermediateField.adjoin ℚ {δ})
  set N := IntermediateField.adjoin ℚ {δ} with hN
  set p := P.under (𝓞 ℚ) with hp'
  have h0 : p ≠ ⊥ := TotallyRealFunctoriality.V4.ne_bot_Q P
  have hr := (CharactersWithLocalConditions.dict ℚ N P).1.2 (by
    rw [TotallyRealFunctoriality.V4.galA_rat_eq_top, galoisFixingSubgroupOfAlgebra_eq_gal]
    exact fun g hg => mem_Gal_adjoin.2 (H g hg.1))
  have : (P.under (𝓞 N)).LiesOver p := ⟨rfl⟩
  rw [← Ideal.ramificationIdx'_eq_ramificationIdx p _ h0] at hr
  have l : p.map (algebraMap (𝓞 ℚ) (𝓞 N)) ≤ P.under (𝓞 N) := Ideal.map_le_iff_le_comap.2 fun a ha => ha
  refine (Ideal.ramificationIdx'_ne_one_iff l).2 ?_ hr
  have di : IsIntegral ℤ δ := int_of 0 (-(e * m)) (by push_cast; linear_combination hδ)
  obtain ⟨Y, hY⟩ := exists_alg (k := N) (mkZ δ di) (IntermediateField.mem_adjoin_simple_self ℚ δ)
  have hYq : Y * Y = (e : 𝓞 N) * (m : 𝓞 N) := FaithfulSMul.algebraMap_injective (𝓞 N) Zb (by
    rw [map_mul, hY, map_mul, map_natCast, map_intCast]
    apply RingOfIntegers.ext
    rw [coe_mul', coe_mul', coe_mk_algebraicInteger, coe_nat', SquareRootSplitting.coe_int']
    linear_combination hδ)
  have hmP : (m : 𝓞 N) ∈ P.under (𝓞 N) := by
    show algebraMap (𝓞 N) Zb _ ∈ P
    rwa [map_natCast]
  have hYP : Y ∈ P.under (𝓞 N) := by
    have : Y * Y ∈ P.under (𝓞 N) := by
      rw [hYq]; exact Ideal.mul_mem_left _ _ hmP
    rcases Ideal.IsPrime.mem_or_mem inferInstance this with a | a <;> exact a
  refine Ideal.map_le_iff_le_comap.2 fun a ha => ?_
  obtain ⟨n, rfl⟩ := Rat.ringOfIntegersEquiv.symm.surjective a
  have e0 : Rat.ringOfIntegersEquiv.symm n = (n : 𝓞 ℚ) := map_intCast _ n
  rw [e0] at ha ⊢
  have hnP : (n : Zb) ∈ P := by
    have : algebraMap (𝓞 ℚ) Zb (n : 𝓞 ℚ) ∈ P := ha
    rwa [map_intCast] at this
  have hd : (m : ℤ) ∣ n := by
    by_contra hnd
    have cop : IsCoprime n (m : ℤ) :=
      (((Nat.prime_iff_prime_int.1 mp).coprime_iff_not_dvd).2 hnd).symm
    obtain ⟨u, v, e'⟩ := cop
    have e' : (u : Zb) * n + v * m = 1 := by exact_mod_cast congrArg (Int.cast : ℤ → Zb) e'
    have : (1 : Zb) ∈ P := e' ▸ P.add_mem (P.mul_mem_left _ hnP) (P.mul_mem_left _ hm)
    exact Ideal.IsPrime.ne_top inferInstance ((Ideal.eq_top_iff_one _).2 this)
  obtain ⟨t, rfl⟩ := hd
  rw [Ideal.mem_comap, map_intCast]
  have he2 : (e : 𝓞 N) * e = 1 := by
    rcases he with rfl | rfl <;> simp
  have : (((m : ℤ) * t : ℤ) : 𝓞 N) = ((e : 𝓞 N) * t) * (Y * Y) := by
    rw [hYq]; push_cast; linear_combination (-(m : 𝓞 N) * t) * he2
  rw [this, pow_two]
  exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_mul hYP hYP)
end

theorem ram_of {k k' : Fld} [NumberField k] [NumberField k'] {s : G} {σ : k' ≃+* k'} {η : Hecke k}
    (C : CycExt k k' 2 s σ η) {P : Ideal Zb} [hP : P.IsMaximal] {g : G} (hi : g ∈ Ine P) (hk : g ∈ Gal k)
    (hn : g ∉ Gal k') : ∃ v : AdelicSymplecticBasics.Pl k, v.asIdeal = P.under (𝓞 k) ∧ ∃ x : (AdelicSymplecticBasics.Fv k v)ˣ, ‖x.val‖ = 1 ∧ η.loc v x ≠ 1 := by
  let v : AutomorphicTensorProduct.Pl k := ⟨P.under (𝓞 k), inferInstance, CharactersWithLocalConditions.under_ne_bot k P⟩
  refine ⟨v, rfl, ?_⟩
  by_contra! H
  have hU : AutomorphicTensorProduct.UnrIn C.le v := (TotallyRealFunctoriality.V4.unr_iff C v).1 H
  letI := (AutomorphicRepresentationsGL.incl C.le).toAlgebra
  haveI : IsScalarTower k k' Qb := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have h1 := (BaseChangeAndInduction.Q.ramification_inertia_unramified_place C.le v).1 hU (P.under (𝓞 k')) ⟨inferInstance, ⟨by ext x; rfl⟩⟩
  have h2 := (CharactersWithLocalConditions.dict k k' P).1.1 h1
  rw [galoisFixingSubgroupOfAlgebra_eq_gal, galoisFixingSubgroupOfAlgebra_eq_gal] at h2
  exact hn (h2 ⟨hi, hk⟩)

end UnitaryTraceFormula.SquareRootSplitting
end
end
section
open scoped NumberField Matrix Classical
open NumberField Polynomial Filter
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceFormula
open SquareRootSplitting in
theorem qFT : ImaginaryQuadraticSteps := by
  intro k _ _ R T X hX hG
  have := hX
  obtain ⟨A, hA0, hA⟩ := TotallyRealFunctoriality.V4.exists_A k
  have hM2 : 2 ≤ 8 * ∏ l ∈ R.filter Nat.Prime, l := by
    have : 0 < ∏ l ∈ R.filter Nat.Prime, l :=
      Finset.prod_pos fun l hl => (Finset.mem_filter.1 hl).2.pos
    omega
  obtain ⟨m, mp, hn, hM, δ, hδ, hout⟩ := exists_m X (8 * ∏ l ∈ R.filter Nat.Prime, l) (T.sup id + A) hM2 (-1) (.inr rfl)
  have he : (-1 : ℤ) = 1 ∨ (-1 : ℤ) = -1 := .inr rfl
  have hδ' : δ ^ 2 = ((-(m : ℤ) : ℤ) : Qb) := by rw [hδ]; push_cast; ring
  have hsq : δ ^ 2 = -(m : Qb) := by rw [hδ']; push_cast; ring
  have hM' : ((8 * ∏ l ∈ R.filter Nat.Prime, l : ℕ) : ℤ) ∣ 1 - (-(m : ℤ)) := by simpa using hM
  have hImQ : ImaginaryQuadratic (IntermediateField.adjoin ℚ {δ}) := ⟨m, δ, mp.pos, hsq, rfl⟩
  have hTR : TR k := ⟨inferInstance, inferInstance⟩
  obtain ⟨fd, cm⟩ := AutomorphyLiftingStatement.isCMField_sup_of_totallyReal_imaginaryQuadratic hTR hImQ
  have eK : k ⊔ IntermediateField.adjoin ℚ {δ} = Kd k δ := sup_comm _ _
  rw [eK] at fd cm
  have := fd
  have nK : NumberField (Kd k δ) := nf (Kd k δ)
  have hk : δ ∉ k := fun h => hout (hG.1 h)
  have idx := idxK (k := k) he mp hδ hk
  obtain ⟨s, σ, η, C⟩ := AutomorphicRepresentationsGL.CM.cyc_two (AutomorphicRepresentationsGL.cycOf ClassFieldsTheory.classFieldTheory_of_reciprocity) (le_quadraticCompositum (k := k) (δ := δ)) idx
  refine ⟨Kd k δ, nK, cm, m, δ, η, ?_⟩
  refine ⟨⟨mp, fun h => ?_⟩, hδ, mem_Kd', ⟨s, σ, C⟩, idx, ?_, disjoint_compositum he mp hδ hG.1 hout, ?_, ?_, ?_⟩
  · have := Finset.le_sup (f := id) h
    simp only [id] at this
    omega
  · have b := Subgroup.relIndex_mul_index (Gal_anti (le_quadraticCompositum (k := k) (δ := δ)))
    rw [WeilDeligneTheory.gal_index, WeilDeligneTheory.gal_index, idx] at b
    exact b.symm
  · intro l hl lp P hP hlP
    have := hP
    have hd : (l : ℤ) ∣ ((∏ l ∈ R.filter Nat.Prime, l : ℕ) : ℤ) :=
      Int.natCast_dvd_natCast.2 (Finset.dvd_prod_of_mem _ (Finset.mem_filter.2 ⟨hl, lp⟩))
    have h8 : (8 : ℤ) ∣ 1 - (-(m : ℤ)) := Dvd.dvd.trans ⟨_, by push_cast; rfl⟩ hM'
    have hr : (l : ℤ) ∣ 1 - (-(m : ℤ)) := hd.trans (Dvd.dvd.trans ⟨8, by push_cast; ring⟩ hM')
    exact decomposition_le_gal_adjoin_sqrt _ lp hlP h8 hr hδ'
  · intro P h g hg
    exact (mem_K hg.2).2 (mem_Gal_adjoin.1 (h hg.1))
  · obtain ⟨P, hP, hmP⟩ := TotallyRealFunctoriality.V4.ex_P mp
    have := hP
    obtain ⟨g, hi, hg⟩ := exists_inertia_smul_sqrt_ne he mp hδ hmP
    have hAP : (A : Zb) ∉ P := by
      intro hAP
      have cop : Nat.Coprime m A := (Nat.Prime.coprime_iff_not_dvd mp).2 fun h => by
        have := Nat.le_of_dvd hA0 h
        omega
      obtain ⟨a, b, hab⟩ := Nat.isCoprime_iff_coprime.2 cop
      have h2 : (a : Zb) * (m : Zb) + (b : Zb) * (A : Zb) = 1 := by
        exact_mod_cast congrArg (Int.cast : ℤ → Zb) hab
      have h1 : (1 : Zb) ∈ P := h2 ▸ P.add_mem (P.mul_mem_left _ hmP) (P.mul_mem_left _ hAP)
      exact hP.ne_top ((Ideal.eq_top_iff_one _).2 h1)
    have hgk : g ∈ Gal k := hA P hP hAP hi
    obtain ⟨v, hv, x, hx, hne⟩ := ram_of C hi hgk (fun h => hg ((mem_K hgk).1 h))
    refine ⟨v, ?_, x, hx, hne⟩
    rw [hv]
    show algebraMap (𝓞 k) Zb _ ∈ P
    rwa [map_natCast]
end UnitaryTraceFormula
end
end
section
end
section
open NumberField IsDedekindDomain Polynomial
open scoped Classical
noncomputable section
namespace UnitaryTraceFormula.SquareRootSplitting
open CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicRepresentationsGL UnitarySimilitudeShimura.ImaginaryQuadraticFields₂

variable {k : Fld} {δ : Qb}

theorem qs [NumberField k] [NumberField (Kd k δ)] {R T : Finset ℕ} {X : Fld} {e : ℤ} {m A : ℕ}
    (he : e = 1 ∨ e = -1) (mp : m.Prime) (hδ : δ ^ 2 = (e : Qb) * m) (mT : m ∉ T) (hkX : k ≤ X) (hout : δ ∉ X)
    (hA : ∀ P : Ideal Zb, P.IsMaximal → (A : Zb) ∉ P → Ine P ≤ Gal k)
    (hM : ((8 * (∏ r ∈ R.filter Nat.Prime, r) * A : ℕ) : ℤ) ∣ 1 - e * m) :
    ∃ η, IsQuadraticStep k R T X e (Kd k δ) m δ η := by
  have hidx := idxK (k := k) he mp hδ (fun h => hout (hkX h))
  obtain ⟨s, σ, η, c⟩ := AutomorphicRepresentationsGL.CM.cyc_two (AutomorphicRepresentationsGL.cycOf ClassFieldsTheory.classFieldTheory_of_reciprocity) le_quadraticCompositum hidx
  have hδ' : δ ^ 2 = ((e * m : ℤ) : Qb) := by rw [hδ]; push_cast; ring
  have h8 : (8 : ℤ) ∣ 1 - e * m := Dvd.dvd.trans ⟨(∏ r ∈ R.filter Nat.Prime, (r : ℤ)) * A, by push_cast; ring⟩ hM
  refine ⟨η, ⟨⟨mp, mT⟩, hδ, mem_Kd', ⟨s, σ, c⟩, hidx, ?_, disjoint_compositum he mp hδ hkX hout, ?_, ?_, ?_⟩⟩
  · have := Subgroup.relIndex_mul_index (Gal_anti (le_quadraticCompositum (k := k) (δ := δ)))
    rw [WeilDeligneTheory.gal_index, WeilDeligneTheory.gal_index, hidx] at this
    exact this.symm
  · intro l hl lp P hP hlP
    have hd : l ∣ 8 * (∏ r ∈ R.filter Nat.Prime, r) * A :=
      Dvd.dvd.mul_right (Dvd.dvd.mul_left (Finset.dvd_prod_of_mem (fun r => r) (Finset.mem_filter.2 ⟨hl, lp⟩)) 8) A
    exact SquareRootSplitting.decomposition_le_gal_adjoin_sqrt (e * m) lp hlP h8 ((Int.natCast_dvd_natCast.2 hd).trans hM) hδ'
  · rintro P hD g ⟨gD, gk⟩
    exact (mem_K gk).2 (mem_Gal_adjoin.1 (hD gD))
  · obtain ⟨P, hP, hmP⟩ := BaseChangeAndInduction.QuadraticRadicalTower.ex_max mp
    obtain ⟨g, gi, gm⟩ := exists_inertia_smul_sqrt_ne he mp hδ hmP
    have hAP : (A : Zb) ∉ P := fun h => by
      obtain ⟨t, ht⟩ : (A : ℤ) ∣ 1 - e * m :=
        Dvd.dvd.trans ⟨8 * (∏ r ∈ R.filter Nat.Prime, (r : ℤ)), by push_cast; ring⟩ hM
      have e1 : (1 : Zb) = (e : Zb) * m + (A : Zb) * t := by
        have := congrArg (Int.cast : ℤ → Zb) ht
        push_cast at this
        linear_combination this
      have : (1 : Zb) ∈ P := e1 ▸ P.add_mem (P.mul_mem_left _ hmP) (P.mul_mem_right _ h)
      exact hP.ne_top ((Ideal.eq_top_iff_one _).2 this)
    have gk := hA P hP hAP gi
    obtain ⟨v, hv, x, hx, hx'⟩ := ram_of c gi gk (fun h => gm ((mem_K gk).1 h))
    exact ⟨v, by rw [hv]; exact (nat_mem_under k P m).2 hmP, x, hx, hx'⟩

theorem conj_pos {z : ℂ} {n : ℕ} (hn : 0 < n) (h : z ^ 2 = (n : ℂ)) : (starRingEnd ℂ) z = z := by
  have h1 := congrArg Complex.re h
  have h2 := congrArg Complex.im h
  simp only [pow_two, Complex.mul_re, Complex.mul_im, Complex.natCast_re, Complex.natCast_im] at h1 h2
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have : z.im = 0 := by
    rcases mul_eq_zero.1 (show z.re * z.im = 0 by linarith) with h | h
    · rw [h] at h1; nlinarith [sq_nonneg z.im]
    · exact h
  exact Complex.conj_eq_iff_im.2 this

theorem fdK [NumberField k] : FiniteDimensional ℚ (Kd k δ) := by
  have := fd_adjoin δ
  unfold Kd; infer_instance

theorem conj_fix {c : G} (hc : PolarisedDeformation.GreenbergWilesCohomology.Conj c) {m : ℕ} (m0 : 0 < m) (hδ : δ ^ 2 = (m : Qb)) : c δ = δ := by
  obtain ⟨φ, hφ⟩ := hc
  apply φ.injective
  rw [hφ, conj_pos m0 (by rw [← map_pow, hδ]; simp)]

theorem cmReal [NumberField k] [IsCMField k] [NumberField (Kd k δ)] {m : ℕ} (m0 : 0 < m) (hδ : δ ^ 2 = (m : Qb)) :
    IsCMField (Kd k δ) := by
  have : NumberField (IntermediateField.adjoin ℚ {δ} ⊔ k : Fld) := ‹NumberField (Kd k δ)›
  exact LocalLanglandsCorrespondence.fx.isCM_sup_real _ k fun c hc => mem_Gal_adjoin.2 (conj_fix hc m0 hδ)

theorem trAdj {m : ℕ} (m0 : 0 < m) (hδ : δ ^ 2 = (m : Qb)) : NumberField.IsTotallyReal (IntermediateField.adjoin ℚ {δ}) := by
  have e : NumberField.IsTotallyReal (IntermediateField.adjoin ℚ {δ}) ↔
      (IntermediateField.adjoin ℚ {δ}).toSubfield ≤ NumberField.maximalRealSubfield Qb :=
    NumberField.isTotallyReal_iff_le_maximalRealSubfield (E := (IntermediateField.adjoin ℚ {δ}).toSubfield)
  rw [e]
  let R : Fld := (NumberField.maximalRealSubfield Qb).toIntermediateField fun x φ => by simp
  have : IntermediateField.adjoin ℚ {δ} ≤ R := IntermediateField.adjoin_simple_le_iff.2 (fun φ => by
    show star (φ δ) = φ δ
    rw [Complex.star_def, conj_pos m0 (by rw [← map_pow, hδ]; simp)])
  exact fun x hx => this hx

theorem unrReal [NumberField k] [IsCMField k] [NumberField (Kd k δ)] [IsCMField (Kd k δ)] {m : ℕ} (m0 : 0 < m)
    (hδ : δ ^ 2 = (m : Qb)) (hu : AutomorphicTensorProduct.IsUnramifiedCMField k) : AutomorphicTensorProduct.IsUnramifiedCMField (Kd k δ) := by
  have := fd_adjoin δ
  have := nf (IntermediateField.adjoin ℚ {δ})
  have := trAdj m0 hδ
  rw [AutomorphicTensorProduct.GrunwaldSplitAuxiliaryPlaces.isUnramifiedCMField_iff_inertia_le (Kd k δ)]
  intro P hP g ⟨gi, gp⟩
  have gF : g ∈ Gal (IntermediateField.adjoin ℚ {δ}) :=
    Gal_anti (AutomorphicTensorProduct.GrunwaldSplitAuxiliaryPlaces.le_realSubfield_of_isTotallyReal (Kd k δ) (F := IntermediateField.adjoin ℚ {δ}) le_sup_left) gp
  have gk : g ∈ Gal k := (AutomorphicTensorProduct.GrunwaldSplitAuxiliaryPlaces.isUnramifiedCMField_iff_inertia_le k).1 hu P hP
    ⟨gi, Gal_anti (AutomorphicTensorProduct.GrunwaldSplitAuxiliaryPlaces.le_realSubfield_of_isTotallyReal (Kd k δ) (F := AutomorphicTensorProduct.GrunwaldSplitAuxiliaryPlaces.kp k) ((AutomorphicTensorProduct.GrunwaldSplitAuxiliaryPlaces.maximalRealSubfield_le₃ k).trans le_quadraticCompositum)) gp⟩
  exact mem_Gal_sup.2 ⟨gF, gk⟩

theorem cmAdj {m : ℕ} (m0 : 0 < m) (hδ : δ ^ 2 = -(m : Qb)) [NumberField (IntermediateField.adjoin ℚ {δ})] :
    IsCMField (IntermediateField.adjoin ℚ {δ}) := by
  have h := (AutomorphyLiftingStatement.isCMField_sup_of_totallyReal_imaginaryQuadratic BaseChangeAndInduction.QuadraticRadicalTower.tr_bot (show ImaginaryQuadratic (IntermediateField.adjoin ℚ {δ}) from ⟨m, δ, m0, hδ, rfl⟩)).2
  rwa [bot_sup_eq] at h

theorem cmImag [NumberField k] [IsCMField k] [NumberField (Kd k δ)] {m : ℕ} (m0 : 0 < m) (hδ : δ ^ 2 = -(m : Qb)) :
    IsCMField (Kd k δ) := by
  have := fd_adjoin δ
  have := nf (IntermediateField.adjoin ℚ {δ})
  have := cmAdj m0 hδ
  have : NumberField (IntermediateField.adjoin ℚ {δ} ⊔ k : Fld) := ‹NumberField (Kd k δ)›
  exact AutomorphicTensorProduct.isCMField_sup _ k

theorem unrImag [NumberField k] [IsCMField k] [NumberField (Kd k δ)] [IsCMField (Kd k δ)] {m t A : ℕ} (m0 : 0 < m)
    (hm : m + 1 = 4 * t) (hδ : δ ^ 2 = -(m : Qb)) (hA : ∀ P : Ideal Zb, P.IsMaximal → (A : Zb) ∉ P → Ine P ≤ Gal k)
    (hAm : ∀ P : Ideal Zb, P.IsMaximal → (m : Zb) ∈ P → (A : Zb) ∉ P) : AutomorphicTensorProduct.IsUnramifiedCMField (Kd k δ) := by
  rw [AutomorphicTensorProduct.GrunwaldSplitAuxiliaryPlaces.isUnramifiedCMField_iff_inertia_le (Kd k δ)]
  rintro P hP g ⟨gi, gp⟩
  by_contra gn
  have := hP
  obtain ⟨c, hc⟩ := AutomorphicRepresentationsGL.La.exists_complexConjugation₂
  have cg : ∀ a : Kd k δ, g (a : Qb) = c a := fun a => (AutomorphicTensorProduct.GrunwaldSplitAuxiliaryPlaces.conj_eq _ gp gn a).trans (AutomorphicRepresentationsGL.La.cc_eq hc _)
  have d0 := ne_zero_of_sq m0.ne' hδ
  have gd : g δ = -δ := (cg ⟨δ, mem_Kd'⟩).trans (imag hc m0 hδ)
  have hmP := SquareRootSplitting.over_m hm hδ gi (fun h => d0 (eq_of_neg (h.symm.trans gd)))
  have gk := hA P hP (hAm P hP hmP) gi
  refine IsCMField.complexConj_ne_one k (AlgEquiv.ext fun a => Subtype.ext ?_)
  rw [AutomorphicRepresentationsGL.La.cc_eq hc a]
  exact ((cg ⟨a, le_quadraticCompositum a.2⟩).symm.trans (mem_Gal.1 gk a a.2))

end UnitaryTraceFormula.SquareRootSplitting

namespace UnitaryTraceFormula
open CharactersWithLocalConditions AutomorphyLiftingStatement SquareRootSplitting

theorem qF : QuadraticStepExistence := by
  intro k _ _
  obtain ⟨A, A0, hA⟩ := TotallyRealFunctoriality.V4.exists_A k
  have pos : ∀ R : Finset ℕ, 2 ≤ 8 * (∏ r ∈ R.filter Nat.Prime, r) * A := fun R => by
    have h1 : 0 < ∏ r ∈ R.filter Nat.Prime, r := Finset.prod_pos fun r hr => (Finset.mem_filter.1 hr).2.pos
    have h2 := Nat.mul_pos h1 A0
    nlinarith
  have mT : ∀ {T : Finset ℕ} {m : ℕ}, T.sup id < m → m ∉ T := fun h c => by
    have := Finset.le_sup (f := id) c
    simp only [id] at this
    omega
  refine ⟨fun R T X fx go hu => ?_, ∅, fun R T X _ fx go => ?_⟩
  · have := fx
    obtain ⟨m, mp, hn, hd, δ, hδ, hout⟩ := exists_m X _ (T.sup id) (pos R) 1 (.inl rfl)
    have hδ' : δ ^ 2 = (m : Qb) := by rw [hδ]; simp
    have := fdK (k := k) (δ := δ)
    have nK := nf (Kd k δ)
    have cK := cmReal (k := k) mp.pos hδ'
    obtain ⟨η, q⟩ := qs (.inl rfl) mp hδ (mT hn) go.1 hout hA hd
    exact ⟨Kd k δ, nK, cK, m, δ, η, q, unrReal mp.pos hδ' hu⟩
  · have := fx
    obtain ⟨m, mp, hn, hd, δ, hδ, hout⟩ := exists_m X _ (T.sup id) (pos R) (-1) (.inr rfl)
    have hδ' : δ ^ 2 = -(m : Qb) := by rw [hδ]; simp
    have := fdK (k := k) (δ := δ)
    have nK := nf (Kd k δ)
    have cK := cmImag (k := k) mp.pos hδ'
    obtain ⟨η, q⟩ := qs (.inr rfl) mp hδ (mT hn) go.1 hout hA hd
    obtain ⟨j, hj⟩ : (8 : ℤ) ∣ 1 - (-1) * m := Dvd.dvd.trans ⟨(∏ r ∈ R.filter Nat.Prime, (r : ℤ)) * A, by push_cast; ring⟩ hd
    have h7 : m % 8 = 7 := by omega
    have hAm : ∀ P : Ideal Zb, P.IsMaximal → (m : Zb) ∈ P → (A : Zb) ∉ P := fun P hP hmP h => by
      obtain ⟨t, ht⟩ : (A : ℤ) ∣ 1 - (-1) * m :=
        Dvd.dvd.trans ⟨8 * (∏ r ∈ R.filter Nat.Prime, (r : ℤ)), by push_cast; ring⟩ hd
      have e1 : (1 : Zb) = -(m : Zb) + (A : Zb) * t := by
        have := congrArg (Int.cast : ℤ → Zb) ht
        push_cast at this
        linear_combination this
      have : (1 : Zb) ∈ P := e1 ▸ P.add_mem (P.neg_mem hmP) (P.mul_mem_right _ h)
      exact hP.ne_top ((Ideal.eq_top_iff_one _).2 this)
    exact ⟨Kd k δ, nK, cK, m, δ, η, q, h7, unrImag mp.pos (t := (m + 1) / 4) (by omega) hδ' hA hAm⟩

end UnitaryTraceFormula
end
end
