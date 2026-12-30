import Gln.Functoriality.SmallRank.EllipticCurves.GaloisImage.ImaginaryQuadraticHeckeCharacter
import Gln.Functoriality.SmallRank.NumberFields.CharactersWithLocalConditions.InductiveStep
section
open WeierstrassCurve CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain
open scoped Classical Matrix Pointwise
noncomputable section
namespace EllipticTateModule.ResidualFullImage
variable {l : ℕ} [Fact l.Prime]

theorem nat_bound {P : Ideal Zb} (hP : P.IsMaximal) : ∃ b : ℕ, ∀ l : ℕ, l.Prime → b < l → (l : Zb) ∉ P := by
  by_cases h : ∃ p : ℕ, p.Prime ∧ (p : Zb) ∈ P
  · obtain ⟨p, hp, hm⟩ := h
    refine ⟨p, fun l hl hb hl' => hP.ne_top ((Ideal.eq_top_iff_one _).2 ?_)⟩
    have c : IsCoprime (l : ℤ) (p : ℤ) := Nat.isCoprime_iff_coprime.2
      ((Nat.coprime_primes hl hp).2 hb.ne')
    obtain ⟨u, v, e⟩ := c.map (Int.castRingHom Zb)
    rw [← e]
    simp only [eq_intCast, Int.cast_natCast]
    exact P.add_mem (P.mul_mem_left _ hl') (P.mul_mem_left _ hm)
  · exact ⟨0, fun l hl _ hm => h ⟨l, hl, hm⟩⟩

theorem r_one {H : Subgroup G} {r : G → GL (Fin 2) (ZMod l)} (h : IsHom H r) : r 1 = 1 := by
  have := h 1 (one_mem _) 1 (one_mem _)
  rw [mul_one] at this
  exact left_eq_mul.1 this

theorem exK {k : Fld} {W : WeierstrassCurve Qb} {B : Finset ℕ} {r : G → GL (Fin 2) (ZMod l)}
    (pk : ResidualRepBasisProperties k W r) (hfd : FiniteDimensional ℚ k) (hsp : SplC l k) (h5 : 5 < l)
    (hgood : ∀ P : Ideal Zb, P.IsMaximal → Off B P → ∃ a, GoodAt k W P a)
    (hcy : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → ∀ d : (ZMod l)ˣ, ∃ g ∈ Ine P, um l (ez l g) = d)
    (hda : ∀ g ∈ Gal k, dg (r g).val ∨ ad (r g).val) (hne : ∃ g ∈ Gal k, ¬ dg (r g).val) :
    ∃ K : Fld, FiniteDimensional ℚ K ∧ k ≤ K ∧ k.relfinrank K = 2 ∧
      (∀ P : Ideal Zb, P.IsMaximal → Off B P → Ine P ⊓ Gal k ≤ Gal K) ∧
      ∀ g ∈ Gal k, g ∉ Gal K → ad (r g).val := by
  have hm : ∀ x ∈ Gal k, ∀ y ∈ Gal k, (r (x * y)).val = (r x).val * (r y).val := fun x hx y hy => by
    rw [pk.hom x hx y hy]; rfl
  have one : dg (1 : Matrix (Fin 2) (Fin 2) (ZMod l)) := by simp [dg]
  let H : Subgroup G :=
    { carrier := {g | g ∈ Gal k ∧ dg (r g).val}
      mul_mem' := fun {a b} x y => ⟨mul_mem x.1 y.1, by rw [hm a x.1 b y.1]; exact diagonal_mul_diagonal_isDiagonal x.2 y.2⟩
      one_mem' := ⟨one_mem _, by rw [r_one pk.hom]; exact one⟩
      inv_mem' := fun {a} x => ⟨inv_mem x.1, (hda _ (inv_mem x.1)).resolve_right fun y => by
        have := diagonal_mul_antidiagonal x.2 y
        rw [← hm a x.1 _ (inv_mem x.1), mul_inv_cancel, r_one pk.hom] at this
        exact not_both 1 one this⟩ }
  have hH : ∀ g, g ∈ H ↔ g ∈ Gal k ∧ dg (r g).val := fun g => Iff.rfl
  obtain ⟨N, hN, hr⟩ := pk.fz
  have : FiniteDimensional ℚ (N ⊔ k : Fld) := IntermediateField.finiteDimensional_sup _ _
  obtain ⟨K, hK, e⟩ := fld_of_sub (N := N ⊔ k) H this fun g hg => by
    have g1 : g ∈ Gal k := Gal_anti le_sup_right hg
    refine ⟨g1, ?_⟩
    rw [hr g ⟨g1, Gal_anti le_sup_left hg⟩]; exact one
  have hle : k ≤ K := fun x hx => mem_of_fixed fun g hg => mem_Gal.1 (e.le hg).1 x hx
  have hmem : ∀ g, g ∈ Gal K ↔ g ∈ Gal k ∧ dg (r g).val := fun g => by rw [e]; rfl
  have hKad : ∀ g ∈ Gal k, g ∉ Gal K → ad (r g).val := fun g hg h =>
    (hda g hg).resolve_left fun d => h ((hmem g).2 ⟨hg, d⟩)
  refine ⟨K, hK, hle, ?_, ?_, hKad⟩
  · obtain ⟨g0, h0, h1⟩ := hne
    have a0 := (hda g0 h0).resolve_left h1
    rw [(relfinrank_eq hle).1]
    refine Subgroup.index_eq_two_iff.2 ⟨⟨g0, h0⟩, fun b => ?_⟩
    simp only [Subgroup.mem_subgroupOf, Subgroup.coe_mul]
    rw [hmem, hmem]
    rcases hda b b.2 with d | d
    · refine .inr ⟨⟨b.2, d⟩, fun h => ?_⟩
      have := diagonal_mul_antidiagonal d a0
      rw [← hm _ b.2 _ h0] at this
      exact not_both _ h.2 this
    · refine .inl ⟨⟨mul_mem b.2 h0, ?_⟩, fun h => not_both _ h.2 d⟩
      rw [hm _ b.2 _ h0]; exact ad_mul d a0
  · intro P hP ho g hg
    by_cases hl : (l : Zb) ∈ P
    · by_contra hn
      have hI : Ine P ≤ Gal k := (Ine_le_Dec P).trans (hsp P hP hl)
      have a0 := hKad g hg.2 hn
      have two : (2 : ZMod l) ≠ 0 := fun z => by
        have := (ZMod.natCast_eq_zero_iff 2 l).1 (by exact_mod_cast z)
        have := Nat.le_of_dvd (by norm_num) this
        omega
      have three : (3 : ZMod l) ≠ 0 := fun z => by
        have := (ZMod.natCast_eq_zero_iff 3 l).1 (by exact_mod_cast z)
        have := Nat.le_of_dvd (by norm_num) this
        omega
      obtain ⟨y, hy, ey⟩ := hcy P hP hl (Units.mk0 2 two)
      have hyk := hI hy
      have ty := pk.tr P hP hl y ⟨hy, hyk⟩
      have dy := pk.det y hyk
      rw [ey] at ty dy
      have dy' : ¬ ad (r y).val := fun h => three (by
        rw [Matrix.trace_fin_two, h.1, h.2] at ty
        simp only [Units.val_mk0] at ty
        linear_combination -ty)
      have d0 := (hda y hyk).resolve_right dy'
      have tg := pk.tr P hP hl g hg
      rw [← pk.det g hg.2, Matrix.trace_fin_two, a0.1, a0.2] at tg
      have a1 := ad_mul' a0 d0
      have t2 := pk.tr P hP hl _ ⟨mul_mem hg.1 hy, mul_mem hg.2 hyk⟩
      rw [← pk.det _ (mul_mem hg.2 hyk), hm _ hg.2 _ hyk, Matrix.det_mul, ← hm _ hg.2 _ hyk,
        Matrix.trace_fin_two, hm _ hg.2 _ hyk, a1.1, a1.2, dy] at t2
      simp only [Units.val_mk0] at t2
      have : (1 : ZMod l) = 0 := by linear_combination t2 - 2 * tg
      exact one_ne_zero this
    · obtain ⟨a, ha⟩ := hgood P hP ho
      refine (hmem g).2 ⟨hg.2, ?_⟩
      rw [pk.unr P a hP ha hl g hg]; exact one

theorem dihedral_quadratic_field_false_of_lt (hI : T.AbelianInertiaImages) {k K : Fld} {W : WeierstrassCurve Qb} {B : Finset ℕ}
    (hfd : FiniteDimensional ℚ k) (hD : ¬ IsDihedralCurve k W)
    (hgood : ∀ P : Ideal Zb, P.IsMaximal → Off B P → ∃ a, GoodAt k W P a)
    (hK : FiniteDimensional ℚ K) (hle : k ≤ K) (h2 : k.relfinrank K = 2) :
    ∃ b : ℕ, ∀ (l : ℕ) [Fact l.Prime] (r : G → GL (Fin 2) (ZMod l)), b < l → ResidualRepBasisProperties k W r →
      (∀ P : Ideal Zb, P.IsMaximal → Off B P → Ine P ⊓ Gal k ≤ Gal K) →
      (∀ g ∈ Gal k, g ∉ Gal K → ad (r g).val) → False := by
  have : ∃ P : Ideal Zb, P.IsMaximal ∧ Off B P ∧ ¬ loc k P ≤ Gal K ∧ ¬ GoodAt k W P 0 := by
    by_contra hn
    simp only [not_exists, not_and, not_not] at hn
    exact hD ⟨K, hle, h2, B, fun P a b c => hn P a b c⟩
  obtain ⟨P, hP, ho, hnl, h0⟩ := this
  obtain ⟨a, ha⟩ := hgood P hP ho
  have a0 : a ≠ 0 := fun e => h0 (e ▸ ha)
  obtain ⟨b, hb⟩ := nat_bound hP
  refine ⟨max b a.natAbs, fun l _ r hl pk hu had => ?_⟩
  have hlP := hb l Fact.out (lt_of_le_of_lt (le_max_left _ _) hl)
  obtain ⟨g, hg, hgK⟩ := SetLike.not_le_iff_exists.1 hnl
  obtain ⟨φ, hφ⟩ := hI.2.2.1 k P hfd hP
  obtain ⟨-, h4⟩ := hI.2.2.2 k K P φ hfd hK hP hφ
  obtain ⟨m, i, h, hi, hh, rfl⟩ := h4 g hg
  have hφK : φ ∉ Gal K := fun hc =>
    hgK (mul_mem (mul_mem (pow_mem hc m) (hu P hP ho hi)) hh)
  have := had φ hφ.1 hφK
  have t := (pk.fr P a φ hP ha hlP hφ).1
  rw [Matrix.trace_fin_two, this.1, this.2] at t
  have d := (ZMod.intCast_zmod_eq_zero_iff_dvd a l).1 (by simpa using t.symm)
  have := Nat.le_of_dvd (Int.natAbs_pos.2 a0) (Int.natAbs_dvd_natAbs.2 d)
  simp at this
  have := lt_of_le_of_lt (le_max_right b a.natAbs) hl
  omega
end EllipticTateModule.ResidualFullImage
end
end
section
open WeierstrassCurve CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain
open scoped Classical Matrix Pointwise nonZeroDivisors
noncomputable section
namespace EllipticTateModule.ResidualFullImage
variable {l : ℕ} [Fact l.Prime]

theorem prime_uniq {P : Ideal Zb} (hP : P.IsMaximal) {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (h : (p : Zb) ∈ P) (h' : (q : Zb) ∈ P) : p = q := by
  by_contra hne
  refine hP.ne_top ((Ideal.eq_top_iff_one _).2 ?_)
  have c : IsCoprime (p : ℤ) (q : ℤ) := Nat.isCoprime_iff_coprime.2 ((Nat.coprime_primes hp hq).2 hne)
  obtain ⟨u, v, e⟩ := c.map (Int.castRingHom Zb)
  rw [← e]
  simp only [eq_intCast, Int.cast_natCast]
  exact P.add_mem (P.mul_mem_left _ h) (P.mul_mem_left _ h')

theorem off_big {B : Finset ℕ} {P : Ideal Zb} (hP : P.IsMaximal) {p : ℕ} (hp : p.Prime)
    (h : (p : Zb) ∈ P) (hb : B.sup id < p) : Off B P := fun q hq hqp hm => by
  have := prime_uniq hP hp hqp h hm
  have := Finset.le_sup (f := id) hq
  simp only [id] at this
  omega

theorem principal (k : Fld) (hk : FiniteDimensional ℚ k) (I : Ideal (𝓞 k)) (hI : I ≠ ⊥) :
    ∃ (h : ℕ) (π : 𝓞 k), 0 < h ∧ Ideal.span {π} = I ^ h := by
  have : NumberField k := { to_charZero := inferInstance, to_finiteDimensional := hk }
  let J : (Ideal (𝓞 k))⁰ := ⟨I, mem_nonZeroDivisors_of_ne_zero hI⟩
  have e : ClassGroup.mk0 (J ^ orderOf (ClassGroup.mk0 J)) = 1 := by
    rw [map_pow, pow_orderOf_eq_one]
  obtain ⟨π, hπ⟩ := ((ClassGroup.mk0_eq_one_iff (J ^ orderOf (ClassGroup.mk0 J)).2).1 e).principal
  exact ⟨_, π, orderOf_pos _, hπ.symm⟩

theorem um_surjective (d : (ZMod l)ˣ) : ∃ u, um l u = d := by
  obtain ⟨x, hx⟩ := ZMod.ringHom_surjective (PadicInt.toZMod (p := l)) (d : ZMod l)
  have : IsUnit x := by
    by_contra h
    have h1 : x ∈ IsLocalRing.maximalIdeal ℤ_[l] := h
    rw [← PadicInt.ker_toZMod, RingHom.mem_ker, hx] at h1
    exact d.ne_zero h1
  obtain ⟨u, rfl⟩ := this
  exact ⟨u, Units.ext hx⟩

theorem reductionMod_val (ρ : Rep 2 ℤ_[l]) (g : G) : (md ρ g).val = (ρ g).val.map PadicInt.toZMod := rfl
theorem trace_md (ρ : Rep 2 ℤ_[l]) (g : G) : (md ρ g).val.trace = PadicInt.toZMod (ρ g).val.trace := by
  simp [reductionMod_val, Matrix.trace_fin_two]
theorem det_md₂ (ρ : Rep 2 ℤ_[l]) (g : G) : (md ρ g).val.det = PadicInt.toZMod (ρ g).val.det := by
  simp [reductionMod_val, Matrix.det_fin_two]
theorem trace_conj_zmod (Z x : GL (Fin 2) (ZMod l)) : (Z * x * Z⁻¹).val.trace = x.val.trace :=
  Matrix.trace_units_conj Z x.val
theorem det_conj_zmod (Z x : GL (Fin 2) (ZMod l)) : (Z * x * Z⁻¹).val.det = x.val.det :=
  Matrix.det_units_conj Z x.val

theorem residualRepBasisProperties_of_ordinary (hX : T.TateModuleExistence) (hT : T.TateModuleGoodReduction) (hD : T.TateDeterminantCyclotomic) (hO : T.OrdinaryUnramifiedQuotient) {k : Fld} {W : WeierstrassCurve Qb}
    (ov : IsEllipticCurveOver k W) {e : ℕ → Fin 2 → Pt W} {ρ : Rep 2 ℤ_[l]} (ht : Tate k W e ρ)
    (hord : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → ∃ a, GoodAt k W P a ∧ ¬ (l : ℤ) ∣ a)
    (Z : GL (Fin 2) (ZMod l)) : ResidualRepBasisProperties k W fun g => Z * md ρ g * Z⁻¹ := by
  obtain ⟨-, -, -, hn, hl⟩ := hX k W ov
  obtain ⟨hh, -, hker, -⟩ := (hl l).2 e ρ ht
  have hm : IsHom (Gal k) (md ρ) := fun a ha b hb => by
    show Matrix.GeneralLinearGroup.map _ _ = _
    rw [hh a ha b hb]; exact map_mul _ _ _
  have one : ∀ g, ρ g = 1 → md ρ g = 1 := fun g h => by
    show Matrix.GeneralLinearGroup.map _ _ = 1
    rw [h, map_one]
  have cj1 : ∀ x : GL (Fin 2) (ZMod l), x = 1 → Z * x * Z⁻¹ = 1 := by rintro _ rfl; simp
  have l0 : l ^ 1 ≠ 0 := pow_ne_zero _ (Fact.out : l.Prime).ne_zero
  refine ⟨fun a ha b hb => ?_, ⟨tf k W (l ^ 1), (hn _ l0).1, fun g hg => ?_⟩,
    fun P a hP ha hlP g hg => cj1 _ (one _ ((hT l k W e ρ P a ov ht hP ha hlP).1 g hg)),
    fun P a φ hP ha hlP hφ => ?_, fun g hg => ?_, fun P hP hlP g hg => ?_⟩
  · show Z * md ρ (a * b) * Z⁻¹ = Z * md ρ a * Z⁻¹ * (Z * md ρ b * Z⁻¹)
    rw [hm a ha b hb]; group
  · refine cj1 _ (Units.ext (Matrix.ext fun i j => ?_))
    obtain ⟨c, hc⟩ := (hker 1 g hg.1).1 hg.2 i j
    have h0 : PadicInt.toZMod (((ρ g).val - 1) i j) = 0 := by rw [hc]; simp
    rw [Matrix.sub_apply, map_sub, sub_eq_zero] at h0
    rw [reductionMod_val, Matrix.map_apply, h0]
    by_cases e : i = j
    · subst e; simp
    · simp [e]
  · obtain ⟨f1, f2, -⟩ := (hT l k W e ρ P a ov ht hP ha hlP).2 φ hφ
    simp only [trace_conj_zmod, det_conj_zmod, trace_md, det_md₂, f1, f2]
    simp
  · show (Z * md ρ g * Z⁻¹).val.det = _
    rw [det_conj_zmod, det_md₂, hD l k W e ρ ov ht g hg]; rfl
  · obtain ⟨a, ha, hna⟩ := hord P hP hlP
    obtain ⟨X, x1, x2, -⟩ := hO l k W e ρ P a ov ht hP ha hlP hna
    have y1 := x1 g ⟨Ine_le_Dec P hg.1, hg.2⟩
    have y2 := x2 g hg
    have t : (ρ g).val.trace = (ρ g).val.det + 1 := by
      rw [← Matrix.trace_units_conj X, ← Matrix.det_units_conj X,
        show X.val * (ρ g).val * X⁻¹.val = (X * ρ g * X⁻¹).val from rfl, Matrix.trace_fin_two,
        Matrix.det_fin_two, y1, y2]
      ring
    show (Z * md ρ g * Z⁻¹).val.trace = _
    rw [trace_conj_zmod, trace_md, t, map_add, hD l k W e ρ ov ht g hg.2, map_one]; rfl
end EllipticTateModule.ResidualFullImage
end
end
section
open WeierstrassCurve CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain
open scoped Classical Matrix Pointwise
noncomputable section
namespace EllipticTateModule
namespace ResidualFullImage
variable {l : ℕ} [Fact l.Prime]

theorem fin_fld (L : Fld) (hL : FiniteDimensional ℚ L) : {K : Fld | K ≤ L}.Finite := by
  have : Finite (IntermediateField ℚ L) :=
    (Field.exists_primitive_element_iff_finite_intermediateField ℚ L).1
      ⟨Algebra.IsAlgebraic.of_finite ℚ L, Field.exists_primitive_element ℚ L⟩
  refine (Set.finite_range fun K : IntermediateField ℚ L => IntermediateField.lift K).subset fun K hK => ?_
  exact ⟨IntermediateField.restrict hK, IntermediateField.lift_restrict hK⟩

theorem full_of (hD : T.TateDeterminantCyclotomic) {k : Fld} {W : WeierstrassCurve Qb} {e : ℕ → Fin 2 → Pt W}
    {ρ : Rep 2 ℤ_[l]} (ov : IsEllipticCurveOver k W) (ht : Tate k W e ρ) {Z : GL (Fin 2) (ZMod l)}
    (h : ∀ s : GL (Fin 2) (ZMod l), s.val.det = 1 → ∃ g ∈ Gal k, Z * md ρ g * Z⁻¹ = s) : Full k ρ := by
  intro s hs
  obtain ⟨g, hg, e1⟩ := h (Z * s * Z⁻¹) (by rw [det_conj_zmod, hs])
  have e2 : md ρ g = s := by
    have := mul_right_cancel (mul_left_cancel (a := Z) (by
      rw [← mul_assoc, ← mul_assoc]; exact e1) : md ρ g * Z⁻¹ = s * Z⁻¹)
    exact this
  refine ⟨g, ⟨hg, mem_Gal_cyc.2 fun z hz => ?_⟩, e2⟩
  have d : (modCyclotomicCharacter l g : ZMod l) = 1 := by
    have := det_md₂ ρ g
    rw [e2, hs, hD l k W e ρ ov ht g hg] at this
    exact this.symm
  rw [modCyclotomicCharacter_spec₂ g hz, d, ZMod.val_one, pow_one]

def img {k : Fld} {r : G → GL (Fin 2) (ZMod l)} (h : IsHom (Gal k) r) : Subgroup (GL (Fin 2) (ZMod l)) where
  carrier := r '' (Gal k : Subgroup G)
  mul_mem' := by
    rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨a * b, mul_mem ha hb, h a ha b hb⟩
  one_mem' := ⟨1, one_mem _, r_one h⟩
  inv_mem' := by
    rintro _ ⟨a, ha, rfl⟩
    exact ⟨a⁻¹, inv_mem ha, eq_inv_of_mul_eq_one_left (by
      rw [← h _ (inv_mem ha) _ ha, inv_mul_cancel, r_one h])⟩

end ResidualFullImage
open ResidualFullImage

theorem big (hCh : CharactersWithLocalConditions.Chebotarev) (hH : AutomorphyLiftingStatement.Hermite) (hX : T.TateModuleExistence) (hB : T.GoodReductionBasics) (hT : T.TateModuleGoodReduction)
    (hD : T.TateDeterminantCyclotomic) (hO : T.OrdinaryUnramifiedQuotient) (h5 : T.FiveTorsionSplitOrdinary) (hR : T.CyclotomicPowerReciprocity) (hI : T.AbelianInertiaImages) (hS : T.SplitPrimesBoundedPPart) (hK : T.HalfCartanSubgroups) :
    T.EllipticBigImage₃ := by
  intro k N W b hTR ov hnD hN
  have hfd := hTR.1
  have : NumberField k := { to_charZero := inferInstance, to_finiteDimensional := hfd }
  obtain ⟨⟨B, hgood⟩, -⟩ := hB k W ov
  have h5f : FiniteDimensional ℚ (tf k W 5) := ((hX k W ov).2.2.2.1 5 (by norm_num)).1
  obtain ⟨c0, hc0⟩ := hS.1 (tf k W 5) ∅ h5f
  obtain ⟨p, hp, hpb, hpS, -⟩ := hc0 (5 + B.sup id)
  obtain ⟨P₀, hP₀, hpP⟩ := exists_over hp
  obtain ⟨a, ha⟩ := hgood P₀ hP₀ (off_big hP₀ hp hpP (by omega))
  obtain ⟨hq, hna, hlt⟩ := h5 k W p P₀ a ov hp (by omega) hpS hP₀ hpP ha
  have hne : P₀.under (𝓞 k) ≠ ⊥ := fun e => by
    have : (p : 𝓞 k) ∈ P₀.under (𝓞 k) := by
      rw [Ideal.under_def, Ideal.mem_comap, map_natCast]; exact hpP
    rw [e, Ideal.mem_bot] at this
    exact hp.ne_zero (by exact_mod_cast this)
  obtain ⟨h, π, h0, hspan⟩ := principal k hfd _ hne
  have hNf : FiniteDimensional ℚ (N ⊔ tf k W 5 : Fld) := IntermediateField.finiteDimensional_sup _ _
  obtain ⟨c, hc⟩ := hS.1 (N ⊔ tf k W 5) B hNf
  obtain ⟨M, M0, hMB⟩ := bound k hfd B c
  have hm0 : 0 < 2 * M * h := by positivity
  obtain ⟨s, hs, hL⟩ := lucas a p (Nat.prime_iff_prime_int.1 hp) hna hlt (2 * M * h) hm0
  obtain ⟨ba, hba⟩ := avoid k hTR π (2 * M) s ((p : ℤ) ^ (2 * M * h)) hs
  obtain ⟨C, hC⟩ := hK
  obtain ⟨NK, hNK, hher⟩ := hH k B 2 hfd
  have hb : ∀ K : Fld, ∃ b' : ℕ, K ≤ NK → k ≤ K → k.relfinrank K = 2 →
      ∀ (l : ℕ) [Fact l.Prime] (r : G → GL (Fin 2) (ZMod l)), b' < l → ResidualRepBasisProperties k W r →
      (∀ P : Ideal Zb, P.IsMaximal → Off B P → Ine P ⊓ Gal k ≤ Gal K) →
      (∀ g ∈ Gal k, g ∉ Gal K → ad (r g).val) → False := fun K => by
    by_cases h : K ≤ NK ∧ k ≤ K ∧ k.relfinrank K = 2
    · have fK : FiniteDimensional ℚ K := Module.Finite.of_injective
        (IntermediateField.inclusion h.1).toLinearMap (IntermediateField.inclusion h.1).injective
      obtain ⟨b', hb'⟩ := dihedral_quadratic_field_false_of_lt hI hfd hnD hgood fK h.2.1 h.2.2
      exact ⟨b', fun _ _ _ => hb'⟩
    · exact ⟨0, fun a1 a2 a3 => (h ⟨a1, a2, a3⟩).elim⟩
  choose bK hbK using hb
  obtain ⟨bm, hbm⟩ := ((fin_fld NK hNK).image bK).bddAbove
  obtain ⟨b0, hb0⟩ := nat_bound hP₀
  obtain ⟨l, hl, hlb, hsp, hcl⟩ := hc (b + 5 + B.sup id + ba + C + bm + b0)
  have : Fact l.Prime := ⟨hl⟩
  have hsp5 : SplC l (tf k W 5) := fun P a b => (hsp P a b).trans (Gal_anti le_sup_right)
  have hspN : SplC l N := fun P a b => (hsp P a b).trans (Gal_anti le_sup_left)
  have hspk : SplC l k := fun P a b => (hsp5 P a b).trans (Gal_anti le_sup_left)
  have hord : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → ∃ a, GoodAt k W P a ∧ ¬ (l : ℤ) ∣ a := by
    intro P hP hlP
    obtain ⟨a, ha⟩ := hgood P hP (off_big hP hl hlP (by omega))
    exact ⟨a, ha, (h5 k W l P a ov hl (by omega) hsp5 hP hlP ha).2.1⟩
  refine ⟨l, ‹_›, by omega, hspN, hord, fun e ρ ht => ?_⟩
  obtain ⟨P, hP, hlP⟩ := exists_over hl
  obtain ⟨a1, ha1, hna1⟩ := hord P hP hlP
  obtain ⟨X, x1, x2, -⟩ := hO l k W e ρ P a1 ov ht hP ha1 hlP hna1
  let Z := Matrix.GeneralLinearGroup.map (PadicInt.toZMod (p := l)) X
  have pk := residualRepBasisProperties_of_ordinary hX hT hD hO ov ht hord Z
  have hv : ∀ g, (Z * md ρ g * Z⁻¹).val = (X * ρ g * X⁻¹).val.map PadicInt.toZMod := fun g => by
    have : Z * md ρ g * Z⁻¹ = Matrix.GeneralLinearGroup.map (PadicInt.toZMod (p := l)) (X * ρ g * X⁻¹) := by
      rw [map_mul, map_mul, map_inv]; rfl
    rw [this]; rfl
  have hcy : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → ∀ d : (ZMod l)ˣ, ∃ g ∈ Ine P, um l (ez l g) = d := by
    intro P hP hlP d
    obtain ⟨u, hu⟩ := um_surjective d
    obtain ⟨g, hg, e⟩ := hI.2.1 l P hP hlP u
    exact ⟨g, hg, by rw [show ez l g = u from e]; exact hu⟩
  have half : ∀ d : (ZMod l)ˣ, ∃ h ∈ img pk.hom, h.val 1 0 = 0 ∧ h.val 1 1 = 1 ∧ h.val 0 0 = d := by
    intro d
    obtain ⟨g, hg, e⟩ := hcy P hP hlP d
    have hk : g ∈ Gal k := (Ine_le_Dec P).trans (hspk P hP hlP) hg
    have v10 : (Z * md ρ g * Z⁻¹).val 1 0 = 0 := by
      rw [hv, Matrix.map_apply, x1 g ⟨Ine_le_Dec P hg, hk⟩, map_zero]
    have v11 : (Z * md ρ g * Z⁻¹).val 1 1 = 1 := by
      rw [hv, Matrix.map_apply, x2 g ⟨hg, hk⟩, map_one]
    have dd := pk.det g hk
    rw [e, Matrix.det_fin_two, v10, v11] at dd
    exact ⟨_, ⟨g, hk, rfl⟩, v10, v11, by simpa using dd⟩
  rcases (hC l (img pk.hom) (by omega)).1 half with hi | ⟨X', hX'⟩
  · exact full_of hD ov ht (Z := Z) fun s hs => by
      obtain ⟨g, hg, e⟩ := hi s hs
      exact ⟨g, hg, e⟩
  exfalso
  have pk' := residualRepBasisProperties_of_ordinary hX hT hD hO ov ht hord (X' * Z)
  let r' : G → GL (Fin 2) (ZMod l) := fun g => X' * Z * md ρ g * (X' * Z)⁻¹
  have hr' : ∀ g, r' g = X' * (Z * md ρ g * Z⁻¹) * X'⁻¹ := fun g => by
    simp only [r', mul_inv_rev, mul_assoc]
  have nB : ¬ ∀ g ∈ Gal k, (r' g).val 1 0 = 0 :=
    noB pk' hI hR hfd hspk rfl hP₀ ha (hb0 l hl (by omega)) hq hspan hL (hba l (by omega)) hgood hMB
      (fun p' h1 h2 => hcl p' h1 h2)
  rcases hX' with st | dd
  · exact nB fun g hg => by
      rw [hr']; exact st _ ⟨g, hg, rfl⟩
  · have hda : ∀ g ∈ Gal k, dg (r' g).val ∨ ad (r' g).val := fun g hg => by
      rw [hr']; exact (dd _ ⟨g, hg, rfl⟩).imp And.symm id
    have hne : ∃ g ∈ Gal k, ¬ dg (r' g).val := by
      by_contra hn
      simp only [not_exists, not_and, not_not] at hn
      exact nB fun g hg => (hn g hg).2
    obtain ⟨K, fK, hkK, h2, hun, had⟩ := exK pk' hfd hspk (by omega) hgood hcy hda hne
    have hKN : K ≤ NK := hher K fK hkK h2.le hun
    have := hbm (Set.mem_image_of_mem bK hKN)
    exact hbK K hKN hkK h2 l r' (by omega) pk' hun had

end EllipticTateModule
end
end
