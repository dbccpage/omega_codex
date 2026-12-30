import Gln.Functoriality.SmallRank.Adeles.UnitarySimilitudeGroup.Valuations
import Gln.Functoriality.SmallRank.Adeles.UnitarySimilitudeGroup.SimilitudeFactor
import Gln.Functoriality.SmallRank.Adeles.UnitarySimilitudeGroup.OppositePlaces
import Gln.Functoriality.SmallRank.Algebra.CentralSimpleAlgebras.ReducedNormAbsoluteValue
section
open scoped NumberField TensorProduct Classical Topology
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Filter UnitarySimilitudeShimura.Ex
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitarySimilitudeShimura.AdelicSimilitudeGroup
variable {k : Fld} [NumberField k] [IsCMField k] {C : AdConj k}

abbrev Usq (k : Fld) [NumberField k] : Subgroup (𝓞 k)ˣ := (powMonoidHom 2 : (𝓞 k)ˣ →* (𝓞 k)ˣ).range

instance finite_units_quotient_squares : Finite ((𝓞 k)ˣ ⧸ Usq k) := by
  have : Group.FG (𝓞 k)ˣ := Group.fg_iff_monoid_fg.2 inferInstance
  refine CommGroup.finite_of_fg_isMulTorsion _ fun g => ?_
  obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective g
  refine isOfFinOrder_iff_pow_eq_one.2 ⟨2, by norm_num, ?_⟩
  rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
  exact ⟨u, rfl⟩

lemma sq_real (μ : 𝓞 k) (h : cc (μ ^ 2) = μ ^ 2) : μ ^ 2 = μ * cc μ ∨ μ ^ 2 = -(μ * cc μ) := by
  have h1 : (cc μ - μ) * (cc μ + μ) = 0 := by
    rw [show cc (μ ^ 2) = (cc μ) ^ 2 from map_pow _ _ _] at h
    linear_combination h
  rcases mul_eq_zero.1 h1 with h2 | h2
  · left; rw [sub_eq_zero.1 h2]; ring
  · right; rw [eq_neg_of_add_eq_zero_left h2]; ring

lemma val_unit (μ : (𝓞 k)ˣ) (u : Pl k) : u.valuation k ((μ : 𝓞 k) : k) = 1 := by
  rw [show ((μ : 𝓞 k) : k) = algebraMap (𝓞 k) k μ from rfl, HeightOneSpectrum.valuation_of_algebraMap]
  exact le_antisymm (HeightOneSpectrum.intValuation_le_one _ _)
    (not_lt.1 fun h' => u.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _
      ((HeightOneSpectrum.intValuation_lt_one_iff_mem _ _).1 h') μ.isUnit))

abbrev emb : kˣ →* (Ad k)ˣ := FiniteAdeleRing.unitEmbedding (𝓞 k) k

lemma conjUnits_principalIdele (b : kˣ) : C.u (emb b) = emb (Units.map (IsCMField.complexConj k).toRingEquiv.toRingHom.toMonoidHom b) :=
  Units.ext (C.ext b)

lemma vl_conj_eq_vl_cPl (f : (Ad k)ˣ) (u : Pl k) : vl u (C.u f) = vl (conjPlace k u) f := by
  have := C.val f.val (conjPlace k u)
  rw [cPl_cPl] at this
  exact this

lemma int_of_val {β : k} (h : ∀ u : Pl k, u.valuation k β = 1) : IsIntegral ℤ β :=
  (algebraMap_mem_finiteIntegralAdeles_iff β).1 fun u => by
    have : (algebraMap k (Ad k) β) u = algebraMap k (Ew k u) β := rfl
    rw [this, v_alg, h]

lemma exists_norm_eq_rat_mul_unit {y : (Ad k)ˣ} (hy : y ∈ AdelicCentre₂ C) (b : kˣ) {f : (Ad k)ˣ} (hf : ∀ v, vl v f = 1)
    (e : y = emb b * f) : ∃ (q : ℚ) (ε : (𝓞 k)ˣ), q ≠ 0 ∧ cc (ε : 𝓞 k) = ε ∧
      (b : k) * IsCMField.complexConj k b = (q : k) * ((ε : 𝓞 k) : k) := by
  obtain ⟨ν, hν⟩ := hy
  obtain ⟨q, q0, hq⟩ := exists_rat_valuation_eq_rationalFiniteAdeles_unit ν
  set b' : kˣ := Units.map (IsCMField.complexConj k).toRingEquiv.toRingHom.toMonoidHom b
  have hbb : ((b * b' : kˣ) : k) = (b : k) * IsCMField.complexConj k b := rfl
  have q0' : (q : k) ≠ 0 := by exact_mod_cast q0
  have hv : ∀ u : Pl k, u.valuation k ((b : k) * IsCMField.complexConj k b) = u.valuation k (q : k) := fun u => by
    have h1 : vl u (y * C.u y) = Valued.v ((((ν : RationalFiniteAdeles k)) : Ad k) u) := by rw [hν]; rfl
    rw [hq, e, map_mul, map_mul C.u, conjUnits_principalIdele, map_mul, map_mul, vl_conj_eq_vl_cPl, hf, hf, mul_one, mul_one,
      ← map_mul, ← map_mul, adelicValuation_unitEmbedding, hbb] at h1
    rw [h1, ← v_alg, map_ratCast (algebraMap k (Ew k u))]
  set β : k := (b : k) * IsCMField.complexConj k b / (q : k)
  have hb0 : (b : k) * IsCMField.complexConj k b ≠ 0 :=
    mul_ne_zero b.ne_zero ((map_ne_zero _).2 b.ne_zero)
  have hβ0 : β ≠ 0 := div_ne_zero hb0 q0'
  have hβ : ∀ u : Pl k, u.valuation k β = 1 := fun u => by
    simp only [β]
    rw [map_div₀, hv, div_self ((Valuation.ne_zero_iff _).2 q0')]
  have hβ' : ∀ u : Pl k, u.valuation k β⁻¹ = 1 := fun u => by rw [map_inv₀, hβ, inv_one]
  obtain ⟨t₁, ht₁⟩ : ∃ t₁ : 𝓞 k, (t₁ : k) = β := ⟨⟨_, int_of_val hβ⟩, rfl⟩
  obtain ⟨t₂, ht₂⟩ : ∃ t₂ : 𝓞 k, (t₂ : k) = β⁻¹ := ⟨⟨_, int_of_val hβ'⟩, rfl⟩
  have h12 : t₁ * t₂ = 1 := RingOfIntegers.ext (by
    change (t₁ : k) * (t₂ : k) = 1
    rw [ht₁, ht₂, mul_inv_cancel₀ hβ0])
  refine ⟨q, ⟨t₁, t₂, h12, by rw [mul_comm]; exact h12⟩, q0, ?_, ?_⟩
  · apply RingOfIntegers.ext
    change ((cc t₁ : 𝓞 k) : k) = (t₁ : k)
    rw [IsCMField.coe_ringOfIntegersComplexConj, ht₁]
    simp only [β]
    rw [map_div₀, map_mul, IsCMField.complexConj_apply_apply, map_ratCast, mul_comm (IsCMField.complexConj k _)]
  · change _ = (q : k) * (t₁ : k)
    rw [ht₁]
    simp only [β]
    field_simp
end UnitarySimilitudeShimura.AdelicSimilitudeGroup
end
end
section
open scoped NumberField TensorProduct Classical Topology
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Filter UnitarySimilitudeShimura.Ex
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitarySimilitudeShimura.AdelicSimilitudeGroup
variable {k : Fld} [NumberField k] [IsCMField k] {C : AdConj k}

lemma div_eq_div_mul_div_div {G : Type} [CommGroup G] (A A₁ x z z₁ : G) :
    z / z₁ = (A / A₁) * ((z / (A * x)) / (z₁ / (A₁ * x))) := by
  have h : ∀ (H : Type) [AddCommGroup H] (A A₁ x z z₁ : H),
      z - z₁ = (A - A₁) + ((z - (A + x)) - (z₁ - (A₁ + x))) := by intros; abel
  exact h (Additive G) A A₁ x z z₁

lemma commGroup_eq_mul_of_div_eq {G : Type} [CommGroup G] (z z' z₁ B B' f f' t m : G) (h1 : z / z₁ = B * f)
    (h2 : z' / z₁ = B' * f') (h3 : t * m = B / B') : z = z' * t * (m * (f / f')) := by
  have h : ∀ (H : Type) [AddCommGroup H] (z z' z₁ B B' f f' t m : H), z - z₁ = B + f →
      z' - z₁ = B' + f' → t + m = B - B' → z = z' + t + (m + (f - f')) := by
    intro H _ z z' z₁ B B' f f' t m h1 h2 h3
    have e1 : z = z₁ + B + f := by rw [add_assoc, ← h1]; abel
    have e2 : z' = z₁ + B' + f' := by rw [add_assoc, ← h2]; abel
    have e3 : B = B' + t + m := by rw [add_assoc, h3]; abel
    rw [e1, e2, e3]; abel
  exact h (Additive G) z z' z₁ B B' f f' t m h1 h2 h3

lemma vl_inv_eq_one (v : Pl k) {g : (Ad k)ˣ} (h : vl v g = 1) : vl v g⁻¹ = 1 := by
  have := map_mul (vl v) g⁻¹ g
  rwa [inv_mul_cancel, map_one, h, mul_one, eq_comm] at this

lemma vl_div_eq_one (v : Pl k) {g g' : (Ad k)ˣ} (h : vl v g = 1) (h' : vl v g' = 1) : vl v (g / g') = 1 := by
  rw [div_eq_mul_inv, map_mul, h, vl_inv_eq_one v h', one_mul]

lemma norm_t {B B' Bc Bc' m mc E E' q q' : k} (s : k) (h0 : B' ≠ 0) (h0c : Bc' ≠ 0) (hm : m ≠ 0) (hmc : mc ≠ 0)
    (hE' : E' ≠ 0) (hq' : q' ≠ 0) (h1 : B * Bc = q * E) (h2 : B' * Bc' = q' * E') (h3 : E = E' * m ^ 2)
    (h4 : m ^ 2 = s * (m * mc)) : (B / (B' * m)) * (Bc / (Bc' * mc)) = s * (q / q') := by
  have : (B / (B' * m)) * (Bc / (Bc' * mc)) = (B * Bc) / ((B' * Bc') * (m * mc)) := by
    field_simp
  rw [this, h1, h2, h3, h4]
  field_simp
end UnitarySimilitudeShimura.AdelicSimilitudeGroup
end
end
section
open scoped NumberField TensorProduct Classical Topology
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Filter UnitarySimilitudeShimura.Ex
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitarySimilitudeShimura.AdelicSimilitudeGroup
variable {k : Fld} [NumberField k] [IsCMField k] {C : AdConj k}

lemma tor_a : ∃ (X₀ : Finset (Ad k)ˣ) (x₀ : AdelicCentre₂ C → (Ad k)ˣ) (z₁ : AdelicCentre₂ C → AdelicCentre₂ C) (b : AdelicCentre₂ C → kˣ)
    (f : AdelicCentre₂ C → (Ad k)ˣ), (∀ z, x₀ z ∈ X₀) ∧ (∀ z z', x₀ z = x₀ z' → z₁ z = z₁ z') ∧
      (∀ z v, vl v (f z) = 1) ∧
      ∀ z : AdelicCentre₂ C, (z : (Ad k)ˣ) / (z₁ z : (Ad k)ˣ) = emb (b z) * f z := by
  obtain ⟨X₀, hX₀⟩ := ClassFieldsTheory.B.idele_fin' (E := k)
  choose x₀ hx₀ a ha using fun z : AdelicCentre₂ C => hX₀ (z : (Ad k)ˣ)
  let base : (Ad k)ˣ → AdelicCentre₂ C := fun x => if h : ∃ z, x₀ z = x then h.choose else 1
  have hbase : ∀ z, x₀ (base (x₀ z)) = x₀ z := fun z => by
    have h : ∃ z', x₀ z' = x₀ z := ⟨z, rfl⟩
    simp only [base, dif_pos h]; exact h.choose_spec
  refine ⟨X₀, x₀, fun z => base (x₀ z), fun z => a z / a (base (x₀ z)), fun z =>
    ((z : (Ad k)ˣ) / (emb (a z) * x₀ z)) / ((base (x₀ z) : (Ad k)ˣ) / (emb (a (base (x₀ z))) * x₀ z)),
    hx₀, fun z z' h => by simp only [h], fun z v => ?_, fun z => ?_⟩
  · refine vl_div_eq_one v (by rw [div_eq_mul_inv]; exact ha z v) ?_
    have := ha (base (x₀ z)) v
    rw [hbase z] at this
    rw [div_eq_mul_inv]; exact this
  · simp only [map_div]; exact div_eq_div_mul_div_div _ _ _ _ _

lemma cmp {z z' z₁ : (Ad k)ˣ} {b b' : kˣ} {f f' : (Ad k)ˣ} {q q' : ℚ} {ε ε' μ : (𝓞 k)ˣ} (q0' : q' ≠ 0)
    (hz : z / z₁ = emb b * f) (hz' : z' / z₁ = emb b' * f') (hf : ∀ v, vl v f = 1) (hf' : ∀ v, vl v f' = 1)
    (hε : cc (ε : 𝓞 k) = ε) (hε' : cc (ε' : 𝓞 k) = ε')
    (hq : (b : k) * IsCMField.complexConj k b = (q : k) * ((ε : 𝓞 k) : k))
    (hq' : (b' : k) * IsCMField.complexConj k b' = (q' : k) * ((ε' : 𝓞 k) : k)) (hμ : ε = ε' * μ ^ 2) :
    ∃ (t : kˣ) (qt : ℚ) (e : (Ad k)ˣ), (t : k) * IsCMField.complexConj k t = (qt : k) ∧
      (∀ v, vl v e = 1) ∧ z = z' * emb t * e := by
  have h1 : (ε : 𝓞 k) = (ε' : 𝓞 k) * (μ : 𝓞 k) ^ 2 := by rw [hμ]; push_cast; rfl
  have hre : cc ((μ : 𝓞 k) ^ 2) = (μ : 𝓞 k) ^ 2 := by
    have h2 : cc (ε : 𝓞 k) = cc (ε' : 𝓞 k) * cc ((μ : 𝓞 k) ^ 2) := by
      rw [h1]; exact map_mul (IsCMField.ringOfIntegersComplexConj k) _ _
    rw [hε, hε', h1] at h2
    exact (mul_left_cancel₀ ε'.ne_zero h2).symm
  set m : k := ((μ : 𝓞 k) : k) with hm
  set mc : k := IsCMField.complexConj k m with hmc
  have hcc : ((cc (μ : 𝓞 k) : 𝓞 k) : k) = mc := IsCMField.coe_ringOfIntegersComplexConj _ _
  obtain ⟨s, hs⟩ : ∃ s : ℚ, m ^ 2 = (s : k) * (m * mc) := by
    rcases sq_real (μ : 𝓞 k) hre with h | h
    · refine ⟨1, ?_⟩
      have := congrArg (algebraMap (𝓞 k) k) h
      rw [map_pow, map_mul] at this
      rw [Rat.cast_one, one_mul, ← hcc]; exact this
    · refine ⟨-1, ?_⟩
      have := congrArg (algebraMap (𝓞 k) k) h
      rw [map_pow, map_neg, map_mul] at this
      rw [Rat.cast_neg, Rat.cast_one, neg_one_mul, ← hcc]; exact this
  have m0 : m ≠ 0 := by
    have : ((μ : 𝓞 k) : k) = algebraMap (𝓞 k) k μ := rfl
    rw [hm, this]
    exact (map_ne_zero_iff _ (RingOfIntegers.coe_injective)).2 μ.ne_zero
  have mc0 : mc ≠ 0 := (map_ne_zero _).2 m0
  let μ' : kˣ := Units.mk0 m m0
  let t : kˣ := b / (b' * μ')
  have ht : (t : k) = (b : k) / ((b' : k) * m) := by
    simp only [t]; rw [Units.val_div_eq_div_val, Units.val_mul]; rfl
  have e0 : ((ε' : 𝓞 k) : k) ≠ 0 := by
    have : ((ε' : 𝓞 k) : k) = algebraMap (𝓞 k) k ε' := rfl
    rw [this]
    exact (map_ne_zero_iff _ (RingOfIntegers.coe_injective)).2 ε'.ne_zero
  refine ⟨t, s * (q / q'), emb μ' * (f / f'), ?_, fun v => ?_, ?_⟩
  · rw [ht, map_div₀, map_mul]
    push_cast
    refine norm_t (s : k) b'.ne_zero ((map_ne_zero _).2 b'.ne_zero) m0 mc0 e0
      (by exact_mod_cast q0') hq hq' ?_ hs
    have := congrArg (algebraMap (𝓞 k) k) h1
    rw [map_mul, map_pow] at this
    exact this
  · rw [map_mul, adelicValuation_unitEmbedding, vl_div_eq_one v (hf v) (hf' v), mul_one]
    exact val_unit μ v
  · refine commGroup_eq_mul_of_div_eq z z' z₁ (emb b) (emb b') f f' (emb t) (emb μ') hz hz' ?_
    rw [← map_mul, ← map_div]
    congr 1
    simp only [t]
    rw [div_mul_eq_mul_div, mul_div_mul_right_eq_div]

theorem tor : ∃ X : Finset (AdelicCentre₂ C), ∀ z : AdelicCentre₂ C, ∃ x ∈ X, ∃ (t : kˣ) (q : ℚ) (e : (Ad k)ˣ),
    (t : k) * IsCMField.complexConj k t = (q : k) ∧ (∀ v, vl v e = 1) ∧
      (z : (Ad k)ˣ) = (x : (Ad k)ˣ) * emb t * e := by
  obtain ⟨X₀, x₀, z₁, b, f, hx₀, hz₁, hf, he⟩ := tor_a (C := C) (k := k)
  have hy : ∀ z : AdelicCentre₂ C, (z : (Ad k)ˣ) / (z₁ z : (Ad k)ˣ) ∈ AdelicCentre₂ C := fun z => div_mem z.2 (z₁ z).2
  choose q ε q0 hε hq using fun z => exists_norm_eq_rat_mul_unit (hy z) (b z) (hf z) (he z)
  let cls : AdelicCentre₂ C → (Ad k)ˣ × ((𝓞 k)ˣ ⧸ Usq k) := fun z => (x₀ z, (ε z : (𝓞 k)ˣ ⧸ Usq k))
  have hfin : (Set.range cls).Finite := ((X₀.finite_toSet).prod Set.finite_univ).subset (by
    rintro _ ⟨z, rfl⟩; exact ⟨hx₀ z, Set.mem_univ _⟩)
  let rep := Function.invFun cls
  refine ⟨hfin.toFinset.image rep, fun z => ?_⟩
  have hz' : cls (rep (cls z)) = cls z := Function.invFun_eq ⟨z, rfl⟩
  have hmem : rep (cls z) ∈ hfin.toFinset.image rep :=
    Finset.mem_image.2 ⟨cls z, hfin.mem_toFinset.2 ⟨z, rfl⟩, rfl⟩
  generalize rep (cls z) = z' at hz' hmem
  have e1 : x₀ z' = x₀ z := congrArg Prod.fst hz'
  have e2 : ((ε z' : (𝓞 k)ˣ) : (𝓞 k)ˣ ⧸ Usq k) = ε z := congrArg Prod.snd hz'
  obtain ⟨μ, hμ⟩ := QuotientGroup.eq.1 e2
  have hμ2 : ε z = ε z' * μ ^ 2 := by
    have : μ ^ 2 = (ε z')⁻¹ * ε z := hμ
    rw [this, mul_inv_cancel_left]
  have hzz : z₁ z' = z₁ z := hz₁ _ _ e1
  have hz2 := he z'
  rw [hzz] at hz2
  obtain ⟨t, qt, e, h1, h2, h3⟩ := cmp (q0 z') (he z) hz2 (hf z) (hf z') (hε z) (hε z') (hq z) (hq z') hμ2
  exact ⟨z', hmem, t, qt, e, h1, h2, h3⟩
end UnitarySimilitudeShimura.AdelicSimilitudeGroup
end
end
section
open scoped NumberField TensorProduct Classical Topology
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Filter UnitarySimilitudeShimura.Ex
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitarySimilitudeShimura.AdelicSimilitudeGroup
variable {k : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] [FiniteDimensional k B] {C : AdConj k}

def IntegralIdeles (k : Fld) [NumberField k] : Set (Ad k)ˣ := {z | ∀ v : Pl k, vl v z = 1}

lemma integralIdeles_eq_preimage_embedProduct : IntegralIdeles k = Units.embedProduct (Ad k) ⁻¹' ({x : Ad k | ∀ w, Valued.v (x w) ≤ 1} ×ˢ
    (MulOpposite.op '' {x : Ad k | ∀ w, Valued.v (x w) ≤ 1})) := by
  ext z
  constructor
  · intro h
    refine ⟨fun w => (h w).le, _, fun w => (vl_inv_eq_one w (h w)).le, rfl⟩
  · rintro ⟨h1, y, h2, h3⟩
    have h4 : y = (z⁻¹ : (Ad k)ˣ).val := MulOpposite.op_injective h3
    intro v
    have h5 : vl v z * vl v z⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
    have a : vl v z ≤ 1 := h1 v
    have b : vl v z⁻¹ ≤ 1 := by
      have := h2 v
      rw [h4] at this; exact this
    refine le_antisymm a ?_
    calc (1 : WithZero (Multiplicative ℤ)) = vl v z * vl v z⁻¹ := h5.symm
      _ ≤ vl v z * 1 := mul_le_mul_right b _
      _ = vl v z := mul_one _

lemma isCompact_Uh : IsCompact (IntegralIdeles k) := by
  rw [integralIdeles_eq_preimage_embedProduct]
  exact Units.isClosedEmbedding_embedProduct.isCompact_preimage
    (hat_cpt.prod (hat_cpt.image MulOpposite.continuous_op))

lemma continuous_conjUnits : Continuous C.u := Continuous.units_map _ (cont_c C)

lemma isClosed_centralIdeles : IsClosed (AdelicCentre₂ C : Set (Ad k)ˣ) := by
  have hφ : Continuous fun z : (Ad k)ˣ => z * C.u z := continuous_id.mul continuous_conjUnits
  have hQ : IsClosed (RationalFiniteAdeles k : Set (Ad k)) := Subring.isClosed_topologicalClosure _
  have : (AdelicCentre₂ C : Set (Ad k)ˣ) = ((fun z : (Ad k)ˣ => ((z * C.u z : (Ad k)ˣ) : Ad k)) ⁻¹' (RationalFiniteAdeles k : Set (Ad k))) ∩
      ((fun z : (Ad k)ˣ => (((z * C.u z)⁻¹ : (Ad k)ˣ) : Ad k)) ⁻¹' (RationalFiniteAdeles k : Set (Ad k))) := by
    ext z
    constructor
    · rintro ⟨ν, hν⟩
      refine ⟨?_, ?_⟩
      · change ((z * C.u z : (Ad k)ˣ) : Ad k) ∈ RationalFiniteAdeles k
        rw [hν]; exact (ν : RationalFiniteAdeles k).2
      · change (((z * C.u z)⁻¹ : (Ad k)ˣ) : Ad k) ∈ RationalFiniteAdeles k
        rw [hν]; exact ((ν⁻¹ : (RationalFiniteAdeles k)ˣ) : RationalFiniteAdeles k).2
    · rintro ⟨h1, h2⟩
      refine ⟨⟨⟨_, h1⟩, ⟨_, h2⟩, Subtype.ext ?_, Subtype.ext ?_⟩, Units.ext rfl⟩
      · exact (z * C.u z).mul_inv
      · exact (z * C.u z).inv_mul
  rw [this]
  exact (hQ.preimage (Units.continuous_val.comp hφ)).inter
    (hQ.preimage (Units.continuous_coe_inv.comp hφ))

def IntegralCentre (C : AdConj k) : Set (AdelicCentre₂ C) := {z | ∀ v : Pl k, vl v z = 1}

lemma isCompact_Zh : IsCompact (IntegralCentre C) := by
  rw [Topology.IsInducing.subtypeVal.isCompact_iff]
  have h : IsCompact (IntegralIdeles k ∩ (AdelicCentre₂ C : Set (Ad k)ˣ)) := isCompact_Uh.inter_right isClosed_centralIdeles
  convert h using 1
  ext z
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨hy, y.2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨⟨z, h2⟩, h1, rfl⟩

lemma continuous_iZ : Continuous (iZ (B := B) (C := C)) := by
  refine Continuous.subtype_mk ?_ _
  have hc : Continuous fun a : Ad k => a ⊗ₜ[k] (1 : B) := cont_tmul 1
  exact (Continuous.units_map _ hc).comp continuous_subtype_val

lemma continuous_toUnitarySimilitude : Continuous (UnitarySimilitudeShimura.unitaryToSimilitude₃ (B := B) (C := C)) :=
  Continuous.subtype_mk continuous_subtype_val _
end UnitarySimilitudeShimura.AdelicSimilitudeGroup
end
end
section
open scoped NumberField TensorProduct Classical Topology
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Filter UnitarySimilitudeShimura.Ex
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitarySimilitudeShimura.AdelicSimilitudeGroup
variable {k : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] [FiniteDimensional k B] {C : AdConj k}

lemma hcomm {G : Type} [Group G] {c : G} (hc : ∀ g, c * g = g * c) (a X : G) : a * (c * X) = c * (a * X) := by
  rw [← mul_assoc, ← hc, mul_assoc]

lemma mul_rearrange_of_central {G : Type} [Group G] (c₁ c₂ c₃ c₄ G₁ G₂ G₃ : G) (h₁ : ∀ g, c₁ * g = g * c₁)
    (h₃ : ∀ g, c₃ * g = g * c₃) (h₄ : ∀ g, c₄ * g = g * c₄) :
    c₁ * c₂ * c₃ * (G₁ * G₂ * G₃) = (c₂ * G₁) * (c₁ * c₄ * G₂) * (c₄⁻¹ * c₃ * G₃) := by
  have h₄' : ∀ g, c₄⁻¹ * g = g * c₄⁻¹ := fun g => by
    rw [eq_mul_inv_iff_mul_eq, mul_assoc, ← h₄, inv_mul_cancel_left]
  simp only [mul_assoc]
  rw [hcomm h₄' G₂, mul_inv_cancel_left, hcomm h₃ G₂, hcomm h₁ G₁, hcomm h₁ c₂, hcomm h₃ G₁]

lemma principalIdele_mem_central_of_norm_rat {t : kˣ} {q : ℚ} (h : (t : k) * IsCMField.complexConj k t = (q : k)) : emb t ∈ AdelicCentre₂ C := by
  have q0 : q ≠ 0 := fun e => by
    rw [e, Rat.cast_zero] at h
    exact (mul_ne_zero t.ne_zero ((map_ne_zero _).2 t.ne_zero)) h
  have q0' : (q : k) ≠ 0 := by exact_mod_cast q0
  let ν : (RationalFiniteAdeles k)ˣ := ⟨⟨_, rat_mem q⟩, ⟨_, rat_mem q⁻¹⟩, Subtype.ext (by
      change algebraMap k (Ad k) (q : k) * algebraMap k (Ad k) ((q⁻¹ : ℚ) : k) = 1
      rw [← map_mul, ← Rat.cast_mul, mul_inv_cancel₀ q0, Rat.cast_one, map_one]), Subtype.ext (by
      change algebraMap k (Ad k) ((q⁻¹ : ℚ) : k) * algebraMap k (Ad k) (q : k) = 1
      rw [← map_mul, ← Rat.cast_mul, inv_mul_cancel₀ q0, Rat.cast_one, map_one])⟩
  refine ⟨ν, Units.ext ?_⟩
  change algebraMap k (Ad k) t * C.c (algebraMap k (Ad k) t) = algebraMap k (Ad k) (q : k)
  rw [C.ext, ← map_mul, h]

lemma iZ_emb_mem_Del {t : kˣ} (hz : emb t ∈ AdelicCentre₂ C) : iZ (B := B) ⟨emb t, hz⟩ ∈ Del B C := by
  refine Subgroup.mem_subgroupOf.2 ⟨Units.map (algebraMap k B).toMonoidHom t, Units.ext ?_⟩
  change (1 : Ad k) ⊗ₜ[k] (algebraMap k B t) = (algebraMap k (Ad k) t) ⊗ₜ[k] (1 : B)
  rw [Algebra.algebraMap_eq_smul_one (A := B), Algebra.algebraMap_eq_smul_one (A := Ad k),
    TensorProduct.tmul_smul, TensorProduct.smul_tmul']

lemma toUnitarySimilitude_mem_of_mem_rationalPoints {γ : FiniteAdelicUnitaryGroup₄ B C} (h : γ ∈ RationalPoints B C) : UnitarySimilitudeShimura.unitaryToSimilitude₃ γ ∈ Del B C := by
  obtain ⟨b, hb⟩ := Subgroup.mem_subgroupOf.1 h
  exact Subgroup.mem_subgroupOf.2 ⟨b, hb⟩

theorem fin_cls {E₀ : Fld} {N : ℕ} {S : Finset (Pl k)} (h : Hyp k E₀ B N C S) (K : Subgroup (UnitarySimilitudeGroupType B C))
    (hK : IsOpen (K : Set (UnitarySimilitudeGroupType B C))) : ∃ X : Finset (UnitarySimilitudeGroupType B C), ∀ x, ∃ γ ∈ Del B C, ∃ a ∈ X, ∃ b ∈ K,
      x = γ * a * b := by
  have hn : 0 < N := by have := h.one; omega
  have hF : ReducedNormProperties N k B := reducedNormStatement_holds N k B hn h.dat.central h.dat.dim
  have hN := h.odd
  let e := Module.finBasisOfFinrankEq k B h.dat.dim
  have : Nonempty (Fin (N ^ 2)) := ⟨⟨0, by positivity⟩⟩
  obtain ⟨XA, hXA⟩ := cls_fin e C (K.comap (UnitarySimilitudeShimura.unitaryToSimilitude₃ (B := B) (C := C))) (hK.preimage continuous_toUnitarySimilitude)
  obtain ⟨XT, hXT⟩ := tor (C := C)
  obtain ⟨Y, hY⟩ := (isCompact_Zh (C := C)).elim_finite_subcover
    (fun y : AdelicCentre₂ C => {z : AdelicCentre₂ C | (iZ (B := B) y)⁻¹ * iZ z ∈ K})
    (fun y => hK.preimage (show Continuous fun z : AdelicCentre₂ C => (iZ (B := B) y)⁻¹ * iZ z from
      continuous_const.mul continuous_iZ))
    (fun z _ => Set.mem_iUnion.2 ⟨z, by simp [K.one_mem]⟩)
  refine ⟨(XT ×ˢ Y ×ˢ XA).image fun p => iZ p.1 * iZ p.2.1 * UnitarySimilitudeShimura.unitaryToSimilitude₃ p.2.2, fun g => ?_⟩
  obtain ⟨x, hx, t, q, e', h1, h2, h3⟩ := hXT (zh hF hN g)
  obtain ⟨γ, hγ, a, ha, κ, hκ, hu⟩ := hXA (uh hF hN g)
  have hz : emb t ∈ AdelicCentre₂ C := principalIdele_mem_central_of_norm_rat h1
  have he : e' ∈ AdelicCentre₂ C := by
    have : e' = (x : (Ad k)ˣ)⁻¹ * ((zh hF hN g : AdelicCentre₂ C) : (Ad k)ˣ) * (emb t)⁻¹ := by
      rw [h3, mul_assoc (x : (Ad k)ˣ), inv_mul_cancel_left, mul_comm (emb t), mul_inv_cancel_right]
    rw [this]
    exact mul_mem (mul_mem (inv_mem x.2) (zh hF hN g).2) (inv_mem hz)
  have hzz : zh hF hN g = x * ⟨emb t, hz⟩ * ⟨e', he⟩ := Subtype.ext h3
  obtain ⟨y, hy, hcov⟩ := Set.mem_iUnion₂.1 (hY (show (⟨e', he⟩ : AdelicCentre₂ C) ∈ IntegralCentre C from h2))
  refine ⟨iZ ⟨emb t, hz⟩ * UnitarySimilitudeShimura.unitaryToSimilitude₃ γ, mul_mem (iZ_emb_mem_Del hz) (toUnitarySimilitude_mem_of_mem_rationalPoints hγ), iZ x * iZ y * UnitarySimilitudeShimura.unitaryToSimilitude₃ a,
    Finset.mem_image.2 ⟨(x, y, a), by simp [hx, hy, ha], rfl⟩, (iZ y)⁻¹ * iZ ⟨e', he⟩ * UnitarySimilitudeShimura.unitaryToSimilitude₃ κ,
    mul_mem hcov hκ, ?_⟩
  conv_lhs => rw [← dec hF hN g, hzz, hu]
  simp only [map_mul]
  exact mul_rearrange_of_central _ _ _ _ _ _ _ (iZ_mul_comm _) (iZ_mul_comm _) (iZ_mul_comm _)
end UnitarySimilitudeShimura.AdelicSimilitudeGroup
end
end
