import Gln.Functoriality.SmallRank.Statements.UnitaryShimura.ShimuraVariety
import Gln.Functoriality.SmallRank.TraceFormula.UnitaryComparison.FiniteLevels
section
open scoped NumberField TensorProduct Matrix Topology Classical
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitarySimilitudeShimura.AdelicSimilitudeGroup
variable {k : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] [FiniteDimensional k B] {N : ℕ} {C : AdConj k}

theorem tg : IsTopologicalGroup (UnitarySimilitudeGroupType B C) := inferInstance
theorem t2 : T2Space (UnitarySimilitudeGroupType B C) := inferInstance

theorem sim_iff {x : UnitaryTraceComparison.FiniteAdelicUnits k B} {ν : (RationalFiniteAdeles k)ˣ} :
    Sim C 1 x ν ↔ dag B (adc C) x.val * x.val = ((ν : RationalFiniteAdeles k) : Ad k) ⊗ₜ[k] (1 : B) := by
  simp [Sim, ← Algebra.TensorProduct.one_def]

theorem mem_unitarySimilitudes_iff {x : UnitaryTraceComparison.FiniteAdelicUnits k B} : x ∈ GUs B C ↔ ∃ ν : (RationalFiniteAdeles k)ˣ,
    dag B (adc C) x.val * x.val = ((ν : RationalFiniteAdeles k) : Ad k) ⊗ₜ[k] (1 : B) := by
  simp only [GUs, Subgroup.mem_mk, Submonoid.mem_mk, Subsemigroup.mem_mk, Set.mem_ofPred_eq, sim_iff]

variable (C) in
def jU : FiniteAdelicUnitaryGroup₄ B C →* UnitarySimilitudeGroupType B C where
  toFun g := ⟨g.1, mem_unitarySimilitudes_iff.2 ⟨1, by rw [(mem_U C).1 g.2]; simp [Algebra.TensorProduct.one_def]⟩⟩
  map_one' := rfl
  map_mul' _ _ := rfl

theorem unitaryInclusion_val₂ (g : FiniteAdelicUnitaryGroup₄ B C) : ((jU C g).1 : UnitaryTraceComparison.FiniteAdelicUnits k B) = g.1 := rfl

theorem continuous_unitaryInclusion : Continuous (jU (B := B) C) :=
  Continuous.subtype_mk (continuous_subtype_val) _

theorem unitaryInclusion_injective₂ : Function.Injective (jU (B := B) C) := fun _ _ h =>
  Subtype.ext (congrArg (fun x : UnitarySimilitudeGroupType B C => (x.1 : UnitaryTraceComparison.FiniteAdelicUnits k B)) h)

theorem central_comm (u : Pl k) (a : Ew k u) (y : LocalAlgebraAt B u) : (a ⊗ₜ[k] (1 : B)) * y = y * (a ⊗ₜ[k] 1) := by
  induction y using TensorProduct.induction_on with
  | zero => simp
  | add x y h h' => simp [add_mul, mul_add, h, h']
  | tmul a b => simp [mul_comm]

theorem localComponent_eq_one_of_splitComponentGL_eq_one {w : Pl k} (ψ : Spl B N w) {δ : UnitarySimilitudeGroupType B C} (h : cwG ψ δ = 1) :
    pr B w (δ.1 : UnitaryTraceComparison.FiniteAdelicUnits k B).val = 1 := by
  have := congrArg Units.val h
  change ψ (pr B w (δ.1 : UnitaryTraceComparison.FiniteAdelicUnits k B).val) = 1 at this
  exact ψ.injective (by rw [this, map_one])

theorem comp_c {w : Pl k} {δ : UnitarySimilitudeGroupType B C} (h1 : pr B w (δ.1 : UnitaryTraceComparison.FiniteAdelicUnits k B).val = 1) :
    ∃ a : Ew k (conjPlace k w), pr B (conjPlace k w) (δ.1 : UnitaryTraceComparison.FiniteAdelicUnits k B).val = a ⊗ₜ[k] (1 : B) := by
  obtain ⟨ν, hν⟩ := mem_unitarySimilitudes_iff.1 δ.2
  have := congrArg (pr B (conjPlace k w)) hν
  rw [map_mul, pr_dagger_eq_localDagger C rfl, h1, localDagger_one, one_mul, localComponent_tmul] at this
  exact ⟨_, this⟩

theorem splitW (w : Pl k) (ψ : Spl B N w) (hw : conjPlace k w ≠ w) : ∃ a : GLw w N →* UnitarySimilitudeGroupType B C, IsInc ψ a ∧
    Continuous a ∧ Continuous (cwG (C := C) ψ) ∧ ∀ g δ, cwG ψ δ = 1 → Commute (a g) δ := by
  obtain ⟨ι, hc, hr, hpr, hval⟩ := exists_iota (B := B) C hw
  have : IsModuleTopology (Ew k w) (LocalAlgebraAt B w) := ⟨rfl⟩
  have : IsModuleTopology (Ew k w) (Matrix (Fin N) (Fin N) (Ew k w)) :=
    inferInstanceAs (IsModuleTopology (Ew k w) (Fin N → Fin N → Ew k w))
  let m : GLw w N →* (LocalAlgebraAt B w)ˣ := Units.map ψ.symm.toRingEquiv.toRingHom.toMonoidHom
  refine ⟨(jU C).comp (ι.comp m), fun g => ⟨⟨ι (m g), hr ▸ ⟨_, rfl⟩, rfl⟩, ?_⟩, ?_, ?_, ?_⟩
  · ext : 1
    change ψ (pr B w (ι (m g)).1.1) = g.val
    have := congrArg Units.val (hpr (m g))
    rw [coe_unitaryComponent] at this
    rw [this]; simp [m]
  · exact continuous_unitaryInclusion.comp (hc.comp (Units.continuous_map
      (IsModuleTopology.continuous_of_linearMap ψ.symm.toLinearMap)))
  · exact (Units.continuous_map (IsModuleTopology.continuous_of_linearMap ψ.toLinearMap)).comp
      ((UnitaryTraceComparison.AdelicTopologyLemmas.unitsProj_continuous w).comp continuous_subtype_val)
  · intro g δ hδ
    have h1 := localComponent_eq_one_of_splitComponentGL_eq_one ψ hδ
    obtain ⟨a, ha⟩ := comp_c (C := C) h1
    refine Subtype.ext (Units.ext (ext_localComponent₂ fun u => ?_))
    change pr B u ((ι (m g)).1.1 * (δ.1 : UnitaryTraceComparison.FiniteAdelicUnits k B).val) = pr B u ((δ.1 : UnitaryTraceComparison.FiniteAdelicUnits k B).val * (ι (m g)).1.1)
    rw [map_mul, map_mul, hval]
    by_cases hu : u = w
    · subst hu; rw [h1, mul_one, one_mul]
    by_cases hu' : u = conjPlace k w
    · subst hu'; rw [ha, central_comm]
    · rw [localComponent_splitPlaceAdelicElement_of_ne C hu hu', one_mul, mul_one]
end UnitarySimilitudeShimura.AdelicSimilitudeGroup
end
end
section
open scoped NumberField TensorProduct Classical
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitarySimilitudeShimura.AdelicSimilitudeGroup
variable {k : Fld} [NumberField k] [IsCMField k]

lemma ex_prime (v : Pl k) : ∃ p : ℕ, p.Prime ∧ (p : 𝓞 k) ∈ v.asIdeal := by
  obtain ⟨P, hP, e⟩ := CharactersWithLocalConditions.exists_over v
  obtain ⟨p, hp, hpP⟩ := CharactersWithLocalConditions.exists_prime_under P
  refine ⟨p, hp, ?_⟩
  rw [← e]
  exact (CharactersWithLocalConditions.nat_mem_under k P p).2 hpP

lemma finite_over (p₀ : ℕ) (hp₀ : p₀.Prime) : {w : Pl k | (p₀ : 𝓞 k) ∈ w.asIdeal}.Finite := by
  have h0 : Ideal.span {(p₀ : 𝓞 k)} ≠ 0 := by
    rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]
    exact_mod_cast hp₀.ne_zero
  refine (Ideal.finite_factors h0).subset fun w hw => ?_
  simp only [Set.mem_setOf_eq] at hw ⊢
  rw [Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem]
  exact hw

lemma int_mem_iff {p : ℕ} (hp : p.Prime) {u : Pl k} (hu : (p : 𝓞 k) ∈ u.asIdeal) (m : ℤ) :
    (m : 𝓞 k) ∈ u.asIdeal ↔ (p : ℤ) ∣ m := by
  constructor
  · intro h
    by_contra hd
    have hco : IsCoprime (p : ℤ) m :=
      (Irreducible.coprime_iff_not_dvd (Nat.prime_iff_prime_int.1 hp).irreducible).2 hd
    obtain ⟨a, b, hab⟩ := hco.map (Int.castRingHom (𝓞 k))
    have h1 : (1 : 𝓞 k) ∈ u.asIdeal := by
      rw [← hab]
      refine add_mem (Ideal.mul_mem_left _ _ ?_) (Ideal.mul_mem_left _ _ h)
      simpa using hu
    exact u.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 h1)
  · rintro ⟨t, rfl⟩
    push_cast
    exact Ideal.mul_mem_right _ _ (by exact_mod_cast hu)

lemma prime_uniq {p q : ℕ} (hp : p.Prime) (hq : q.Prime) {u : Pl k} (hpu : (p : 𝓞 k) ∈ u.asIdeal)
    (hqu : (q : 𝓞 k) ∈ u.asIdeal) : q = p := by
  have := (int_mem_iff hp hpu q).1 (by exact_mod_cast hqu)
  have h2 : p ∣ q := by exact_mod_cast this
  exact ((Nat.prime_dvd_prime_iff_eq hp hq).1 h2).symm

abbrev cc (y : 𝓞 k) : 𝓞 k := IsCMField.ringOfIntegersComplexConj k y

lemma mem_cPl {u : Pl k} {x : 𝓞 k} : x ∈ (conjPlace k u).asIdeal ↔ cc x ∈ u.asIdeal := Iff.rfl

lemma cc_cc (y : 𝓞 k) : cc (cc y) = y := by
  apply RingOfIntegers.ext
  simp [cc, IsCMField.coe_ringOfIntegersComplexConj]

lemma ringOfIntegers_ext_coe {a b : 𝓞 k} (h : ((a : k) : Qb) = ((b : k) : Qb)) : a = b :=
  RingOfIntegers.ext (Subtype.ext h)

lemma int_of_rat (y : 𝓞 k) (r : ℚ) (h : ((y : k) : Qb) = (r : Qb)) : ∃ m : ℤ, y = m := by
  have h1 : (y : k) = algebraMap ℚ k r := Subtype.ext (by simpa using h)
  have hi : IsIntegral ℤ (algebraMap ℚ k r) := h1 ▸ RingOfIntegers.isIntegral_coe y
  have hi' : IsIntegral ℤ r := by
    have := (isIntegral_algHom_iff ((Algebra.ofId ℚ k).restrictScalars ℤ)
      (algebraMap ℚ k).injective).1 hi
    exact this
  obtain ⟨m, hm⟩ := IsIntegrallyClosed.isIntegral_iff.1 hi'
  refine ⟨m, RingOfIntegers.ext (h1.trans ?_)⟩
  rw [← hm]; simp
end UnitarySimilitudeShimura.AdelicSimilitudeGroup
end
end
section
open scoped NumberField TensorProduct Classical
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Polynomial
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitarySimilitudeShimura.AdelicSimilitudeGroup
variable {k : Fld} [NumberField k] [IsCMField k] {E₀ : Fld}

lemma rep (h : ImaginaryQuadratic E₀) : ∃ (d : ℕ) (δ : Qb), 0 < d ∧ δ ^ 2 = -(d : Qb) ∧ δ ∈ E₀ ∧
    ∀ x ∈ E₀, ∃ α β : ℚ, x = α + β * δ := by
  obtain ⟨d, δ, d0, h2, rfl⟩ := h
  refine ⟨d, δ, d0, h2, IntermediateField.mem_adjoin_simple_self ℚ δ, fun x hx => ?_⟩
  have hint : IsAlgebraic ℚ δ := Algebra.IsAlgebraic.isAlgebraic δ
  have hx' : x ∈ (IntermediateField.adjoin ℚ {δ}).toSubalgebra := hx
  rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hint,
    Algebra.adjoin_singleton_eq_range_aeval] at hx'
  obtain ⟨p, rfl⟩ := hx'
  clear hx
  induction p using Polynomial.induction_on with
  | C a => exact ⟨a, 0, by simp⟩
  | add p q hp hq =>
    obtain ⟨a, b, e⟩ := hp
    obtain ⟨a', b', e'⟩ := hq
    exact ⟨a + a', b + b', by simp only [AlgHom.toRingHom_eq_coe, map_add] at e e' ⊢; rw [e, e']; push_cast; ring⟩
  | monomial n a hp =>
    obtain ⟨a₁, b₁, e⟩ := hp
    refine ⟨-(d : ℚ) * b₁, a₁, ?_⟩
    have : (aeval δ) (C a * X ^ (n + 1)) = (aeval δ) (C a * X ^ n) * δ := by
      simp [pow_succ, mul_assoc]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at e ⊢
    rw [this, e]
    push_cast
    linear_combination b₁ * h2

lemma conj_delta (h : Base k E₀) : ∃ (d : ℕ) (δ : Qb), 0 < d ∧ δ ^ 2 = -(d : Qb) ∧ δ ∈ E₀ ∧
    (∀ x ∈ E₀, ∃ α β : ℚ, x = α + β * δ) ∧ ∃ δk : k, (δk : Qb) = δ ∧ IsCMField.complexConj k δk = -δk := by
  obtain ⟨d, δ, d0, h2, hδ, hr⟩ := rep h.iq
  refine ⟨d, δ, d0, h2, hδ, hr, ⟨δ, h.le hδ⟩, rfl, ?_⟩
  set δk : k := ⟨δ, h.le hδ⟩
  have h1 : δk ^ 2 = -(d : k) := Subtype.ext (by simpa using h2)
  refine (sq_eq_sq_iff_eq_or_eq_neg.1 (by rw [← map_pow, h1]; simp)).resolve_left fun e => ?_
  obtain ⟨φ⟩ : Nonempty (k →+* ℂ) := inferInstance
  have := IsCMField.complexEmbedding_complexConj k φ δk
  rw [e] at this
  obtain ⟨x, hx⟩ := Complex.conj_eq_iff_real.1 this.symm
  have h3 := congrArg φ h1
  rw [map_pow, hx, map_neg, map_natCast] at h3
  have h4 : x ^ 2 = -(d : ℝ) := by exact_mod_cast h3
  have : (0 : ℝ) < d := by exact_mod_cast d0
  nlinarith [sq_nonneg x]

lemma conj_mem_and_trace_norm_int (h : Base k E₀) (y : 𝓞 k) (hy : ((y : k) : Qb) ∈ E₀) :
    ((cc y : k) : Qb) ∈ E₀ ∧ (∃ m : ℤ, y + cc y = m) ∧ ∃ m : ℤ, y * cc y = m := by
  obtain ⟨d, δ, d0, h2, hδ, hr, δk, hδk, hc⟩ := conj_delta h
  obtain ⟨α, β, e⟩ := hr _ hy
  have ey : (y : k) = (α : k) + (β : k) * δk :=
    Subtype.ext (by rw [e]; simp [hδk])
  have ec : ((cc y : k) : Qb) = α - β * δ := by
    rw [IsCMField.coe_ringOfIntegersComplexConj, ey, map_add, map_mul, map_ratCast, map_ratCast, hc]
    simp [hδk]; ring
  refine ⟨?_, int_of_rat _ (2 * α) ?_, int_of_rat _ (α ^ 2 + d * β ^ 2) ?_⟩
  · rw [ec]
    exact sub_mem (IntermediateField.algebraMap_mem _ α)
      (mul_mem (IntermediateField.algebraMap_mem _ β) hδ)
  · change ((y : k) : Qb) + ((cc y : k) : Qb) = _
    rw [ec, e]; push_cast; ring
  · change ((y : k) : Qb) * ((cc y : k) : Qb) = _
    rw [ec, e]; push_cast
    linear_combination (-β ^ 2) * h2
end UnitarySimilitudeShimura.AdelicSimilitudeGroup
end
end
