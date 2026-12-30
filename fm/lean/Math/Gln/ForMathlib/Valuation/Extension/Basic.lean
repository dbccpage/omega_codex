import Gln.ForMathlib.Valuation.IntegralClosure.Basic

namespace ValuationSubring

variable {K L : Type*} [Field K] [Field L] (O : ValuationSubring K)

def LiesOver [Algebra K L] (U : ValuationSubring L) (O : ValuationSubring K) : Prop :=
  U.comap (algebraMap K L) = O

theorem exists_comap_eq [Algebra K L] :
    ∃ O' : ValuationSubring L, O'.comap (algebraMap K L) = O := by
  obtain ⟨O', subset, isLocal⟩ :=
    IsLocalRing.exists_factor_valuationRing ((algebraMap K L).comp O.subtype)
  let f : O'.comap (algebraMap K L) →+* O' := (algebraMap K L).restrict _ _ fun _ mem ↦ mem
  have le : O.toLocalSubring ≤ (O'.comap (algebraMap K L)).toLocalSubring :=
    ⟨fun x hx ↦ subset ⟨x, hx⟩, ⟨fun a unit ↦ isLocal.map_nonunit a (unit.map f)⟩⟩
  exact ⟨O', toLocalSubring_injective (le_antisymm (O.isMax_toLocalSubring le) le)⟩

theorem exists_eq_valuationSubring_adic {A : Type*} [CommRing A] [IsDedekindDomain A] [Algebra A K]
    [IsFractionRing A K] (V : ValuationSubring K) (hV : V ≠ ⊤) (hA : ∀ a, algebraMap A K a ∈ V) :
    ∃ p : IsDedekindDomain.HeightOneSpectrum A, V = (p.valuation K).valuationSubring := by
  let p := (IsLocalRing.maximalIdeal V).comap ((algebraMap A K).codRestrict V hA)
  have div_mem (a : A) {s : A} (hs : s ∉ p) : algebraMap A K a / algebraMap A K s ∈ V := by
    have unit : V.valuation (algebraMap A K s) = 1 := (V.valuation_eq_one_iff _).1 (not_not.1 hs)
    exact V.mem_of_valuation_le_one _ (by simpa [unit] using V.valuation_le_one ⟨_, hA a⟩)
  have p_ne_bot : p ≠ ⊥ := by
    refine fun hp ↦ hV (top_unique fun x _ ↦ ?_)
    obtain ⟨a, s, hs, rfl⟩ := IsFractionRing.div_surjective A x
    exact div_mem a (by simpa [hp] using nonZeroDivisors.ne_zero hs)
  let v : IsDedekindDomain.HeightOneSpectrum A := ⟨p, inferInstance, p_ne_bot⟩
  have localisation_le : v.valuationSubringAtPrime K ≤ V := by
    rintro _ ⟨a, s, hs, rfl⟩
    simpa only [div_eq_mul_inv] using div_mem a hs
  refine ⟨v, ?_⟩
  rw [← v.valuationSubringAtPrime_eq_valuationSubring]
  exact (eq_of_le_of_ne_top _ localisation_le hV).symm

theorem valuation_top_eq_one_iff {x : K} : (⊤ : ValuationSubring K).valuation x = 1 ↔ x ≠ 0 := by
  refine ((⊤ : ValuationSubring K).valuation_eq_one_iff ⟨x, trivial⟩).symm.trans ?_
  rw [isUnit_iff_ne_zero]
  exact Subtype.ext_iff.not

theorem comap_ne_top_of_isAlgebraic {F : Type*} [Field F] [Algebra F K] [Algebra.IsAlgebraic F K]
    {O : ValuationSubring K} (hO : O ≠ ⊤) : O.comap (algebraMap F K) ≠ ⊤ := by
  refine fun top ↦ hO (top_unique fun a _ ↦ ?_)
  have hF (c : F) : algebraMap F K c ∈ O := mem_comap.1 (top.ge (mem_top c))
  exact mem_of_isAlgebraic hF (Algebra.IsAlgebraic.isAlgebraic a)

theorem isEquiv_valuation_comap (f : L →+* K) :
    (O.comap f).valuation.IsEquiv (O.valuation.comap f) :=
  Valuation.isEquiv_iff_val_le_one.mpr (by simp [valuation_le_one_iff])

theorem valuation_comap_lt_one_iff (f : L →+* K) {z : L} :
    (O.comap f).valuation z < 1 ↔ O.valuation (f z) < 1 :=
  (O.isEquiv_valuation_comap f).lt_one_iff_lt_one

theorem charZero_residueField_of_ratCast_mem [CharZero K] (hO : ∀ q : ℚ, (q : K) ∈ O) :
    CharZero (IsLocalRing.ResidueField O) :=
  let φ := (IsLocalRing.residue O).comp ((Rat.castHom K).codRestrict O hO)
  (RingHom.charZero_iff φ.injective).1 inferInstance

theorem ratCast_mem [CharZero (IsLocalRing.ResidueField O)] (q : ℚ) : (q : K) ∈ O := by
  have den_unit : IsUnit (q.den : O) := (IsLocalRing.residue_ne_zero_iff_isUnit _).1 (by simp)
  have valuation_den : O.valuation (q.den : K) = 1 := by
    simpa using (O.valuation_eq_one_iff _).1 den_unit
  rw [← O.valuation_le_one_iff, Rat.cast_def, map_div₀, valuation_den, div_one]
  exact (O.valuation_le_one_iff _).2 (intCast_mem O q.num)

open IsLocalRing Polynomial

variable [IsAlgClosed K] (W : ValuationSubring K)

theorem splits_of_monic {f : W[X]} (monic : f.Monic) : f.Splits :=
  .of_splits_map_of_injective (IsFractionRing.injective W K) (IsAlgClosed.splits _) fun _ root ↦
    IsIntegrallyClosed.isIntegral_iff.1 ⟨f, monic, (mem_aroots.1 root).2⟩

theorem isAlgClosed_residueField : IsAlgClosed (ResidueField W) := by
  refine IsAlgClosed.of_exists_root _ fun p monic irreducible ↦ ?_
  obtain ⟨q, rfl, -, q_monic⟩ :=
    lifts_and_degree_eq_and_monic (mem_lifts_of_surjective residue_surjective p) monic
  exact ((W.splits_of_monic q_monic).map _).exists_eval_eq_zero
    (degree_pos_of_irreducible irreducible).ne'

end ValuationSubring

theorem Valuation.exists_isEquiv_comap {K Γ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ]
    (v : Valuation K Γ) (Ω : Type*) [Field Ω] [Algebra K Ω] :
    ∃ O : ValuationSubring Ω, v.IsEquiv (O.valuation.comap (algebraMap K Ω)) := by
  obtain ⟨O, hO⟩ := v.valuationSubring.exists_comap_eq (L := Ω)
  exact ⟨O, v.isEquiv_valuation_valuationSubring.trans (hO ▸ O.isEquiv_valuation_comap _)⟩
