import Gln.ForMathlib.Derivation.Basic
import Gln.ForMathlib.Field.Transcendence.AlgebraicIndependent
import Gln.ForMathlib.Valuation.Gauss.Norm
later_mathlib

open MvPolynomial IsLocalRing IntermediateField

namespace Valuation

variable {K E L Γ ι τ : Type*} [Field K] [Field E] [Field L] [Algebra K L]
  [LinearOrderedCommGroupWithZero Γ] {v : Valuation L Γ} {T : ι → L}

variable (K) in
structure IsGaussFamily (v : Valuation L Γ) (T : ι → L) : Prop where
  le_one (i : ι) : v (T i) ≤ 1
  coeff_le (P : MvPolynomial ι K) (d : ι →₀ ℕ) : v (algebraMap K L (P.coeff d)) ≤ v (aeval T P)

theorem isGaussFamily_iff_reduction_eq_zero {O : ValuationSubring K}
    (hO : ∀ c, v (algebraMap K L c) ≤ 1 ↔ c ∈ O) (le_one : ∀ i, v (T i) ≤ 1) :
    v.IsGaussFamily K T ↔ ∀ Q : MvPolynomial ι O, v (aeval T Q) < 1 → Q.map (residue O) = 0 := by
  refine ⟨fun h Q small ↦ MvPolynomial.ext _ _ fun d ↦ ?_, fun h ↦ ⟨le_one, fun P d ↦ ?_⟩⟩
  · have equiv : (v.comap (algebraMap K L)).IsEquiv O.valuation :=
      isEquiv_iff_val_le_one.2 (by simp [hO, O.valuation_le_one_iff])
    have coeff_le : v (algebraMap K L (Q.coeff d : O)) ≤ v (aeval T Q) := by
      simpa [coeff_map, aeval_map_algebraMap] using h.coeff_le (Q.map (algebraMap O K)) d
    have mem : Q.coeff d ∈ maximalIdeal O :=
      (O.valuation_lt_one_iff _).2 (equiv.lt_one_iff_lt_one.1 (coeff_le.trans_lt small))
    simpa [coeff_map] using mem
  obtain rfl | hP := eq_or_ne P 0
  · simp
  obtain ⟨c, Q, primitive, rfl⟩ := O.exists_mvPolynomial_eq_C_mul_residue_ne_zero hP
  suffices v (algebraMap K L c) * v (algebraMap K L (Q.coeff d : O)) ≤
      v (algebraMap K L c) * v (aeval T Q) by
    simpa [coeff_map, aeval_map_algebraMap]
  gcongr
  calc v (algebraMap K L (Q.coeff d : O)) ≤ 1 := (hO _).2 (Q.coeff d).2
    _ ≤ v (aeval T Q) := not_lt.1 (mt (h Q) primitive)

theorem IsGaussFamily.of_isEquiv (h : v.IsGaussFamily K T) {Γ' : Type*}
    [LinearOrderedCommGroupWithZero Γ']
    {v' : Valuation L Γ'} (equiv : v.IsEquiv v') : v'.IsGaussFamily K T :=
  ⟨fun i ↦ equiv.le_one_iff_le_one.1 (h.le_one i), fun P d ↦ (equiv _ _).1 (h.coeff_le P d)⟩

theorem IsGaussFamily.comp (h : v.IsGaussFamily K T) {f : τ → ι} (hf : f.Injective) :
    v.IsGaussFamily K (T ∘ f) where
  le_one _ := h.le_one _
  coeff_le P d := by
    simpa [aeval_rename, coeff_rename_mapDomain f hf] using h.coeff_le (rename f P) (d.mapDomain f)

theorem IsGaussFamily.comap {K' L' : Type*} [Field K'] [Field L'] [Algebra K' L'] {a : K →+* K'}
    {j : L →+* L'} (hj : j.comp (algebraMap K L) = (algebraMap K' L').comp a) {v' : Valuation L' Γ}
    (h : v'.IsGaussFamily K' (j ∘ T)) : (v'.comap j).IsGaussFamily K T where
  le_one := h.le_one
  coeff_le P d := by
    have constant (c : K) : j (algebraMap K L c) = algebraMap K' L' (a c) := RingHom.congr_fun hj c
    have aeval_eq : j (aeval T P) = aeval (j ∘ T) (P.map a) := by
      simp only [aeval_def, eval₂_comp_left, eval₂_map, hj]
    simpa only [comap_apply, aeval_eq, constant, coeff_map] using h.coeff_le (P.map a) d

theorem isGaussFamily_comap_algebraMap_iff [Algebra K E] [Algebra E L] [IsScalarTower K E L]
    {S : τ → E} :
    (v.comap (algebraMap E L)).IsGaussFamily K S ↔ v.IsGaussFamily K (algebraMap E L ∘ S) := by
  constructor <;> refine fun h ↦ ⟨h.le_one, fun P d ↦ ?_⟩ <;>
    simpa [aeval_algebraMap_apply, ← IsScalarTower.algebraMap_apply] using h.coeff_le P d

theorem _root_.ValuationSubring.isGaussFamily_comap_iff [Algebra K E] [Algebra E L]
    [IsScalarTower K E L] (U : ValuationSubring L) {S : τ → E} :
    (U.comap (algebraMap E L)).valuation.IsGaussFamily K S ↔
      U.valuation.IsGaussFamily K (algebraMap E L ∘ S) :=
  have equiv := U.isEquiv_valuation_comap (algebraMap E L)
  .trans ⟨(·.of_isEquiv equiv), (·.of_isEquiv equiv.symm)⟩ isGaussFamily_comap_algebraMap_iff

namespace IsGaussFamily

variable (h : v.IsGaussFamily K T)
include h

theorem valuation_aeval (P : MvPolynomial ι K) :
    v (aeval T P) = (v.comap (algebraMap K L)).gauss P :=
  le_antisymm (v.map_aeval_le ((v.comap (algebraMap K L)).coeff_le_gauss P) h.le_one)
    ((gauss_le_iff _).2 (h.coeff_le P))

theorem exists_valuation_aeval_eq_valuation_coeff (P : MvPolynomial ι K) :
    ∃ d, v (aeval T P) = v (algebraMap K L (P.coeff d)) :=
  (isGreatest_gauss _ P).1.imp fun _ eq ↦ (h.valuation_aeval P).trans eq.symm

theorem valuation_eq_one (i : ι) : v (T i) = 1 := by
  simpa using h.valuation_aeval (X i)

theorem algebraicIndependent : AlgebraicIndependent K T :=
  algebraicIndependent_iff.2 fun P root ↦ MvPolynomial.ext _ _ fun d ↦ by
    simpa [root] using h.coeff_le P d

theorem le_one_iff_of_mem_adjoin {Γ' : Type*} [LinearOrderedCommGroupWithZero Γ']
    {v' : Valuation L Γ'} (h' : v'.IsGaussFamily K T)
    (same : ∀ c, v (algebraMap K L c) ≤ 1 ↔ v' (algebraMap K L c) ≤ 1) {x : L}
    (hx : x ∈ adjoin K (Set.range T)) : v x ≤ 1 ↔ v' x ≤ 1 := by
  have equiv : (v.comap (algebraMap K L)).IsEquiv (v'.comap (algebraMap K L)) :=
    isEquiv_iff_val_le_one.2 (same _)
  have largest (P : MvPolynomial ι K) :
      ∃ c, v (aeval T P) = v (algebraMap K L c) ∧ v' (aeval T P) = v' (algebraMap K L c) := by
    obtain ⟨d, hd⟩ := h.exists_valuation_aeval_eq_valuation_coeff P
    refine ⟨P.coeff d, hd, le_antisymm ?_ (h'.coeff_le P d)⟩
    exact v'.map_aeval_le (fun e ↦ (equiv _ _).1 ((h.coeff_le P e).trans_eq hd)) h'.le_one
  choose c value value' using largest
  obtain ⟨P, Q, rfl⟩ := (mem_adjoin_range_iff K T x).1 hx
  simpa only [map_div₀, value, value'] using same (c P / c Q)

theorem mem_of_mem_adjoin {B : Subring L} (mem : ∀ i, T i ∈ B)
    (constants : ∀ c, v (algebraMap K L c) ≤ 1 → algebraMap K L c ∈ B)
    (inverses : ∀ b ∈ B, v b = 1 → b⁻¹ ∈ B)
    {x : L} (hx : x ∈ adjoin K (Set.range T)) (le_one : v x ≤ 1) : x ∈ B := by
  have polynomial {P : MvPolynomial ι K} (le : v (aeval T P) ≤ 1) : aeval T P ∈ B :=
    eval₂_mem (fun d _ ↦ constants _ ((h.coeff_le P d).trans le)) mem
  obtain ⟨P, Q, rfl⟩ := (mem_adjoin_range_iff K T x).1 hx
  obtain zero | ne := eq_or_ne (aeval T Q) 0
  · simp [zero]
  obtain ⟨d, largest⟩ := h.exists_valuation_aeval_eq_valuation_coeff Q
  set c := Q.coeff d
  have c_ne : algebraMap K L c ≠ 0 := by rwa [← v.ne_zero_iff, ← largest, v.ne_zero_iff]
  have unit : v (aeval T (C c⁻¹ * Q)) = 1 := by simp [← largest, ne]
  have integral : v (aeval T (C c⁻¹ * P)) ≤ 1 := by simpa [← largest, div_eq_inv_mul] using le_one
  exact Set.mem_of_eq_of_mem (by simp [field])
    (mul_mem (polynomial integral) (inverses _ (polynomial unit.le) unit))

theorem exists_valuation_eq_valuation_algebraMap {x : L} (hx : x ∈ adjoin K (Set.range T)) :
    ∃ c : K, v x = v (algebraMap K L c) := by
  obtain ⟨P, Q, rfl⟩ := (mem_adjoin_range_iff K T x).1 hx
  choose d hd using h.exists_valuation_aeval_eq_valuation_coeff
  exact ⟨P.coeff (d P) / Q.coeff (d Q), by simp [hd]⟩

variable {R : Type*} [CommRing R] [Algebra R L] {δ : Derivation R L L} {x : L}

theorem derivation_le_one (hT : ∀ i, v (δ (T i)) ≤ 1)
    (units : ∀ c, v (algebraMap K L c) = 1 → v (δ (algebraMap K L c)) ≤ 1)
    (hx : x ∈ adjoin K (Set.range T)) (le_one : v x ≤ 1) : v (δ x) ≤ 1 := by
  have constant (c : K) (le : v (algebraMap K L c) ≤ 1) : v (δ (algebraMap K L c)) ≤ 1 :=
    le.eq_or_lt.elim (units c) fun small ↦ by
      simpa using units (1 + c) (by simpa using v.map_one_add_of_lt small)
  let B : Subring L :=
    { carrier := {a ∈ v.integer | δ a ∈ v.integer}
      zero_mem' := by simp
      one_mem' := by simp
      neg_mem' := by simp
      add_mem' := by simp +contextual [add_mem]
      mul_mem' := by simp +contextual [add_mem, mul_mem] }
  have inverses (b) (hb : b ∈ B) (unit : v b = 1) : b⁻¹ ∈ B := by
    simpa [B, mem_integer_iff, δ.leibniz_inv, unit] using hb.2
  exact (h.mem_of_mem_adjoin (B := B) (fun i ↦ ⟨h.le_one i, hT i⟩)
    (fun c hc ↦ ⟨hc, constant c hc⟩) inverses hx
    le_one).2

theorem derivation_le (D : Derivation R L L)
    (constants : ∀ c, v (D (algebraMap K L c)) ≤ v (algebraMap K L c)) (hD : ∀ i, v (D (T i)) ≤ 1)
    {x : L} (hx : x ∈ adjoin K (Set.range T)) : v (D x) ≤ v x := by
  obtain rfl | ne := eq_or_ne x 0
  · simp
  obtain ⟨c, value⟩ := h.exists_valuation_eq_valuation_algebraMap hx
  have c_ne : algebraMap K L c ≠ 0 := by rwa [← v.ne_zero_iff, ← value, v.ne_zero_iff]
  obtain ⟨u, hu, unit, rfl⟩ : ∃ u ∈ adjoin K (Set.range T), v u = 1 ∧ algebraMap K L c * u = x :=
    ⟨_, div_mem hx (IntermediateField.algebraMap_mem _ c), by simp [← value, ne],
      mul_div_cancel₀ x c_ne⟩
  have regular : v (D u) ≤ 1 :=
    h.derivation_le_one hD (fun a ha ↦ (constants a).trans ha.le) hu unit.le
  rw [D.leibniz, value]
  refine v.map_add_le ?_ (by simpa [unit] using constants c)
  grw [smul_eq_mul, map_mul, regular, mul_one]

end IsGaussFamily

theorem exists_comap_eq_of_isFractionRing {R Γ : Type*} [CommRing R] [IsDomain R]
    [LinearOrderedCommGroupWithZero Γ] (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K]
    (u : Valuation R Γ) (hu : u.supp = ⊥) : ∃ w : Valuation K Γ, w.comap (algebraMap R K) = u := by
  have le : nonZeroDivisors R ≤ u.supp.primeCompl := fun a ha ↦ by
    simpa [Ideal.primeCompl, hu] using nonZeroDivisors.ne_zero ha
  exact ⟨u.extendToLocalization le K, Valuation.ext (u.extendToLocalization_apply_map_apply le K)⟩

theorem _root_.AlgebraicIndependent.exists_valuationSubring_weightedGauss
    (hT : AlgebraicIndependent K T) (u : Valuation K Γ) {w : ι → Γ} (hw : ∀ i, w i ≠ 0) :
    ∃ O : ValuationSubring L, ∀ P Q : MvPolynomial ι K,
      O.valuation (aeval T P) ≤ O.valuation (aeval T Q) ↔
        u.weightedGauss w P ≤ u.weightedGauss w Q := by
  let A := MvPolynomial ι K
  let F := FractionRing A
  obtain ⟨u', hu'⟩ : ∃ u' : Valuation F Γ, u'.comap (algebraMap A F) = u.weightedGauss w :=
    exists_comap_eq_of_isFractionRing F _ (u.supp_weightedGauss hw)
  let : Algebra A L := (aeval T : A →ₐ[K] L).toAlgebra
  have : FaithfulSMul A L := (faithfulSMul_iff_algebraMap_injective ..).2 hT
  let : Algebra F L := FractionRing.liftAlgebra A L
  obtain ⟨O, equiv⟩ := u'.exists_isEquiv_comap L
  refine ⟨O, fun P Q ↦ ?_⟩
  simpa only [← hu', comap_apply, ← IsScalarTower.algebraMap_apply] using!
    equiv.symm (algebraMap A F P) (algebraMap A F Q)

theorem _root_.ValuationSubring.exists_isGaussFamily (O : ValuationSubring K)
    (hT : AlgebraicIndependent K T) :
    ∃ U : ValuationSubring L, U.comap (algebraMap K L) = O ∧ U.valuation.IsGaussFamily K T := by
  obtain ⟨U, hU⟩ : ∃ U : ValuationSubring L, ∀ P Q : MvPolynomial ι K,
      U.valuation (aeval T P) ≤ U.valuation (aeval T Q) ↔
        O.valuation.gauss P ≤ O.valuation.gauss Q :=
    hT.exists_valuationSubring_weightedGauss O.valuation fun _ ↦ one_ne_zero
  refine ⟨U, ?_, fun i ↦ by simpa using hU (X i) 1, fun P d ↦ ?_⟩
  · ext c
    simpa [ValuationSubring.valuation_le_one_iff] using hU (C c) 1
  · simpa [coeff_le_gauss] using hU (C (P.coeff d)) P

instance hasExtension_comap (v : Valuation L Γ) : (v.comap (algebraMap K L)).HasExtension v :=
  ⟨.refl⟩

variable (K v) in
abbrev constantResidueField := ResidueField (v.comap (algebraMap K L)).valuationSubring

variable (v) in
theorem residue_eq_zero_iff_lt_one (x : v.valuationSubring) :
    residue v.valuationSubring x = 0 ↔ v x < 1 := by
  rw [residue_eq_zero_iff, mem_maximalIdeal_iff]

theorem isGaussFamily_iff_algIndependent_residue (T : ι → v.valuationSubring) :
    v.IsGaussFamily K (fun i ↦ (T i : L)) ↔
      AlgebraicIndependent (v.constantResidueField K) fun i ↦ residue v.valuationSubring (T i) := by
  let O := (v.comap (algebraMap K L)).valuationSubring
  have reduction (P : MvPolynomial ι O) :
      aeval (fun i ↦ residue _ (T i)) (P.map (residue O)) = residue _ (aeval T P) :=
    (aeval_map_algebraMap _ _ P).trans (aeval_algebraMap_apply _ T P)
  have value (P : MvPolynomial ι O) : aeval (fun i ↦ (T i : L)) P = ↑(aeval T P) :=
    aeval_algebraMap_apply L T P
  rw [v.isGaussFamily_iff_reduction_eq_zero (O := O) (fun _ ↦ .rfl) fun i ↦ (T i).2,
    algebraicIndependent_iff,
    (map_surjective _ residue_surjective).forall]
  exact forall_congr' fun P ↦ by rw [reduction, value, residue_eq_zero_iff_lt_one]

local instance instFaithfulSMul_forMathlib {k l : Type*} [Field k] [Field l] [Algebra k l] : FaithfulSMul k l := inferInstance

variable (K v) in
theorem trdeg_residueField_le :
    Algebra.trdeg (v.constantResidueField K) (ResidueField v.valuationSubring) ≤
      Algebra.trdeg K L := by
  obtain ⟨s, basis⟩ :=
    exists_isTranscendenceBasis (v.constantResidueField K) (ResidueField v.valuationSubring)
  choose U eq using fun a : s ↦ residue_surjective a.1
  have gauss : v.IsGaussFamily K fun a ↦ (U a : L) :=
    (isGaussFamily_iff_algIndependent_residue U).2 (by simpa only [eq] using basis.1)
  exact basis.cardinalMk_eq_trdeg ▸ gauss.algebraicIndependent.cardinalMk_le_trdeg

variable [Algebra K E] [Algebra E L] [IsScalarTower K E L] {S : τ → E}

variable (K) in
theorem IsGaussFamily.restrictScalars (h : v.IsGaussFamily E T) : v.IsGaussFamily K T :=
  IsGaussFamily.comap (j := .id L) (IsScalarTower.algebraMap_eq K E L) h

instance instHasExtensionComapAlgebraMap : (v.comap (algebraMap K L)).HasExtension (v.comap (algebraMap E L)) :=
  ⟨IsScalarTower.algebraMap_eq K E L ▸ .refl⟩

instance instIsScalarTowerSubtypeMemValuationSubringValuationSubringComapAlgebraMap : IsScalarTower (v.comap (algebraMap K L)).valuationSubring
    (v.comap (algebraMap E L)).valuationSubring
    v.valuationSubring :=
  .of_algebraMap_eq fun c ↦ Subtype.ext (IsScalarTower.algebraMap_apply K E L c)

open Algebra in
theorem IsGaussFamily.exists_comap.{u} {E L : Type u} [Field E] [Field L] [Algebra K E]
    [Algebra K L] [Algebra E L] [IsScalarTower K E L] {v : Valuation L Γ} {T : ι → L} [Fintype ι]
    (h : v.IsGaussFamily K T) {p n r : ℕ}
    (hE : p ≤ Algebra.trdeg K E) (hL : Algebra.trdeg K L ≤ n) (hr : r ≤ Fintype.card ι + p - n) :
    ∃ S : Fin r → E, v.IsGaussFamily K (algebraMap E L ∘ S) := by
  lift T to ι → v.valuationSubring using h.le_one
  let k := v.constantResidueField K
  let e := v.constantResidueField E
  let l := ResidueField v.valuationSubring
  have residues : Fintype.card ι ≤ trdeg k l := by
    simpa using ((isGaussFamily_iff_algIndependent_residue T).1 h).lift_cardinalMk_le_trdeg
  have count := calc (Fintype.card ι + p : Cardinal)
    _ ≤ trdeg k e + trdeg e l + trdeg K E := by grw [trdeg_add_eq, residues, hE]
    _ ≤ trdeg k e + trdeg E L + trdeg K E := by grw [v.trdeg_residueField_le E]
    _ ≤ trdeg k e + n := by grw [add_right_comm, add_assoc, trdeg_add_eq, hL]
  have r_le : r ≤ trdeg k e := by
    obtain rfl | le : r = 0 ∨ r + n ≤ Fintype.card ι + p := by omega
    · simp
    · exact (Cardinal.add_nat_le_add_nat_iff n).1 (count.trans' (mod_cast le))
  obtain ⟨y, independent⟩ := exists_algebraicIndependent_of_le_trdeg r_le
  obtain ⟨S, rfl⟩ := residue_surjective.comp_left y
  let S' (i) : v.valuationSubring := algebraMap _ _ (S i)
  exact ⟨(S ·), (isGaussFamily_iff_algIndependent_residue S').2
    (independent.map' (f := IsScalarTower.toAlgHom k e l) (RingHom.injective _))⟩

end Valuation
