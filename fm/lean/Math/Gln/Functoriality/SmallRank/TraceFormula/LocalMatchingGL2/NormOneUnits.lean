import Gln.Functoriality.SmallRank.TraceFormula.LocalMatchingGL2.SupercuspidalCoefficient
import Gln.Functoriality.SmallRank.TraceFormula.JacquetLanglands.LocalMatching
section
open scoped Classical
open MulAction
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
set_option linter.unusedSectionVars false
noncomputable section
namespace HilbertGaloisRepresentation
section
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {D : Type} [Ring D] [Algebra (Fv F v) D]
  [FiniteDimensional (Fv F v) D] [TopologicalSpace D] [IsModuleTopology (Fv F v) D]
variable (v D) in
def UnitNormHom : Dˣ →* (Fv F v)ˣ := Units.map (Algebra.norm (Fv F v) : D →* Fv F v)
variable (v) in
def U1 : Subgroup (Fv F v)ˣ where
  carrier := {c | ‖(c : Fv F v)‖ = 1}
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_setOf_eq, Units.val_mul, norm_mul] at *; rw [ha, hb, one_mul]
  one_mem' := by simp
  inv_mem' {a} ha := by
    simp only [Set.mem_setOf_eq, Units.val_inv_eq_inv_val, norm_inv] at *; rw [ha, inv_one]
variable (v D) in
def K1 : Subgroup Dˣ := (U1 v).comap (UnitNormHom v D)
variable (v) in
def nr (x : Dˣ) : ℝ := ‖((UnitNormHom v D x : (Fv F v)ˣ) : Fv F v)‖
theorem nr_eq (x : Dˣ) : nr v x = ‖Algebra.norm (Fv F v) (x : D)‖ := rfl
theorem mem_K1 {x : Dˣ} : x ∈ K1 v D ↔ nr v x = 1 := Iff.rfl
instance : (K1 v D).Normal := Subgroup.Normal.comap inferInstance _
theorem nr_mul (x y : Dˣ) : nr v (x * y) = nr v x * nr v y := by simp only [nr, map_mul, Units.val_mul, norm_mul]
theorem nr_zpow (x : Dˣ) (k : ℤ) : nr v (x ^ k) = nr v x ^ k := by
  simp only [nr, map_zpow, Units.val_zpow_eq_zpow_val, norm_zpow]
theorem nr_inv (x : Dˣ) : nr v x⁻¹ = (nr v x)⁻¹ := by rw [← zpow_neg_one, nr_zpow, zpow_neg_one]
theorem nr_pos (x : Dˣ) : 0 < nr v x := norm_pos_iff.2 (Units.ne_zero _)
theorem mem_normWindow_iff {x : Dˣ} : x ∈ SimpleTraceFormula.UniformizerFundamentalDomain v D ↔
    (SymplecticTransfer.qv v ^ Module.finrank (Fv F v) D)⁻¹ < nr v x ∧ nr v x ≤ 1 := Iff.rfl
theorem mul_mem_normWindow_iff {a g : Dˣ} (ha : a ∈ K1 v D) :
    (a * g ∈ SimpleTraceFormula.UniformizerFundamentalDomain v D ↔ g ∈ SimpleTraceFormula.UniformizerFundamentalDomain v D) ∧ (g * a ∈ SimpleTraceFormula.UniformizerFundamentalDomain v D ↔ g ∈ SimpleTraceFormula.UniformizerFundamentalDomain v D) := by
  simp only [mem_normWindow_iff, nr_mul, mem_K1.1 ha, one_mul, mul_one, and_self]
theorem nr_sc (u : (Fv F v)ˣ) : nr v (scD v D u) = ‖(u : Fv F v)‖ ^ Module.finrank (Fv F v) D := by
  rw [nr_eq]; simp [scD, Algebra.norm_algebraMap]
theorem q1 (h : SimpleTraceFormula.LocalJacquetLanglandsExistence.DivisionAlgebraHypotheses v 2 D) : 1 < SymplecticTransfer.qv v ^ Module.finrank (Fv F v) D := by
  rw [h.hf]; exact one_lt_pow₀ (SymplecticTransfer.one_lt_residueCard₇ v) (by norm_num)
theorem K1_eq (h : SimpleTraceFormula.LocalJacquetLanglandsExistence.DivisionAlgebraHypotheses v 2 D) : (K1 v D : Set Dˣ) = SimpleTraceFormula.UniformizerFundamentalDomain v D ∩ (fun x => x⁻¹) ⁻¹' SimpleTraceFormula.UniformizerFundamentalDomain v D := by
  have hq := inv_lt_one_of_one_lt₀ (q1 h)
  ext x
  simp only [SetLike.mem_coe, mem_K1, Set.mem_inter_iff, Set.mem_preimage, mem_normWindow_iff, nr_inv]
  constructor
  · intro e; rw [e]; simp [hq]
  · rintro ⟨⟨-, a⟩, ⟨-, b⟩⟩
    exact le_antisymm a ((inv_le_one₀ (nr_pos x)).1 b)
theorem K1_open (h : SimpleTraceFormula.LocalJacquetLanglandsExistence.DivisionAlgebraHypotheses v 2 D) : IsOpen (K1 v D : Set Dˣ) := by
  have := (SimpleTraceFormula.div F v 2 D h.hn h.hu h.hc h.hf).1
  rw [K1_eq h]; exact h.oW.inter (h.oW.preimage continuous_inv)
theorem K1_subset_Win (h : SimpleTraceFormula.LocalJacquetLanglandsExistence.DivisionAlgebraHypotheses v 2 D) : (K1 v D : Set Dˣ) ⊆ SimpleTraceFormula.UniformizerFundamentalDomain v D := by
  rw [K1_eq h]; exact Set.inter_subset_left
theorem fdD (h : SimpleTraceFormula.LocalJacquetLanglandsExistence.DivisionAlgebraHypotheses v 2 D) {J : Subgroup Dˣ} (hJ : J ≤ K1 v D) :
    Fd J (scD v D (SymplecticTransfer.unif v)) (SimpleTraceFormula.UniformizerFundamentalDomain v D) :=
  ⟨fun g => Units.ext (by simp [scD, Algebra.commutes]),
    (SimpleTraceFormula.div F v 2 D h.hn h.hu h.hc h.hf).2.2.2.2.2.2.2.1, fun a ha g => (mul_mem_normWindow_iff (hJ ha)).2⟩
theorem sc_free {J : Subgroup Dˣ} (hJ : J ≤ K1 v D) (h : SimpleTraceFormula.LocalJacquetLanglandsExistence.DivisionAlgebraHypotheses v 2 D) {u : (Fv F v)ˣ}
    (hu : ‖(u : Fv F v)‖ < 1) {n : ℤ} (hn : scD v D u ^ n ∈ J) : n = 0 := by
  have e := mem_K1.1 (hJ hn)
  rw [nr_zpow, nr_sc, h.hf] at e
  have p0 : 0 < ‖(u : Fv F v)‖ := norm_pos_iff.2 u.ne_zero
  exact (zpow_eq_one_iff_right₀ (by positivity) (pow_lt_one₀ p0.le hu (by norm_num)).ne).1 e
theorem scalarUnit_zpow_mul_comm (c : (Fv F v)ˣ) (k : ℤ) (g : Dˣ) : scD v D c ^ k * g = g * scD v D c ^ k :=
  Commute.zpow_left (show Commute (scD v D c) g from Units.ext (by simp [scD, Algebra.commutes])) k
theorem finite_domainCosets_window (h : SimpleTraceFormula.LocalJacquetLanglandsExistence.DivisionAlgebraHypotheses v 2 D) {J : Subgroup Dˣ} (hJo : IsOpen (J : Set Dˣ)) : Finite (DomainCosets J (SimpleTraceFormula.UniformizerFundamentalDomain v D)) := by
  have := (SimpleTraceFormula.div F v 2 D h.hn h.hu h.hc h.hf).1
  exact (fin_cpt hJo h.cW).to_subtype
theorem finite_quotient_zpowers_sup (h : SimpleTraceFormula.LocalJacquetLanglandsExistence.DivisionAlgebraHypotheses v 2 D) {J : Subgroup Dˣ} (hJ : J ≤ K1 v D) (hJo : IsOpen (J : Set Dˣ)) {u : (Fv F v)ˣ}
    (hu : ‖(u : Fv F v)‖ < 1) : Finite (Dˣ ⧸ (Subgroup.zpowers (scD v D u) ⊔ J)) := by
  have := finite_domainCosets_window h hJo
  set Q := SymplecticTransfer.qv v ^ Module.finrank (Fv F v) D with hQ
  have Q1 := q1 h
  have Qi0 : 0 < Q⁻¹ := inv_pos.2 (one_pos.trans Q1)
  have Qi1 : Q⁻¹ ≤ 1 := (inv_lt_one_of_one_lt₀ Q1).le
  set ρ := nr v (scD v D u) with hρ
  have ρ0 : 0 < ρ := nr_pos _
  have ρ1 : ρ < 1 := by rw [hρ, nr_sc, h.hf]; exact pow_lt_one₀ (norm_nonneg _) hu (by norm_num)
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one ρ0 (inv_lt_one_of_one_lt₀ Q1)
  have FD := fdD h hJ
  have np : nr v (scD v D (SymplecticTransfer.unif v)) = Q⁻¹ := by rw [nr_sc, SymplecticTransfer.norm_unif, inv_pow]
  refine Finite.of_surjective (fun iw : Fin m × DomainCosets J (SimpleTraceFormula.UniformizerFundamentalDomain v D) => ((scD v D (SymplecticTransfer.unif v) ^ (iw.1 : ℕ) *
    iw.2.1.out : Dˣ) : Dˣ ⧸ (Subgroup.zpowers (scD v D u) ⊔ J))) ?_
  intro y
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective y
  obtain ⟨n, hn1, hn2⟩ := exists_mem_Ioc_zpow (nr_pos (v := v) x) ((one_lt_inv₀ ρ0).2 ρ1)
  rw [inv_zpow'] at hn1 hn2
  set t := scD v D u ^ (n + 1) * x with htd
  have e1 : ρ ^ (n + 1) * ρ ^ (-n) = ρ := by rw [← zpow_add₀ ρ0.ne']; simp
  have e2 : ρ ^ (n + 1) * ρ ^ (-(n + 1)) = 1 := by rw [← zpow_add₀ ρ0.ne']; simp
  have ht1 : ρ < nr v t := by
    rw [htd, nr_mul, nr_zpow, ← hρ]
    calc ρ = ρ ^ (n + 1) * ρ ^ (-n) := e1.symm
      _ < ρ ^ (n + 1) * nr v x := mul_lt_mul_of_pos_left hn1 (zpow_pos ρ0 _)
  have ht2 : nr v t ≤ 1 := by
    rw [htd, nr_mul, nr_zpow, ← hρ]
    calc ρ ^ (n + 1) * nr v x ≤ ρ ^ (n + 1) * ρ ^ (-(n + 1)) := mul_le_mul_of_nonneg_left hn2 (zpow_pos ρ0 _).le
      _ = 1 := e2
  set k := FD.kk t
  have hw := FD.zpow_domainExponent_mul_mem t
  rw [mem_normWindow_iff, nr_mul, nr_zpow, np, ← hQ] at hw
  have tp := nr_pos (v := v) t
  have k0 : k ≤ 0 := by
    by_contra hk; push Not at hk
    have : (Q⁻¹) ^ k ≤ Q⁻¹ := by
      calc (Q⁻¹) ^ k ≤ (Q⁻¹) ^ (1 : ℤ) := zpow_le_zpow_right_of_le_one₀ Qi0 Qi1 hk
        _ = Q⁻¹ := zpow_one _
    nlinarith [hw.1]
  have km : -(m : ℤ) < k := by
    by_contra hk; push Not at hk
    have a1 : (Q⁻¹) ^ (-(m : ℤ)) ≤ (Q⁻¹) ^ k := zpow_le_zpow_right_of_le_one₀ Qi0 Qi1 hk
    have e3 : (Q⁻¹) ^ (-(m : ℤ)) * (Q⁻¹) ^ m = 1 := by
      rw [zpow_neg, zpow_natCast, inv_mul_cancel₀ (pow_ne_zero _ Qi0.ne')]
    have a2 : 0 < (Q⁻¹) ^ (-(m : ℤ)) := zpow_pos Qi0 _
    nlinarith [hw.2]
  refine ⟨(⟨(-k).toNat, by omega⟩, FD.mkW t), ?_⟩
  obtain ⟨j, hj, ej⟩ := out_mkL (K := J) (scD v D (SymplecticTransfer.unif v) ^ k * t)
  show ((scD v D (SymplecticTransfer.unif v) ^ ((-k).toNat) * (((scD v D (SymplecticTransfer.unif v) ^ k * t : Dˣ)) : Dˣ ⧸ J).out : Dˣ) :
    Dˣ ⧸ (Subgroup.zpowers (scD v D u) ⊔ J)) = x
  rw [ej, QuotientGroup.eq, show scD v D (SymplecticTransfer.unif v) ^ ((-k).toNat) = scD v D (SymplecticTransfer.unif v) ^ (-k) by
    rw [← zpow_natCast, Int.toNat_of_nonneg (by omega)], htd,
    show (scD v D (SymplecticTransfer.unif v) ^ (-k) * (scD v D (SymplecticTransfer.unif v) ^ k * (scD v D u ^ (n + 1) * x) * j))⁻¹ * x =
      j⁻¹ * (x⁻¹ * (scD v D u ^ (n + 1))⁻¹ * x) by group, ← zpow_neg, mul_assoc x⁻¹, scalarUnit_zpow_mul_comm,
    inv_mul_cancel_left]
  exact mul_mem (Subgroup.mem_sup_right (inv_mem hj)) (Subgroup.mem_sup_left (zpow_mem (Subgroup.mem_zpowers _) _))
end
end HilbertGaloisRepresentation
end
end
section
open scoped Classical
open MulAction MeasureTheory Matrix
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
set_option linter.unusedSectionVars false
noncomputable section
namespace HilbertGaloisRepresentation
section
variable {F : Type} [Field F] [NumberField F] {v : Pl F}
def nU (x : Fv F v) : GLv (Fin 2) v := ⟨!![1, x; 0, 1], !![1, -x; 0, 1], by
  ext a b; fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply], by
  ext a b; fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply]⟩
theorem unipotent_mem_unipotentRadical (x : Fv F v) : nU x ∈ SimpleTraceFormula.MaximalUnipotentRadical v (0 : Fin 2) :=
  SimpleTraceFormula.SupercuspidalOrbitalVanishing.mem_maximalUnipotentRadical.2 fun a b h => by fin_cases a <;> fin_cases b <;> simp_all [nU, SimpleTraceFormula.SupercuspidalOrbitalVanishing.weightAux]
def nH : Fv F v ≃ₜ SimpleTraceFormula.MaximalUnipotentRadical v (0 : Fin 2) where
  toFun x := ⟨nU x, unipotent_mem_unipotentRadical x⟩
  invFun u := u.1.val 0 1
  left_inv x := by simp [nU]
  right_inv u := by
    have hu := SimpleTraceFormula.SupercuspidalOrbitalVanishing.mem_maximalUnipotentRadical.1 u.2
    refine Subtype.ext (Units.ext (Matrix.ext fun a b => ?_))
    have h00 := hu 0 0 (by simp [SimpleTraceFormula.SupercuspidalOrbitalVanishing.weightAux])
    have h10 := hu 1 0 (by simp [SimpleTraceFormula.SupercuspidalOrbitalVanishing.weightAux])
    have h11 := hu 1 1 (by simp [SimpleTraceFormula.SupercuspidalOrbitalVanishing.weightAux])
    simp only [Matrix.sub_apply, sub_eq_zero] at h00 h10 h11
    fin_cases a <;> fin_cases b <;> simp [nU, h00, h10, h11]
  continuous_toFun := by
    refine Continuous.subtype_mk (Units.continuous_iff.2 ⟨?_, ?_⟩) _
    · exact continuous_pi fun i => continuous_pi fun j => by
        fin_cases i <;> fin_cases j <;> simp [nU] <;> fun_prop
    · exact continuous_pi fun i => continuous_pi fun j => by
        fin_cases i <;> fin_cases j <;> simp [nU] <;> fun_prop
  continuous_invFun := (Units.continuous_val.comp continuous_subtype_val).matrix_elem 0 1
theorem unipotentParam_add (a b : Fv F v) : nH (a + b) = nH a * nH b := Subtype.ext (Units.ext (Matrix.ext fun i j => by
  fin_cases i <;> fin_cases j <;> simp [nH, nU, Matrix.mul_apply, add_comm]))
theorem haar_map_unipotentParam [MeasurableSpace (Fv F v)] [BorelSpace (Fv F v)] [MeasurableSpace (SimpleTraceFormula.MaximalUnipotentRadical v (0 : Fin 2))]
    [BorelSpace (SimpleTraceFormula.MaximalUnipotentRadical v (0 : Fin 2))] (ν : Measure (Fv F v)) [ν.IsAddHaarMeasure] :
    (ν.map (nH (v := v))).IsHaarMeasure := by
  have m := (nH (v := v)).measurable
  refine { lt_top_of_isCompact := fun {K} hK => ?_, map_mul_left_eq_self := fun g => ?_, open_pos := fun U hU hne => ?_ }
  · rw [Measure.map_apply m hK.measurableSet]
    exact (nH.isCompact_preimage.2 hK).measure_lt_top
  · obtain ⟨a, rfl⟩ := (nH (v := v)).surjective g
    rw [Measure.map_map (measurable_const_mul _) m]
    have : (fun x => nH a * x) ∘ (nH (v := v)) = nH ∘ (fun x => a + x) := funext fun x => (unipotentParam_add a x).symm
    rw [this, ← Measure.map_map m (measurable_const_add a), map_add_left_eq_self]
  · rw [Measure.map_apply m hU.measurableSet]
    exact (hU.preimage nH.continuous).measure_ne_zero ν (hne.preimage nH.surjective)
theorem hyp_of (hc : OrbitalVanishingOfConstantTerm) {K' : Subgroup (GLv (Fin 2) v)} {f' : GLv (Fin 2) v → ℂ}
    (ko : IsOpen (K' : Set (GLv (Fin 2) v))) (kK : K' ≤ SymplecticTransfer.IntegralGLSubgroup v (Fin 2)) (hF : IsComplexHeckeFunction K' f') (cu : SimpleTraceFormula.CuspLoc f') :
    SplitOrbitalSumsVanish K' f' := by
  refine hc F v K' f' ko kK hF fun ν hν t n _ _ hn => ?_
  refine finsum_eq_zero_of_forall_eq_zero fun k => ?_
  letI : MeasurableSpace (SimpleTraceFormula.MaximalUnipotentRadical v (0 : Fin 2)) := borel _
  have : BorelSpace (SimpleTraceFormula.MaximalUnipotentRadical v (0 : Fin 2)) := ⟨rfl⟩
  have e := cu 0 ⟨1, by decide⟩ (ν.map (nH (v := v))) (haar_map_unipotentParam ν) ((k.out : GLv (Fin 2) v)⁻¹ * t) k.out
  rw [nH.measurableEmbedding.integral_map] at e
  rw [← e]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  show f' _ = f' _
  rw [show n x = nU x from Units.ext (hn x), show ((nH x : SimpleTraceFormula.MaximalUnipotentRadical v (0 : Fin 2)) : GLv (Fin 2) v) = nU x from rfl]
  simp only [mul_assoc]
end
end HilbertGaloisRepresentation
end
end
