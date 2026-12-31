import Mathlib
import Gln.Functoriality.SmallRank.AutomorphicForms.BorelEisenstein.Statements
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryWhittaker.FlathStatements
import Gln.Functoriality.SmallRank.MeasureTheory.QuotientMeasures.ArchimedeanQuotient
import Gln.Functoriality.SmallRank.LFunctions.RankinSelbergGL2.Statements
section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.RestrictedProductHaarMeasure
variable {X Y0 I : Type} {Y : I → Type} [Group X] [TopologicalSpace X] [IsTopologicalGroup X] [MeasurableSpace X]
  [BorelSpace X] [Group Y0] [TopologicalSpace Y0] [IsTopologicalGroup Y0] [LocallyCompactSpace Y0]
  [SecondCountableTopology Y0] [T2Space Y0] [MeasurableSpace Y0] [BorelSpace Y0]
  [∀ v, Group (Y v)] [∀ v, TopologicalSpace (Y v)] [∀ v, IsTopologicalGroup (Y v)] [∀ v, LocallyCompactSpace (Y v)]
  [∀ v, SecondCountableTopology (Y v)] [∀ v, T2Space (Y v)] [∀ v, MeasurableSpace (Y v)] [∀ v, BorelSpace (Y v)]
structure IsAdelicRestrictedProduct (e0 : X →* Y0) (e : ∀ v, X →* Y v) (B : ∀ v, Subgroup (Y v)) : Prop where
  c0 : Continuous e0
  ce : ∀ v, Continuous (e v)
  Bo : ∀ v, IsOpen (B v : Set (Y v))
  Bc : ∀ v, IsCompact (B v : Set (Y v))
  Ao : ∀ S : Finset I, IsOpen {x | ∀ v ∉ S, e v x ∈ B v}
  ex : ∀ (S : Finset I) (y0 : Y0) (y : ∀ v : S, Y v.1), ∃ x, e0 x = y0 ∧ (∀ v : S, e v.1 x = y v) ∧ ∀ v ∉ S, e v x ∈ B v
  cpt : ∀ C : Set Y0, IsCompact C → IsCompact {x | e0 x ∈ C ∧ ∀ v, e v x ∈ B v}
variable {e0 : X →* Y0} {e : ∀ v, X →* Y v} {B : ∀ v, Subgroup (Y v)}
def IntegralOutsideFinset (e : ∀ v, X →* Y v) (B : ∀ v, Subgroup (Y v)) (S : Finset I) : Set X := {x | ∀ v ∉ S, e v x ∈ B v}
def pS (e0 : X →* Y0) (e : ∀ v, X →* Y v) (S : Finset I) (x : X) : Y0 × ∀ v : S, Y v.1 := (e0 x, fun v => e v.1 x)
theorem pS_cont (h : IsAdelicRestrictedProduct e0 e B) (S : Finset I) : Continuous (pS e0 e S) :=
  h.c0.prodMk (continuous_pi fun v => h.ce v.1)
theorem pS_mul (S : Finset I) (x y : X) : pS e0 e S (x * y) = pS e0 e S x * pS e0 e S y := by
  simp only [pS, map_mul]; rfl
theorem mul_mem_integralOutside_iff {S : Finset I} {a x : X} (ha : a ∈ IntegralOutsideFinset e B S) : a * x ∈ IntegralOutsideFinset e B S ↔ x ∈ IntegralOutsideFinset e B S :=
  forall₂_congr fun v hv => by rw [map_mul, (B v).mul_mem_cancel_left (ha v hv)]
theorem rho_inv (h : IsAdelicRestrictedProduct e0 e B) (μ : Measure X) [μ.IsMulLeftInvariant] (S : Finset I) :
    ((μ.restrict (IntegralOutsideFinset e B S)).map (pS e0 e S)).IsMulLeftInvariant := by
  have mp := (pS_cont h S).measurable
  have mA : MeasurableSet (IntegralOutsideFinset e B S) := (h.Ao S).measurableSet
  refine ⟨fun y => Measure.ext fun E hE => ?_⟩
  obtain ⟨a, a0, a1, a2⟩ := h.ex S y.1 y.2
  rw [Measure.map_apply (measurable_const_mul y) hE, Measure.map_apply mp (measurable_const_mul y hE),
    Measure.map_apply mp hE, Measure.restrict_apply (mp (measurable_const_mul y hE)), Measure.restrict_apply (mp hE),
    ← measure_preimage_mul μ a (pS e0 e S ⁻¹' E ∩ IntegralOutsideFinset e B S)]
  congr 1
  ext x
  have e1 : pS e0 e S (a * x) = y * pS e0 e S x := by
    rw [pS_mul]; congr 1; exact Prod.ext a0 (funext a1)
  simp only [mem_inter_iff, mem_preimage, e1, mul_mem_integralOutside_iff a2]
def CompactBox (B : ∀ v, Subgroup (Y v)) (C : Set Y0) (S : Finset I) : Set (Y0 × ∀ v : S, Y v.1) :=
  C ×ˢ Set.pi univ fun v : S => (B v.1 : Set (Y v.1))
theorem isCompact_compactBox (h : IsAdelicRestrictedProduct e0 e B) {C : Set Y0} (hC : IsCompact C) (S : Finset I) : IsCompact (CompactBox B C S) :=
  hC.prod (isCompact_univ_pi fun v : S => h.Bc v.1)
theorem interior_compactBox_nonempty (h : IsAdelicRestrictedProduct e0 e B) {C : Set Y0} (hC : (1 : Y0) ∈ interior C) (S : Finset I) : (interior (CompactBox B C S)).Nonempty := by
  refine ⟨1, mem_interior.2 ⟨interior C ×ˢ Set.pi univ fun v : S => (B v.1 : Set (Y v.1)), ?_, ?_, ?_⟩⟩
  · exact prod_mono interior_subset subset_rfl
  · exact isOpen_interior.prod (isOpen_set_pi finite_univ fun v _ => h.Bo v.1)
  · exact ⟨hC, fun v _ => one_mem _⟩
theorem preimage_compactBox_inter (C : Set Y0) (S : Finset I) : pS e0 e S ⁻¹' CompactBox B C S ∩ IntegralOutsideFinset e B S = {x | e0 x ∈ C ∧ ∀ v, e v x ∈ B v} := by
  ext x
  constructor
  · rintro ⟨⟨a, b⟩, c⟩
    refine ⟨a, fun v => ?_⟩
    by_cases hv : v ∈ S
    · exact b ⟨v, hv⟩ (mem_univ _)
    · exact c v hv
  · rintro ⟨a, b⟩
    exact ⟨⟨a, fun v _ => b v.1⟩, fun v _ => b v⟩
theorem map_restrict_compactBox (h : IsAdelicRestrictedProduct e0 e B) (μ : Measure X) {C : Set Y0} (hC : IsCompact C) (S : Finset I) :
    ((μ.restrict (IntegralOutsideFinset e B S)).map (pS e0 e S)) (CompactBox B C S) = μ {x | e0 x ∈ C ∧ ∀ v, e v x ∈ B v} := by
  have mp := (pS_cont h S).measurable
  have mB : MeasurableSet (CompactBox B C S) := (isCompact_compactBox h hC S).measurableSet
  rw [Measure.map_apply mp mB, Measure.restrict_apply (mp mB), preimage_compactBox_inter]
theorem D_pos (h : IsAdelicRestrictedProduct e0 e B) (μ : Measure X) [μ.IsOpenPosMeasure] {C : Set Y0} (hC : (1 : Y0) ∈ interior C) :
    μ {x | e0 x ∈ C ∧ ∀ v, e v x ∈ B v} ≠ 0 := by
  have ho : IsOpen (e0 ⁻¹' interior C ∩ IntegralOutsideFinset e B ∅) := (isOpen_interior.preimage h.c0).inter (h.Ao ∅)
  have := ho.measure_pos μ (⟨1, by simpa using hC, fun v _ => by simp [one_mem]⟩ : (e0 ⁻¹' interior C ∩ IntegralOutsideFinset e B ∅).Nonempty)
  exact (this.trans_le (measure_mono (show e0 ⁻¹' interior C ∩ IntegralOutsideFinset e B ∅ ⊆ {x | e0 x ∈ C ∧ ∀ v, e v x ∈ B v} from
    fun x hx => ⟨interior_subset hx.1, fun v => hx.2 v (by simp)⟩))).ne'
theorem eul_int (h : IsAdelicRestrictedProduct e0 e B) (μ : Measure X) [μ.IsHaarMeasure] (l : Measure Y0) [l.IsHaarMeasure] (ν : ∀ v, Measure (Y v))
    [∀ v, (ν v).IsHaarMeasure] (hν : ∀ v, ν v (B v) = 1) : ∃ c : ℝ, 0 < c ∧ ∀ (S : Finset I) (a : Y0 → ℂ) (b : ∀ v, Y v → ℂ),
      Continuous a → (∀ v, Continuous (b v)) →
      ∫ x in IntegralOutsideFinset e B S, a (e0 x) * ∏ v ∈ S, b v (e v x) ∂μ = c * (∫ y, a y ∂l) * ∏ v ∈ S, ∫ y, b v y ∂ν v := by
  classical
  obtain ⟨C, hC, hC1⟩ := exists_compact_mem_nhds (1 : Y0)
  have hCi : (1 : Y0) ∈ interior C := mem_interior_iff_mem_nhds.2 hC1
  set m := μ {x | e0 x ∈ C ∧ ∀ v, e v x ∈ B v} with hm
  have m0 : m ≠ 0 := D_pos h μ hCi
  have mt : m ≠ ⊤ := (h.cpt C hC).measure_lt_top.ne
  have l0 : l C ≠ 0 := (Measure.measure_pos_of_nonempty_interior l ⟨1, hCi⟩).ne'
  have lt : l C ≠ ⊤ := hC.measure_lt_top.ne
  refine ⟨(m / l C).toReal, ENNReal.toReal_pos (ENNReal.div_ne_zero.2 ⟨m0, lt⟩) (ENNReal.div_ne_top mt l0), fun S a b ha hb => ?_⟩
  have mA : MeasurableSet (IntegralOutsideFinset e B S) := (h.Ao S).measurableSet
  set ρ := (μ.restrict (IntegralOutsideFinset e B S)).map (pS e0 e S) with hρ
  have := rho_inv h μ S
  have hρB := map_restrict_compactBox h μ hC S
  have : ρ.IsHaarMeasure := Measure.isHaarMeasure_of_isCompact_nonempty_interior ρ (CompactBox B C S) (isCompact_compactBox h hC S) (interior_compactBox_nonempty h hCi S)
    (by rw [hρ, hρB]; exact m0) (by rw [hρ, hρB]; exact mt)
  set π : Measure (Y0 × ∀ v : S, Y v.1) := l.prod (Measure.pi fun v : S => ν v.1) with hπ
  have e1 := Measure.isMulLeftInvariant_eq_smul ρ π
  set t := Measure.haarScalarFactor ρ π with ht
  have πB : π (CompactBox B C S) = l C := by
    rw [hπ, CompactBox, Measure.prod_prod, Measure.pi_pi]
    simp [hν]
  have e2 : m = t * l C := by
    have := congrArg (fun M : Measure (Y0 × ∀ v : S, Y v.1) => M (CompactBox B C S)) e1
    simp only [hρ, hρB] at this
    refine Eq.trans this ?_
    simp only [Measure.smul_apply, πB]
    rfl
  have e3 : (m / l C).toReal = t := by
    rw [e2, mul_div_assoc, ENNReal.div_self l0 lt, mul_one]; rfl
  set G : Y0 × (∀ v : S, Y v.1) → ℂ := fun p => a p.1 * ∏ v : S, b v.1 (p.2 v) with hG
  have Gc : Continuous G := (ha.comp continuous_fst).mul (continuous_finsetProd _ fun v _ => (hb v.1).comp ((continuous_apply v).comp continuous_snd))
  have e4 : ∫ x in IntegralOutsideFinset e B S, a (e0 x) * ∏ v ∈ S, b v (e v x) ∂μ = ∫ p, G p ∂ρ := by
    rw [hρ, integral_map (pS_cont h S).aemeasurable Gc.aestronglyMeasurable]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [hG, pS]
    rw [Finset.prod_coe_sort S fun v => b v (e v x)]
  rw [e4, e1, integral_smul_nnreal_measure, hπ, integral_prod_mul (fun y => a y) (fun y : ∀ v : S, Y v.1 => ∏ v : S, b v.1 (y v)), 
    integral_fintype_prod_eq_prod (fun (v : S) y => b v.1 y), e3, Finset.prod_coe_sort S fun v => ∫ y, b v y ∂ν v]
  simp [NNReal.smul_def, mul_assoc]
end UnitaryWhittaker.RestrictedProductHaarMeasure
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ComplexConjugate
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.RestrictedProductHaarMeasure
open AutomorphicRepresentationsGL RankinSelbergTheory ArchimedeanWhittakerTheory UnitaryWhittaker.B
open AutomorphicRepresentationsGL.Loc (cp continuous_localComponent₂ cp_jF_snd localComponent_finiteEmbedding_of_ne₂ Kf mem_Kf Kf_compact)
open AutomorphicComparison (GLv Rp)
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct jG ideleToAdele tG eR eC)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (psi AdelicColumnRadical νV mk1 jH mem_adelicColumnRadical)
open SymplecticTransfer (UniT IntegralGLSubgroup)
variable {K : Type} [Field K] [NumberField K] {m : ℕ}
instance (priority := high) secondCountable_localGL (v : RankinSelbergTheory.Pl K) : SecondCountableTopology (GLv (Fin m) v) := SymplecticTransfer.glSecondCountable
instance (priority := high) secondCountable_localUnipotent (v : RankinSelbergTheory.Pl K) : SecondCountableTopology (UnitaryWhittaker.B.LocalUnipotentSubgroup m v) := SymplecticTransfer.secondCountable_subgroup _
instance borelSpace_localUnipotent (v : RankinSelbergTheory.Pl K) : BorelSpace (UnitaryWhittaker.B.LocalUnipotentSubgroup m v) := ⟨rfl⟩
instance niBorel : BorelSpace (RankinSelbergTheory.ArchUnipotent K m) := ⟨rfl⟩
theorem uni_iff {A : Type} [CommRing A] {u : GL (Fin m) A} : u ∈ SymplecticTransfer.unipotentRadicalGL (fun a : Fin m => -(a : ℤ)) A ↔ UniT u := by
  rw [SymplecticTransfer.mem_unipotentRadicalGL]
  exact forall₂_congr fun i j => imp_congr (by
    show -((i : ℕ) : ℤ) ≤ -((j : ℕ) : ℤ) ↔ j ≤ i
    rw [Fin.le_def]; omega) Iff.rfl
theorem isClosed_Nv (v : RankinSelbergTheory.Pl K) : IsClosed (UnitaryWhittaker.B.LocalUnipotentSubgroup m v : Set (GLv (Fin m) v)) := SymplecticTransfer.isClosed_unipotentRadicalGL _
theorem mem_V {u : LocalHarmonicAnalysis.StrongMultiplicityOne₂.GG K m} : u ∈ AdelicColumnRadical m K 1 ↔ UniT (jH u) := by
  rw [mem_adelicColumnRadical]
  refine ⟨LocalHarmonicAnalysis.Four.unitriangular_of_columnUnipotent, fun h i j hij => ?_⟩
  have : j ≤ i := by
    rcases hij with h | h
    · exact h
    · have : (j : ℕ) = 0 := by omega
      exact Fin.le_def.2 (by omega)
  rw [h i j this, Matrix.one_apply]; simp [eq_comm]
theorem unipotent_adelic_iff {g : G K m} : UniT (jG g) ↔ LocalHarmonicAnalysis.StrongMultiplicityOne₂.IsArchimedeanUnitriangular g.1 ∧ ∀ v : RankinSelbergTheory.Pl K, UniT (cp v g.2) := by
  constructor
  · intro h
    refine ⟨⟨fun w => ?_, fun w => ?_⟩, fun v => ?_⟩
    · exact (h.map (eR w) :)
    · exact (h.map (eC w) :)
    · exact ((h.map (RingHom.snd _ _)).map (ev v) :)
  · rintro ⟨⟨h1, h2⟩, h3⟩ i j hij
    refine LocalHarmonicAnalysis.FlathNumberField.adeleRingProduct_ext (fun w => ?_) (fun w => ?_) (ext_ev fun v => ?_)
    · refine (h1 w i j hij).trans ?_
      by_cases e : i = j <;> simp [Matrix.one_apply, e]
    · refine (h2 w i j hij).trans ?_
      by_cases e : i = j <;> simp [Matrix.one_apply, e]
    · refine (h3 v i j hij).trans ?_
      by_cases e : i = j <;> simp [Matrix.one_apply, e]
def mkV (g : G K m) (h : UniT (jG g)) : AdelicColumnRadical m K 1 := ⟨mk1 (jG g) h.det, mem_V.2 (by
  rw [LocalHarmonicAnalysis.StrongMultiplicityOne₂.jH_mk1_eq_self]; exact h)⟩
theorem mkV_val (g : G K m) (h) : (mkV g h).1.1 = g := LocalHarmonicAnalysis.FlathNumberField.tG_jG_eq_self g
theorem uni_V (u : AdelicColumnRadical m K 1) : UniT (jG u.1.1) := mem_V.1 u.2
def e0 : AdelicColumnRadical m K 1 →* RankinSelbergTheory.ArchUnipotent K m where
  toFun u := ⟨u.1.1.1, RankinSelbergTheory.L1.mem_archimedeanUnipotent_iff.2 (unipotent_adelic_iff.1 (uni_V u)).1⟩
  map_one' := rfl
  map_mul' _ _ := rfl
def eF (v : RankinSelbergTheory.Pl K) : AdelicColumnRadical m K 1 →* UnitaryWhittaker.B.LocalUnipotentSubgroup m v where
  toFun u := ⟨cp v u.1.1.2, uni_iff.2 ((unipotent_adelic_iff.1 (uni_V u)).2 v)⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' _ _ := Subtype.ext (map_mul _ _ _)
def BK (m : ℕ) (v : RankinSelbergTheory.Pl K) : Subgroup (UnitaryWhittaker.B.LocalUnipotentSubgroup m v) := (IntegralGLSubgroup v (Fin m)).comap (UnitaryWhittaker.B.LocalUnipotentSubgroup m v).subtype
theorem coe_BK_eq_integral_points (v : RankinSelbergTheory.Pl K) : (BK m v : Set (UnitaryWhittaker.B.LocalUnipotentSubgroup m v)) = {u | u.1 ∈ IntegralGLSubgroup v (Fin m)} := rfl
theorem exists_comp (y : ∀ v : RankinSelbergTheory.Pl K, GLv (Fin m) v) (S : Finset (RankinSelbergTheory.Pl K)) :
    ∃ h : GF K m, (∀ v ∈ S, cp v h = y v) ∧ ∀ v ∉ S, cp v h = 1 := by
  induction S using Finset.induction_on with
  | empty => exact ⟨1, by simp, fun v _ => map_one _⟩
  | insert a S ha ih =>
    obtain ⟨h, h1, h2⟩ := ih
    refine ⟨(finitePlaceEmbeddingGL a (y a)).2 * h, fun v hv => ?_, fun v hv => ?_⟩
    · by_cases e : v = a
      · subst e; rw [map_mul, cp_jF_snd, h2 _ ha, mul_one]
      · rw [map_mul, localComponent_finiteEmbedding_of_ne₂ e, h1 v (by simpa [e] using hv), one_mul]
    · have e : v ≠ a := fun e => hv (e ▸ Finset.mem_insert_self _ _)
      rw [map_mul, localComponent_finiteEmbedding_of_ne₂ e, h2 v fun c => hv (Finset.mem_insert_of_mem c), one_mul]
def IntegralOutside (K : Type) [Field K] [NumberField K] (m : ℕ) (S : Finset (RankinSelbergTheory.Pl K)) : Set (GF K m) := {h | ∀ v ∉ S, cp v h ∈ IntegralGLSubgroup v (Fin m)}
theorem isOpen_integralOutside₅ (S : Finset (RankinSelbergTheory.Pl K)) : IsOpen (IntegralOutside K m S) := by
  refine isOpen_iff_mem_nhds.2 fun h hh => ?_
  have : (fun x => h⁻¹ * x) ⁻¹' (Kf K (Fin m) : Set (GF K m)) ∈ 𝓝 h :=
    (continuous_const_mul _).continuousAt.preimage_mem_nhds (by
      rw [inv_mul_cancel]; exact (LocalHarmonicAnalysis.NumberFieldFlath.Kf_open.mem_nhds (one_mem _)))
  refine mem_of_superset this fun x hx v hv => ?_
  have := mul_mem (hh v hv) (mem_Kf.1 hx v)
  rwa [← map_mul, mul_inv_cancel_left] at this
theorem exists_mem_KS (g : GF K m) : ∃ S, g ∈ IntegralOutside K m S := by
  refine ⟨(AutomorphicRepresentationsGL.Loc.eventually_localComponent_mem_integral₂ g).toFinset, fun v hv => ?_⟩
  by_contra c
  exact hv ((Set.Finite.mem_toFinset _).2 c)
theorem continuous_finitePart_unipotent : Continuous fun x : AdelicColumnRadical m K 1 => x.1.1.2 := continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)
theorem V_emb : IsClosedEmbedding fun x : AdelicColumnRadical m K 1 => x.1.1 :=
  (AutomorphicRepresentationsGL.isClosed_normOneSubgroup.isClosedEmbedding_subtypeVal).comp (LocalHarmonicAnalysis.StrongMultiplicityOne₂.isClosed_adelicUnipotentRadicalGL _).isClosedEmbedding_subtypeVal
theorem rd : IsAdelicRestrictedProduct (e0 (K := K) (m := m)) eF (BK m) where
  c0 := Continuous.subtype_mk (continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)) _
  ce v := Continuous.subtype_mk ((continuous_localComponent₂ v).comp continuous_finitePart_unipotent) _
  Bo v := SymplecticTransfer.integralGLSubgroup_open.preimage continuous_subtype_val
  Bc v := (isClosed_Nv v).isClosedEmbedding_subtypeVal.isCompact_preimage SymplecticTransfer.integralGLSubgroup_compact
  Ao S := (isOpen_integralOutside₅ S).preimage continuous_finitePart_unipotent
  ex S y0 y := by
    obtain ⟨h, h1, h2⟩ := exists_comp (fun v => if hv : v ∈ S then (y ⟨v, hv⟩).1 else 1) S
    have hU : UniT (jG ((y0.1, h) : G K m)) := unipotent_adelic_iff.2 ⟨RankinSelbergTheory.L1.mem_archimedeanUnipotent_iff.1 y0.2, fun v => by
      by_cases hv : v ∈ S
      · show UniT (cp v h)
        rw [h1 v hv, dif_pos hv]; exact uni_iff.1 (y ⟨v, hv⟩).2
      · show UniT (cp v h)
        rw [h2 v hv]; exact SymplecticTransfer.UniT.one⟩
    have hv' := mkV_val _ hU
    refine ⟨mkV _ hU, Subtype.ext (congrArg Prod.fst hv'), fun v => Subtype.ext ?_, fun v hv => ?_⟩
    · show cp v.1 (mkV _ hU).1.1.2 = _
      rw [hv']
      show cp v.1 h = _
      rw [h1 v.1 v.2, dif_pos v.2]
    · show cp v (mkV _ hU).1.1.2 ∈ IntegralGLSubgroup v (Fin m)
      rw [hv']
      show cp v h ∈ _
      rw [h2 v hv]; exact one_mem _
  cpt C hC := by
    have hc : IsCompact ((Subtype.val '' C) ×ˢ (Kf K (Fin m) : Set (GF K m)) : Set (G K m)) :=
      (hC.image continuous_subtype_val).prod Kf_compact
    convert V_emb.isCompact_preimage hc using 1
    ext x
    simp only [mem_ofPred_eq, mem_preimage, mem_prod, SetLike.mem_coe, mem_Kf]
    refine and_congr ?_ Iff.rfl
    exact ⟨fun h => ⟨_, h, rfl⟩, by rintro ⟨y, hy, e⟩; convert hy; exact Subtype.ext e.symm⟩
theorem isHaarMeasure_localUnipotent (v : RankinSelbergTheory.Pl K) : (UnitaryWhittaker.B.νN m v).IsHaarMeasure ∧ UnitaryWhittaker.B.νN m v (BK m v) = 1 :=
  SymplecticTransfer.normalizedHaar_spec_of_isCompact_isOpen ((rd (K := K) (m := m)).Bc v) ((rd (K := K) (m := m)).Bo v) ⟨1, one_mem (IntegralGLSubgroup v (Fin m))⟩
theorem eul_V (lN : Measure (RankinSelbergTheory.ArchUnipotent K m)) [lN.IsHaarMeasure] : ∃ c : ℝ, 0 < c ∧ ∀ (S : Finset (RankinSelbergTheory.Pl K)) (a : RankinSelbergTheory.ArchUnipotent K m → ℂ)
    (b : ∀ v : RankinSelbergTheory.Pl K, UnitaryWhittaker.B.LocalUnipotentSubgroup m v → ℂ), Continuous a → (∀ v, Continuous (b v)) →
    ∫ x in IntegralOutsideFinset eF (BK m) S, a (e0 x) * ∏ v ∈ S, b v (eF v x) ∂νV m K 1 =
      c * (∫ y, a y ∂lN) * ∏ v ∈ S, ∫ y, b v y ∂UnitaryWhittaker.B.νN m v := by
  have := (LocalHarmonicAnalysis.StrongMultiplicityOne₂.qV (F := K) (n := m) 1).1
  have : ∀ v : RankinSelbergTheory.Pl K, (UnitaryWhittaker.B.νN m v).IsHaarMeasure := fun v => (isHaarMeasure_localUnipotent v).1
  exact eul_int rd _ lN (fun v => UnitaryWhittaker.B.νN m v) fun v => (isHaarMeasure_localUnipotent v).2
end UnitaryWhittaker.RestrictedProductHaarMeasure
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ComplexConjugate
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.RestrictedProductHaarMeasure
open AutomorphicRepresentationsGL RankinSelbergTheory ArchimedeanWhittakerTheory UnitaryWhittaker.B
open AutomorphicRepresentationsGL.Loc (cp continuous_localComponent₂ cp_jF_snd localComponent_finiteEmbedding_of_ne₂ Kf mem_Kf Kf_compact)
open AutomorphicComparison (GLv Rp)
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct jG ideleToAdele tG eR eC)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (psi AdelicColumnRadical νV mk1 jH mem_adelicColumnRadical sA χK finiteAdeleAddChar)
open SymplecticTransfer (UniT IntegralGLSubgroup supA)
variable {K : Type} [Field K] [NumberField K] {m : ℕ}
def GlobalProductSection (fi : ArchimedeanGL₃ K m → ℂ) (f : ∀ v : RankinSelbergTheory.Pl K, GLv (Fin m) v → ℂ) (g : G K m) : ℂ := fi g.1 * ∏ᶠ v, f v (cp v g.2)
def IsOneOnMaximalCompactOutside (f : ∀ v : RankinSelbergTheory.Pl K, GLv (Fin m) v → ℂ) (T : Finset (RankinSelbergTheory.Pl K)) : Prop := ∀ v ∉ T, ∀ k ∈ IntegralGLSubgroup v (Fin m), f v k = 1
variable {fi : ArchimedeanGL₃ K m → ℂ} {f : ∀ v : RankinSelbergTheory.Pl K, GLv (Fin m) v → ℂ} {T S : Finset (RankinSelbergTheory.Pl K)}
theorem pureTensor_eq_finset_prod (h : IsOneOnMaximalCompactOutside f T) (hS : T ⊆ S) {g : G K m} (hg : g.2 ∈ IntegralOutside K m S) :
    GlobalProductSection fi f g = fi g.1 * ∏ v ∈ S, f v (cp v g.2) := by
  rw [GlobalProductSection, finprod_eq_prod_of_mulSupport_subset]
  intro v hv
  by_contra c
  exact hv (h v (fun m => c (hS m)) _ (hg v c))
theorem continuous_pureTensor₂ (hi : Continuous fi) (hf : ∀ v, Continuous (f v)) (h : IsOneOnMaximalCompactOutside f T) : Continuous (GlobalProductSection fi f) := by
  refine continuous_iff_continuousAt.2 fun g => ?_
  obtain ⟨S0, hS0⟩ := exists_mem_KS g.2
  set S := S0 ∪ T
  have hg : g.2 ∈ IntegralOutside K m S := fun v hv => hS0 v fun c => hv (Finset.mem_union_left _ c)
  have hc : Continuous fun x : G K m => fi x.1 * ∏ v ∈ S, f v (cp v x.2) :=
    (hi.comp continuous_fst).mul (continuous_finsetProd _ fun v _ => (hf v).comp ((continuous_localComponent₂ v).comp continuous_snd))
  refine hc.continuousAt.congr ?_
  filter_upwards [((isOpen_integralOutside₅ S).preimage continuous_snd).mem_nhds hg] with x hx
  exact (pureTensor_eq_finset_prod h Finset.subset_union_right hx).symm
def archimedeanJacquetIntegrand (fi : ArchimedeanGL₃ K m → ℂ) (g : ArchimedeanGL₃ K m) (x : RankinSelbergTheory.ArchUnipotent K m) : ℂ := fi (ArchimedeanAntidiagonal K m * x.1 * g) * conj (cb false x.1)
def finitePlaceJacquetIntegrand {v : RankinSelbergTheory.Pl K} (f : GLv (Fin m) v → ℂ) (g : GLv (Fin m) v) (y : UnitaryWhittaker.B.LocalUnipotentSubgroup m v) : ℂ :=
  f (SymplecticTransfer.Jn m _ * y.1 * g) * (psi v (supA y.1.val) : ℂ)
theorem cp_JA_eq_Jn (v : RankinSelbergTheory.Pl K) : cp v (UnitaryWhittaker.B.AdelicLongWeylElement K m).2 = SymplecticTransfer.Jn m (AdelicSymplecticBasics.Fv K v) := by
  show cp v (Matrix.GeneralLinearGroup.map (algebraMap K (FiniteAdeles₄ K)) (SymplecticTransfer.Jn m K)) = _
  rw [SymplecticTransfer.map_antidiagonalMatrix, SymplecticTransfer.map_antidiagonalMatrix]
theorem conj_chi (x : AdeleRingProduct K) : conj (χb K false x) = χK K x := by
  have h1 : χb K false x = (χK K x)⁻¹ := by
    simp only [χb, Bool.false_eq_true, if_false, AddChar.inv_apply, AddChar.map_neg_eq_inv]
  have h2 : χK K x * conj (χK K x) = 1 := by rw [Complex.mul_conj', LocalHarmonicAnalysis.StrongMultiplicityOne₂.χK_nrm]; simp
  rw [h1, map_inv₀, ← eq_comm]
  exact eq_inv_of_mul_eq_one_left h2
theorem psi_sup (v : RankinSelbergTheory.Pl K) {M : Matrix (Fin m) (Fin m) (AdelicSymplecticBasics.Fv K v)} (h : SymplecticTransfer.IsIntegralMatrix₃ v M) : psi v (supA M) = 1 := by
  have hs {ι : Type} (s : Finset ι) (x : ι → AdelicSymplecticBasics.Fv K v) (hx : ∀ i ∈ s, psi v (x i) = 1) : psi v (∑ i ∈ s, x i) = 1 :=
    Finset.sum_induction x (fun y => psi v y = 1) (fun a b ha hb => by rw [AddChar.map_add_eq_mul, ha, hb, one_mul])
      (AddChar.map_zero_eq_one _) hx
  refine hs _ _ fun i _ => hs _ _ fun j _ => ?_
  split_ifs
  · exact LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi_triv v _ (h i j)
  · exact AddChar.map_zero_eq_one _
theorem chi_split (u : AdelicColumnRadical m K 1) (hu : u.1.1.2 ∈ IntegralOutside K m S) :
    χK K (sA u.1) = conj (cb false (e0 u).1) * ∏ v ∈ S, (psi v (supA (eF v u).1.val) : ℂ) := by
  have e1 : LocalHarmonicAnalysis.StrongMultiplicityOne₂.trI (sA u.1).1 = ∑ w, supA (u.1.1.1.1 w).val + ∑ w, 2 * (supA (u.1.1.1.2 w).val).re := by
    unfold LocalHarmonicAnalysis.StrongMultiplicityOne₂.trI
    congr 1
    · exact Finset.sum_congr rfl fun w _ => (SymplecticTransfer.superdiagonalSum_map₂ (eR w) (jH u.1).val).symm
    · exact Finset.sum_congr rfl fun w _ => by
        congr 2
        exact (SymplecticTransfer.superdiagonalSum_map₂ (eC w) (jH u.1).val).symm
  have e2 (v : RankinSelbergTheory.Pl K) : ev v (sA u.1).2 = supA (cp v u.1.1.2).val :=
    (SymplecticTransfer.superdiagonalSum_map₂ ((ev v).comp (RingHom.snd _ _)) (jH u.1).val).symm
  have e3 : finiteAdeleAddChar (sA u.1).2 = ∏ v ∈ S, psi v (supA (eF v u).1.val) := by
    rw [(_root_.RankinSelbergTheory.UnramifiedPrincipalSeriesFamily.finiteAdeleAddChar_eq_finprod _).2, finprod_eq_prod_of_mulSupport_subset]
    · exact Finset.prod_congr rfl fun v _ => by rw [e2]; rfl
    · intro v hv
      by_contra c
      refine hv ?_
      show psi v (ev v (sA u.1).2) = 1
      rw [e2]
      exact psi_sup v (SymplecticTransfer.mem_integralGLSubgroup.1 (hu v c)).1
  rw [LocalHarmonicAnalysis.StrongMultiplicityOne₂.χK_ap, e1, e3]
  simp only [cb, Bool.false_eq_true, if_false, Complex.conj_conj]
  rw [show ((∏ v ∈ S, psi v (supA (eF v u).1.val) : Circle) : ℂ) = ∏ v ∈ S, (psi v (supA (eF v u).1.val) : ℂ) from
    map_prod Circle.coeHom _ _]
  rfl
theorem Ph_integrand_eq_aF_mul_prod_bF (h : IsOneOnMaximalCompactOutside f T) (hS : T ⊆ S) {g : G K m} (hg : g.2 ∈ IntegralOutside K m S) {u : AdelicColumnRadical m K 1} (hu : u ∈ IntegralOutsideFinset eF (BK m) S) :
    GlobalProductSection fi f (UnitaryWhittaker.B.AdelicLongWeylElement K m * u.1.1 * g) * conj (χb K false (sA u.1)) =
      archimedeanJacquetIntegrand fi g.1 (e0 u) * ∏ v ∈ S, finitePlaceJacquetIntegrand (f v) (cp v g.2) (eF v u) := by
  have hu' : u.1.1.2 ∈ IntegralOutside K m S := hu
  have e (v : RankinSelbergTheory.Pl K) : cp v (UnitaryWhittaker.B.AdelicLongWeylElement K m * u.1.1 * g).2 = SymplecticTransfer.Jn m _ * (eF v u).1 * cp v g.2 := by
    show cp v ((UnitaryWhittaker.B.AdelicLongWeylElement K m).2 * u.1.1.2 * g.2) = _
    rw [map_mul, map_mul, cp_JA_eq_Jn]
    rfl
  have hx : (UnitaryWhittaker.B.AdelicLongWeylElement K m * u.1.1 * g).2 ∈ IntegralOutside K m S := fun v hv => by
    rw [e]
    exact mul_mem (mul_mem SymplecticTransfer.Jn_mem_integralGL (hu' v hv)) (hg v hv)
  rw [pureTensor_eq_finset_prod h hS hx, conj_chi, chi_split u hu']
  simp only [archimedeanJacquetIntegrand, finitePlaceJacquetIntegrand, Finset.prod_mul_distrib, e]
  show fi (ArchimedeanAntidiagonal K m * (e0 u).1 * g.1) * _ * _ = _
  ring
theorem continuous_genericCharacter : Continuous (LocalHarmonicAnalysis.StrongMultiplicityOne₂.genericUnipotentCharacter : ArchimedeanGL₃ K m → ℂ) := by
  unfold LocalHarmonicAnalysis.StrongMultiplicityOne₂.genericUnipotentCharacter
  have c : Continuous fun z : Circle => (z : ℂ) := continuous_subtype_val
  refine c.comp (Circle.exp.continuous.comp (continuous_const.mul ?_))
  have h1 (w : RP K) : Continuous fun u : ArchimedeanGL₃ K m => supA (u.1 w).val :=
    SymplecticTransfer.continuous_superdiagonalSum.comp (Units.continuous_val.comp ((continuous_apply w).comp continuous_fst))
  have h2 (w : CP K) : Continuous fun u : ArchimedeanGL₃ K m => supA (u.2 w).val :=
    SymplecticTransfer.continuous_superdiagonalSum.comp (Units.continuous_val.comp ((continuous_apply w).comp continuous_snd))
  exact (continuous_finsetSum _ fun w _ => h1 w).add
    (continuous_finsetSum _ fun w _ => continuous_const.mul (Complex.continuous_re.comp (h2 w)))
theorem continuous_aF (hi : Continuous fi) (g : ArchimedeanGL₃ K m) : Continuous (archimedeanJacquetIntegrand fi g) := by
  unfold archimedeanJacquetIntegrand
  simp only [cb, Bool.false_eq_true, if_false, Complex.conj_conj]
  exact (hi.comp ((continuous_const.mul continuous_subtype_val).mul continuous_const)).mul (continuous_genericCharacter.comp continuous_subtype_val)
theorem continuous_bF {v : RankinSelbergTheory.Pl K} {f : GLv (Fin m) v → ℂ} (hi : Continuous f) (g : GLv (Fin m) v) : Continuous (finitePlaceJacquetIntegrand f g) := by
  unfold finitePlaceJacquetIntegrand
  have c : Continuous fun z : Circle => (z : ℂ) := continuous_subtype_val
  exact (hi.comp ((continuous_const.mul continuous_subtype_val).mul continuous_const)).mul
    (c.comp ((LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi_cont v).comp (SymplecticTransfer.continuous_superdiagonalSum.comp (Units.continuous_val.comp continuous_subtype_val))))
theorem box (lN : Measure (RankinSelbergTheory.ArchUnipotent K m)) {c : ℝ} (hc : ∀ (S : Finset (RankinSelbergTheory.Pl K)) (a : RankinSelbergTheory.ArchUnipotent K m → ℂ)
    (b : ∀ v : RankinSelbergTheory.Pl K, UnitaryWhittaker.B.LocalUnipotentSubgroup m v → ℂ), Continuous a → (∀ v, Continuous (b v)) →
    ∫ x in IntegralOutsideFinset eF (BK m) S, a (e0 x) * ∏ v ∈ S, b v (eF v x) ∂νV m K 1 =
      c * (∫ y, a y ∂lN) * ∏ v ∈ S, ∫ y, b v y ∂UnitaryWhittaker.B.νN m v) (hi : Continuous fi) (hf : ∀ v, Continuous (f v))
    (h : IsOneOnMaximalCompactOutside f T) (hS : T ⊆ S) {g : G K m} (hg : g.2 ∈ IntegralOutside K m S) :
    ∫ u in IntegralOutsideFinset eF (BK m) S, GlobalProductSection fi f (UnitaryWhittaker.B.AdelicLongWeylElement K m * u.1.1 * g) * conj (χb K false (sA u.1)) ∂νV m K 1 =
      c * ArchimedeanWhittakerTheory.Jac lN fi g.1 * ∏ v ∈ S, UnitaryWhittaker.B.LocalJacquetIntegral v (f v) (cp v g.2) := by
  have e := setIntegral_congr_fun (μ := νV m K 1) (s := IntegralOutsideFinset eF (BK m) S)
    (f := fun u : AdelicColumnRadical m K 1 => GlobalProductSection fi f (UnitaryWhittaker.B.AdelicLongWeylElement K m * u.1.1 * g) * conj (χb K false (sA u.1)))
    (g := fun u : AdelicColumnRadical m K 1 => archimedeanJacquetIntegrand fi g.1 (e0 u) * ∏ v ∈ S, finitePlaceJacquetIntegrand (f v) (cp v g.2) (eF v u))
    (rd.Ao S).measurableSet fun u hu => Ph_integrand_eq_aF_mul_prod_bF h hS hg hu
  rw [e, hc S _ _ (continuous_aF hi _) fun v => continuous_bF (hf v) _]
  rfl
theorem lim_box {F : AdelicColumnRadical m K 1 → ℂ} (hF : Integrable F (νV m K 1)) :
    Tendsto (fun S : Finset (RankinSelbergTheory.Pl K) => ∫ u in IntegralOutsideFinset eF (BK m) S, F u ∂νV m K 1) atTop (𝓝 (∫ u, F u ∂νV m K 1)) := by
  have hU : ⋃ S : Finset (RankinSelbergTheory.Pl K), IntegralOutsideFinset eF (BK m) S = univ := Set.eq_univ_of_forall fun u => by
    obtain ⟨S, hS⟩ := exists_mem_KS u.1.1.2
    exact Set.mem_iUnion.2 ⟨S, hS⟩
  have := tendsto_setIntegral_of_monotone (μ := νV m K 1) (f := F) (s := fun S : Finset (RankinSelbergTheory.Pl K) => IntegralOutsideFinset eF (BK m) S)
    (fun S => (rd.Ao S).measurableSet) (fun S S' hS u hu v hv => hu v fun c => hv (hS c)) (by rw [hU]; exact hF.integrableOn)
  rwa [hU, setIntegral_univ] at this
end UnitaryWhittaker.RestrictedProductHaarMeasure
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ComplexConjugate
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.RestrictedProductHaarMeasure
open AutomorphicRepresentationsGL RankinSelbergTheory ArchimedeanWhittakerTheory UnitaryWhittaker.B
open AutomorphicRepresentationsGL.Loc (cp continuous_localComponent₂ cp_jF_snd localComponent_finiteEmbedding_of_ne₂ Kf mem_Kf Kf_compact)
open AutomorphicComparison (GLv Rp)
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct jG ideleToAdele tG eR eC)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (psi AdelicColumnRadical νV mk1 jH mem_adelicColumnRadical sA χK finiteAdeleAddChar)
open SymplecticTransfer (UniT IntegralGLSubgroup supA)
variable {K : Type} [Field K] [NumberField K] {m : ℕ}
theorem integrable_bF {v : RankinSelbergTheory.Pl K} {f : GLv (Fin m) v → ℂ} {g : GLv (Fin m) v}
    (hI : Integrable (fun u : UnitaryWhittaker.B.LocalUnipotentSubgroup m v => f (SymplecticTransfer.Jn m _ * u.1 * g)) (UnitaryWhittaker.B.νN m v)) : Integrable (finitePlaceJacquetIntegrand f g) (UnitaryWhittaker.B.νN m v) := by
  have c : Continuous fun z : Circle => (z : ℂ) := continuous_subtype_val
  have hp : Continuous fun u : UnitaryWhittaker.B.LocalUnipotentSubgroup m v => (psi v (supA u.1.val) : ℂ) :=
    c.comp ((LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi_cont v).comp (SymplecticTransfer.continuous_superdiagonalSum.comp (Units.continuous_val.comp continuous_subtype_val)))
  exact hI.mul_bdd (c := 1) hp.aestronglyMeasurable (.of_forall fun u => (Circle.norm_coe _).le)
theorem norm_JL_one_sub_one_le_integral {v : RankinSelbergTheory.Pl K} {f : GLv (Fin m) v → ℂ} (h1 : ∀ k ∈ IntegralGLSubgroup v (Fin m), f k = 1)
    (hI : Integrable (fun u : UnitaryWhittaker.B.LocalUnipotentSubgroup m v => f (SymplecticTransfer.Jn m _ * u.1 * 1)) (UnitaryWhittaker.B.νN m v)) :
    ‖UnitaryWhittaker.B.LocalJacquetIntegral v f 1 - 1‖ ≤ ∫ u : {u : UnitaryWhittaker.B.LocalUnipotentSubgroup m v | u.1 ∉ IntegralGLSubgroup v (Fin m)}, ‖f (SymplecticTransfer.Jn m _ * u.1.1)‖ ∂(UnitaryWhittaker.B.νN m v).comap Subtype.val := by
  have hs : MeasurableSet (BK m v : Set (UnitaryWhittaker.B.LocalUnipotentSubgroup m v)) := (rd (K := K) (m := m)).Bo v |>.measurableSet
  have hs' : MeasurableSet {u : UnitaryWhittaker.B.LocalUnipotentSubgroup m v | u.1 ∉ IntegralGLSubgroup v (Fin m)} := hs.compl
  have hb := integrable_bF hI
  have := (isHaarMeasure_localUnipotent (m := m) v).1
  have e1 : ∫ u in (BK m v : Set (UnitaryWhittaker.B.LocalUnipotentSubgroup m v)), finitePlaceJacquetIntegrand f 1 u ∂UnitaryWhittaker.B.νN m v = 1 := by
    rw [setIntegral_congr_fun (g := fun _ => (1 : ℂ)) hs fun u hu => ?_, setIntegral_const, measureReal_def, (isHaarMeasure_localUnipotent (m := m) v).2]
    · simp
    · have hu' : u.1 ∈ IntegralGLSubgroup v (Fin m) := hu
      simp only [finitePlaceJacquetIntegrand, mul_one]
      rw [h1 _ (mul_mem SymplecticTransfer.Jn_mem_integralGL hu'), psi_sup v (SymplecticTransfer.mem_integralGLSubgroup.1 hu').1]
      simp
  have e2 : UnitaryWhittaker.B.LocalJacquetIntegral v f 1 = 1 + ∫ u in {u : UnitaryWhittaker.B.LocalUnipotentSubgroup m v | u.1 ∉ IntegralGLSubgroup v (Fin m)}, finitePlaceJacquetIntegrand f 1 u ∂UnitaryWhittaker.B.νN m v := by
    rw [← e1]
    exact (integral_add_compl hs hb).symm
  rw [e2, add_sub_cancel_left, integral_subtype_comap hs' fun u : UnitaryWhittaker.B.LocalUnipotentSubgroup m v => ‖f (SymplecticTransfer.Jn m _ * u.1)‖]
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  refine integral_congr_ae (.of_forall fun u => ?_)
  simp only [finitePlaceJacquetIntegrand, mul_one, norm_mul]
  rw [show ‖(psi v (supA u.1.val) : ℂ)‖ = 1 from Circle.norm_coe _, mul_one]
theorem exists_P (a : RankinSelbergTheory.Pl K → ℂ) (h0 : ∀ v, a v ≠ 0) (C : ℝ) (hb : ∀ᶠ v in cofinite, ‖a v - 1‖ ≤ C * SymplecticTransfer.qv v ^ (-2 : ℝ)) :
    ∃ P, P ≠ 0 ∧ HasProd a P := by
  have h1 : Summable fun v => a v - 1 := Summable.of_norm_bounded_eventually ((SymplecticTransfer.summable_residueCard_rpow_neg₂ one_lt_two).mul_left C) hb
  have h2 := Complex.summable_log_one_add_of_summable h1
  simp only [add_sub_cancel] at h2
  exact ⟨_, Complex.exp_ne_zero _, Complex.hasProd_of_hasSum_log h0 h2.hasSum⟩
theorem euler (lN : Measure (RankinSelbergTheory.ArchUnipotent K m)) {c : ℝ} (hc : ∀ (S : Finset (RankinSelbergTheory.Pl K)) (a : RankinSelbergTheory.ArchUnipotent K m → ℂ)
    (b : ∀ v : RankinSelbergTheory.Pl K, UnitaryWhittaker.B.LocalUnipotentSubgroup m v → ℂ), Continuous a → (∀ v, Continuous (b v)) →
    ∫ x in IntegralOutsideFinset eF (BK m) S, a (e0 x) * ∏ v ∈ S, b v (eF v x) ∂νV m K 1 =
      c * (∫ y, a y ∂lN) * ∏ v ∈ S, ∫ y, b v y ∂UnitaryWhittaker.B.νN m v)
    {fi : ArchimedeanGL₃ K m → ℂ} {f : ∀ v : RankinSelbergTheory.Pl K, GLv (Fin m) v → ℂ} {T : Finset (RankinSelbergTheory.Pl K)}
    (hi : Continuous fi) (hf : ∀ v, Continuous (f v)) (h : IsOneOnMaximalCompactOutside f T)
    {P : ℂ} (hP : HasProd (fun v => UnitaryWhittaker.B.LocalJacquetIntegral v (f v) 1) P) (h0 : ∀ v, UnitaryWhittaker.B.LocalJacquetIntegral v (f v) 1 ≠ 0)
    (hW : ∀ᶠ v in cofinite, ∀ k ∈ IntegralGLSubgroup v (Fin m), UnitaryWhittaker.B.LocalJacquetIntegral v (f v) k / UnitaryWhittaker.B.LocalJacquetIntegral v (f v) 1 = 1) (g : G K m)
    (hF : Integrable (fun u : AdelicColumnRadical m K 1 => GlobalProductSection fi f (UnitaryWhittaker.B.AdelicLongWeylElement K m * u.1.1 * g) * conj (χb K false (sA u.1))) (νV m K 1)) :
    ∫ u : AdelicColumnRadical m K 1, GlobalProductSection fi f (UnitaryWhittaker.B.AdelicLongWeylElement K m * u.1.1 * g) * conj (χb K false (sA u.1)) ∂νV m K 1 =
      c * ArchimedeanWhittakerTheory.Jac lN fi g.1 * (P * ∏ᶠ v, UnitaryWhittaker.B.LocalJacquetIntegral v (f v) (cp v g.2) / UnitaryWhittaker.B.LocalJacquetIntegral v (f v) 1) := by
  obtain ⟨S0, hS0⟩ := exists_mem_KS g.2
  set T1 := (eventually_cofinite.1 hW).toFinset
  have hT1 : ∀ v ∉ T1, ∀ k ∈ IntegralGLSubgroup v (Fin m), UnitaryWhittaker.B.LocalJacquetIntegral v (f v) k / UnitaryWhittaker.B.LocalJacquetIntegral v (f v) 1 = 1 := fun v hv => by
    by_contra c'
    exact hv ((Set.Finite.mem_toFinset _).2 c')
  set S1 := S0 ∪ T ∪ T1
  have hP' : Tendsto (fun S : Finset (RankinSelbergTheory.Pl K) => ∏ v ∈ S, UnitaryWhittaker.B.LocalJacquetIntegral v (f v) 1) atTop (𝓝 P) := hP
  refine tendsto_nhds_unique (lim_box hF) (Tendsto.congr' ?_ ((hP'.mul_const _).const_mul _))
  filter_upwards [eventually_ge_atTop S1] with S hS
  have s0 : S0 ⊆ S := fun v hv => hS (Finset.mem_union_left _ (Finset.mem_union_left _ hv))
  have sT : T ⊆ S := fun v hv => hS (Finset.mem_union_left _ (Finset.mem_union_right _ hv))
  have s1 : T1 ⊆ S := fun v hv => hS (Finset.mem_union_right _ hv)
  have hg : g.2 ∈ IntegralOutside K m S := fun v hv => hS0 v fun c => hv (s0 c)
  rw [box lN hc hi hf h sT hg, finprod_eq_prod_of_mulSupport_subset (s := S), ← Finset.prod_mul_distrib]
  · congr 1
    refine Finset.prod_congr rfl fun v _ => ?_
    rw [mul_div_cancel₀ _ (h0 v)]
  · intro v hv
    by_contra c'
    exact hv (hT1 v (fun m => c' (s1 m)) _ (hg v c'))
end UnitaryWhittaker.RestrictedProductHaarMeasure
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ComplexConjugate
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.RestrictedProductHaarMeasure
open AutomorphicRepresentationsGL RankinSelbergTheory ArchimedeanWhittakerTheory UnitaryWhittaker.B
open AutomorphicComparison (GLv Rp)
variable {K : Type} [Field K] [NumberField K] {m : ℕ}
theorem realCharacter_one (e : ℕ) (u : ℂ) : chR e u 1 = 1 := by simp [chR]
theorem complexCharacter_one₂ (k : ℤ) (u : ℂ) : chC k u 1 = 1 := by simp [chC]
theorem nrm_exp (z : ℂ) : ‖((Real.exp 1 : ℝ) : ℂ) ^ z‖ = Real.exp z.re := by
  rw [Complex.norm_cpow_eq_rpow_re_of_pos (Real.exp_pos 1), Real.exp_one_rpow]
theorem re_zero_R {χ : Hecke K} {e u l z} (hU : UHe χ) (hH : HasHeckeInfinityType χ e u l z) (w : RP K) : (u w).re = 0 := by
  set a : ℝˣ := Units.mk0 (Real.exp 1) (Real.exp_ne_zero 1)
  set x : (RP K → ℝˣ) × (CP K → ℂˣ) := (Pi.mulSingle w a, 1) with hx
  have h1 := hH x
  have h2 : ∏ w', chR (e w') (u w') (x.1 w' : ℝ) = chR (e w) (u w) (Real.exp 1) := by
    rw [Finset.prod_eq_single w]
    · simp [hx, a]
    · intro b _ hb
      simp [hx, Pi.mulSingle_eq_of_ne hb, realCharacter_one]
    · simp
  have h3 : ∏ w', chC (l w') (z w') (x.2 w' : ℂ) = 1 := Finset.prod_eq_one fun b _ => by simp [hx, complexCharacter_one₂]
  rw [h2, h3, mul_one] at h1
  have h4 := hU (x, 1)
  rw [h1] at h4
  have h5 : ‖chR (e w) (u w) (Real.exp 1)‖ = Real.exp (u w).re := by
    simp only [chR, abs_of_pos (Real.exp_pos 1), sign_pos (Real.exp_pos 1)]
    rw [norm_mul, nrm_exp]; simp
  rw [h5] at h4
  exact Real.exp_eq_one_iff _ |>.1 h4
theorem re_zero_C {χ : Hecke K} {e u l z} (hU : UHe χ) (hH : HasHeckeInfinityType χ e u l z) (w : CP K) : (z w).re = 0 := by
  set a : ℂˣ := Units.mk0 ((Real.exp 1 : ℝ) : ℂ) (by exact_mod_cast Real.exp_ne_zero 1)
  set x : (RP K → ℝˣ) × (CP K → ℂˣ) := (1, Pi.mulSingle w a) with hx
  have h1 := hH x
  have h2 : ∏ w', chC (l w') (z w') (x.2 w' : ℂ) = chC (l w) (z w) ((Real.exp 1 : ℝ) : ℂ) := by
    rw [Finset.prod_eq_single w]
    · simp [hx, a]
    · intro b _ hb
      simp [hx, Pi.mulSingle_eq_of_ne hb, complexCharacter_one₂]
    · simp
  have h3 : ∏ w', chR (e w') (u w') (x.1 w' : ℝ) = 1 := Finset.prod_eq_one fun b _ => by simp [hx, realCharacter_one]
  rw [h2, h3, one_mul] at h1
  have h4 := hU (x, 1)
  rw [h1] at h4
  have hn : ‖((Real.exp 1 : ℝ) : ℂ)‖ = Real.exp 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos 1).le]
  have h5 : ‖chC (l w) (z w) ((Real.exp 1 : ℝ) : ℂ)‖ = Real.exp (2 * (z w).re) := by
    have h0 : ((Real.exp 1 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast Real.exp_ne_zero 1
    simp only [chC, hn, div_self h0, _root_.one_zpow, one_mul]
    rw [nrm_exp]; simp
  rw [h5] at h4
  have := Real.exp_eq_one_iff _ |>.1 h4
  linarith
theorem coneS_of_cone {c : ℝ} {e l μ} {χ : Fin m → Hecke K} {s : Fin m → ℂ} (hc : Cone c μ) (hF : HasHeckeFamilyInfinityType χ s e l μ) : InShiftedDominantCone c s := by
  intro i j hij
  obtain ⟨w⟩ : Nonempty (InfinitePlace K) := inferInstance
  by_cases hw : w.IsReal
  · have hi := re_zero_R (hF i).1 (hF i).2 ⟨w, hw⟩
    have hj := re_zero_R (hF j).1 (hF j).2 ⟨w, hw⟩
    have := (hc i j hij).1 ⟨w, hw⟩
    simp only [Complex.sub_re] at hi hj
    linarith
  · have hw' : w.IsComplex := InfinitePlace.not_isReal_iff_isComplex.1 hw
    have hi := re_zero_C (hF i).1 (hF i).2 ⟨w, hw'⟩
    have hj := re_zero_C (hF j).1 (hF j).2 ⟨w, hw'⟩
    have := (hc i j hij).2 ⟨w, hw'⟩
    simp only [Complex.sub_re] at hi hj
    linarith
theorem cpow_prod' {ι : Type} (s : Finset ι) (x : ι → ℝ) (h : ∀ i, 0 ≤ x i) (Z : ℂ) :
    ((∏ i ∈ s, x i : ℝ) : ℂ) ^ Z = ∏ i ∈ s, (x i : ℂ) ^ Z := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg (h a)
      (Finset.prod_nonneg fun i _ => h i), ih]
theorem arR (e : ℕ) (μ s ρ : ℂ) {x : ℝ} (hx : x ≠ 0) :
    chR e (μ - s) x * ((|x| : ℝ) : ℂ) ^ (s + ρ) = chR e μ x * ((‖x‖ : ℝ) : ℂ) ^ ((Module.finrank ℝ ℝ : ℂ) * ρ) := by
  have h0 : ((|x| : ℝ) : ℂ) ≠ 0 := by exact_mod_cast abs_ne_zero.2 hx
  have h1 : ((|x| : ℝ) : ℂ) ^ μ = ((|x| : ℝ) : ℂ) ^ (μ - s) * ((|x| : ℝ) : ℂ) ^ s := by
    rw [← Complex.cpow_add _ _ h0]; simp
  rw [Real.norm_eq_abs, Module.finrank_self, chR, chR, h1, Complex.cpow_add _ _ h0]
  simp only [Nat.cast_one, one_mul]
  ring
theorem sq_cpow {r : ℝ} (hr : 0 ≤ r) (Z : ℂ) : ((r ^ 2 : ℝ) : ℂ) ^ Z = (r : ℂ) ^ Z * (r : ℂ) ^ Z := by
  rw [sq, Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg hr hr]
theorem arC (k : ℤ) (μ s ρ : ℂ) {z : ℂ} (hz : z ≠ 0) :
    chC k (μ - s) z * ((‖z‖ ^ 2 : ℝ) : ℂ) ^ (s + ρ) = chC k μ z * ((‖z‖ : ℝ) : ℂ) ^ ((Module.finrank ℝ ℂ : ℂ) * ρ) := by
  have h0 : ((‖z‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hz
  rw [sq_cpow (norm_nonneg z), Complex.finrank_real_complex, chC, chC, mul_assoc, mul_assoc, ← Complex.cpow_add _ _ h0,
    ← Complex.cpow_add _ _ h0, ← Complex.cpow_add _ _ h0]
  congr 2
  push_cast
  ring
end UnitaryWhittaker.RestrictedProductHaarMeasure
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ComplexConjugate
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.RestrictedProductHaarMeasure
open AutomorphicRepresentationsGL RankinSelbergTheory ArchimedeanWhittakerTheory UnitaryWhittaker.B
open AutomorphicRepresentationsGL.Loc (cp continuous_localComponent₂ Kf mem_Kf)
open AutomorphicComparison (GLv Rp)
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct jG ideleToAdele tG eR eC)
open RankinSelbergTheory.EisensteinWhittakerGL2 (evU)
open SymplecticTransfer (IntegralGLSubgroup)
variable {K : Type} [Field K] [NumberField K] {m : ℕ}
theorem nrm_ae (y : (FiniteAdeles₄ K)ˣ) : ∀ᶠ v in cofinite, ‖ev v y.val‖ = 1 := by
  filter_upwards [AutomorphicRepresentationsGL.ev_int y.val, AutomorphicRepresentationsGL.ev_int (y⁻¹).val] with v h1 h2
  have h3 : ‖ev v y.val‖ * ‖ev v (y⁻¹).val‖ = 1 := by
    rw [← norm_mul, ← map_mul, Units.mul_inv, map_one, norm_one]
  refine le_antisymm h1 ?_
  by_contra c
  have : ‖ev v y.val‖ * ‖ev v (y⁻¹).val‖ < 1 :=
    (mul_le_of_le_one_right (norm_nonneg _) h2).trans_lt (not_le.1 c)
  linarith
theorem id1 {χ : Hecke K} {e u l z} (hH : HasHeckeInfinityType χ e u l z) (t : IdeleGroup₃ K) (Z : ℂ) {S : Finset (RankinSelbergTheory.Pl K)}
    (h1 : ∀ v ∉ S, ‖ev v t.2.val‖ = 1) (h2 : ∀ v ∉ S, (χ.loc v (evU v t.2) : ℂ) = 1) :
    (χ.χ t : ℂ) * (abI t : ℂ) ^ Z = (∏ w, chR (e w) (u w) (t.1.1 w : ℝ) * ((|(t.1.1 w : ℝ)| : ℝ) : ℂ) ^ Z) *
      (∏ w, chC (l w) (z w) (t.1.2 w : ℂ) * ((‖(t.1.2 w : ℂ)‖ ^ 2 : ℝ) : ℂ) ^ Z) *
      ∏ v ∈ S, (χ.loc v (evU v t.2) : ℂ) * ((‖ev v t.2.val‖ : ℝ) : ℂ) ^ Z := by
  have e1 : χ.χ t = χ.χ (t.1, 1) * χ.χ (1, t.2) := by
    rw [← map_mul]; congr 1; exact Prod.ext (mul_one _).symm (one_mul _).symm
  have e2 : (∏ᶠ v, ‖ev v t.2.val‖) = ∏ v ∈ S, ‖ev v t.2.val‖ :=
    finprod_eq_prod_of_mulSupport_subset _ fun v hv => by
      by_contra c
      exact hv (h1 v c)
  have e3 : (χ.χ (1, t.2) : ℂ) = ∏ v ∈ S, (χ.loc v (evU v t.2) : ℂ) := by
    rw [(_root_.RankinSelbergTheory.UnramifiedPrincipalSeriesFamily.finChar1 χ t.2).2]
    refine finprod_eq_prod_of_mulSupport_subset _ fun v hv => ?_
    by_contra c
    exact hv (h2 v c)
  have e4 : (abI t : ℂ) ^ Z = (∏ w, ((|(t.1.1 w : ℝ)| : ℝ) : ℂ) ^ Z) * (∏ w, ((‖(t.1.2 w : ℂ)‖ ^ 2 : ℝ) : ℂ) ^ Z) *
      ∏ v ∈ S, ((‖ev v t.2.val‖ : ℝ) : ℂ) ^ Z := by
    have a1 : 0 ≤ ∏ w, |(t.1.1 w : ℝ)| := Finset.prod_nonneg fun _ _ => abs_nonneg _
    have a2 : 0 ≤ ∏ w, ‖(t.1.2 w : ℂ)‖ ^ 2 := Finset.prod_nonneg fun _ _ => by positivity
    have a3 : 0 ≤ ∏ v ∈ S, ‖ev v t.2.val‖ := Finset.prod_nonneg fun _ _ => norm_nonneg _
    rw [abI, e2, Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg (mul_nonneg a1 a2) a3, Complex.ofReal_mul,
      Complex.mul_cpow_ofReal_nonneg a1 a2,
      cpow_prod' _ _ (fun _ => abs_nonneg _), cpow_prod' _ _ (fun _ => by positivity), cpow_prod' _ _ (fun _ => norm_nonneg _)]
  rw [e1, Units.val_mul, hH t.1, e3, e4]
  simp only [Finset.prod_mul_distrib]
  ring
theorem Ph_borel_equivariant {e l μ} {χ : Fin m → Hecke K} {s : Fin m → ℂ} {fi : ArchimedeanGL₃ K m → ℂ} {f : ∀ v : RankinSelbergTheory.Pl K, GLv (Fin m) v → ℂ}
    {T : Finset (RankinSelbergTheory.Pl K)} (hF : HasHeckeFamilyInfinityType χ s e l μ) (hi : Sect e l μ fi) (hf : ∀ v, UnitaryWhittaker.B.IsLocalBorelSection χ s v (f v)) (h : IsOneOnMaximalCompactOutside f T)
    (b : G K m) (t : Fin m → IdeleGroup₃ K) (g : G K m) (hb : (jG b).val.BlockTriangular id) (ht : ∀ i, (jG b).val i i = ideleToAdele (t i)) :
    GlobalProductSection fi f (b * g) = (∏ i, ((χ i).χ (t i) : ℂ) * (abI (t i) : ℂ) ^ (s i + rhoB m i)) * GlobalProductSection fi f g := by
  set Z : Fin m → ℂ := fun i => s i + rhoB m i with hZ
  set d : Fin m → RankinSelbergTheory.Pl K → ℂ := fun i v => ((χ i).loc v (evU v (t i).2) : ℂ) * ((‖ev v (t i).2.val‖ : ℝ) : ℂ) ^ Z i with hd
  have fin1 : ∀ i, ∃ S : Finset (RankinSelbergTheory.Pl K), (∀ v ∉ S, ‖ev v (t i).2.val‖ = 1) ∧ ∀ v ∉ S, ((χ i).loc v (evU v (t i).2) : ℂ) = 1 := fun i => by
    refine ⟨(eventually_cofinite.1 (nrm_ae (t i).2)).toFinset ∪ (_root_.RankinSelbergTheory.UnramifiedPrincipalSeriesFamily.finChar1 (χ i) (t i).2).1.toFinset, fun v hv => ?_, fun v hv => ?_⟩
    · by_contra c
      exact hv (Finset.mem_union_left _ ((Set.Finite.mem_toFinset _).2 c))
    · by_contra c
      exact hv (Finset.mem_union_right _ ((Set.Finite.mem_toFinset _).2 c))
  choose Si hS1 hS2 using fin1
  obtain ⟨Sb, hSb⟩ := exists_mem_KS b.2
  obtain ⟨Sg, hSg⟩ := exists_mem_KS g.2
  set S := (Finset.univ.biUnion Si) ∪ Sb ∪ Sg ∪ T with hS
  have mSi : ∀ i, Si i ⊆ S := fun i v hv => Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
    (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, hv⟩)))
  have mSb : Sb ⊆ S := fun v hv => Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hv))
  have mSg : Sg ⊆ S := fun v hv => Finset.mem_union_left _ (Finset.mem_union_right _ hv)
  have mT : T ⊆ S := fun v hv => Finset.mem_union_right _ hv
  have kb : b.2 ∈ IntegralOutside K m S := fun v hv => hSb v fun c => hv (mSb c)
  have kg : g.2 ∈ IntegralOutside K m S := fun v hv => hSg v fun c => hv (mSg c)
  have kbg : (b * g).2 ∈ IntegralOutside K m S := fun v hv => by
    show cp v (b.2 * g.2) ∈ _
    rw [map_mul]; exact mul_mem (kb v hv) (kg v hv)
  have loc (v : RankinSelbergTheory.Pl K) (x : GLv (Fin m) v) : f v (cp v b.2 * x) = (∏ i, d i v) * f v x := by
    refine ((hf v).2 (cp v b.2) (fun i => evU v (t i).2) x (fun i j hij => ?_) fun i => ?_).trans ?_
    · show ev v (b.2.val i j) = 0
      have : (jG b).val i j = 0 := hb hij
      rw [show b.2.val i j = ((jG b).val i j).2 from rfl, this]
      simp
    · show ev v (b.2.val i i) = ev v (t i).2.val
      rw [show b.2.val i i = ((jG b).val i i).2 from rfl, ht i]
      rfl
    · rfl
  have hB : InArchimedeanBorel b.1 := ⟨fun w i j hij => by
      have : (jG b).val i j = 0 := hb hij
      show eR w ((jG b).val i j) = 0
      rw [this, map_zero], fun w i j hij => by
      have : (jG b).val i j = 0 := hb hij
      show eC w ((jG b).val i j) = 0
      rw [this, map_zero]⟩
  have dR (w : RP K) (i : Fin m) : (b.1.1 w).val i i = ((t i).1.1 w : ℝ) := by
    show eR w ((jG b).val i i) = _
    rw [ht i]; rfl
  have dC (w : CP K) (i : Fin m) : (b.1.2 w).val i i = ((t i).1.2 w : ℂ) := by
    show eC w ((jG b).val i i) = _
    rw [ht i]; rfl
  have arch : cBI e l μ b.1 = (∏ i, ∏ w, chR (e w i) (μ.1 w i - s i) ((t i).1.1 w : ℝ) * ((|((t i).1.1 w : ℝ)| : ℝ) : ℂ) ^ Z i) *
      ∏ i, ∏ w, chC (l w i) (μ.2 w i - s i) ((t i).1.2 w : ℂ) * ((‖((t i).1.2 w : ℂ)‖ ^ 2 : ℝ) : ℂ) ^ Z i := by
    rw [cBI, Finset.prod_comm (s := Finset.univ (α := Fin m)), Finset.prod_comm (s := Finset.univ (α := Fin m))]
    congr 1
    · refine Finset.prod_congr rfl fun w _ => ?_
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [arR _ _ _ _ ((t i).1.1 w).ne_zero, dR]
    · refine Finset.prod_congr rfl fun w _ => ?_
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [arC _ _ _ _ ((t i).1.2 w).ne_zero, dC]
  have glob : (∏ i, ((χ i).χ (t i) : ℂ) * (abI (t i) : ℂ) ^ Z i) = cBI e l μ b.1 * ∏ v ∈ S, ∏ i, d i v := by
    rw [arch, Finset.prod_comm (s := S), ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    exact id1 (hF i).2 (t i) (Z i) (fun v hv => hS1 i v fun c => hv (mSi i c)) fun v hv => hS2 i v fun c => hv (mSi i c)
  rw [glob, pureTensor_eq_finset_prod h mT kbg, pureTensor_eq_finset_prod h mT kg]
  have e1 : (b * g).1 = b.1 * g.1 := rfl
  have e2 (v : RankinSelbergTheory.Pl K) : cp v (b * g).2 = cp v b.2 * cp v g.2 := map_mul _ _ _
  simp only [e1, e2, loc, Finset.prod_mul_distrib, hi.2 _ _ hB]
  ring
theorem gsec_Ph_of_local_sections {e l μ} {χ : Fin m → Hecke K} {s : Fin m → ℂ} {fi : ArchimedeanGL₃ K m → ℂ} {f : ∀ v : RankinSelbergTheory.Pl K, GLv (Fin m) v → ℂ}
    {T : Finset (RankinSelbergTheory.Pl K)} (hF : HasHeckeFamilyInfinityType χ s e l μ) (hi : Sect e l μ fi) (hf : ∀ v, UnitaryWhittaker.B.IsLocalBorelSection χ s v (f v)) (h : IsOneOnMaximalCompactOutside f T) :
    IsGlobalBorelSection χ s (GlobalProductSection fi f) :=
  ⟨continuous_pureTensor₂ hi.1 (fun v => (SymplecticTransfer.FSmooth.isLocallyConstant (hf v).1).continuous) h, fun b t g hb ht => Ph_borel_equivariant hF hi hf h b t g hb ht⟩
end UnitaryWhittaker.RestrictedProductHaarMeasure
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ComplexConjugate
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.RestrictedProductHaarMeasure
open AutomorphicRepresentationsGL RankinSelbergTheory ArchimedeanWhittakerTheory UnitaryWhittaker.B
open AutomorphicRepresentationsGL.Loc (cp)
open AutomorphicComparison (GLv Rp)
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct jG ideleToAdele tG eR eC)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (psi AdelicColumnRadical νV sA χK)
open SymplecticTransfer (UniT IntegralGLSubgroup supA)
variable {K : Type} [Field K] [NumberField K] {m : ℕ}
theorem coneS_mono {c c' : ℝ} {s : Fin m → ℂ} (h : c' ≤ c) (hs : InShiftedDominantCone c s) : InShiftedDominantCone c' s :=
  fun i j hij => h.trans (hs i j hij)
theorem integrable_mul_conj_character {Φ : G K m → ℂ} {g : G K m} (h : Integrable (fun u : AdelicColumnRadical m K 1 => Φ (UnitaryWhittaker.B.AdelicLongWeylElement K m * u.1.1 * g)) (νV m K 1)) :
    Integrable (fun u : AdelicColumnRadical m K 1 => Φ (UnitaryWhittaker.B.AdelicLongWeylElement K m * u.1.1 * g) * conj (χb K false (sA u.1))) (νV m K 1) := by
  simp only [conj_chi]
  exact h.mul_bdd (c := 1) (LocalHarmonicAnalysis.StrongMultiplicityOne₂.χK_cont.comp (LocalHarmonicAnalysis.StrongMultiplicityOne₂.sA_cont.comp continuous_subtype_val)).aestronglyMeasurable
    (.of_forall fun u => (LocalHarmonicAnalysis.StrongMultiplicityOne₂.χK_nrm _).le)
theorem whittakerCoefficient_const_mul (κ : ℂ) (χ : AddChar (AdeleRingProduct K) ℂ) (φ : G K m → ℂ) (g : G K m) :
    PartialWhittakerCoefficient χ 1 (fun x => κ * φ x) g = κ * PartialWhittakerCoefficient χ 1 φ g := by
  simp only [PartialWhittakerCoefficient, mul_assoc]
  exact integral_const_mul _ _
theorem div_const_mem_whittakerModel {v : RankinSelbergTheory.Pl K} {ρ : Rp (GLv (Fin m) v)} {ψ : AddChar (AdelicSymplecticBasics.Fv K v) Circle} {W : GLv (Fin m) v → ℂ}
    (h : W ∈ AutomorphicRepresentationsGL.Wh ρ ψ) (a : ℂ) : (fun g => W g / a) ∈ AutomorphicRepresentationsGL.Wh ρ ψ ∧
      ∀ u, UniT u → ∀ g, W (u * g) / a = (ψ (supA u.val) : ℂ) * (W g / a) := by
  obtain ⟨Λ, h1, y, rfl⟩ := h
  refine ⟨⟨a⁻¹ • Λ, fun u hu y' => ?_, y, funext fun g => ?_⟩, fun u hu g => ?_⟩
  · simp only [LinearMap.smul_apply, h1 u hu, smul_eq_mul]
    ring
  · simp [div_eq_inv_mul]
  · show Λ (ρ.π (u * g) y) / a = _ * (Λ (ρ.π g y) / a)
    rw [map_mul, Module.End.mul_apply, h1 u hu, mul_div_assoc]
end UnitaryWhittaker.RestrictedProductHaarMeasure
namespace UnitaryWhittaker.B
open AutomorphicRepresentationsGL RankinSelbergTheory ArchimedeanWhittakerTheory UnitaryWhittaker.RestrictedProductHaarMeasure
open AutomorphicRepresentationsGL.Loc (cp)
open AutomorphicComparison (GLv Rp)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (psi AdelicColumnRadical νV sA χK)
open SymplecticTransfer (UniT IntegralGLSubgroup supA)
theorem e3 : E3 := by
  intro hE1 hE2 K _ _ m lN hm hN
  obtain ⟨c1, h1⟩ := hE1 K m hm
  obtain ⟨c2, h2⟩ := hE2 K m hm
  obtain ⟨c0, hcZeroPos, hc0⟩ := eul_V lN
  refine ⟨max c1 c2, fun e l μ χ s fi hC hF hS => ?_⟩
  have cs := coneS_of_cone hC hF
  have hU : ∀ i, UHe (χ i) := fun i => (hF i).1
  obtain ⟨f, hf, C, hCf⟩ := h2 χ s hU (coneS_mono (le_max_right _ _) cs)
  set T := (eventually_cofinite.1 (hCf.mono fun v h => h.1)).toFinset with hT
  have hT1 : IsOneOnMaximalCompactOutside f T := fun v hv => by
    by_contra c
    exact hv ((Set.Finite.mem_toFinset _).2 c)
  have hG := gsec_Ph_of_local_sections hF hS (fun v => (hf v).1) hT1
  obtain ⟨φ', hA, ⟨r, B, hMG⟩, ⟨z, hz⟩, hW⟩ := h1 χ s _ hU (coneS_mono (le_max_left _ _) cs) hG
  have h0 : ∀ v, LocalJacquetIntegral v (f v) 1 ≠ 0 := fun v => (hf v).2.2.2.1
  obtain ⟨P, P0, hP⟩ := exists_P (fun v => LocalJacquetIntegral v (f v) 1) h0 C (hCf.mono fun v h =>
    (norm_JL_one_sub_one_le_integral h.1 ((hf v).2.1 1)).trans h.2.1)
  have hWk : ∀ᶠ v in cofinite, ∀ k ∈ IntegralGLSubgroup v (Fin m), LocalJacquetIntegral v (f v) k / LocalJacquetIntegral v (f v) 1 = 1 := hCf.mono fun v h k hk => by
    have a := h.2.2 1 0 k hk SymplecticTransfer.UniT.one
    have b := h.2.2 1 0 1 (one_mem _) SymplecticTransfer.UniT.one
    simp only [SymplecticTransfer.tμ_zero, one_mul, mul_one] at a b
    rw [a, ← b, div_self (h0 v)]
  set κ : ℂ := ((c0 : ℂ) * P)⁻¹ with hκ
  have c0' : (c0 : ℂ) ≠ 0 := by exact_mod_cast hcZeroPos.ne'
  have κ1 : κ * ((c0 : ℂ) * P) = 1 := inv_mul_cancel₀ (mul_ne_zero c0' P0)
  have hfc : ∀ v, Continuous (f v) := fun v => (SymplecticTransfer.FSmooth.isLocallyConstant (hf v).1.1).continuous
  refine ⟨fun g => κ * φ' g, fun v g => LocalJacquetIntegral v (f v) g / LocalJacquetIntegral v (f v) 1, ⟨continuous_const.mul hA.cont, fun γ g => by
    simp only [hA.inv]⟩, ⟨r, ‖κ‖ * B, fun h => ?_⟩, ⟨z, fun τ g => ?_⟩, funext fun g => ?_, fun v => ?_, hCf.mono fun v h => h.2.2⟩
  · rw [norm_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hMG h) (norm_nonneg _)
  · simp only [hz]; ring
  · rw [whittakerCoefficient_const_mul, (hW g).2, euler lN hc0 hS.1 hfc hT1 hP h0 hWk g (integrable_mul_conj_character (hW g).1), pW]
    calc _ = (κ * ((c0 : ℂ) * P)) * (Jac lN fi g.1 * ∏ᶠ v, LocalJacquetIntegral v (f v) (cp v g.2) / LocalJacquetIntegral v (f v) 1) := by ring
      _ = _ := by rw [κ1, one_mul]
  · obtain ⟨a, b⟩ := div_const_mem_whittakerModel (hf v).2.2.1 (LocalJacquetIntegral v (f v) 1)
    exact ⟨a, div_self (h0 v), (hf v).2.2.2.2.div_const _, b⟩
end UnitaryWhittaker.B
end
end
