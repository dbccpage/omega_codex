import Mathlib
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspFormVectors.HeckeSums
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspFormVectors.LocalHeckeOperators
import Gln.Functoriality.SmallRank.Statements.CuspForms.FunctionForm
section
open MeasureTheory
set_option linter.unusedVariables false
noncomputable section
namespace RamanujanSelberg
namespace LatticeQuotientHaarMeasure
variable {X Q : Type} [AddCommGroup X] [TopologicalSpace X] [IsTopologicalAddGroup X] [MeasurableSpace X]
  [BorelSpace X] [SecondCountableTopology X]
  [AddCommGroup Q] [TopologicalSpace Q] [IsTopologicalAddGroup Q] [MeasurableSpace Q] [BorelSpace Q]
  {e : X →+ Q} {P : AddSubgroup X} [Countable P] {μ : Measure X} [μ.IsAddHaarMeasure] {D : Set X}

def RestrictedPushforward (e : X →+ Q) (μ : Measure X) (D : Set X) : Measure Q := (μ.restrict D).map e

theorem pushforwardRestrict_apply (he : Continuous e) {S : Set Q} (hS : MeasurableSet S) : RestrictedPushforward e μ D S = μ (e ⁻¹' S ∩ D) := by
  rw [RestrictedPushforward, Measure.map_apply he.measurable hS, Measure.restrict_apply (he.measurable hS)]

theorem pre_inv (hP : ∀ p ∈ P, e p = 0) (S : Set Q) (p : P) :
    (fun x => p +ᵥ x) ⁻¹' (e ⁻¹' S) = e ⁻¹' S := by
  ext x
  show e (p.1 + x) ∈ S ↔ e x ∈ S
  rw [map_add, hP _ p.2, zero_add]

theorem pushforwardRestrict_preimage_add (he : Continuous e) (hP : ∀ p ∈ P, e p = 0) (hD : IsAddFundamentalDomain P D μ) (b : X)
    {S : Set Q} (hS : MeasurableSet S) : RestrictedPushforward e μ D ((fun y => e b + y) ⁻¹' S) = RestrictedPushforward e μ D S := by
  have hm : MeasurableSet ((fun y => e b + y) ⁻¹' S) := (measurable_const_add _) hS
  rw [pushforwardRestrict_apply he hm, pushforwardRestrict_apply he hS]
  have hD' : IsAddFundamentalDomain P ((fun x => -b + x) ⁻¹' D) μ :=
    hD.preimage_of_equiv (e := id) (measurePreserving_add_left μ (-b)).quasiMeasurePreserving
      Function.bijective_id fun g x => add_left_comm _ _ _
  have e1 : e ⁻¹' ((fun y => e b + y) ⁻¹' S) ∩ D = (fun x => b + x) ⁻¹' (e ⁻¹' S ∩ (fun x => -b + x) ⁻¹' D) := by
    ext x
    simp [map_add]
  rw [e1, measure_preimage_add μ b]
  exact hD'.measure_set_eq hD (he.measurable hS) (pre_inv hP S)

theorem restrictedPushforward_isAddHaarMeasure (he : Continuous e) (hs : Function.Surjective e) (hP : ∀ p ∈ P, e p = 0)
    (hD : IsAddFundamentalDomain P D μ) (h1 : μ D < ⊤) : (RestrictedPushforward e μ D).IsAddHaarMeasure := by
  have fin : IsFiniteMeasure (RestrictedPushforward e μ D) := ⟨by
    rw [pushforwardRestrict_apply he MeasurableSet.univ]
    simpa using h1⟩
  have li : (RestrictedPushforward e μ D).IsAddLeftInvariant := ⟨fun g => by
    obtain ⟨b, rfl⟩ := hs g
    ext S hS
    rw [Measure.map_apply (measurable_const_add _) hS]
    exact pushforwardRestrict_preimage_add he hP hD b hS⟩
  have op : (RestrictedPushforward e μ D).IsOpenPosMeasure := ⟨fun U hU hne h0 => by
    rw [pushforwardRestrict_apply he hU.measurableSet] at h0
    have h2 := hD.measure_zero_of_invariant (e ⁻¹' U) (fun g => by
      ext x
      rw [Set.mem_vadd_set_iff_neg_vadd_mem]
      show e (-g.1 + x) ∈ U ↔ e x ∈ U
      rw [map_add, map_neg, hP _ g.2, neg_zero, zero_add]) h0
    exact ((hU.preimage he).measure_pos μ (hne.preimage hs)).ne' h2⟩
  exact {}

theorem integral_pushforwardRestrict (he : Continuous e) {f : Q → ℂ} (hf : Continuous f) :
    ∫ y, f y ∂(RestrictedPushforward e μ D) = ∫ x in D, f (e x) ∂μ :=
  integral_map he.aemeasurable hf.aestronglyMeasurable

theorem cpt (he : Continuous e) (hs : Function.Surjective e) {C : Set X} (hC : IsCompact C)
    (hc : ∀ x, ∃ y ∈ C, e y = e x) : CompactSpace Q := ⟨by
  have h := hC.image he
  have : (e '' C) = Set.univ := Set.eq_univ_of_forall fun y => by
    obtain ⟨x, rfl⟩ := hs y
    obtain ⟨z, hz, e1⟩ := hc x
    exact ⟨z, hz, e1⟩
  rwa [this] at h⟩

theorem fubini_integral_eq_zero_of_setIntegral_translate (he : Continuous e) (hs : Function.Surjective e) [CompactSpace Q] (h0 : 0 < μ D) (h1 : μ D < ⊤)
    (ν : Measure Q) [ν.IsAddHaarMeasure] {f : Q → ℂ} (hf : Continuous f)
    (hz : ∀ w, ∫ x in D, f (e w + e x) ∂μ = 0) : ∫ y, f y ∂ν = 0 := by
  have fD : IsFiniteMeasure (μ.restrict D) := ⟨by simpa using h1⟩
  have fν : IsFiniteMeasure ν := CompactSpace.isFiniteMeasure
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  have hint : Integrable (Function.uncurry fun (b : X) (y : Q) => f (e b + y)) ((μ.restrict D).prod ν) := by
    refine Integrable.of_bound (Continuous.aestronglyMeasurable ?_) C
      (Filter.Eventually.of_forall fun x => hC _ (Set.mem_univ _))
    exact hf.comp ((he.comp continuous_fst).add continuous_snd)
  have sw := integral_integral_swap hint
  have a1 : ∀ b : X, ∫ y, f (e b + y) ∂ν = ∫ y, f y ∂ν := fun b => integral_add_left_eq_self f (e b)
  simp_rw [a1] at sw
  have z : ∫ y, ∫ b in D, f (e b + y) ∂μ ∂ν = 0 := by
    refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun y => ?_)
    obtain ⟨w, rfl⟩ := hs y
    show ∫ b in D, f (e b + e w) ∂μ = 0
    simp_rw [add_comm (e _) (e w)]
    exact hz w
  rw [z, integral_const, smul_eq_zero] at sw
  refine sw.resolve_left ?_
  simp only [Measure.real, Measure.restrict_apply_univ]
  exact ENNReal.toReal_ne_zero.2 ⟨h0.ne', h1.ne⟩
end LatticeQuotientHaarMeasure
end RamanujanSelberg
end
end
section
noncomputable section
namespace RamanujanSelberg
theorem bA1 : VectorFormSatakeComparison := HeckeSumCosetOrbit.heckeSum_cosetOrbit_of_localHecke hkL
end RamanujanSelberg
end
end
section
open NumberField IsDedekindDomain Matrix
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace RamanujanSelberg
namespace LatticeQuotientHaarMeasure
open HeckeSumCosetOrbit
variable {K : Type} [Field K] [NumberField K] {n : ℕ} (v : Pl K)

theorem triv_eq (p : CuspidalFunctoriality.Place K) : CuspidalFunctoriality.trivAt n p = UnitaryCuspidalRepresentation.trivAt n p := by
  cases p <;> rfl

theorem Gv_eq_localGLSubgroup (p : CuspidalFunctoriality.Place K) : CuspidalFunctoriality.LocalGLInAdelic n p = UnitaryCuspidalRepresentation.LocalGLSubgroup n p := by
  simp only [CuspidalFunctoriality.LocalGLInAdelic, UnitaryCuspidalRepresentation.LocalGLSubgroup, triv_eq]

theorem mem_localMaximalCompact_iff {k : G K n} : k ∈ CuspidalFunctoriality.Kv n v ↔ k ∈ UnitaryCuspidalRepresentation.LocalIntegralGL n v := by
  rw [CuspidalFunctoriality.Kv, Subgroup.mem_inf, Gv_eq_localGLSubgroup]
  refine and_congr_right fun _ => ?_
  show AdelicComponentAt v n k ∈ KO v n ↔ ∀ i j, UnitaryCuspidalRepresentation.adeleProjFinitePlace v (k.val i j) ∈ v.adicCompletionIntegers K ∧
    UnitaryCuspidalRepresentation.adeleProjFinitePlace v ((k⁻¹).val i j) ∈ v.adicCompletionIntegers K
  rw [mem_integralGeneralLinearAt_iff, ← map_inv]
  rfl

theorem mem_localGLSubgroup_of_mem_Kv {k : G K n} (h : k ∈ CuspidalFunctoriality.Kv n v) : k ∈ UnitaryCuspidalRepresentation.LocalGLSubgroup n (.inr v) := by
  rw [← Gv_eq_localGLSubgroup]
  exact h.1

theorem hs_eq (i : ℕ) : CuspidalFunctoriality.heckeSet n v i = UnitaryCuspidalRepresentation.heckeDoubleCoset n v i := by
  ext x
  constructor
  · rintro ⟨k, hk, k', hk', t, ht, ϖ, hϖ, e, rfl⟩
    rw [Gv_eq_localGLSubgroup] at ht
    refine ⟨(UnitaryCuspidalRepresentation.LocalGLSubgroup n (.inr v)).mul_mem ((UnitaryCuspidalRepresentation.LocalGLSubgroup n (.inr v)).mul_mem (mem_localGLSubgroup_of_mem_Kv v hk) ht) (mem_localGLSubgroup_of_mem_Kv v hk'),
      k⁻¹, (mem_localMaximalCompact_iff v).1 ((CuspidalFunctoriality.Kv n v).inv_mem hk), k'⁻¹, (mem_localMaximalCompact_iff v).1 ((CuspidalFunctoriality.Kv n v).inv_mem hk'), ϖ, hϖ, ?_⟩
    have : k⁻¹ * (k * t * k') * k'⁻¹ = t := by group
    rw [this]
    exact e
  · rintro ⟨hG, k₁, h₁, k₂, h₂, ϖ, hϖ, e⟩
    have g₁ := (mem_localMaximalCompact_iff v).2 h₁
    have g₂ := (mem_localMaximalCompact_iff v).2 h₂
    refine ⟨k₁⁻¹, (CuspidalFunctoriality.Kv n v).inv_mem g₁, k₂⁻¹, (CuspidalFunctoriality.Kv n v).inv_mem g₂, k₁ * x * k₂, ?_, ϖ, hϖ, e, by group⟩
    rw [Gv_eq_localGLSubgroup]
    exact (UnitaryCuspidalRepresentation.LocalGLSubgroup n (.inr v)).mul_mem ((UnitaryCuspidalRepresentation.LocalGLSubgroup n (.inr v)).mul_mem (mem_localGLSubgroup_of_mem_Kv v g₁) hG) (mem_localGLSubgroup_of_mem_Kv v g₂)

theorem eig_iff (φ : G K n → ℂ) (i : ℕ) (c : ℂ) : CuspidalFunctoriality.HeckeEigen φ v i c ↔ UnitaryCuspidalRepresentation.HeckeEigen φ v i c := by
  simp only [CuspidalFunctoriality.HeckeEigen, UnitaryCuspidalRepresentation.HeckeEigen, hs_eq, Set.subset_def, Finset.mem_coe, mem_localMaximalCompact_iff]

theorem vec_iff (φ : G K n → ℂ) (a : Multiset ℂ) : CuspidalFunctoriality.SatakeVec φ v a ↔ UnitaryCuspidalRepresentation.HasSatake φ v a := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨fun k hk => h2 k ((mem_localMaximalCompact_iff v).2 hk), h1, fun i a1 a2 => (eig_iff v φ _ _).1 (h3 i a1 a2)⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h2, fun k hk => h1 k ((mem_localMaximalCompact_iff v).1 hk), fun i a1 a2 => (eig_iff v φ _ _).2 (h3 i a1 a2)⟩
end LatticeQuotientHaarMeasure
end RamanujanSelberg
end
end
section
open NumberField IsDedekindDomain MeasureTheory Matrix
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
noncomputable section
namespace RamanujanSelberg
namespace LatticeQuotientHaarMeasure
open UnipotentRadicalParametrization HeckeSumCosetOrbit
variable {K : Type} [Field K] [NumberField K] {n i : ℕ}

theorem mem_blk {X : Matrix (Fin n) (Fin n) (Ad K)} :
    X ∈ CuspidalFunctoriality.blk K n i ↔ ∀ a b : Fin n, ¬ (a.val < i ∧ i ≤ b.val) → X a b = 0 := by
  simp only [CuspidalFunctoriality.blk, AddSubgroup.mem_iInf, AddMonoidHom.mem_ker, entryAddMonoidHom_apply]

def eH : (Blk n i → Ad K) ≃ₜ CuspidalFunctoriality.blk K n i where
  toFun x := ⟨blk x, mem_blk.2 fun a b h => blk_neg x h⟩
  invFun X p := X.1 p.1.1 p.1.2
  left_inv x := funext fun p => blk_pos x p.2
  right_inv X := Subtype.ext (Matrix.ext fun a b => by
    show blk (fun p : Blk n i => X.1 p.1.1 p.1.2) a b = X.1 a b
    by_cases h : a.val < i ∧ i ≤ b.val
    · exact blk_pos _ h
    · rw [blk_neg _ h]
      exact (mem_blk.1 X.2 a b h).symm)
  continuous_toFun := Continuous.subtype_mk (continuous_matrix fun a b => blk_cont a b) _
  continuous_invFun := continuous_pi fun p => continuous_subtype_val.matrix_elem p.1.1 p.1.2

def eQ : (Blk n i → Ad K) →+ (CuspidalFunctoriality.blk K n i ⧸ CuspidalFunctoriality.blkRat K n i) :=
  (QuotientAddGroup.mk' _).comp (AddMonoidHom.mk' eH fun x y => Subtype.ext (blk_add x y))

theorem eQ_q : Topology.IsQuotientMap (eQ : (Blk n i → Ad K) → (CuspidalFunctoriality.blk K n i ⧸ CuspidalFunctoriality.blkRat K n i)) :=
  (QuotientAddGroup.isOpenQuotientMap_mk.isQuotientMap).comp eH.isQuotientMap

theorem eQ_ps {p : Blk n i → Ad K} (hp : p ∈ PS K n i) : eQ p = 0 := by
  refine (QuotientAddGroup.eq_zero_iff _).2 (AddSubgroup.mem_addSubgroupOf.2 ?_)
  have h' : ∀ q, ∃ b : K, algebraMap K (Ad K) b = p q := fun q => hp q (Set.mem_univ q)
  choose a ha using h'
  refine ⟨(blk a : Matrix (Fin n) (Fin n) K), ?_⟩
  show (blk a : Matrix (Fin n) (Fin n) K).map (algebraMap K (Ad K)) = blk p
  refine Matrix.ext fun c d => ?_
  rw [Matrix.map_apply]
  by_cases h : c.val < i ∧ i ≤ d.val
  · rw [blk_pos _ h, blk_pos _ h, ha]
  · rw [blk_neg _ h, blk_neg _ h, map_zero]

theorem eQ_eq {x y : Blk n i → Ad K} (h : eQ x = eQ y) : ∃ p ∈ PS K n i, x = p + y := by
  have h0 : eQ (x - y) = 0 := by rw [map_sub, h, sub_self]
  obtain ⟨M, hM⟩ := AddSubgroup.mem_addSubgroupOf.1 ((QuotientAddGroup.eq_zero_iff _).1 h0)
  refine ⟨x - y, fun q _ => ⟨M q.1.1 q.1.2, ?_⟩, (sub_add_cancel x y).symm⟩
  have h2 : M.map (algebraMap K (Ad K)) = blk (x - y) := hM
  have h3 := congrFun (congrFun h2 q.1.1) q.1.2
  rw [Matrix.map_apply, blk_pos _ q.2] at h3
  exact h3

theorem compactSpace_adelicBlock_quotient_rational : CompactSpace (CuspidalFunctoriality.blk K n i ⧸ CuspidalFunctoriality.blkRat K n i) := by
  letI : MeasurableSpace (CuspidalFunctoriality.blk K n i ⧸ CuspidalFunctoriality.blkRat K n i) := borel _
  haveI : BorelSpace (CuspidalFunctoriality.blk K n i ⧸ CuspidalFunctoriality.blkRat K n i) := ⟨rfl⟩
  obtain ⟨C, hC, hs⟩ := DP_compact (K := K) (n := n) (i := i)
  refine cpt eQ_q.continuous eQ_q.surjective hC fun x => ?_
  choose c hc using fun p => GT.San.exists_rep (x p)
  refine ⟨(fun p => algebraMap K (Ad K) (c p)) + x, hs fun p _ => hc p, ?_⟩
  rw [map_add, eQ_ps (fun p _ => ⟨c p, rfl⟩), zero_add]

theorem cusp_fwd' {φ : G K n → ℂ} (hφ : IsCuspForm φ) : CuspidalFunctoriality.Cuspidal φ := by
  intro k h0 h1 g
  letI : MeasurableSpace (CuspidalFunctoriality.blk K n k ⧸ CuspidalFunctoriality.blkRat K n k) := borel _
  haveI : BorelSpace (CuspidalFunctoriality.blk K n k ⧸ CuspidalFunctoriality.blkRat K n k) := ⟨rfl⟩
  intro ν hν f hf
  obtain ⟨⟨μ, D, hμ, hD⟩, h2⟩ := sanDom K n k
  have := hμ
  obtain ⟨p0, p1, -⟩ := h2 μ μ D D hD hD
  have hfe : ∀ x, f (eQ x) = φ (uni x * g) := fun x => hf (eH x) (uni x) rfl
  have hc : Continuous f := eQ_q.continuous_iff.2 (by
    have : f ∘ eQ = fun x => φ (uni x * g) := funext hfe
    rw [this]
    exact hφ.cont.comp (uni_cont.mul continuous_const))
  have := compactSpace_adelicBlock_quotient_rational (K := K) (n := n) (i := k)
  refine fubini_integral_eq_zero_of_setIntegral_translate eQ_q.continuous eQ_q.surjective p0 p1 ν hc fun w => ?_
  rw [← hφ.cusp k h0 h1 μ D hD (uni w * g)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  show f (eQ w + eQ x) = φ (uni x * (uni w * g))
  rw [← map_add, hfe, add_comm, uni_add, mul_assoc]

theorem setIntegral_unipotentOfBlock_mul_eq_zero {φ : G K n → ℂ} (hcont : Continuous φ)
    (hrat : ∀ (γ : GL (Fin n) K) g, φ (GeneralLinearGroup.map (algebraMap K (Ad K)) γ * g) = φ g)
    (hb : CuspidalFunctoriality.Cuspidal φ) (h0 : 0 < i) (h1 : i < n) (μ : Measure (Blk n i → Ad K)) [μ.IsAddHaarMeasure]
    (D : Set (Blk n i → Ad K)) (hD : IsAddFundamentalDomain (PS K n i) D μ) (g : G K n) :
    ∫ x in D, φ (uni x * g) ∂μ = 0 := by
  letI : MeasurableSpace (CuspidalFunctoriality.blk K n i ⧸ CuspidalFunctoriality.blkRat K n i) := borel _
  haveI : BorelSpace (CuspidalFunctoriality.blk K n i ⧸ CuspidalFunctoriality.blkRat K n i) := ⟨rfl⟩
  obtain ⟨p0, p1, -⟩ := (sanDom K n i).2 μ μ D D hD hD
  have hF : ∀ p ∈ PS K n i, ∀ x, φ (uni (p + x) * g) = φ (uni x * g) := fun p hp x => by
    obtain ⟨γ, e⟩ := uni_rat hp
    rw [uni_add, ← e, mul_assoc]
    exact hrat γ _
  let f : (CuspidalFunctoriality.blk K n i ⧸ CuspidalFunctoriality.blkRat K n i) → ℂ :=
    fun y => φ (uni (Function.surjInv eQ_q.surjective y) * g)
  have hfe : ∀ x, f (eQ x) = φ (uni x * g) := fun x => by
    obtain ⟨p, hp, e⟩ := eQ_eq (Function.surjInv_eq (eQ_q (K := K) (n := n) (i := i)).surjective (eQ x))
    show φ (uni (Function.surjInv eQ_q.surjective (eQ x)) * g) = _
    rw [e, hF p hp]
  have hc : Continuous f := eQ_q.continuous_iff.2 (by
    have : f ∘ eQ = fun x => φ (uni x * g) := funext hfe
    rw [this]
    exact hcont.comp (uni_cont.mul continuous_const))
  have hq := hb i h0 h1 g (RestrictedPushforward eQ μ D) (restrictedPushforward_isAddHaarMeasure eQ_q.continuous eQ_q.surjective (P := PS K n i)
    (fun p hp => eQ_ps hp) hD p1) f (fun X u hu => by
      have e2 : u = uni (eH.symm X) := Units.ext (hu.trans
        (congrArg (1 + ·) (congrArg Subtype.val (eH.apply_symm_apply X).symm)))
      have e3 : (X : CuspidalFunctoriality.blk K n i ⧸ CuspidalFunctoriality.blkRat K n i) = eQ (eH.symm X) := by
        show _ = QuotientAddGroup.mk (eH (eH.symm X))
        rw [eH.apply_symm_apply]
      rw [e3, hfe, e2])
  rw [integral_pushforwardRestrict eQ_q.continuous hc] at hq
  simpa only [hfe] using hq
end LatticeQuotientHaarMeasure
end RamanujanSelberg
end
end
