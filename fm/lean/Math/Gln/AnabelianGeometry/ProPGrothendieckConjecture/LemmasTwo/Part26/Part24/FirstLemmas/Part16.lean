import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part24.FirstLemmas.Part15
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part24.FirstLemmas.Part13
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.CurvesPositiveCharacteristic.FirstLemmas.Part16
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.CurvesPositiveCharacteristic.FirstLemmas.Part12
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.CurvesPositiveCharacteristic.Coverings.PullbackDegree

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.GoodReductionTowerFrames
open Filter IntermediateField ProPGrothendieck.CurveTowers ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G Multiplicative
open ProPGrothendieck.MotivicMarkedExtensions.T1.B (ProPQuotientKernel SetSubgroupPairCondition)
open ProPGrothendieck.CurveTowers.T.K (ClassKillsSubgroup EveryKillingClassIsNorm KillingClassForms)
open ProPGrothendieck.CurveTowers.X.E (LevelSubgroupAt)
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.ResiduesAndForms.C.Res (Place IsUnif)
open AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch (ord Dv LL)
open AbsoluteGrothendieck.ClassGroupPTorsion.C
variable {p : ℕ} [hp : Fact p.Prime]
theorem exists_tame_abelian_step_derivedSeries_le (ly : LayerLevelsStatement) (X : Fr p) (O : OpenNormalSubgroup X.P) (hO : ¬ p ∣ O.toSubgroup.index) {n : ℕ} (n0 : n ≠ 0) (hn : ¬ p ∣ n) :
    ∃ V : OpenNormalSubgroup X.P, V.toSubgroup = Lw O.toSubgroup n ∧ ¬ p ∣ V.toSubgroup.index ∧ (1 < n → V.toSubgroup ≠ ⊤) ∧ ∀ m, derivedSeries X.P m ≤ O.toSubgroup → derivedSeries X.P (m + 1) ≤ V.toSubgroup := by
  obtain ⟨o, ri, -⟩ := ly p X O.toOpenSubgroup n _ n0 rfl
  have nO : O.toSubgroup.Normal := O.isNormal'
  have nm : (Lw O.toSubgroup n).Normal := ⟨fun y hy g => by
    have yO := Lw_le_self hy
    let cg : O.toSubgroup →* O.toSubgroup := ((MulAut.conj g).toMonoidHom.comp O.toSubgroup.subtype).codRestrict _ fun d => nO.conj_mem _ d.2 g
    have cc : Continuous cg := Continuous.subtype_mk (by show Continuous fun d : O.toSubgroup => g * d.1 * g⁻¹; fun_prop) _
    exact (mem_Lw_iff_locallyConstant (d := (⟨g * y * g⁻¹, nO.conj_mem _ yO g⟩ : O.toSubgroup))).2 fun f lf => (mem_Lw_iff_locallyConstant (d := (⟨y, yO⟩ : O.toSubgroup))).1 hy (f.comp cg) (lf.comp_continuous cc)⟩
  refine ⟨⟨⟨Lw O.toSubgroup n, o⟩, nm⟩, rfl, ?_, ?_, ?_⟩
  · show ¬ p ∣ (Lw O.toSubgroup n).index
    rw [← Subgroup.relIndex_mul_index Lw_le_self, ri]
    exact fun h => (hp.out.dvd_mul.1 h).elim (fun h => hn (hp.out.dvd_of_dvd_pow h)) hO
  · intro n1 e
    have e' : Lw O.toSubgroup n = ⊤ := e
    rw [e', Subgroup.relIndex_top_left] at ri
    exact absurd ri.symm (Nat.one_lt_pow (by omega) n1).ne'
  · intro m h
    refine (Subgroup.commutator_mono h h).trans (Subgroup.commutator_le.2 fun a ha b hb => ?_)
    rw [commutatorElement_def]
    exact (mem_Lw_iff_locallyConstant (d := ((⟨a, ha⟩ : O.toSubgroup) * ⟨b, hb⟩ * (⟨a, ha⟩ : O.toSubgroup)⁻¹ * (⟨b, hb⟩ : O.toSubgroup)⁻¹)) (n := n)).2 fun f _ => by
      rw [map_mul, map_mul, map_mul, map_inv, map_inv, mul_comm (f ⟨a, ha⟩), mul_inv_cancel_right, mul_inv_cancel]
section
variable {k F L M : Type} [Field k] [Field F] [Algebra k F] [Field L] [Algebra k L] [Field M] [Algebra k M]
def preservesOrders (ψ : F →ₐ[k] L) : Prop := ∃ m : CurvesPositiveChar.CurveMapWithPlaces k F L, m.ψ = ψ ∧ ∀ τ a, ord τ (ψ a) = ord (m.π τ) a
theorem preservesOrders_comp {ψ : F →ₐ[k] L} {φ : L →ₐ[k] M} (h : preservesOrders ψ) (h' : preservesOrders φ) : preservesOrders (φ.comp ψ) := by
  obtain ⟨m, rfl, o⟩ := h
  obtain ⟨m', rfl, o'⟩ := h'
  exact ⟨⟨m'.ψ.comp m.ψ, m.π ∘ m'.π, fun τ a => (m'.ov τ _).trans (m.ov _ a)⟩, rfl, fun τ a => (o' τ _).trans (o _ a)⟩
end
section
variable {k : Type} [Field k] [IsAlgClosed k] {Y T : CurvesPositiveChar.Fn k} {ψ : Y.F →ₐ[k] T.F}
theorem preservesOrders_of_Fu (kM : CurvesPositiveChar.LevelCoveringStatement) {n : ℕ} (n0 : (n : k) ≠ 0) (f : CurvesPositiveChar.CoveringFullnessCondition ψ n) : preservesOrders ψ := by
  obtain ⟨m, rfl⟩ := (CurvesPositiveChar.curvePullbackStatement_holds k Y T).1 ψ
  exact ⟨m, rfl, (kM k Y T m n n0 f).2.2.1⟩
theorem preservesOrders_section_pullback (u : preservesOrders ψ) {d : Derivation k Y.F Y.F} {K : Dv k Y.F} {d' : Derivation k T.F T.F} {K' : Dv k T.F} (kn : CurvesPositiveChar.IsDivisorOfDualForm d K) (ex : CurvesPositiveChar.DerivationExtends (d := d) ψ d' K') {n : ℕ} {f : Y.F} (h : f ∈ LL (n • K)) : ψ f ∈ LL (n • K') := by
  obtain ⟨m, rfl, o⟩ := u
  rcases h with rfl | h
  · exact .inl (map_zero _)
  · refine .inr fun τ => ?_
    obtain ⟨t, ht⟩ := exists_isUnif_thm (m.π τ)
    have ut : IsUnif τ (m.ψ t) := isUnif_of_ord τ (by rw [o, ord_unif _ ht])
    have e : K' τ = K (m.π τ) := by rw [(ex.2 τ _ ut).2, ex.1, o, (kn _ _ ht).2]
    rw [o]
    simpa [e] using h (m.π τ)
theorem pow_mem_LL_mul_smul {K : Dv k Y.F} {n : ℕ} {f : Y.F} (h : f ∈ LL (n • K)) (m : ℕ) : f ^ m ∈ LL ((m * n) • K) := by
  rcases h with rfl | h
  · rcases m with _ | m
    · exact .inr fun τ => by simp [ord_one]
    · exact .inl (by simp)
  · refine .inr fun τ => ?_
    have := h τ
    rw [ord_pow]
    simp only [Finsupp.smul_apply, nsmul_eq_mul, Nat.cast_mul] at this ⊢
    nlinarith [this, (Nat.cast_nonneg m : (0 : ℤ) ≤ m)]
end
section
variable (X : Fr p) {k : Type} [Field k] (ρ : Qb p → k)
def levelReductionData (V : Subgroup X.P) (Y : CurvesPositiveChar.Fn k) (d : Derivation k Y.F Y.F) (r : X.T.KK → Y.F) (K : Dv k Y.F) : Prop :=
  CurvesPositiveChar.IsResidueFieldOf X.v X.D (fx _ X.T.af V) ρ d r ∧ CurvesPositiveChar.IsDivisorOfDualForm d K ∧ d (r X.x) = 1 ∧ ∀ a, ¬ (a ∈ fx (Qb p) X.T.af V ∧ X.v a ≤ 1) → r a = 0
variable {X ρ} [IsAlgClosed k] {z : Qb p}
theorem exists_levelReductionData_of_not_dvd_index [CharP k p] (km : Z.TowerLayersStatement) (tl : LayersOverTameLayer) (rf : CurvesPositiveChar.ReductionExists) (hs : CurvesPositiveChar.HS) (rc : CurvesPositiveChar.IsConstantResidueMap ρ) (hz : IsPrimitiveRoot z p) (V : OpenNormalSubgroup X.P) (hV : ¬ p ∣ V.toSubgroup.index) : ∃ Y d r K, levelReductionData X ρ V.toSubgroup Y d r K := by
  classical
  obtain ⟨-, -, gn, -⟩ := km p X V.toOpenSubgroup _ rfl
  have sm := ((tl p X z V hz hV).2 V.toSubgroup le_rfl).1.1
  obtain ⟨Y, d, r, re⟩ := rf p _ X.v X.D (fx _ X.T.af V.toSubgroup) X.odd X.gd.1 X.gd.2.1 _ X.x gn X.gd.2.2.1 sm k ρ rc
  let r' : X.T.KK → Y.F := fun a => if a ∈ fx (Qb p) X.T.af V.toSubgroup ∧ X.v a ≤ 1 then r a else 0
  have e : ∀ a, a ∈ fx (Qb p) X.T.af V.toSubgroup → X.v a ≤ 1 → r' a = r a := fun a m l => if_pos ⟨m, l⟩
  have re' : CurvesPositiveChar.IsResidueFieldOf X.v X.D (fx _ X.T.af V.toSubgroup) ρ d r' := ⟨fun a ma b mb la lb => by
      have dD := sm.2.2.2.2 a ma
      rw [e _ (add_mem ma mb) ((X.gd.1 _ _).trans (max_le la lb)), e _ (mul_mem ma mb) (by rw [map_mul]; exact mul_le_one₀ la (X.v.nonneg _) lb), e a ma la, e b mb lb,
        e _ dD.1 (dD.2.trans (by rw [X.gd.2.2.1, map_one, mul_one]; exact la))]
      exact re.1 a ma b mb la lb, fun c hc => by rw [e _ (IntermediateField.algebraMap_mem _ c) (by rw [X.gd.2.1]; exact hc)]; exact re.2.1 c hc, fun y => by
      obtain ⟨a, m, l, rfl⟩ := re.2.2 y
      exact ⟨a, m, l, e a m l⟩⟩
  have dx : d (r' X.x) = 1 := by
    rw [(re'.1 _ sm.1.1 _ sm.1.1 sm.1.2.1 sm.1.2.1).2.2.2, X.gd.2.2.1]
    exact map_one (CurvesPositiveChar.absValueResidueHom X.gd.1 re')
  obtain ⟨-, ⟨K, kn⟩, -⟩ := hs p k Y d _ dx
  exact ⟨Y, d, r', K, re', kn, dx, fun a h => if_neg h⟩
theorem reduction_property_of_levelReductionData {R} (h : CurvesPositiveChar.ForallCurveWithReductionData R) (km : Z.TowerLayersStatement) (tl : LayersOverTameLayer) (rc : CurvesPositiveChar.IsConstantResidueMap ρ) (hz : IsPrimitiveRoot z p) (V : OpenNormalSubgroup X.P) (hV : ¬ p ∣ V.toSubgroup.index) {Y d r K} (D : levelReductionData X ρ V.toSubgroup Y d r K) :
    R p (V.toSubgroup.index * (X.g - 1) + 1) X.T.KK k X.v X.D (fx _ X.T.af V.toSubgroup) X.x ρ Y d r K :=
  let ⟨_, _, gn, gal, _⟩ := km p X V.toOpenSubgroup _ rfl
  h p _ X.v X.D _ X.odd X.gd.1 X.gd.2.1 _ X.x gn gal X.gd.2.2.1 ((tl p X z V hz hV).2 _ le_rfl).1 k ρ Y d r K rc D.1 D.2.1
theorem reduction_mem_riemannRochSpace_of_isSectionOfDegree (tl : LayersOverTameLayer) (hz : IsPrimitiveRoot z p) (V : OpenNormalSubgroup X.P) (hV : ¬ p ∣ V.toSubgroup.index) {Y d r K} (D : levelReductionData X ρ V.toSubgroup Y d r K) {n : ℕ} {h : X.T.KK} (s : IsSectionOfDegree X V.toSubgroup n h) :
    X.v h ≤ 1 ∧ r h ∈ LL (n • K) := by
  have sm := ((tl p X z V hz hV).2 V.toSubgroup le_rfl).1.1
  obtain ⟨re, kn, -, -⟩ := D
  obtain ⟨hL, hs⟩ := s
  have key : ∀ P : Place k Y.F, X.v h ≤ 1 ∧ (r h = 0 ∨ -(n • K) P ≤ ord P (r h)) := fun P => by
    obtain ⟨W, ov⟩ := CurvesPositiveChar.exists_valuationSubring_over_residue_place re X.gd.1 X.gd.2.1 P
    obtain ⟨u, hu⟩ := exists_isUnif_thm P
    obtain ⟨s, ms, ls, rfl⟩ := re.2.2 u
    have s1 : X.v s = 1 := le_antisymm ls (not_lt.1 fun l => hu.1 ((CurvesPositiveChar.residue_eq_zero_iff_abs_lt_one re ms ls).2 l))
    have hw := hs W s ov.1 (CurvesPositiveChar.un_of_isUnif_residue re ov ms s1 hu)
    have dD := sm.2.2.2.2 s ms
    have lD : X.v (X.D s) ≤ 1 := dD.2.trans (by rw [X.gd.2.2.1, map_one, mul_one]; exact ls)
    have dr : d (r s) = r (X.D s) := (re.1 s ms s ms ls ls).2.2.2
    have d0 : r (X.D s) ≠ 0 := dr ▸ (kn P _ hu).1
    have D1 : X.v (X.D s) = 1 := le_antisymm lD (not_lt.1 fun l => d0 ((CurvesPositiveChar.residue_eq_zero_iff_abs_lt_one re dD.1 lD).2 l))
    have v1 : X.v (h / X.D s ^ n) ≤ 1 := ov.1.1 _ hw
    have vh : X.v h ≤ 1 := by simpa [map_div₀, D1] using v1
    have rp : r (X.D s ^ n) = r (X.D s) ^ n := map_pow (CurvesPositiveChar.absValueResidueHom X.gd.1 re) ⟨_, dD.1, lD⟩ n
    have rr : r (h / X.D s ^ n) = r h / r (X.D s) ^ n := by rw [CurvesPositiveChar.residue_div_of_abs_eq_one re hL (pow_mem dD.1 n) vh (by simp [D1]), rp]
    have mem : r (h / X.D s ^ n) ∈ P.1 := (ov.2 _ (div_mem hL (pow_mem dD.1 n)) v1).1 hw
    refine ⟨vh, (em (r h = 0)).imp_right fun h0 => ?_⟩
    have t := (mem_iff_ord P _).1 mem
    rw [rr, ord_div P h0 (pow_ne_zero n d0), ord_pow, ← dr] at t
    simp only [Finsupp.smul_apply, nsmul_eq_mul, (kn P _ hu).2]
    linarith
  obtain ⟨P⟩ := exists_place (k := k) (F := Y.F)
  exact ⟨(key P).1, (em (r h = 0)).imp_right fun h0 P => (key P).2.resolve_left h0⟩
end
end ProPGrothendieck.MotivicMarkedExtensions.T1.GoodReductionTowerFrames
