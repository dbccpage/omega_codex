import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.Statements.SurfaceGroup
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.ReductionStatementsPart01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FunctionFieldTowers.GaloisPlacesAbove
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Basic.ValueHomomorphism
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Basic.GaloisGroups

noncomputable section
namespace ProPGrothendieck.SurfaceActionWeightCriterion
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions IntermediateField ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles
open AbsoluteGrothendieck.NodalSurfaceGroup (ActsOnSecondHomologyBy nl)
open AbsoluteGrothendieck.ProcyclicUniformWeights (Cyc)
open scoped Pointwise Matrix

section
variable {p : ℕ} [Fact p.Prime]

theorem valuation_lt_one_iff_eq_zero_or_inv_notMem₁₀ {K : Type} [Field K] (W : ValuationSubring K) (x : K) :
    W.valuation x < 1 ↔ x = 0 ∨ x⁻¹ ∉ W := by
  by_cases hx : x = 0
  · simp [hx]
  · have h0 : 0 < W.valuation x := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hx)
    rw [← W.valuation_le_one_iff, map_inv₀, inv_le_one₀ h0]
    simp [hx]

theorem smul_valuation_lt_one_iff_of_fixed (X : ClosedCurveField p) (W : X.ValuationRings) (s : X.Au) (x : X.Ω) (hx : s x = x) :
    (s • W).valuation x < 1 ↔ W.valuation x < 1 := by
  rw [valuation_lt_one_iff_eq_zero_or_inv_notMem₁₀, valuation_lt_one_iff_eq_zero_or_inv_notMem₁₀]
  have h1 : s x⁻¹ = x⁻¹ := by rw [map_inv₀, hx]
  have h2 : x⁻¹ ∈ s • W ↔ x⁻¹ ∈ W := by
    have h3 := bas_smul_mem (X := X) (V := W) (s := s) (f := x⁻¹)
    rwa [h1] at h3
  rw [h2]

theorem ev_smul_eq_of_fixed₂ (X : ClosedCurveField p) (W : X.ValuationRings) (s : X.Au) (t : X.Ω) (ht : s t = t) (hs : s ∈ X.PointwiseFixingSubgroup X.ConstantField₃) :
    X.ev (s • W) t = X.ev W t := by
  unfold ClosedCurveField.ev
  congr 1
  funext a
  apply propext
  apply smul_valuation_lt_one_iff_of_fixed
  rw [map_sub, ht, mem_Fx_Cs_iff.1 hs a]

theorem th_congr_of_eqOn_fixing (X : ClosedCurveField p) (t : X.Ω) {n : ℕ} (ρ ρ' : X.Au → Matrix (Fin n) (Fin n) ℂ_[p]) (V : X.ValuationRings)
    (T : Set X.Ω) (hT : T.Finite) (h : ∀ g ∈ X.PointwiseFixingSubgroup (T ∪ X.ConstantField₃), ρ g = ρ' g) : th X t ρ V = th X t ρ' V := by
  have key : ∀ ρ₁ ρ₂ : X.Au → Matrix (Fin n) (Fin n) ℂ_[p], (∀ g ∈ X.PointwiseFixingSubgroup (T ∪ X.ConstantField₃), ρ₁ g = ρ₂ g) →
      ∀ θ, IsHiggsFieldAt X t ρ₁ V θ → IsHiggsFieldAt X t ρ₂ V θ := by
    intro ρ₁ ρ₂ h12 θ hθ
    obtain ⟨c, M, W, S, d, η, D, h1, h2, h3, h4, h5, h6, h7, h8⟩ := hθ
    refine ⟨c, M, W, S ∪ T, d, η, D, h1, h2, h3.union hT, h4, h5, h6, h7, fun s hs => ?_⟩
    have hs1 : s.1 ∈ X.PointwiseFixingSubgroup (S ∪ X.ConstantField₃) :=
      pointwiseFixer_antitone (Set.union_subset_union_left X.ConstantField₃ Set.subset_union_left) hs
    have hs2 : s.1 ∈ X.PointwiseFixingSubgroup (T ∪ X.ConstantField₃) :=
      pointwiseFixer_antitone (Set.union_subset_union_left X.ConstantField₃ Set.subset_union_right) hs
    obtain ⟨e1, e2, e3⟩ := h8 s hs1
    refine ⟨e1, e2, ?_⟩
    rw [← h12 _ hs2]
    exact e3
  have e : IsHiggsFieldAt X t ρ V = IsHiggsFieldAt X t ρ' V :=
    funext fun θ => propext ⟨key ρ ρ' h θ, key ρ' ρ (fun g hg => (h g hg).symm) θ⟩
  unfold th
  rw [e]
end

section
variable {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] {g : ℕ} (S : NodalCurveWithGroup p Q g) (v : Fin (S.r + 1))

theorem vertex_pi_one : S.π v 1 = 1 := by
  have h := S.mul v 1 (one_mem _) 1 (one_mem _)
  rw [one_mul] at h
  have h' : S.π v 1 * S.π v 1 = S.π v 1 * 1 := by rw [mul_one]; exact h.symm
  exact mul_left_cancel h'

theorem vertex_pi_inv {a : S.X.Au} (ha : a ∈ S.X.PointwiseFixingSubgroup (S.M v)) : S.π v a⁻¹ = (S.π v a)⁻¹ := by
  have h := S.mul v a⁻¹ (inv_mem ha) a ha
  rw [inv_mul_cancel, vertex_pi_one] at h
  exact eq_inv_of_mul_eq_one_left h.symm

theorem mem_fixing_constants_of_mem_fixing_vertex {a : S.X.Au} (ha : a ∈ S.X.PointwiseFixingSubgroup (S.M v)) : a ∈ S.X.PointwiseFixingSubgroup S.X.ConstantField₃ :=
  mem_Fx_Cs_iff.2 fun b => mem_pointwiseFixer_iff.1 ha _ ((S.M v).algebraMap_mem b)

def vertexConjPreimage (O : Subgroup Q) (f : Q) : Subgroup S.X.Au where
  carrier := {a | a ∈ S.X.PointwiseFixingSubgroup (S.M v) ∧ f * S.π v a * f⁻¹ ∈ O}
  one_mem' := ⟨one_mem _, by simp [vertex_pi_one]⟩
  mul_mem' := by
    rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
    refine ⟨mul_mem ha hb, ?_⟩
    rw [S.mul v a ha b hb]
    have h := mul_mem ha' hb'
    simpa [mul_assoc] using h
  inv_mem' := by
    rintro a ⟨ha, ha'⟩
    refine ⟨inv_mem ha, ?_⟩
    rw [vertex_pi_inv S v ha]
    have h := inv_mem ha'
    simpa [mul_assoc] using h

theorem mem_vertexConjPreimage_iff (O : Subgroup Q) (f : Q) {a : S.X.Au} :
    a ∈ vertexConjPreimage S v O f ↔ a ∈ S.X.PointwiseFixingSubgroup (S.M v) ∧ f * S.π v a * f⁻¹ ∈ O := Iff.rfl
end

theorem lb_HC : ProPGrothendieck.PadicSimpsonCocycles.FieldNaturality → CornerGermSemilinear := by
  intro hF p _ Y S O ψ c f v hZ V hV s T ψ' c' hst hT hγ
  obtain ⟨hψc, hcc, hψ1, hmul⟩ := hZ
  have hc1 : c 1 = 0 := by
    have h := (hmul 1 (one_mem _) 1 (one_mem _)).2
    rw [one_mul, hψ1, one_mul] at h
    have h' : c 1 + c 1 = c 1 + 0 := by rw [add_zero]; exact h.symm
    exact add_left_cancel h'
  let ρ : S.X.Au → Matrix (Fin 2) (Fin 2) ℂ_[p] := fun g => !![ψ (f * S.π v g * f⁻¹), c (f * S.π v g * f⁻¹); 0, 1]
  have hRc : IsUnramifiedContinuousRep S.X S.t S.B (vertexConjPreimage S v O.toSubgroup f) ρ := by
    refine ⟨S.tr, S.fin.1, fun a ha => mem_fixing_constants_of_mem_fixing_vertex S v ((mem_vertexConjPreimage_iff S v _ f).1 ha).1, ?_, ?_, ?_, ?_⟩
    · show !![ψ (f * S.π v 1 * f⁻¹), c (f * S.π v 1 * f⁻¹); 0, 1] = 1
      rw [vertex_pi_one, mul_one, mul_inv_cancel, hψ1, hc1, Matrix.one_fin_two]
    · intro a ha b hb
      obtain ⟨ha, ha'⟩ := (mem_vertexConjPreimage_iff S v _ f).1 ha
      obtain ⟨hb, hb'⟩ := (mem_vertexConjPreimage_iff S v _ f).1 hb
      have e : f * S.π v (a * b) * f⁻¹ = (f * S.π v a * f⁻¹) * (f * S.π v b * f⁻¹) := by
        rw [S.mul v a ha b hb]; group
      show !![ψ (f * S.π v (a * b) * f⁻¹), c (f * S.π v (a * b) * f⁻¹); 0, 1] =
        !![ψ (f * S.π v a * f⁻¹), c (f * S.π v a * f⁻¹); 0, 1] * !![ψ (f * S.π v b * f⁻¹), c (f * S.π v b * f⁻¹); 0, 1]
      rw [e, (hmul _ ha' _ hb').1, (hmul _ ha' _ hb').2, Matrix.mul_fin_two]
      congr 1 <;> simp <;> ring
    · intro ε hε
      have hO1 : (O : Set Y.Q) ∈ nhds (1 : Y.Q) := O.isOpen.mem_nhds (one_mem O)
      have hψa : ContinuousAt ψ 1 := hψc.continuousAt hO1
      have hca : ContinuousAt c 1 := hcc.continuousAt hO1
      have hN1 : (O : Set Y.Q) ∩ ψ ⁻¹' Metric.ball 1 ε ∩ c ⁻¹' Metric.ball 0 ε ∈ nhds (1 : Y.Q) := by
        refine Filter.inter_mem (Filter.inter_mem hO1 ?_) ?_
        · exact hψa.preimage_mem_nhds (by rw [hψ1]; exact Metric.ball_mem_nhds _ hε)
        · exact hca.preimage_mem_nhds (by rw [hc1]; exact Metric.ball_mem_nhds _ hε)
      have hconj : Continuous fun q : Y.Q => f * q * f⁻¹ := (continuous_const.mul continuous_id).mul continuous_const
      have hN2 : (fun q : Y.Q => f * q * f⁻¹) ⁻¹' ((O : Set Y.Q) ∩ ψ ⁻¹' Metric.ball 1 ε ∩ c ⁻¹' Metric.ball 0 ε) ∈ nhds (1 : Y.Q) :=
        hconj.continuousAt.preimage_mem_nhds (by rw [mul_one, mul_inv_cancel]; exact hN1)
      obtain ⟨W0, hW0, h1W0, hW0N⟩ := (isTopologicalBasis_isClopen (X := Y.Q)).mem_nhds_iff.1 hN2
      obtain ⟨N, hN⟩ := IsTopologicalGroup.exist_openSubgroup_sub_clopen_nhds_of_one hW0 h1W0
      obtain ⟨S0, hS0, hS0N⟩ := S.con v N
      obtain ⟨s0, hs0⟩ := gal_fg (S.curveCondition v).2
      refine ⟨S0 ∪ (s0 : Set S.X.Ω), hS0.union s0.finite_toSet, fun a ha => ?_⟩
      have haM : a ∈ S.X.PointwiseFixingSubgroup (S.M v) := by
        rw [← hs0, Fx_adjoin_Qb_eq_Fx_union_Cs]
        exact pointwiseFixer_antitone (Set.union_subset_union_left _ Set.subset_union_right) ha
      have haS : a ∈ S.X.PointwiseFixingSubgroup (S0 ∪ (S.M v : Set S.X.Ω)) := by
        rw [Fx_union_eq_inf]
        exact Subgroup.mem_inf.2 ⟨pointwiseFixer_antitone (Set.subset_union_left.trans Set.subset_union_left) ha, haM⟩
      have hx := hW0N (hN (hS0N a haS))
      obtain ⟨⟨hxO, hxψ⟩, hxc⟩ := hx
      rw [Set.mem_preimage, Metric.mem_ball, dist_eq_norm] at hxψ hxc
      rw [sub_zero] at hxc
      refine ⟨(mem_vertexConjPreimage_iff S v _ f).2 ⟨haM, hxO⟩, fun i j => ?_⟩
      fin_cases i <;> fin_cases j <;> simp [ρ, Matrix.one_fin_two] <;> first | exact hxψ.le | exact hxc.le | exact hε.le
    · intro V' hV' a ha haV
      have haM : a ∈ S.X.PointwiseFixingSubgroup (S.M v) := S.et v V' hV' a ha haV
      have hπ : S.π v a = 1 := by
        refine (S.ker v ⟨a, haM⟩).2 ?_
        intro N _ _ _ hcond
        refine hcond V' hV'.1 ?_ ⟨a, haM⟩ haV
        intro b _ s' hs' hs'V
        have hn : S.X.ev V' S.t ∉ S.B := hV'.2.2
        apply hn
        rw [← hs'V, ev_smul_eq_of_fixed₂ S.X (S.P b) s' S.t (mem_pointwiseFixer_iff.1 hs' _ (S.curveCondition v).1) (mem_fixing_constants_of_mem_fixing_vertex S v hs')]
        exact (S.marking₂ b).1.2.2
      refine ⟨(mem_vertexConjPreimage_iff S v _ f).2 ⟨haM, by rw [hπ, mul_one, mul_inv_cancel]; exact one_mem _⟩, ?_⟩
      show !![ψ (f * S.π v a * f⁻¹), c (f * S.π v a * f⁻¹); 0, 1] = 1
      rw [hπ, mul_one, mul_inv_cancel, hψ1, hc1, Matrix.one_fin_two]
  have hF2 := (hF p S.X Y.odd S.t S.B (vertexConjPreimage S v O.toSubgroup f) 2 ρ hRc V hV).2.1 s
  rw [hst] at hF2
  have hgerm : th S.X S.t (fun g => (ρ (s⁻¹ * g * s)).map (S.X.res s • ·)) (s • V) =
      th S.X S.t (fun g => !![ψ' g, c' g; 0, 1]) (s • V) := by
    apply th_congr_of_eqOn_fixing S.X S.t _ _ _ ((⇑s) '' T) (hT.image _)
    intro g hg
    have hγ' : s⁻¹ * g * s ∈ S.X.PointwiseFixingSubgroup (T ∪ S.X.ConstantField₃) := by
      rw [mem_pointwiseFixer_iff] at hg ⊢
      intro z hz
      rcases hz with hz | ⟨b, rfl⟩
      · have h1 := hg (s z) (Or.inl ⟨z, hz, rfl⟩)
        show s⁻¹ (g (s z)) = z
        rw [h1]
        exact AlgEquiv.symm_apply_apply s z
      · have h1 := hg (S.X.c (S.X.res s b)) (Or.inr ⟨_, rfl⟩)
        show s⁻¹ (g (s (S.X.c b))) = S.X.c b
        rw [← c_res_apply, h1, c_res_apply]
        exact AlgEquiv.symm_apply_apply s _
    obtain ⟨h1, h2⟩ := hγ _ hγ'
    have e : s * (s⁻¹ * g * s) * s⁻¹ = g := by group
    rw [e] at h1 h2
    show (ρ (s⁻¹ * g * s)).map (S.X.res s • ·) = !![ψ' g, c' g; 0, 1]
    rw [h1, h2]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [ρ] <;> first | exact map_zero (galoisExtendCompletion _) | exact map_one (galoisExtendCompletion _)
  have hE := congrFun (congrFun hF2 0) 1
  rw [hgerm] at hE
  simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul] at hE
  exact hE
end ProPGrothendieck.SurfaceActionWeightCriterion
