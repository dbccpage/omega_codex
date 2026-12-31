import Gln.AutomorphicForms.GeneralLinear.GammaMultiplicativity.FirstRowBlockMatrices

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg MeasureTheory
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.FirstRowIntegrability
open GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.RankinSelbergDefinitions

open Matrix GeneralLinearForms.GodementJacquet GeneralLinearForms.LocalZetaFunction GeneralLinearForms.WhittakerRays
open scoped Topology

theorem ljC (hbas : AdelicAnalysis.St_bas) (hcmp : AdelicAnalysis.St_cmp) {k : Type} [Field k] [NumberField k] (v : Pl k) (n : ℕ) (t : v.adicCompletion k) (F : GL (Fin n) (v.adicCompletion k) → ℂ) (ht : t ≠ 0)
    (hF : HasLevelAlong v (MonoidHom.id _) t F) : IsLocallyConstant F := by
  have um : ∀ x y : v.adicCompletion k, ‖x + y‖ ≤ max ‖x‖ ‖y‖ := fun x y => (((hbas k).nrm v x).2.2 y).2
  have hn : 0 < ‖t‖ := norm_pos_iff.2 ht
  have hε : 0 < min ‖t‖ 1 := lt_min hn one_pos
  have cv : Continuous fun κ : GL (Fin n) (v.adicCompletion k) => (κ.val : Matrix (Fin n) (Fin n) (v.adicCompletion k)) := Units.continuous_val
  have ci : Continuous fun κ : GL (Fin n) (v.adicCompletion k) => (κ⁻¹.val : Matrix (Fin n) (Fin n) (v.adicCompletion k)) := Units.continuous_coe_inv
  have c1 : ∀ a b : Fin n, Continuous fun κ : GL (Fin n) (v.adicCompletion k) => (κ.val - 1) a b := fun a b => by
    show Continuous fun κ : GL (Fin n) (v.adicCompletion k) => κ.val a b - (1 : Matrix (Fin n) (Fin n) (v.adicCompletion k)) a b
    exact (cv.matrix_elem a b).sub continuous_const
  have c2 : ∀ a b : Fin n, Continuous fun κ : GL (Fin n) (v.adicCompletion k) => (κ⁻¹.val - 1) a b := fun a b => by
    show Continuous fun κ : GL (Fin n) (v.adicCompletion k) => κ⁻¹.val a b - (1 : Matrix (Fin n) (Fin n) (v.adicCompletion k)) a b
    exact (ci.matrix_elem a b).sub continuous_const
  have hnb : ∀ᶠ κ in 𝓝 (1 : GL (Fin n) (v.adicCompletion k)), κ ∈ PrincipalCongruenceSubgroup₉ v n t := by
    have e1 : ∀ a b : Fin n, ∀ᶠ κ in 𝓝 (1 : GL (Fin n) (v.adicCompletion k)), ‖(κ.val - 1) a b‖ ≤ min ‖t‖ 1 := fun a b => by
      have := (c1 a b).continuousAt.preimage_mem_nhds (x := 1) (by simpa using Metric.closedBall_mem_nhds (0 : v.adicCompletion k) hε)
      filter_upwards [this] with κ hκ
      simpa using hκ
    have e2 : ∀ a b : Fin n, ∀ᶠ κ in 𝓝 (1 : GL (Fin n) (v.adicCompletion k)), ‖(κ⁻¹.val - 1) a b‖ ≤ 1 := fun a b => by
      have := (c2 a b).continuousAt.preimage_mem_nhds (x := 1) (by simpa using Metric.closedBall_mem_nhds (0 : v.adicCompletion k) one_pos)
      filter_upwards [this] with κ hκ
      simpa using hκ
    have E1 := Filter.eventually_all.2 fun a => Filter.eventually_all.2 (e1 a)
    have E2 := Filter.eventually_all.2 fun a => Filter.eventually_all.2 (e2 a)
    filter_upwards [E1, E2] with κ h1 h2
    have int : ∀ (A : Matrix (Fin n) (Fin n) (v.adicCompletion k)), (∀ a b, ‖(A - 1) a b‖ ≤ 1) → ∀ a b, ‖A a b‖ ≤ 1 := fun A hA a b => by
      have e : A a b = (A - 1) a b + (1 : Matrix (Fin n) (Fin n) (v.adicCompletion k)) a b := by simp
      rw [e]
      refine le_trans (um _ _) (max_le (hA a b) ?_)
      rw [Matrix.one_apply]; split_ifs <;> simp
    exact ⟨((hcmp k n).ko v κ).2 fun a b => ⟨int _ (fun a b => le_trans (h1 a b) (min_le_right _ _)) a b, int κ⁻¹.val h2 a b⟩,
      fun a b => le_trans (h1 a b) (min_le_left _ _)⟩
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  have hc : Continuous fun y : GL (Fin n) (v.adicCompletion k) => x⁻¹ * y := continuous_const.mul continuous_id
  have : ∀ᶠ y in 𝓝 x, x⁻¹ * y ∈ PrincipalCongruenceSubgroup₉ v n t := by
    have h1 : Filter.Tendsto (fun y : GL (Fin n) (v.adicCompletion k) => x⁻¹ * y) (𝓝 x) (𝓝 1) := by
      have := hc.tendsto x
      rwa [inv_mul_cancel] at this
    exact h1.eventually hnb
  filter_upwards [this] with y hy
  have := hF _ hy x
  simpa using this

theorem measurable_extendByZero_of_level (hbas : AdelicAnalysis.St_bas) (hcmp : AdelicAnalysis.St_cmp) {k : Type} [Field k] [NumberField k] (v : Pl k) [ProperSpace (v.adicCompletion k)] (n : ℕ) (t : v.adicCompletion k) (f : GL (Fin n) (v.adicCompletion k) → ℂ) (ht : t ≠ 0)
    (hf : HasLevelAlong v (MonoidHom.id _) t f) : Measurable (ex0 f) := by
  have hloc := ljC hbas hcmp v n t f ht hf
  intro S _
  have hdet : Continuous fun x : Mx n (v.adicCompletion k) => (of x).det := Continuous.matrix_det continuous_id
  have hU : IsOpen {x : Mx n (v.adicCompletion k) | IsUnit (of x)} := by
    have : {x : Mx n (v.adicCompletion k) | IsUnit (of x)} = (fun x : Mx n (v.adicCompletion k) => (of x).det) ⁻¹' {0}ᶜ := by
      ext x; simp [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    rw [this]; exact isOpen_compl_singleton.preimage hdet
  let σ : {x : Mx n (v.adicCompletion k) // IsUnit (of x)} → GL (Fin n) (v.adicCompletion k) := fun x => x.2.unit
  have hσ : Continuous σ := by
    refine Units.continuous_iff.2 ⟨continuous_subtype_val, ?_⟩
    have e : (fun x : {x : Mx n (v.adicCompletion k) // IsUnit (of x)} => ((σ x)⁻¹ : GL (Fin n) (v.adicCompletion k)).val) = fun x => ((of x.1).det)⁻¹ • (of x.1).adjugate := by
      funext x
      rw [Matrix.coe_units_inv, Matrix.inv_def, Ring.inverse_eq_inv']
      rfl
    show Continuous fun x : {x : Mx n (v.adicCompletion k) // IsUnit (of x)} => ((σ x)⁻¹ : GL (Fin n) (v.adicCompletion k)).val
    rw [e]
    refine Continuous.smul ((hdet.comp continuous_subtype_val).inv₀ fun x => ?_) (Continuous.matrix_adjugate continuous_subtype_val)
    exact isUnit_iff_ne_zero.1 ((Matrix.isUnit_iff_isUnit_det _).1 x.2)
  have hV : IsOpen (Subtype.val '' (σ ⁻¹' (f ⁻¹' S))) := hU.isOpenMap_subtype_val _ ((hloc S).preimage hσ)
  have hsplit : ex0 f ⁻¹' S = Subtype.val '' (σ ⁻¹' (f ⁻¹' S)) ∪ (if (0 : ℂ) ∈ S then {x : Mx n (v.adicCompletion k) | IsUnit (of x)}ᶜ else ∅) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_union, Set.mem_image, Subtype.exists, exists_and_right, exists_eq_right]
    by_cases h : IsUnit (of x)
    · have e : ex0 f x = f h.unit := by simp only [ex0, dif_pos h]
      rw [e]
      constructor
      · intro hx; exact Or.inl ⟨h, hx⟩
      · rintro (⟨_, hx⟩ | hx)
        · exact hx
        · split_ifs at hx
          · exact absurd h hx
          · exact absurd hx (Set.notMem_empty _)
    · have e : ex0 f x = 0 := by simp only [ex0, dif_neg h]
      rw [e]
      constructor
      · intro hx; right; rw [if_pos hx]; exact h
      · rintro (⟨h', _⟩ | hx)
        · exact absurd h' h
        · by_contra h0; rw [if_neg h0] at hx; exact hx
  rw [hsplit]
  refine hV.measurableSet.union ?_
  split_ifs
  · exact hU.measurableSet.compl
  · exact MeasurableSet.empty

theorem continuous_unit_of_isUnit {K : Type} [NormedField K] {n : ℕ} : Continuous fun x : {x : Mx n K // IsUnit (of x)} => x.2.unit := by
  have hdet : Continuous fun x : Mx n K => (of x).det := Continuous.matrix_det continuous_id
  refine Units.continuous_iff.2 ⟨continuous_subtype_val, ?_⟩
  have e : (fun x : {x : Mx n K // IsUnit (of x)} => ((x.2.unit)⁻¹ : GL (Fin n) K).val) = fun x => ((of x.1).det)⁻¹ • (of x.1).adjugate := by
    funext x
    rw [Matrix.coe_units_inv, Matrix.inv_def, Ring.inverse_eq_inv']
    rfl
  show Continuous fun x : {x : Mx n K // IsUnit (of x)} => ((x.2.unit)⁻¹ : GL (Fin n) K).val
  rw [e]
  refine Continuous.smul ((hdet.comp continuous_subtype_val).inv₀ fun x => ?_) (Continuous.matrix_adjugate continuous_subtype_val)
  exact isUnit_iff_ne_zero.1 ((Matrix.isUnit_iff_isUnit_det _).1 x.2)

theorem main : GodementJacquet.AdicCompletionProperMeasure → LocalZetaFunction.St_chr → LocalZetaFunction.St_ball → AdelicAnalysis.St_bas → AdelicAnalysis.St_cmp → FirstRowIntegrandIntegrable := by
  intro hlc hchr hball hbas hcmp k _ _ v μ _ n t R e f ht hR hf
  have B := hbas k
  haveI : ProperSpace (v.adicCompletion k) := (hlc k v).1
  obtain ⟨ρ, hρ⟩ := hchr k v
  have hT : TruncatedTraceCharacter₂ v n R ∈ TsF (v.adicCompletion k) n := (hball k v n _ ρ 1 R hρ (by rw [norm_one]) hR).1
  obtain ⟨P, hP⟩ := hT.2.exists_bound_of_continuous hT.1.continuous
  have hP0 : 0 ≤ P := le_trans (norm_nonneg _) (hP 0)
  have hE := measurable_extendByZero_of_level hbas hcmp v n t f ht hf
  have hfc := (ljC hbas hcmp v n t f ht hf).continuous
  have hdetc : Continuous fun x : Mx n (v.adicCompletion k) => ‖(of x).det‖ := (Continuous.matrix_det continuous_id).norm
  have hset : {x : Mx n (v.adicCompletion k) | Valued.v (of x).det = WithZero.exp (-e)} = (fun x : Mx n (v.adicCompletion k) => ‖(of x).det‖) ⁻¹' {q v ^ (-e)} := by
    ext x; exact (B.nrm v _).2.1 e
  have hcl : IsClosed {x : Mx n (v.adicCompletion k) | Valued.v (of x).det = WithZero.exp (-e)} := by
    rw [hset]; exact isClosed_singleton.preimage hdetc
  set Z : Set (Mx n (v.adicCompletion k)) := Metric.closedBall 0 R ∩ {x | Valued.v (of x).det = WithZero.exp (-e)} with hZ
  have hZk : IsCompact Z := (isCompact_closedBall _ _).inter_right hcl
  have hZu : ∀ x ∈ Z, IsUnit (of x) := fun x hx => by
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    intro h0
    have h1 : Valued.v (of x).det = WithZero.exp (-e) := hx.2
    rw [h0, map_zero] at h1
    exact WithZero.exp_ne_zero h1.symm
  have hs : IsCompact {x : {x : Mx n (v.adicCompletion k) // IsUnit (of x)} | x.1 ∈ Z} := by
    rw [Subtype.isCompact_iff]
    have : (Subtype.val '' {x : {x : Mx n (v.adicCompletion k) // IsUnit (of x)} | x.1 ∈ Z}) = Z := by
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩; exact hy
      · intro hx; exact ⟨⟨x, hZu x hx⟩, hx, rfl⟩
    rw [this]; exact hZk
  obtain ⟨Cf, hCf⟩ := (hs.image continuous_unit_of_isUnit).exists_bound_of_continuousOn hfc.continuousOn
  have hCf' : ∀ x ∈ Z, ‖ex0 f x‖ ≤ Cf := fun x hx => by
    have hu := hZu x hx
    simp only [ex0, dif_pos hu]
    exact hCf _ ⟨⟨x, hu⟩, hx, rfl⟩
  have hcm : Measurable (restrictToDetValuation e (TruncatedTraceCharacter₂ v n R)) := Measurable.ite hcl.measurableSet hT.1.continuous.measurable measurable_const
  haveI s1 : SigmaFinite μ := inferInstance
  haveI s2 : IsFiniteMeasureOnCompacts (Measure.pi fun _ : Fin n => μ) := inferInstance
  haveI s3 : IsFiniteMeasureOnCompacts (Measure.pi fun _ : Fin n => Measure.pi fun _ : Fin n => μ) := inferInstance
  have hi : Integrable (Z.indicator fun _ => Cf * P) (muM μ n n) := by
    rw [integrable_indicator_iff hZk.isClosed.measurableSet]
    refine integrableOn_const ?_
    unfold muM; exact hZk.measure_lt_top.ne
  refine hi.mono' (hE.mul hcm).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  by_cases hx : x ∈ Z
  · rw [Set.indicator_of_mem hx, norm_mul]
    have h1 : ‖restrictToDetValuation e (TruncatedTraceCharacter₂ v n R) x‖ ≤ P := by
      unfold restrictToDetValuation; split_ifs
      · exact hP x
      · rw [norm_zero]; exact hP0
    exact mul_le_mul (hCf' x hx) h1 (norm_nonneg _) (le_trans (norm_nonneg _) (hCf' x hx))
  · rw [Set.indicator_of_notMem hx]
    have : restrictToDetValuation e (TruncatedTraceCharacter₂ v n R) x = 0 := by
      unfold restrictToDetValuation
      split_ifs with h
      · unfold TruncatedTraceCharacter₂
        rw [if_neg]
        intro hn
        exact hx ⟨mem_closedBall_zero_iff.2 hn, h⟩
      · rfl
    rw [this, mul_zero, norm_zero]

end GeneralLinearForms.Proofs₂.FirstRowIntegrability
