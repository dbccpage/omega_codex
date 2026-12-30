import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.GoodFieldLocal.Statement
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LocalParameters.Uniqueness
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LocalParameters.PositiveDegreeCharacters

open NumberField Filter RamanujanSelberg MeasureTheory Topology
open QuaternionForms QuaternionForms.Local QuaternionForms.Local.Fields
open scoped Classical

noncomputable section
namespace GeneralLinearForms.GoodFieldModel
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.Local.Uniq

theorem Uniq.weight {X : Type} [MeasurableSpace X] [TopologicalSpace X] [BorelSpace X] [T2Space X] [CompactSpace X] (μ : Measure X) [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]
    {S : Set X} (hS : IsClopen S) {F F' : X → ℂ} {ν : X → ℝ} (c : ContinuousOn F S) (c' : ContinuousOn F' S) (cν : Continuous ν) (n0 : ∀ x, 0 ≤ ν x) {y : X} (hy : y ∈ S) (ny : ν y ≠ 0)
    (h : ⨍ x in S, F x * ν x ∂μ = ⨍ x in S, F' x * ν x ∂μ) {z : ℂ} {η : ℝ} (b : ∀ x ∈ S, ν x ≠ 0 → F x - F' x ∈ Metric.closedBall z η) : dist 0 z ≤ η := by
  have k := hS.1.isCompact
  have cc : ContinuousOn (fun x => (ν x : ℂ)) S := (Complex.continuous_ofReal.comp cν).continuousOn
  have i : IntegrableOn (fun x => F x * ν x) S μ := (c.mul cc).integrableOn_compact (μ := μ) k
  have i' : IntegrableOn (fun x => F' x * ν x) S μ := (c'.mul cc).integrableOn_compact (μ := μ) k
  have iν := cν.continuousOn.integrableOn_compact (μ := μ) k
  have pos : 0 < ∫ x in S, ν x ∂μ := (setIntegral_pos_iff_support_of_nonneg_ae (.of_forall n0) iν).2 ((cν.isOpen_support.inter hS.2).measure_pos μ ⟨y, ny, hy⟩)
  rw [setAverage_eq, setAverage_eq] at h
  have h := smul_right_injective ℂ (inv_ne_zero ((measureReal_ne_zero_iff (measure_ne_top _ _)).2 (hS.2.measure_ne_zero μ ⟨y, hy⟩))) h
  have e : ∫ x in S, (ν x * z - (F x * ν x - F' x * ν x)) ∂μ = (∫ x in S, ν x ∂μ : ℝ) * z := by
    rw [integral_sub (g := fun x => F x * ν x - F' x * ν x) ((cc.integrableOn_compact k).mul_const z) (i.sub i'), integral_sub i i', h, sub_self, sub_zero, integral_mul_const, integral_complex_ofReal]
  have := norm_integral_le_of_norm_le (f := fun x => ν x * z - (F x * ν x - F' x * ν x)) (iν.mul_const η) (ae_restrict_of_forall_mem hS.2.measurableSet fun x hx => by
    rw [show ν x * z - (F x * ν x - F' x * ν x) = ν x * (z - (F x - F' x)) by ring, norm_mul, Complex.norm_of_nonneg (n0 x)]
    by_cases o : ν x = 0
    · simp [o]
    · exact mul_le_mul_of_nonneg_left (mem_closedBall_iff_norm'.1 (b x hx o)) (n0 x))
  rw [e, norm_mul, Complex.norm_of_nonneg pos.le, integral_mul_const] at this
  rw [dist_zero_left]
  exact le_of_mul_le_mul_left this pos

theorem s_unique : St_unique := fun cut M f K _ _ R R' i i' p t γ hγ g hg => by
  obtain ⟨Y, hY, -⟩ := (f.rules K).1.full γ hγ
  obtain ⟨⟨v, pl⟩, sv⟩ := (f.named K).2 p t
  obtain ⟨dv, g₀, h₀, d₀⟩ := (sv v pl).1
  refine congrFun (s_pos p (CompletionLanglandsSubgroup t) _ _ _ _ (i'.char p t Y γ hY) (i.char p t Y γ hY) ⟨g₀, h₀, d₀ ▸ Nat.cast_pos.2 (degree_pos v)⟩ fun ⟨g, hg⟩ k => ?_) ⟨g, hg⟩
  have ι : Continuous fun τ : WeilGroup.inertia p => ((τ.1, 1) : LG p) := continuous_subtype_val.prodMk continuous_const
  have cont : ∀ {R : Family}, IsRecAt K R → ∀ τ : WeilGroup.inertia p, (τ.1, 1) ∈ CompletionLanglandsSubgroup t → ContinuousAt (fun τ : WeilGroup.inertia p => R t γ (g * (τ.1, 1))) τ := fun {R} i τ h => by
    obtain ⟨ρ, c, -, h'⟩ := i.char p t Y γ hY
    have : ContinuousOn (R t γ) (CompletionLanglandsSubgroup t) := continuousOn_iff_continuous_domRestrict.2 (c.matrix_trace.congr h')
    exact (this.continuousAt ((isOpen_embeddingStabilizer t).mem_nhds (mul_mem hg h))).comp (f := fun τ : WeilGroup.inertia p => g * (τ.1, 1)) (continuous_const.mul ι).continuousAt
  refine sub_eq_zero.1 (eq_of_forall_dist_le fun η hη => ?_).symm
  obtain ⟨E, _, _, _, t₁, e₁, g₁, small⟩ := exists_field t g hg k _
    (((cont i' 1 (one_mem _)).sub (cont i 1 (one_mem _))).preimage_mem_nhds (Metric.closedBall_mem_nhds _ hη))
  obtain ⟨E', _, _, _, ⟨t', e', g'⟩, cj⟩ := cut K E p t₁ g g₁ k
  rw [e₁] at e' cj
  obtain ⟨j, hj⟩ := dv g hg
  lift j to ℕ+ using (mul_pos_iff_of_pos_left (Nat.cast_pos.2 (degree_pos v))).1 (hj ▸ k)
  have hS : IsClopen {τ : WeilGroup.inertia p | (τ.1, 1) ∈ CompletionLanglandsSubgroup t} := IsClopen.preimage ⟨(CompletionLanglandsSubgroup t).isClosed_of_isOpen (isOpen_embeddingStabilizer t), isOpen_embeddingStabilizer t⟩ ι
  let ν (τ : WeilGroup.inertia p) : ℝ := (Finset.univ.filter fun s : E' →+* PadicAlgCl p => s.comp (algebraMap K E') = t ∧ g * (τ.1, 1) ∈ CompletionLanglandsSubgroup s).card
  have cν : Continuous ν := by
    simp only [ν, Finset.natCast_card_filter]
    refine continuous_finsetSum _ fun s _ => continuous_if (fun a ha => ?_) continuousOn_const continuousOn_const
    have o : IsClopen {τ : WeilGroup.inertia p | s.comp (algebraMap K E') = t ∧ g * (τ.1, 1) ∈ CompletionLanglandsSubgroup s} :=
      IsClopen.inter ⟨isClosed_const, isOpen_const⟩ (IsClopen.preimage ⟨(CompletionLanglandsSubgroup s).isClosed_of_isOpen (isOpen_embeddingStabilizer s), isOpen_embeddingStabilizer s⟩ (continuous_const.mul ι))
    rw [o.frontier_eq] at ha
    exact ha.elim
  have ne : ∀ τ, ν τ ≠ 0 ↔ ∃ s : E' →+* PadicAlgCl p, s.comp (algebraMap K E') = t ∧ g * (τ.1, 1) ∈ CompletionLanglandsSubgroup s := fun τ => by simp [ν]
  have avg := fun {R : Family} (i : IsRecAt K R) => ((i.factor p t v _ (i.mul γ _ hγ (i.zeta E').1).1 pl).2 g hg j hj).symm.trans
    (setAverage_congr_fun (g := fun τ => R t γ (g * (τ.1, 1)) * ν τ) hS.2.measurableSet (.of_forall fun τ h =>
      ((i.mul γ _ hγ (i.zeta E').1).2 p t _ (mul_mem hg h)).trans (congrArg _ (((i.zeta E').2 p t _ (mul_mem hg h)).trans (Complex.ofReal_natCast _).symm))))
  have c := fun {R : Family} (i : IsRecAt K R) => continuousOn_of_forall_continuousAt fun τ (h : τ ∈ {τ : WeilGroup.inertia p | (τ.1, 1) ∈ CompletionLanglandsSubgroup t}) => cont i τ h
  have := Uniq.weight _ hS (c i') (c i) cν (fun _ => Nat.cast_nonneg _) (y := 1) (one_mem (CompletionLanglandsSubgroup t)) ((ne 1).2 ⟨t', e', mul_mem g' (one_mem _)⟩) ((avg i').symm.trans (avg i))
    (z := R' t γ (g * 1) - R t γ (g * 1)) (η := η) fun τ hτ n => by
      obtain ⟨s, es, hs⟩ := (ne τ).1 n
      have dτ : WeilGroup.deg τ.1 = 0 := mem_inertia.1 τ.2
      obtain ⟨u, hu, m⟩ := cj s es _ hs (by rw [Prod.fst_mul, deg_mul, dτ, add_zero])
      let σ : WeilGroup.inertia p := ⟨g.1⁻¹ * (u⁻¹ * (g.1 * τ.1) * u), mem_inertia.2 (by simp only [deg_mul, deg_inv, dτ]; ring)⟩
      have e : g * (σ.1, 1) = (u, 1)⁻¹ * (g * (τ.1, 1)) * (u, 1) := Prod.ext (by simp [σ]) (by simp)
      have q : ∀ {R : Family}, IsRecAt K R → R t γ (g * (σ.1, 1)) = R t γ (g * (τ.1, 1)) := fun {R} i => by
        have := (i.char p t Y γ hY).map_conj ⟨_, mul_mem hg hτ⟩ ⟨_, hu⟩⁻¹
        rw [inv_inv] at this
        rw [e]; exact this
      rw [← q i, ← q i']
      exact small σ (((CompletionLanglandsSubgroup t₁).mul_mem_cancel_left g₁).1 (e ▸ m))
  rwa [mul_one] at this

end GeneralLinearForms.GoodFieldModel
