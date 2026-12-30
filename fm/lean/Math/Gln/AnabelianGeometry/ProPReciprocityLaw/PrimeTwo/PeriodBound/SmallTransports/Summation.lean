import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.PeriodBound.SmallTransports.HeatEquation
import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.PeriodBound.SmallTransports.TorsionLabels
import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.PeriodBound.SmallTransports.PeriodMap
import Gln.AnabelianGeometry.ProPReciprocityLaw.Family.Varieties.Disc

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Two.SmallDisc.Flow
open Filter Topology Matrix MumfordTateTateForms.LG ProP.Family
open Two.Hecke (SumsTo)
open ProP.Family.Varieties (null_ne_zero isPeriodMatrix_fibre)
open ProP.Count (Mat)

variable {ι : ℂ ≃+* ℂ_[2]} {K₀ : IntermediateField ℚ ℂ} {n g l : ℕ} {Φ : Raw K₀ n g}
  {Z : LevelRing.Lin n g} {w v s : Fin n → ℂ} {ε ε' : ℝ} {Ω Ω' : Mat g ℂ} {T : Mx g ℂ}

theorem eventually_line_mem (hF : Φ.Fam l) (hw : w ∈ Φ.T) (s) : ∀ᶠ z : ℂ in 𝓝 0, w + z • s ∈ Φ.T :=
  (Continuous.tendsto' (by fun_prop) 0 w (by simp)).eventually (hF.dom.1.mem_nhds hw)

theorem isSymm_apply (hS : LevelRing.Std Φ Z 0) (s) : (Z s).IsSymm := ((hS.rng.2 _).1 ⟨s, rfl⟩).1

theorem exists_apply_eq (hS : LevelRing.Std Φ Z 0) (h : Ω.IsSymm) : ∃ s, Z s = Ω := (hS.rng.2 _).2 ⟨h, by simp⟩

theorem eq_of_null_eq (hS : LevelRing.Std Φ Z 0) (hF : Φ.Fam l) (hw : w ∈ Φ.T) (hv : IsPeriodMatrix (Z v)) {c : ℂ}
    (e : null (Z v) = c • null (Z w)) : v ∈ Φ.T ∧ ∀ G ∈ Φ.Reg, G v = G w := by
  simp only [← thetaNull_eq_null] at e
  have mem := hS.sat w hw v c hv e
  refine ⟨mem, fun G hG => ?_⟩
  obtain ⟨d, P, Q, hP, hQ, ne, ratio⟩ := hS.gen ⟨_, reg_mem ⟨hF, le_rfl, hS.fin⟩ ⟨G, hG⟩⟩ ⟨v, mem⟩
  refine mul_right_cancel₀ ne ((ratio ⟨v, mem⟩).trans ?_)
  simp only [e, LevelRing.Z.aeval_smul hP, LevelRing.Z.aeval_smul hQ]
  rw [← ratio ⟨w, hw⟩, mul_left_comm]

theorem eventually_sumsTo_null (bounded : JetsAreBounded ι) (hg : 0 < g) (hS : LevelRing.Std Φ Z 0)
    (h : IsPeriodMatrix Ω) :
    ∀ᶠ s in small ι n, ∀ β, ∃ c, SumsTo ι (fun z => null (Ω + z • Z s) β) c ∧ (null Ω β ≠ 0 → c ≠ 0) := by
  refine eventually_all.2 fun β => ?_
  obtain ⟨K, b⟩ := exists_coeff_thetaJet_le h Z bounded hg (isSymm_apply hS)
  have mem := mem_convergent (analyticAt_thetaJet h Z 1 0 β 0) (b β 0).choose_spec
  simp only [coeff_zero_thetaJet, Germs.torsionPoint_zero] at mem
  obtain ⟨δ, hδ, lt⟩ : ∃ δ > (0 : ℝ), null Ω β ≠ 0 → δ < ‖ι (null Ω β)‖ :=
    (eventually_imp_distrib_left.2 fun ne => eventually_lt_nhds (by simpa using ne)).exists_gt
  filter_upwards [tendsto_line.eventually (eventually_exists_sumsTo mem hδ)] with s ⟨c, sum, le⟩
  exact ⟨c, by simpa using sum, fun ne zero => (lt ne).not_ge (by simpa [zero] using le)⟩

theorem filtration_of_sumsTo (hS : LevelRing.Std Φ Z 0) (hF : Φ.Fam l) (hw : w ∈ Φ.T) (hv : v ∈ Φ.T)
    (hT : IsUnit T.det) (per : ∀ i j, SumsTo ι (fun z => Φ.per (w + z • s) i j) ((Φ.per v * T) i j)) :
    ∃ A : Mat g ℂ, IsUnit A ∧ periods (Z v) * T = A * periods (Z w + Z s) := by
  have first (i j) : SumsTo ι (fun z => Φ.P (w + z • s) i j) ((Φ.P v * T) i j) := by
    simpa only [Matrix.mul_apply, period_eq_two_pi_I_mul_periodMatrix, Finset.mul_sum, mul_assoc] using
      (SumsTo.const (2 * Real.pi * Complex.I)).mul (per (i.castAdd g) j)
  have line (i j) : SumsTo ι (fun z => periods (Z (w + z • s)) i j) (periods (Z w + Z s) i j) := by
    induction j using Fin.addCases with
    | left j => simpa [periods] using (SumsTo.const (ι := ι) (Z w i j)).add (.mul .id (.const (Z s i j)))
    | right j => simpa only [periods, of_apply, Fin.append_right] using .const _
  obtain ⟨B, hB⟩ : ∃ B : Mat g ℂ, Φ.P v * T = B * periods (Z w + Z s) := by
    refine ⟨_, Matrix.ext fun i j => (first i j).unique (sumsTo_matrix_mul (A := LevelRing.W.rt (Φ.P v * T))
      (F := fun z => LevelRing.W.rt (Φ.P (w + z • s))) (fun _ _ => first ..) line i j) ?_⟩
    filter_upwards [eventually_line_mem hF hw s] with z hz
    obtain ⟨A, e⟩ := (hS.sieg _ hz).2
    rw [e, LevelRing.W.rightBlock_mul_periods, normalizedPeriods_eq_periods]
  obtain ⟨A, det, hA⟩ := LevelRing.W.P_eq hF hS hv
  have e : periods (Z v) * T = A⁻¹ * B * periods (Z w + Z s) := by
    rw [Matrix.mul_assoc, ← hB, hA, Matrix.mul_assoc, nonsing_inv_mul_cancel_left _ _ det.isUnit, normalizedPeriods_eq_periods]
  refine ⟨_, .of_mul_eq_one (LevelRing.W.rt (periods (Z w + Z s) * T⁻¹)) ?_, e⟩
  rw [← LevelRing.W.columnTransform_mul_left, ← Matrix.mul_assoc, ← e, mul_nonsing_inv_cancel_right _ _ hT]
  simpa [normalizedPeriods_eq_periods] using LevelRing.W.rightBlock_mul_periods 1 (Z v)

variable [Fact l.Prime]

variable (Φ Z l) in
structure IsSummation (w v : Fin n → ℂ) (t : Transport ι ε Ω Ω') : Prop where
  step_eq : t.step = Z (periodMap ι Φ w v)
  scalar_ne_zero : t.scalar ≠ 0
  filtration : ∃ A : Mat g ℂ, IsUnit A ∧ periods Ω' * t.deRham = A * periods (Ω + t.step)
  label_symplectic : ∀ N, Odd N →
    ((t.label N)ᵀ * riemannForm ℤ g * t.label N).map Int.cast = riemannForm (ZMod N) g
  carries : Carries ι Φ w v (t.tate l) t.deRham

theorem IsSummation.of_step_eq {t : Transport ι ε Ω Ω'} (h : IsSummation l Φ Z w v t) (hl : Odd l)
    {t' : Transport ι ε' Ω Ω'} (step : t'.step = t.step) : IsSummation l Φ Z w v t' := by
  obtain ⟨deRham, scalar, label⟩ := eq_of_step_eq t h.scalar_ne_zero t' step
  refine ⟨step ▸ h.step_eq, scalar ▸ h.scalar_ne_zero, step ▸ deRham ▸ h.filtration, fun N hN => ?_, ?_⟩
  · have e (A B : Mx g ℤ) : (A * B).map (Int.cast : ℤ → ZMod N) =
        A.map (Int.cast : ℤ → ZMod N) * B.map (Int.cast : ℤ → ZMod N) := Matrix.map_mul (f := Int.castRingHom _)
    simpa only [e, transpose_map, label N hN] using h.label_symplectic N hN
  · rw [deRham, tate_eq t' fun a => (map_tate_of_ne_two t h.scalar_ne_zero l (by grind) a).trans (label _ hl.pow).symm]
    exact h.carries

variable (hS : LevelRing.Std Φ Z 0) (hF : Φ.Fam l) (hw : w ∈ Φ.T)
include hS hF hw

theorem exists_sumsTo_thetaJet (hv : v ∈ Φ.T)
    (regular : ∀ G ∈ Φ.Reg, SumsTo ι (fun z => G (w + z • s)) (G v))
    (per : ∀ i j, SumsTo ι (fun z => Φ.per (w + z • s) i j) ((Φ.per v * T) i j))
    {x : Quarter g → ℂ} (nulls : ∀ β, SumsTo ι (fun z => null (Z w + z • Z s) β) (x β)) :
    ∃ c : ℂ, ∀ N m m', (∀ i α, SumsTo ι (fun z => MumfordTateTateForms.LG.ext Φ (dz Φ N m i α) (w + z • s))
      (MumfordTateTateForms.LG.ext Φ (dz Φ N m' i α) v)) → ∀ β d,
      SumsTo ι (fun z => (thetaJet (Z w + z • Z s) 1 N m β).coeff d) (c * (thetaJet (Z v) T N m' β).coeff d) := by
  obtain ⟨β, ν, -, hν⟩ := jetsInChart hS hF
  obtain ⟨c, factor⟩ : ∃ c, SumsTo ι (fun z => (ν (w + z • s))⁻¹) c := by
    obtain ⟨θ, r, unit⟩ := hF.zero
    refine ⟨_, sumsTo_congr (.sum Finset.univ fun i => (regular _ (r i).2).mul (nulls (β i))) ?_⟩
    filter_upwards [eventually_line_mem hF hw s] with z hz
    refine eq_inv_of_mul_eq_one_right (Eq.trans ?_ (unit _ hz).2)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← (unit _ hz).1, ← torsionThetaValue_zero 1, ← (hν _ hz).2.1, Germs.torsionPoint_zero, map_add, map_smul, mul_left_comm]
  refine ⟨c * ν v, fun N m m' jets => β.surjective.forall.2 fun i d => ?_⟩
  have polynomial {τ} (hτ : τ ∈ Φ.T) (T m) : ν τ * (thetaJet (Z τ) T N m (β i)).coeff d = MvPolynomial.aeval
      (Sum.elim (fun k => 2 * Real.pi * Complex.I * (Φ.per τ * T) k.1 k.2) fun α =>
        ((∏ k, (α k).factorial : ℕ) : ℂ)⁻¹ * MumfordTateTateForms.LG.ext Φ (dz Φ N m i α) τ) (Germs.frameJetCoeffPolynomial d) := by
    rw [← MvPowerSeries.coeff_smul, (hν _ hτ).2.2, Germs.coeff_frameJet]
    simp only [Germs.coeff_taylorSeries_chartTheta hτ, ext_apply _ ⟨τ, hτ⟩, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul]
  have scaled : SumsTo ι (fun z => ν (w + z • s) * (thetaJet (Z (w + z • s)) 1 N m (β i)).coeff d)
      (ν v * (thetaJet (Z v) T N m' (β i)).coeff d) := by
    rw [polynomial hv]
    refine sumsTo_congr ?_ ((eventually_line_mem hF hw s).mono fun z hz => (polynomial hz 1 m).symm)
    refine sumsTo_aeval ?_ _
    simp only [Matrix.mul_one]
    rintro (k | α)
    exacts [.mul (.const _) (per ..), .mul (.const _) (jets ..)]
  rw [mul_assoc]
  exact sumsTo_congr (factor.mul scaled) ((eventually_line_mem hF hw s).mono fun z hz => by
    rw [inv_mul_cancel_left₀ (hν _ hz).1, map_add, map_smul])

theorem map_eq_label {γ : Mx g ℤ_[l]} (h : Carries ι Φ w v γ T) {a : ℕ} {U : Mx g ℤ}
    (label : ∀ m i, Φ.val ι.toRingHom w (ι ∘ Φ.y v) (MumfordTateTateForms.LG.ext Φ (dz Φ (l ^ a) m i 0)) =
      ι (MumfordTateTateForms.LG.ext Φ (dz Φ (l ^ a) (U *ᵥ m) i 0) v)) : γ.map (PadicInt.toZModPow a) = U.map Int.cast := by
  have e (m i τ) (hτ : τ ∈ Φ.T) : MumfordTateTateForms.LG.ext Φ (dz Φ (l ^ a) m i 0) τ = Φ.Y (l ^ a) m i τ := by
    rw [ext_apply _ ⟨τ, hτ⟩, thetaJet_zero]
  simp only [Disc.val_congr hF hw (e _ _), e _ _ _ h.mem] at label
  refine zmod_matrix_eq_of_mulVec_imp _ _ fun m m' hm => funext fun k => ?_
  obtain ⟨c, hc⟩ := h.sends a m m' hm
  exact (((LevelRing.C.pt_ev ι.toRingHom h.mem).sep ⟨hF, le_rfl, hS.fin⟩ a (U *ᵥ m)).2 m' c
    (fun i => (label m i).symm.trans (hc i)) k).symm.trans ((Int.castRingHom _).map_mulVec U m k)

variable (disc : HasSmallDisc ι Φ l w) (bounded : JetsAreBounded ι) (hg : 0 < g)
include disc bounded hg

theorem eventually_isSummation (hε : 0 < ε) :
    ∀ᶠ v in nearby ι Φ w, ∃ t : Transport ι ε (Z w) (Z v), IsSummation l Φ Z w v t := by
  obtain ⟨r, hr, regular, per, jets⟩ := disc.converges
  have period := isPeriodMatrix_fibre hS hw
  have limit : Tendsto _ _ _ := (map_periodMap hS hF hw disc).le
  filter_upwards [eventually_sumsTo_val hS hF hw disc hr, disc.labels, disc.carries, Disc.eventually_norm_lt hr,
    limit.eventually (eventually_sumsTo_null bounded hg hS period),
    limit.eventually ((hasBasis_small_matrix ι hS.rng.1).mem_of_mem hε)]
    with v sums labels ⟨γ, T, carries⟩ near nulls small
  choose! U symplectic labels using labels
  choose x nulls ne using nulls
  have frame (i j) : SumsTo ι (fun z => Φ.per (w + z • periodMap ι Φ w v) i j) ((Φ.per v * T) i j) := by
    rw [← carries.transport, Disc.transport_eq hF hw near per]
    exact sums _ (per i j)
  obtain ⟨c, hc⟩ := exists_sumsTo_thetaJet hS hF hw carries.mem (fun G hG => by
    simpa only [carries.regular G hG, ι.symm_apply_apply] using sums G (regular G hG)) frame nulls
  let t : Transport ι ε (Z w) (Z v) :=
    { step := Z (periodMap ι Φ w v)
      deRham := T
      label := U
      scalar := c
      isPeriodMatrix := isPeriodMatrix_fibre hS carries.mem
      isSymm := isSymm_apply hS _
      small := small
      symplectic := by simpa only [standardRiemannForm_eq_riemannForm] using carries.deRham_symplectic
      jets N hN m β d := (hc N m _ (fun i α => by
        simpa only [labels N hN, ι.symm_apply_apply] using sums _ (jets N hN m i α)) β d).2 }
  obtain ⟨β, hβ⟩ := Function.ne_iff.1 (null_ne_zero period)
  refine ⟨t, rfl, left_ne_zero_of_mul ((hasTaylorSum_unique (hasTaylorSum_null t β) (nulls β).2).trans_ne (ne β hβ)),
    filtration_of_sumsTo hS hF hw carries.mem carries.isUnit_det_deRham frame,
    by simpa only [standardRiemannForm_eq_riemannForm] using symplectic, ?_⟩
  rwa [tate_eq t fun a => map_eq_label hS hF hw carries fun m i => labels _ hF.b_dvd.1.pow m i 0]

theorem exists_fibre {V} (hV : V ∈ nearby ι Φ w) : ∃ ε > (0 : ℝ), ∀ (S Ω' : Mat g ℂ) (c : ℂ), S.IsSymm →
    (∀ i j, ‖ι (S i j)‖ ≤ ε) → IsPeriodMatrix Ω' →
    (∀ β, HasTaylorSum ι (fun z => null (Z w + z • S) β) (c * null Ω' β)) →
    ∃ v ∈ V, Z v = Ω' ∧ S = Z (periodMap ι Φ w v) := by
  have image := image_mem_map (m := periodMap ι Φ w)
    ((Disc.eventually_mem_nearby hV).and (eventually_isSummation hS hF hw disc bounded hg one_pos))
  rw [map_periodMap hS hF hw disc, (hasBasis_small_matrix ι hS.rng.1).mem_iff] at image
  refine image.imp fun ε => And.imp_right fun onto S Ω' c symm small period sums => ?_
  obtain ⟨s, rfl⟩ := exists_apply_eq hS symm
  obtain ⟨v, rfl⟩ := exists_apply_eq hS period.1
  obtain ⟨v', ⟨near, t, ht⟩, rfl⟩ := onto small
  have e : c • null (Z v) = t.scalar • null (Z v') :=
    funext fun β => hasTaylorSum_unique (sums β) (ht.step_eq ▸ hasTaylorSum_null t β)
  have hc : c ≠ 0 :=
    left_ne_zero_of_smul (e.trans_ne (smul_ne_zero ht.scalar_ne_zero (null_ne_zero t.isPeriodMatrix)))
  rw [← eq_inv_smul_iff₀ hc, smul_smul] at e
  obtain ⟨hv, same⟩ := eq_of_null_eq hS hF ht.carries.mem period e
  have y : Φ.y v = Φ.y v' := funext fun i => same _ (Disc.coordinate_mem_regular i)
  refine ⟨v, Disc.mem_of_mem_nearby (ι := ι) hv ?_, rfl, by simp only [periodMap, y]⟩
  rwa [nearby, y, same _ Disc.primitive_mem_regular]

theorem exists_isSummation {V} (hV : V ∈ nearby ι Φ w) : ∃ ε₀ > (0 : ℝ), ∀ ε ≤ ε₀,
    ∀ (Ω' : Mat g ℂ) (t : Transport ι ε (Z w) Ω'), ∃ v ∈ V, Z v = Ω' ∧ IsSummation l Φ Z w v t := by
  obtain ⟨ε₀, pos, h⟩ := exists_fibre hS hF hw disc bounded hg
    (inter_mem hV (eventually_isSummation hS hF hw disc bounded hg one_pos))
  refine ⟨ε₀, pos, fun ε le Ω' t => ?_⟩
  obtain ⟨v, ⟨hv, t', ht⟩, rfl, step⟩ := h _ _ _ t.isSymm (t.mono le).small t.isPeriodMatrix (hasTaylorSum_null t)
  exact ⟨v, hv, rfl, ht.of_step_eq hF.b_dvd.1 (step.trans ht.step_eq.symm)⟩

end MainClauses.AnabelianReciprocity.ProP.Two.SmallDisc.Flow
