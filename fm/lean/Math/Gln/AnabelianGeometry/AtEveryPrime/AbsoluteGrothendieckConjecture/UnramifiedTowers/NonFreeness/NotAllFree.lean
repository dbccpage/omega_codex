import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UnramifiedTowers.NonFreeness.NotAllFree
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.UnramifiedTowers.FreeQuotientStatements
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerBranchPoint.Hypotheses


namespace AbsoluteGrothendieck.UnramifiedTowerOpen.TowerNonFreeness
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 AbsoluteGrothendieck.L1 AbsoluteGrothendieck.TowerFormsPoints AbsoluteGrothendieck.TowerFormsPoints.KY AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂

noncomputable section
variable {p : ℕ} [Fact p.Prime]

section
variable {X0 : CurveHodgeTateWeights.R.CtxAtEveryPrime p} {A0 : CurveHodgeTateWeights.R.ArithAtEveryPrime X0} {T0 : CurveHodgeTateWeights.R.Pre0AtEveryPrime A0} {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X} {T : CrossedProductTowers.PreAtEveryPrime A}
  {f : X.F →* X0.F} {ι : T0.KK →ₐ[Qb p] T.KK}

theorem mem_formsKillingKernel_comap_atEveryPrime (hf : Continuous f) (hD : f.range = T0.D) (hx : ι T0.x = T.x)
    (ha : ∀ (y : X.F) (a : T0.KK), ι (T0.a (f y) a) = T.a y (ι a)) {V : Subgroup X0.F}
    (hU : ∃ U : Subgroup (padicAbsGaloisGroup p), IsOpen (U : Set (padicAbsGaloisGroup p)) ∧
      ∀ σ : A.G1, (σ : padicAbsGaloisGroup p) ∈ U → ∃ σ0 : A0.G1, ∃ t ∈ V, (σ0 : padicAbsGaloisGroup p) = σ ∧
        ∀ y : X.F, f (A.ρ1 σ y) = t * A0.ρ1 σ0 (f y) * t⁻¹) {g : T0.KK} (hg : g ∈ FrmAtEveryPrime T0 V) :
    ι g ∈ FormsKillingKernelAtEveryPrime T.toPre0AtEveryPrime f (V.comap f) := by
  obtain ⟨w, ⟨w1, w2, U1, w3, w4⟩, n, c, P, o1, o2, o3⟩ := hg
  obtain ⟨U, u1, u2⟩ := hU
  have h1 : w 1 = 0 := by
    have := w2 1 V.one_mem 1 V.one_mem
    rw [mul_one] at this
    exact left_eq_add.mp this
  refine ⟨fun v => w (f v), ⟨w1.comp hf.continuousOn fun v hv => hv, fun v hv v' hv' => by
    beta_reduce; rw [map_mul, w2 _ hv _ hv'], U ⊓ U1, u1.inter w3, fun u hu v hv => ?_⟩, fun v hv => by beta_reduce; rw [hv, h1],
    n, c, fun v => P (f v), fun i => ⟨(o1 i).1.comp hf.continuousOn fun v hv => hv, fun v hv v' hv' => by
      beta_reduce; rw [map_mul]; exact (o1 i).2 _ hv _ hv'⟩, fun v hv => o2 _ hv, ?_⟩
  · obtain ⟨σ0, t, ht, e1, e2⟩ := u2 u hu.1
    obtain ⟨b1, b2⟩ := w4 σ0 (e1 ▸ hu.2) (f v) hv
    have h2 : w t⁻¹ = - w t := by
      have := w2 t ht t⁻¹ (V.inv_mem ht)
      rw [mul_inv_cancel, h1] at this
      exact eq_neg_of_add_eq_zero_right this.symm
    refine ⟨by rw [Subgroup.mem_comap, e2]; exact V.mul_mem (V.mul_mem ht b1) (V.inv_mem ht), ?_⟩
    simp only
    rw [e2, w2 _ (V.mul_mem ht b1) _ (V.inv_mem ht), w2 _ ht _ b1, h2, b2, e1]
    ring
  · intro m G io q L x0 F hL D d1 d2 d3 d4 ⟨S, d5, d6⟩
    have h3 := o3 m G (io.comp (ι : T0.KK →+* T.KK)) (fun σ => f (q σ)) L x0 F hL D
      (fun s => by rw [RingHom.comp_apply, RingHom.coe_coe, AlgHom.commutes, d1])
      (by rwa [RingHom.comp_apply, RingHom.coe_coe, hx]) (by rwa [RingHom.comp_apply, RingHom.coe_coe, hx]) d4
      ⟨S, d5, fun σ hσ => ⟨⟨hD ▸ ⟨q σ, rfl⟩, (d6 σ hσ).1.2⟩, fun z => by
        simp only [RingHom.comp_apply, RingHom.coe_coe, ha, (d6 σ hσ).2]⟩⟩
    simpa only [RingHom.comp_apply, RingHom.coe_coe, hx, Fin.sum_univ_one, Matrix.cons_val_zero] using h3

theorem formsKillingKernel_antitone_atEveryPrime {V V' : Subgroup X.F} (hV : IsOpen (V : Set X.F)) (hV' : IsOpen (V' : Set X.F)) (hle : V' ≤ V) :
    FormsKillingKernelAtEveryPrime T.toPre0AtEveryPrime f V ⊆ FormsKillingKernelAtEveryPrime T.toPre0AtEveryPrime f V' := fun _ ⟨w, h1, h2, h3⟩ =>
  have h := characterDifferential_restrict_atEveryPrime (W82.towerBranchPoint_hypotheses_atEveryPrime p).h.gal (W82.towerBranchPoint_hypotheses_atEveryPrime p).h.om T hV h1 h3 hV' hle
  ⟨w, h.1, h2, h.2⟩

end

theorem exists_map_not_all_freeP_atEveryPrime (hB : PuncturedTowerCurveAtEveryPrime p) (hC : Core_Cut_atEveryPrime p) {X0 : CurveHodgeTateWeights.R.CtxAtEveryPrime p} {A0 : CurveHodgeTateWeights.R.ArithAtEveryPrime X0} (T0 : CurveHodgeTateWeights.R.Pre0AtEveryPrime A0)
    (hU : UnrAtEveryPrime T0) (hT : TowerAtEveryPrime T0) : ∃ (X : CtxAtEveryPrime p) (f : X.F →* X0.F), Continuous f ∧ f.range = T0.D ∧
      ¬ ∀ H : Subgroup X.F, IsOpen (H : Set X.F) → f.ker ≤ H → IsFreeProP p (⊤ : Subgroup (H.map f)) := by
  classical
  obtain ⟨X, A, T, f, ι, hn, hE, hL, hf, hD, hc, hx, hM, ha, hG⟩ := hB X0 A0 T0 hU
  refine ⟨X, f, hf, hD, ?_⟩
  let R : Subgroup X.F → IntermediateField (Qb p) T.KK := fun V => IntermediateField.adjoin (Qb p)
    {z : T.KK | ∃ g ∈ FormsKillingKernelAtEveryPrime T.toPre0AtEveryPrime f V, ∃ g' ∈ FormsKillingKernelAtEveryPrime T.toPre0AtEveryPrime f V, z = g / g'}
  have h1 : ∀ a ∈ T.M ⊤, ∃ V : Subgroup X.F, (IsOpen (V : Set X.F) ∧ f.ker ≤ V) ∧ a ∈ R V := fun a haM => by
    obtain ⟨b, -, rfl⟩ := hM a haM
    obtain ⟨V, hV, hb⟩ := hT b
    refine ⟨V.comap f, ⟨hV.preimage hf, fun v hv => by rw [Subgroup.mem_comap, hv]; exact V.one_mem⟩, ?_⟩
    have h2 : FormRatioFieldAtEveryPrime T0 V ≤ (R (V.comap f)).comap ι := IntermediateField.adjoin_le_iff.mpr (by
      rintro _ ⟨g, hg, g', hg', rfl⟩
      exact IntermediateField.subset_adjoin _ _ ⟨_, mem_formsKillingKernel_comap_atEveryPrime hf hD hx ha (hG V hV) hg, _,
        mem_formsKillingKernel_comap_atEveryPrime hf hD hx ha (hG V hV) hg', map_div₀ ι g g'⟩)
    exact h2 hb
  have := ((W82.towerBranchPoint_hypotheses_atEveryPrime p).h.gal X A T.toPre0AtEveryPrime ⊤ isOpen_univ).1
  let b := Module.finBasis (RatFunc (Qb p)) (T.M ⊤)
  choose W hW hW' using fun i => h1 (b i) (b i).2
  obtain ⟨W0, hW0, hW0'⟩ := h1 T.x ((T.M ⊤).algebraMap_mem RatFunc.X)
  have hVo : IsOpen ((W0 ⊓ ⨅ i, W i : Subgroup X.F) : Set X.F) := by
    rw [Subgroup.coe_inf, Subgroup.coe_iInf]
    exact hW0.1.inter (isOpen_iInter_of_finite fun i => (hW i).1)
  have hR : ∀ V : Subgroup X.F, IsOpen (V : Set X.F) → W0 ⊓ ⨅ i, W i ≤ V → R V ≤ R (W0 ⊓ ⨅ i, W i) :=
    fun V hV hle => IntermediateField.adjoin.mono _ _ _ fun _ ⟨g, hg, g', hg', e⟩ =>
      ⟨g, formsKillingKernel_antitone_atEveryPrime hV hVo hle hg, g', formsKillingKernel_antitone_atEveryPrime hV hVo hle hg', e⟩
  obtain ⟨U, hUo, hU'⟩ := hG ⊤ isOpen_univ
  refine hC X A T X0.F f _ hn hE hL hf X0.proP ⟨U, hUo, fun u hu v hv => ?_⟩ hc hVo
    (le_inf hW0.2 (le_iInf fun i => (hW i).2)) fun a haM => ?_
  · obtain ⟨σ0, t, -, -, e⟩ := hU' u hu
    rw [e, hv, map_one, mul_one, mul_inv_cancel]
  · have h3 := W82.Ff.ratFunc_map_mem_subfield (algebraMap (RatFunc (Qb p)) T.KK) (R (W0 ⊓ ⨅ i, W i)).toSubfield
      (hR _ hW0.1 inf_le_left hW0') fun c => by
        rw [← IsScalarTower.algebraMap_apply]
        exact (R _).algebraMap_mem c
    have h4 := congrArg (T.M ⊤).val (b.sum_repr ⟨a, haM⟩)
    rw [map_sum] at h4
    change a ∈ R _
    rw [show a = _ from h4.symm]
    refine sum_mem fun i _ => ?_
    rw [Algebra.smul_def, map_mul, AlgHom.commutes]
    exact mul_mem (h3 _) (hR _ (hW i).1 (inf_le_right.trans (iInf_le _ i)) (hW' i))

end

end AbsoluteGrothendieck.UnramifiedTowerOpen.TowerNonFreeness
