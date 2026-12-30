import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClassesAtPoint.ClassCocycle
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.PairOfClosedGroup
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.TowerOfLevels.Statements.GaussPointClasses

section

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.PointsSpecialisationsForms.PointClassCocycle
open AbsoluteGrothendieck.PointsSpecialisationsForms.Pl (gaussAut_inv_apply_apply)
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.L0

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p} {M : ModAtEveryPrime X} (z : PtAtEveryPrime M)

theorem point_beta_add₅_atEveryPrime (a b : M.B) : z.β (a + b) = z.β a + z.β b := by
  simp only [PtAtEveryPrime.β, form, Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib, mul_add]

theorem point_beta_zero₄_atEveryPrime : z.β 0 = 0 := by
  simp [PtAtEveryPrime.β, form]

theorem point_beta_neg₄_atEveryPrime (a : M.B) : z.β (-a) = -z.β a := by
  have h := point_beta_add₅_atEveryPrime z a (-a)
  rw [add_neg_cancel, point_beta_zero₄_atEveryPrime] at h
  linear_combination -h

theorem point_beta_mem_FF₂_atEveryPrime (a : M.B) : z.β a ∈ z.G.FF := by
  have hs : z.β a ∈ Subfield.closure ((z.G.C' : Set z.G.CC) ∪ Set.range z.G.θ) := by
    refine Subfield.sum_mem _ fun j _ => Subfield.mul_mem _ ?_ ?_
    · exact Subfield.subset_closure (Or.inr ⟨j, rfl⟩)
    · exact Subfield.subset_closure (Or.inl ((z.G.memIffMemRangeEmbedding _).mpr ⟨_, rfl⟩))
  have : z.β a ∈ (z.G.FF : Set z.G.CC) := by
    rw [z.G.FF_eq]
    exact subset_closure hs
  exact this

theorem point_beta_fixed_atEveryPrime (σ : z.G.De) (a : M.B) : σ.1 (z.β a) = z.β a := σ.2.2 _ (point_beta_mem_FF₂_atEveryPrime z a)

theorem point_beta_injective_atEveryPrime (hc : ∃ c : ℝ, 0 < c ∧ ∀ a, c * ‖a‖ ≤ ‖z.β a‖) : Function.Injective z.β := by
  obtain ⟨c, hc0, hc⟩ := hc
  intro a b hab
  have h1 : z.β (a - b) = 0 := by
    rw [sub_eq_add_neg, point_beta_add₅_atEveryPrime, point_beta_neg₄_atEveryPrime, hab, add_neg_cancel]
  have h2 := hc (a - b)
  rw [h1, norm_zero] at h2
  have h3 : ‖a - b‖ = 0 := le_antisymm (by nlinarith [norm_nonneg (a - b)]) (norm_nonneg _)
  exact sub_eq_zero.mp (norm_eq_zero.mp h3)

def pointClassStabilizerAtEveryPrime (x : z.G.CC) : Subgroup z.G.De where
  carrier := {σ | Eqv z.β x (σ.1 x)}
  mul_mem' := by
    rintro σ τ ⟨a, ha⟩ ⟨b, hb⟩
    refine ⟨a + b, ?_⟩
    show σ.1 (τ.1 x) = _
    rw [hb, map_add, point_beta_fixed_atEveryPrime, ha, point_beta_add₅_atEveryPrime]
    ring
  one_mem' := ⟨0, by rw [point_beta_zero₄_atEveryPrime, add_zero]; rfl⟩
  inv_mem' := by
    rintro σ ⟨a, ha⟩
    refine ⟨-a, ?_⟩
    have h := congrArg (σ⁻¹).1 ha
    rw [gaussAut_inv_apply_apply, map_add, point_beta_fixed_atEveryPrime] at h
    rw [point_beta_neg₄_atEveryPrime]
    linear_combination -h

theorem beta_classCocycle_eq_sub₂_atEveryPrime (x : z.G.CC) (σ : z.G.De) (h : σ ∈ pointClassStabilizerAtEveryPrime z x) : z.β (z.P x σ) = σ.1 x - x := by
  obtain ⟨a, ha⟩ := h
  exact Classical.epsilon_spec (p := fun a => z.β a = σ.1 x - x) ⟨a, by rw [ha]; ring⟩

theorem classCocycle_mul₂_atEveryPrime (hinj : Function.Injective z.β) (x : z.G.CC) (σ τ : z.G.De) (hσ : σ ∈ pointClassStabilizerAtEveryPrime z x)
    (hτ : τ ∈ pointClassStabilizerAtEveryPrime z x) : z.P x (σ * τ) = z.P x σ + z.P x τ := by
  apply hinj
  rw [beta_classCocycle_eq_sub₂_atEveryPrime z x _ ((pointClassStabilizerAtEveryPrime z x).mul_mem hσ hτ), point_beta_add₅_atEveryPrime, beta_classCocycle_eq_sub₂_atEveryPrime z x _ hσ, beta_classCocycle_eq_sub₂_atEveryPrime z x _ hτ]
  have e : τ.1 x = x + z.β (z.P x τ) := by rw [beta_classCocycle_eq_sub₂_atEveryPrime z x _ hτ]; ring
  show σ.1 (τ.1 x) - x = _
  rw [e, map_add, point_beta_fixed_atEveryPrime, beta_classCocycle_eq_sub₂_atEveryPrime z x _ hτ]
  ring

theorem classCocycle_inv₂_atEveryPrime (hinj : Function.Injective z.β) (x : z.G.CC) (σ : z.G.De) (hσ : σ ∈ pointClassStabilizerAtEveryPrime z x) :
    z.P x σ⁻¹ = -z.P x σ := by
  apply hinj
  rw [beta_classCocycle_eq_sub₂_atEveryPrime z x _ ((pointClassStabilizerAtEveryPrime z x).inv_mem hσ), point_beta_neg₄_atEveryPrime, beta_classCocycle_eq_sub₂_atEveryPrime z x _ hσ]
  have e : σ.1 x = x + z.β (z.P x σ) := by rw [beta_classCocycle_eq_sub₂_atEveryPrime z x _ hσ]; ring
  have h := congrArg (σ⁻¹).1 e
  rw [gaussAut_inv_apply_apply, map_add, point_beta_fixed_atEveryPrime, beta_classCocycle_eq_sub₂_atEveryPrime z x _ hσ] at h
  linear_combination -h

end

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.PointsSpecialisationsForms.PointClassCocycle

end

section

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.PointsSpecialisationsForms.ClassCocycleApproximation
open AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.L0 AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.PointsSpecialisationsForms.PointClassCocycle AbsoluteGrothendieck.PointsSpecialisationsForms.Dx Filter
open AbsoluteGrothendieck.PointsSpecialisationsForms.Pl (gaussAut_inv_apply_apply)
open AbsoluteGrothendieck.PointsSpecialisationsForms.Xr (norm_gaussField_theta relIndex_le_card_of_coset_injective map_mem_FF_of_isometric gaussField_ev_comap)

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p} {M M' : ModAtEveryPrime X} {z : PtAtEveryPrime M} {z' : PtAtEveryPrime M'}

theorem norm_beta_sub_step_le₂_atEveryPrime (s : StepAtEveryPrime z z') {μ : ℝ} (h0 : 0 ≤ μ) (hμ : ∀ l, l ∉ Set.range s.ι → ∀ i, ‖z'.c l i‖ ≤ μ)
    (a : M'.B) : ‖z'.β a - s.φ (z.β (s.π a))‖ ≤ μ := by
  classical
  have e : s.φ (z.β (s.π a)) = ∑ l ∈ Finset.univ.map s.ι, z'.G.θ l * z'.G.io (form (z'.c l) a) := by
    rw [Finset.sum_map, PtAtEveryPrime.β, map_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [map_mul, s.φ_θ, s.mapCompEmbedding, s.hc]
  rw [e, PtAtEveryPrime.β, ← Finset.sum_sdiff (Finset.subset_univ (Finset.univ.map s.ι)), add_sub_cancel_right]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg h0 fun l hl => ?_
  rw [norm_mul, norm_gaussField_theta, one_mul, z'.G.io_norm, form]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg h0 fun i _ => ?_
  have h1 : ‖GaussFieldAbelConverse.zc p (a i)‖ ≤ 1 := by
    change ‖algebraMap ℚ_[p] ℂ_[p] (a i)‖ ≤ 1
    rw [norm_algebraMap']; exact (a i).2
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) h1).trans (hμ l (fun ⟨j, hj⟩ => (Finset.mem_sdiff.1 hl).2
    (Finset.mem_map.2 ⟨j, Finset.mem_univ _, hj⟩)) i)

theorem exists_step_projection_eq_pow_smul₂_atEveryPrime (s : StepAtEveryPrime z z') (a : M'.B) : ∃ b : M.B, s.π a = (p : ℤ_[p]) ^ s.k • b := by
  obtain ⟨-, -, act, -, -, -, hP, -⟩ := exists_pair_foxDerivationMatrix₂_atEveryPrime M'
  obtain ⟨v, hv, rfl⟩ := hP.2.2.2.1 a
  choose b hb using ((s.hV v).1 hv).2
  exact ⟨b, funext fun i => by rw [← s.hπ v hv, hb]; rfl⟩

theorem norm_eta_step_component_le₂_atEveryPrime (hC : InCAtEveryPrime p) {c : ℝ} (s : StepAtEveryPrime z z') {μ C : ℝ} (hF : s.Fine μ C) {x' : z'.G.CC} (hx : z'.Cl x')
    (hc : ∀ (π : z'.G.De → z.G.De) (W : Subgroup z.G.De) (W' W'' : Subgroup z'.G.De) (P : z.G.De → M.B),
      (∀ τ a, s.φ ((π τ).1 a) = τ.1 (s.φ a)) → z.G.HoldsOnOpenGaussSubgroup (· ∈ W) → W.index ≤ M.R → z.G.IsContinuousHomOnOpenSubgroup P →
      (∀ σ ∈ W, ∀ τ ∈ W, P (σ * τ) = P σ + P τ) →
      (∀ τ, τ ∈ W'' ↔ π τ ∈ W ∧ ∀ i, (p : ℤ_[p]) ^ s.k ∣ P (π τ) i) → W' ≤ W'' → z'.G.HoldsOnOpenGaussSubgroup (· ∈ W') →
      W'.relIndex W'' ≤ M.R → z'.G.IsContinuousHomOnOpenSubgroup (z'.P x') → (∀ σ ∈ W', ∀ τ ∈ W', z'.P x' (σ * τ) = z'.P x' σ + z'.P x' τ) →
      ∀ i j, ‖z'.G.hy (z'.P x') i (s.ι j)‖ ≤ c) (i : Fin M'.h) (j : Fin (M.d + 1)) : ‖z'.eta x' i (s.ι j)‖ ≤ c := by
  classical
  obtain ⟨h0, hsep, hnew, hnear, limitVector_eventually, -⟩ := hF
  obtain ⟨-, hlow, hβ, ⟨XX, hXX⟩, hsum, -, hcl, -, hP⟩ := hC.cl1 X M z
  obtain ⟨-, hlow', hβ', ⟨XX', hXX'⟩, -, -, hcl', -, hP'⟩ := hC.cl1 X M' z'
  obtain ⟨κ, ⟨hκ, -⟩, hd⟩ := hnear x' hx
  obtain ⟨π, hπ⟩ := (hC.hyn _ _ 0 z.G z'.G 1 (fun l k => if l = s.ι k then 1 else 0) s.φ s.φ_norm
    (fun a => (s.mapCompEmbedding a).trans (congrArg z'.G.io (one_smul (AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal.padicAbsGaloisGroup p) a).symm))
    fun k => by rw [s.φ_θ, Finset.sum_eq_single (s.ι k) (fun l _ hl => by simp [hl]) (by simp)]; simp).1
  have hmul : ∀ τ τ', π (τ * τ') = π τ * π τ' := fun τ τ' => Subtype.ext (RingEquiv.ext fun a => s.φ.injective (by
    change _ = s.φ ((π τ).1 ((π τ').1 a))
    rw [hπ, hπ, hπ]; rfl))
  let π' : z'.G.De →* z.G.De := MonoidHom.mk' π hmul
  have hinj := point_beta_injective_atEveryPrime z hlow
  let V : Subgroup z.G.De :=
    { carrier := {σ | σ ∈ pointClassStabilizerAtEveryPrime z κ ∧ ∀ i, (p : ℤ_[p]) ^ s.k ∣ z.P κ σ i}
      one_mem' := ⟨one_mem _, fun i => by
        have := classCocycle_mul₂_atEveryPrime z hinj κ 1 1 (one_mem _) (one_mem _)
        rw [mul_one, left_eq_add] at this
        rw [this]; exact dvd_zero _⟩
      mul_mem' := fun {a b} ha hb => ⟨mul_mem ha.1 hb.1, fun i => by
        rw [classCocycle_mul₂_atEveryPrime z hinj κ a b ha.1 hb.1]; exact dvd_add (ha.2 i) (hb.2 i)⟩
      inv_mem' := fun {a} ha => ⟨inv_mem ha.1, fun i => by
        rw [classCocycle_inv₂_atEveryPrime z hinj κ a ha.1]; exact dvd_neg.2 (ha.2 i)⟩ }
  have evW : ∀ {M : ModAtEveryPrime X} (z : PtAtEveryPrime M) (x : z.G.CC), z.Cl x → z.G.HoldsOnOpenGaussSubgroup (· ∈ pointClassStabilizerAtEveryPrime z x) := fun z x hx => by
    obtain ⟨L, x0, F, hL, -, h1, -⟩ := ((hC.cl1 X _ z).2.2.2.2.2.2.2.2 x hx).2.2.2.2
    obtain ⟨T, t1, t2⟩ := gaussField_ev_fixes_of_genOver z.G hL
    exact ⟨T, t1, fun σ hσ => (h1 σ).1 (t2 σ hσ)⟩
  have orb : ∀ {M : ModAtEveryPrime X} (z : PtAtEveryPrime M) (x : z.G.CC) (σ τ : z.G.De) (y : z.G.CC), Eqv z.β y (σ.1 x) →
      Eqv z.β y (τ.1 x) → σ⁻¹ * τ ∈ pointClassStabilizerAtEveryPrime z x := fun z x σ τ y h1 h2 => by
    obtain ⟨a, ha⟩ := eqv_trans_of_linear (hC.cl1 X _ z).2.2.1 (eqv_symm_of_linear (hC.cl1 X _ z).2.2.1 h1) h2
    refine ⟨a, ?_⟩
    change (σ⁻¹).1 (τ.1 x) = _
    rw [ha, map_add, gaussAut_inv_apply_apply, point_beta_fixed_atEveryPrime]
  have hcard : ∀ {M : ModAtEveryPrime X} (z : PtAtEveryPrime M) (S : Finset z.G.CC), (∀ y ∈ S, z.Cl y) → S.card ≤ ∑ y ∈ S, z.m y :=
    fun z S h => by rw [Finset.card_eq_sum_ones]; exact Finset.sum_le_sum h
  choose f hf hf' using fun σ : z.G.De => hXX.2.2 (σ.1 κ) (by rw [PtAtEveryPrime.Cl, (hcl κ).2.2.2.2]; exact hκ)
  choose f' hg hg' using fun τ : z'.G.De => hXX'.2.2 (τ.1 x') (by rw [PtAtEveryPrime.Cl, (hcl' x').2.2.2.2]; exact hx)
  have hsh : ∀ a, z.Cl (κ + z.β a) := fun a => by rw [PtAtEveryPrime.Cl, ((hcl κ).2.2.2.1 _ ⟨a, rfl⟩).1]; exact hκ
  have hmR : z.m κ ≤ M.R := by
    obtain ⟨y, hy, e⟩ := hXX.2.2 κ hκ
    have := Finset.single_le_sum (f := z.m) (fun _ _ => Nat.zero_le _) hy
    rw [((hcl y).2.2.2.1 _ e).1]
    have := hsum XX hXX
    omega
  refine hc π (pointClassStabilizerAtEveryPrime z κ) (V.comap π' ⊓ pointClassStabilizerAtEveryPrime z' x') (V.comap π') (z.P κ) hπ (evW z κ hκ) ?_ (hP κ hκ).1
    (fun a ha b hb => classCocycle_mul₂_atEveryPrime z hinj κ a b ha hb) (fun _ => Iff.rfl) inf_le_left ?_ ?_ (hP' x' hx).1
    (fun a ha b hb => classCocycle_mul₂_atEveryPrime z' (point_beta_injective_atEveryPrime z' hlow') x' a b ha.2 hb.2) i j
  · rw [← Subgroup.relIndex_top_right]
    refine (relIndex_le_card_of_coset_injective _ _ XX f (fun τ _ => hf τ) fun σ _ τ _ e => orb z κ σ τ _ (hf' σ) (e ▸ hf' τ)).trans ?_
    have := hcard z XX hXX.1
    have := hsum XX hXX
    omega
  · have hFF := map_mem_FF_of_isometric z.G z'.G s.ι s.φ s.φ_norm s.mapCompEmbedding s.φ_θ
    obtain ⟨T, t1, t2⟩ := gaussField_ev_forall_fintype z'.G (Q := ![fun τ => π τ ∈ pointClassStabilizerAtEveryPrime z κ,
      fun τ => ∀ i, (p : ℤ_[p]) ^ s.k ∣ z.P κ (π τ) i, (· ∈ pointClassStabilizerAtEveryPrime z' x')]) fun i => by
        fin_cases i
        exacts [gaussField_ev_comap _ _ s.φ hFF π hπ (evW z κ hκ),
          gaussField_ev_comap _ _ s.φ hFF π hπ ((hP κ hκ).1.choose_spec.2.2 s.k), evW z' x' hx]
    exact ⟨T, t1, fun τ hτ => ⟨⟨t2 τ hτ 0, t2 τ hτ 1⟩, t2 τ hτ 2⟩⟩
  · refine (relIndex_le_card_of_coset_injective (V.comap π' ⊓ pointClassStabilizerAtEveryPrime z' x') _ (XX'.filter fun y => s.Clu y κ) f' (fun τ hτ => Finset.mem_filter.2 ⟨hg τ, ?_⟩)
      fun σ hσ τ hτ e => Subgroup.mem_inf.2 ⟨mul_mem (inv_mem hσ) hτ, orb z' x' σ τ _ (hg' σ) (e ▸ hg' τ)⟩).trans
      ((hcard z' _ fun y hy => hXX'.1 y (Finset.mem_filter.1 hy).1).trans ((limitVector_eventually XX' hXX' κ hκ).1.le.trans hmR))
    obtain ⟨a', ha'⟩ := eqv_symm_of_linear hβ' (hg' τ)
    obtain ⟨b, hb⟩ := exists_step_projection_eq_pow_smul₂_atEveryPrime s a'
    choose b' hb' using hτ.2
    have e1 : (π τ).1 κ = κ + z.β ((p : ℤ_[p]) ^ s.k • b') := by
      rw [show (p : ℤ_[p]) ^ s.k • b' = z.P κ (π τ) from funext fun i => (hb' i).symm, beta_classCocycle_eq_sub₂_atEveryPrime z κ (π τ) hτ.1]; ring
    have e2 : ‖f' τ - s.φ (κ + z.β ((p : ℤ_[p]) ^ s.k • (b' + b)))‖ ≤ μ := by
      rw [smul_add, point_beta_add₅_atEveryPrime, ← add_assoc, ← e1, ← hb, map_add, hπ, ha', add_sub_add_comm, ← map_sub]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (by rw [τ.2.1]; exact hd) (norm_beta_sub_step_le₂_atEveryPrime s h0.le hnew a'))
    obtain ⟨κ1, hn, hd1⟩ := hnear _ (hXX'.1 _ (hg τ))
    obtain ⟨a, ha⟩ := hsep κ1 _ hn.1 (hsh ((p : ℤ_[p]) ^ s.k • (b' + b))) (by
      rw [← s.φ_norm, map_sub, ← sub_add_sub_cancel _ (f' τ)]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (by rw [norm_sub_rev]; exact hd1) e2))
    refine ⟨κ1, a + -(b' + b), hn, ?_⟩
    rw [smul_add, smul_neg, point_beta_add₅_atEveryPrime, point_beta_neg₄_atEveryPrime]
    linear_combination ha

theorem etaComponentsGrowthBound_of_extensionBound₂_atEveryPrime (hC : InCAtEveryPrime p) (hS : StepPropertiesAtEveryPrime p) (hX : OldEtaComponentsExtensionBound p) : OldEtaComponentsGrowthBoundAtEveryPrime p := by
  intro X M
  obtain ⟨c, hc⟩ := hX M.R
  refine ⟨c, fun z M' z' s => ?_⟩
  obtain ⟨⟨μ, h0, hsep⟩, ⟨C, hC'⟩, -⟩ := hS X M M' z z' s
  filter_upwards [hC' μ h0 hsep] with N hF x' hx i j
  exact norm_eta_step_component_le₂_atEveryPrime hC (s.scale N) hF hx (fun π W W' W'' P hπ => hc _ _ _ _ s.k z.G _ s.ι s.φ π W W' W'' P _
    s.φ_norm s.mapCompEmbedding s.φ_θ hπ) i j

end

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.PointsSpecialisationsForms.ClassCocycleApproximation

end
