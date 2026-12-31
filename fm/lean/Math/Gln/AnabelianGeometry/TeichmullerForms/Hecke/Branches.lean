import Gln.AnabelianGeometry.TeichmullerForms.Hecke.PeriodMaps
import Gln.ZilberPink.Siegel.WeaklySpecial.SymplecticAction

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Hecke
open SiegelZilberPink Filter Topology Matrix Metric
open scoped Matrix.Norms.Elementwise

variable {g : ℕ} {X : Type} [TopologicalSpace X]

section matrices
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {l m n : Type} [Fintype l] [Fintype m]
  [Fintype n] {x : E}

theorem analyticAt_matrix {A : E → Matrix m n ℂ} :
    AnalyticAt ℂ A x ↔ ∀ i j, AnalyticAt ℂ (fun x => A x i j) x :=
  (analyticAt_pi_iff (𝕜 := ℂ) (f := fun i x j => A x i j) (e := x)).trans
    (forall_congr' fun _ => analyticAt_pi_iff)

theorem analyticAt_mul {A : E → Matrix l m ℂ} {B : E → Matrix m n ℂ} (hA : AnalyticAt ℂ A x)
    (hB : AnalyticAt ℂ B x) : AnalyticAt ℂ (fun x => A x * B x) x := by
  rw [analyticAt_matrix] at *
  intro i j
  simp only [Matrix.mul_apply]
  exact Finset.analyticAt_fun_sum _ fun k _ => (hA i k).mul (hB k j)

theorem analyticAt_det [DecidableEq n] {A : E → Matrix n n ℂ} (hA : AnalyticAt ℂ A x) :
    AnalyticAt ℂ (fun x => (A x).det) x := by
  rw [analyticAt_matrix] at hA
  simp only [det_apply']
  exact Finset.analyticAt_fun_sum _ fun σ _ =>
    analyticAt_const.mul (Finset.analyticAt_fun_prod _ fun i _ => hA _ _)

theorem analyticAt_inv [DecidableEq n] {A : E → Matrix n n ℂ} (hA : AnalyticAt ℂ A x)
    (h : (A x).det ≠ 0) : AnalyticAt ℂ (fun x => (A x)⁻¹) x := by
  refine analyticAt_matrix.2 fun i j => ?_
  simp only [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul, adjugate_apply]
  refine ((analyticAt_det hA).inv h).mul (analyticAt_det (analyticAt_matrix.2 fun a b => ?_))
  by_cases ha : a = j
  · simpa [updateRow_apply, ha] using analyticAt_const
  · simpa [updateRow_apply, ha] using analyticAt_matrix.1 hA a b

theorem eventually_coercive {Q : Matrix n n ℝ} (hQ : Q.PosDef) :
    ∃ c > 0, ∀ᶠ Q' in 𝓝 Q, ∀ v : n → ℝ, c * ‖v‖ ^ 2 ≤ v ⬝ᵥ Q' *ᵥ v := by
  have hc : Continuous fun q : Matrix n n ℝ × (n → ℝ) => q.2 ⬝ᵥ q.1 *ᵥ q.2 :=
    continuous_snd.dotProduct (continuous_fst.matrix_mulVec continuous_snd)
  obtain ⟨c, hc0, hle⟩ := (isCompact_sphere (0 : n → ℝ) 1).exists_forall_le'
    (f := fun v => v ⬝ᵥ Q *ᵥ v) (a := 0) (hc.comp (Continuous.prodMk_right Q)).continuousOn
    fun v hv => by simpa using hQ.dotProduct_mulVec_pos (x := v) (by rintro rfl; simp at hv)
  refine ⟨c / 2, by positivity, ?_⟩
  filter_upwards [(isCompact_sphere (0 : n → ℝ) 1).eventually_forall_of_forall_eventually (x₀ := Q)
    (P := fun Q' v => c / 2 < v ⬝ᵥ Q' *ᵥ v) fun v hv =>
      (hc.tendsto (Q, v)).eventually_const_lt ((half_lt_self hc0).trans_le (hle v hv))] with Q' h v
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  have hn := norm_pos_iff.2 hv
  have := h (‖v‖⁻¹ • v) (by simp [norm_smul, hn.ne'])
  simp only [mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul] at this
  rw [lt_inv_mul_iff₀ hn, lt_inv_mul_iff₀ hn] at this
  linarith

end matrices

theorem act_mem (γ : Sp g) {τ : Pt g} (h : τ ∈ siegel g) : act γ.1 τ ∈ siegel g := by
  obtain ⟨h1, h2, -, h4⟩ := L2_holds g
  exact h1 γ.1 τ ▸ ((h4 _ (h2 γ).1).2 τ h).1

theorem act_mul (γ δ : Sp g) {τ : Pt g} (h : τ ∈ siegel g) :
    act (γ * δ).1 τ = act γ.1 (act δ.1 τ) := by
  obtain ⟨h1, h2, -, h4⟩ := L2_holds g
  rw [h1, h1, h1, ← ((h4 _ (h2 δ).1).2 τ h).2.2 _ (h2 γ).1]
  exact congrArg (rationalSiegelAction · τ) (Matrix.map_mul (f := Int.castRingHom ℚ))

theorem act_one (τ : Pt g) : act (1 : Sp g).1 τ = τ := by
  obtain ⟨h1, -, h3, -⟩ := L2_holds g
  simpa [h1, toQ] using (h3 τ).1

theorem act_inv_act (γ : Sp g) {τ : Pt g} (h : τ ∈ siegel g) : act γ⁻¹.1 (act γ.1 τ) = τ := by
  rw [← act_mul _ _ h, inv_mul_cancel, act_one]

theorem analyticAt_act (γ : Sp g) {τ : Pt g} (h : τ ∈ siegel g) : AnalyticAt ℂ (act γ.1) τ :=
  analyticAt_mul ((analyticAt_mul analyticAt_const analyticAt_id).add analyticAt_const)
    (analyticAt_inv (A := den γ.1) ((analyticAt_mul analyticAt_const analyticAt_id).add analyticAt_const)
      (((L2_holds g).2.1 γ).2 τ h).1)

theorem intMatrixToReal_mem_symplecticGroup (γ : Sp g) : intMatrixToReal γ.1 ∈ symplecticGroup (Fin g) ℝ := by
  have hJ : (J (Fin g) ℤ).map (Int.castRingHom ℝ) = J (Fin g) ℝ := by
    simp [J, fromBlocks_map, Matrix.map_neg]
  have := congrArg (·.map (Int.castRingHom ℝ)) (SymplecticGroup.mem_iff.1 γ.2)
  simp only [Matrix.map_mul, hJ, transpose_map] at this
  exact SymplecticGroup.mem_iff.2 this

theorem complexStructure_act_mul (γ : Sp g) {τ : Pt g} (h : τ ∈ siegel g) :
    cx (act γ.1 τ) * intMatrixToReal γ.1 = intMatrixToReal γ.1 * cx τ := by
  obtain ⟨h1, h2, -, h4⟩ := L2_holds g
  have : toR (toQ γ.1) = intMatrixToReal γ.1 := by ext; simp [toR, toQ, intMatrixToReal]
  rw [h1, ((h4 _ (h2 γ).1).2 τ h).2.1, this,
    nonsing_inv_mul_cancel_right _ _ (SymplecticGroup.symplectic_det (intMatrixToReal_mem_symplecticGroup γ))]

theorem transpose_mul_hodgeMetric_act_mul (γ : Sp g) {τ : Pt g} (h : τ ∈ siegel g) :
    (intMatrixToReal γ.1)ᵀ * qf (act γ.1 τ) * intMatrixToReal γ.1 = qf τ := by
  simp only [qf, mul_neg, neg_mul, mul_assoc, complexStructure_act_mul γ h]
  simp only [← mul_assoc, SymplecticGroup.mem_iff'.1 (intMatrixToReal_mem_symplecticGroup γ)]

theorem eventually_act_eq {σ σ' : Pt g} (h : σ ∈ siegel g) (h' : σ' ∈ siegel g) :
    ∀ᶠ q : Pt g × Pt g in 𝓝 (σ, σ'), q.1 ∈ siegel g → ∀ γ : Sp g, act γ.1 q.1 = q.2 → act γ.1 σ = σ' := by
  have hq : ContinuousOn qf (siegel g) := (continuousOn_const.mul (L1_holds g).2.2.1).neg
  obtain ⟨c, hc, hco⟩ := eventually_coercive ((L1_holds g).1 σ' h').2.2.1
  have h2 := eventually_nhdsWithin_iff.1 ((hq σ' h').tendsto.eventually hco)
  have h1 := eventually_nhdsWithin_iff.1
    ((hq σ h).tendsto.norm.eventually_lt_const (lt_add_one ‖qf σ‖))
  obtain ⟨N, hN⟩ := exists_int_gt ((‖qf σ‖ + 1) / c)
  have hfin : {γ : Sp g | ∀ i j, γ.1 i j ∈ Set.Icc (-N) N}.Finite :=
    (Set.Finite.pi' fun _ : SymplecticIndex g => Set.Finite.pi' fun _ : SymplecticIndex g => Set.finite_Icc (-N) N).preimage
      (f := fun (γ : Sp g) i j => γ.1 i j) fun _ _ _ _ e => Subtype.ext e
  have hsep : ∀ γ : Sp g, ∀ᶠ q : Pt g × Pt g in 𝓝 (σ, σ'), act γ.1 q.1 = q.2 → act γ.1 σ = σ' := by
    intro γ
    by_contra hne
    simp only [not_eventually, Classical.not_imp] at hne
    exact hne.exists.choose_spec.2 (tendsto_nhds_unique_of_frequently_eq
      ((analyticAt_act γ h).continuousAt.tendsto.comp (continuous_fst.tendsto (σ, σ')))
      (continuous_snd.tendsto (σ, σ')) (hne.mono fun _ e => e.1))
  filter_upwards [h1.prod_nhds h2, hfin.eventually_all.2 fun γ _ => hsep γ] with q hq hall hs γ hγ
  refine hall γ (fun i j => ?_) hγ
  have hb := hq.2 (hγ ▸ act_mem γ hs) fun k => intMatrixToReal γ.1 k j
  have he : (fun k => intMatrixToReal γ.1 k j) ⬝ᵥ qf q.2 *ᵥ (fun k => intMatrixToReal γ.1 k j) = qf q.1 j j := by
    rw [← transpose_mul_hodgeMetric_act_mul γ hs, hγ, mul_assoc]; rfl
  have hi : (γ.1 i j : ℝ) ^ 2 ≤ ‖fun k => intMatrixToReal γ.1 k j‖ ^ 2 :=
    sq_le_sq.2 (by rw [abs_norm]; exact norm_le_pi_norm (fun k => intMatrixToReal γ.1 k j) i)
  have hj := (Real.le_norm_self _).trans (norm_entry_le_entrywise_sup_norm (qf q.1) (i := j) (j := j))
  have : (γ.1 i j : ℝ) ^ 2 ≤ N :=
    le_trans ((le_div_iff₀ hc).2 (by nlinarith [hq.1 hs])) hN.le
  have : γ.1 i j ^ 2 ≤ N := mod_cast this
  constructor <;> nlinarith [Int.le_self_sq (γ.1 i j), Int.le_self_sq (-γ.1 i j)]

namespace PeriodMap
variable {P : PeriodMap X g} {x : X} {σ σ' : Pt g} {τ : X → Pt g}

theorem mem_siegel (h : σ ∈ P.periods x) : σ ∈ siegel g := by
  obtain ⟨τ, hτ, e⟩ := P.orbit x
  obtain ⟨γ, -, _, rfl, rfl⟩ := e ▸ h
  exact act_mem γ hτ

theorem mem_periods_iff (h : σ ∈ P.periods x) : σ' ∈ P.periods x ↔ ∃ γ ∈ P.Γ, σ' = act γ.1 σ := by
  obtain ⟨τ, hτ, e⟩ := P.orbit x
  rw [e] at h ⊢
  obtain ⟨δ, hδ, _, rfl, rfl⟩ := h
  constructor
  · rintro ⟨γ, hγ, _, rfl, rfl⟩
    exact ⟨γ * δ⁻¹, mul_mem hγ (inv_mem hδ), by rw [← act_mul _ _ hτ, inv_mul_cancel_right]⟩
  · rintro ⟨γ, hγ, rfl⟩
    exact ⟨γ * δ, mul_mem hγ hδ, _, rfl, (act_mul _ _ hτ).symm⟩

theorem IsBranch.eventually (h : P.IsBranch x τ) : ∀ᶠ y in 𝓝 x, P.IsBranch y τ := by
  obtain ⟨h, r, hr⟩ := h
  filter_upwards [h.eventually_nhds, hr.eventually_nhds] with y h hr using ⟨h, r, hr⟩

theorem IsBranch.continuousAt (h : P.IsBranch x τ) : ContinuousAt τ x :=
  h.2.choose_spec.self_of_nhds.1

theorem IsBranch.mem (h : P.IsBranch x τ) : τ x ∈ P.periods x := h.1.self_of_nhds

theorem IsBranch.act (h : P.IsBranch x τ) {γ : Sp g} (hγ : γ ∈ P.Γ) :
    P.IsBranch x fun y => act γ.1 (τ y) := by
  obtain ⟨h, r, hr⟩ := h
  refine ⟨h.mono fun y hy => (mem_periods_iff hy).2 ⟨γ, hγ, rfl⟩, r ∘ SiegelZilberPink.act γ⁻¹.1, ?_⟩
  filter_upwards [h, hr] with y hy ⟨h1, h2, h3, h4⟩
  have hs := mem_siegel hy
  have e := act_inv_act γ hs
  have hi := analyticAt_act γ⁻¹ (act_mem γ hs)
  exact ⟨(analyticAt_act γ hs).continuousAt.comp h1, (congrArg r e).trans h2,
    h3.comp_of_eq hi.continuousAt e,
    ((analyticAt_act γ hs).comp_of_eq h4 (congrArg τ h2)).comp_of_eq hi e⟩

theorem exists_branch (h : σ ∈ P.periods x) : ∃ τ, P.IsBranch x τ ∧ τ x = σ := by
  obtain ⟨τ, hτ : P.IsBranch x τ⟩ := P.immersion x
  obtain ⟨γ, hγ, e⟩ := (mem_periods_iff hτ.mem).1 h
  exact ⟨_, hτ.act hγ, e.symm⟩

theorem IsBranch.eventually_exists (h : P.IsBranch x τ) (hσ : σ ∈ siegel g) :
    ∀ᶠ q : X × Pt g in 𝓝 (x, σ), q.2 ∈ P.periods q.1 →
      ∃ γ ∈ P.Γ, q.2 = SiegelZilberPink.act γ.1 (τ q.1) ∧ SiegelZilberPink.act γ.1 (τ x) = σ := by
  have ht : Tendsto (fun q : X × Pt g => (τ q.1, q.2)) (𝓝 (x, σ)) (𝓝 (τ x, σ)) :=
    h.continuousAt.prodMap' continuousAt_id
  filter_upwards [ht.eventually (eventually_act_eq (mem_siegel h.mem) hσ),
    (continuous_fst.tendsto (x, σ)).eventually h.1] with q hq hτ hm
  obtain ⟨γ, hγ, e⟩ := (mem_periods_iff hτ).1 hm
  exact ⟨γ, hγ, e, hq (mem_siegel hτ) γ e.symm⟩

theorem IsBranch.eventually_eq (h : P.IsBranch x τ) :
    ∀ᶠ q : X × Pt g in 𝓝 (x, τ x), q.2 ∈ P.periods q.1 → q.2 = τ q.1 := by
  filter_upwards [h.eventually_exists (mem_siegel h.mem)] with q hq hm
  obtain ⟨γ, hγ, e, e'⟩ := hq hm
  rwa [P.free x γ hγ _ h.mem e', act_one] at e

theorem mem_periods_of_frequently (hσ : σ ∈ siegel g)
    (h : ∃ᶠ q : X × Pt g in 𝓝 (x, σ), q.2 ∈ P.periods q.1) : σ ∈ P.periods x := by
  obtain ⟨τ, hτ : P.IsBranch x τ⟩ := P.immersion x
  obtain ⟨q, γ, hγ, -, e⟩ := (h.mp (hτ.eventually_exists hσ)).exists
  exact (mem_periods_iff hτ.mem).2 ⟨γ, hγ, e.symm⟩

theorem HolomorphicAt.exists_eq {f : X → ℂ} (hf : P.HolomorphicAt f x) (h : P.IsBranch x τ) :
    ∃ F, AnalyticAt ℂ F (τ x) ∧ f =ᶠ[𝓝 x] F ∘ τ := by
  obtain ⟨τ', F, h', hF, hf⟩ := hf
  obtain ⟨γ, hγ, e⟩ := (mem_periods_iff h.mem).1 h'.mem
  refine ⟨F ∘ act γ.1, hF.comp_of_eq (analyticAt_act γ (mem_siegel h.mem)) e.symm, ?_⟩
  have ht : Tendsto (fun y => (y, τ' y)) (𝓝 x) (𝓝 (x, act γ.1 (τ x))) :=
    e ▸ continuousAt_id.prodMk h'.continuousAt
  filter_upwards [hf, h'.1, ht.eventually (h.act hγ).eventually_eq] with y hf hm he
  exact hf.trans (congrArg F (he hm))

end PeriodMap
end MainClauses.AnabelianReciprocity.Forms.Hecke
