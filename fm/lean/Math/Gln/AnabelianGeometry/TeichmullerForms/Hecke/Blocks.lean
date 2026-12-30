import Gln.AnabelianGeometry.TeichmullerForms.Hecke.Disc

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Hecke
open SiegelZilberPink Filter Topology Matrix Metric
open scoped Matrix.Norms.Elementwise

variable {X X₁ : Type} [TopologicalSpace X] [TopologicalSpace X₁] {g g₁ g₂ : ℕ}

section blocks
variable {R S : Type} [CommRing R] [CommRing S] (A A' : Matrix (Fin g₁) (Fin g₁) R)
  (B B' : Matrix (Fin g₂) (Fin g₂) R)

def directSum : Matrix (Fin (g₁ + g₂)) (Fin (g₁ + g₂)) R :=
  (fromBlocks A 0 0 B).submatrix finSumFinEquiv.symm finSumFinEquiv.symm

theorem directSum_mul : directSum A B * directSum A' B' = directSum (A * A') (B * B') := by
  simp [directSum, fromBlocks_multiply]

theorem directSum_add : directSum A B + directSum A' B' = directSum (A + A') (B + B') := by
  ext i j
  simp only [directSum, Matrix.add_apply, submatrix_apply]
  cases finSumFinEquiv.symm i <;> cases finSumFinEquiv.symm j <;> simp

theorem directSum_map (f : R → S) (h : f 0 = 0) : (directSum A B).map f = directSum (A.map f) (B.map f) := by
  simp [directSum, ← submatrix_map, fromBlocks_map, Matrix.map_zero f h]

theorem directSum_transpose : (directSum A B)ᵀ = directSum Aᵀ Bᵀ := by
  simp [directSum, fromBlocks_transpose]

@[simp] theorem directSum_one : directSum (g₁ := g₁) (g₂ := g₂) (R := R) 1 1 = 1 := by simp [directSum]

@[simp] theorem directSum_zero : directSum (g₁ := g₁) (g₂ := g₂) (R := R) 0 0 = 0 := by simp [directSum]

theorem directSum_neg : directSum (-A) (-B) = -directSum A B :=
  (directSum_map A B Neg.neg neg_zero).symm

@[simp] theorem directSum_left : (directSum A B).submatrix (Fin.castAdd g₂) (Fin.castAdd g₂) = A := by
  ext; simp [directSum]

@[simp] theorem directSum_right : (directSum A B).submatrix (Fin.natAdd g₁) (Fin.natAdd g₁) = B := by
  ext; simp [directSum]

theorem directSum_inv (hA : IsUnit A.det) (hB : IsUnit B.det) : (directSum A B)⁻¹ = directSum A⁻¹ B⁻¹ :=
  inv_eq_right_inv (by rw [directSum_mul, mul_nonsing_inv _ hA, mul_nonsing_inv _ hB, directSum_one])

def symplecticSum (γ : Mat g₁ R) (δ : Mat g₂ R) : Mat (g₁ + g₂) R :=
  fromBlocks (directSum γ.toBlocks₁₁ δ.toBlocks₁₁) (directSum γ.toBlocks₁₂ δ.toBlocks₁₂)
    (directSum γ.toBlocks₂₁ δ.toBlocks₂₁) (directSum γ.toBlocks₂₂ δ.toBlocks₂₂)

theorem symplecticSum_mul (γ γ' : Mat g₁ R) (δ δ' : Mat g₂ R) :
    symplecticSum γ δ * symplecticSum γ' δ' = symplecticSum (γ * γ') (δ * δ') := by
  conv_rhs => rw [← fromBlocks_toBlocks γ, ← fromBlocks_toBlocks γ', ← fromBlocks_toBlocks δ,
    ← fromBlocks_toBlocks δ']
  simp [symplecticSum, fromBlocks_multiply, directSum_mul, directSum_add]

theorem symplecticSum_one : symplecticSum (1 : Mat g₁ R) (1 : Mat g₂ R) = 1 := by
  simp [← fromBlocks_one, symplecticSum]

theorem symplecticSum_transpose (γ : Mat g₁ R) (δ : Mat g₂ R) :
    (symplecticSum γ δ)ᵀ = symplecticSum γᵀ δᵀ := by
  simp only [symplecticSum, fromBlocks_transpose, directSum_transpose]; rfl

theorem symplecticSum_J : symplecticSum (J (Fin g₁) R) (J (Fin g₂) R) = J _ R := by
  simp [symplecticSum, J, directSum_neg]

theorem symplecticSum_map (γ : Mat g₁ R) (δ : Mat g₂ R) (f : R → S) (h : f 0 = 0) :
    (symplecticSum γ δ).map f = symplecticSum (γ.map f) (δ.map f) := by
  simp only [symplecticSum, fromBlocks_map, directSum_map _ _ f h]; rfl

end blocks

def symplecticSumHom : Sp g₁ × Sp g₂ →* Sp (g₁ + g₂) where
  toFun γ := ⟨symplecticSum γ.1.1 γ.2.1, by
    rw [SymplecticGroup.mem_iff, ← symplecticSum_J, symplecticSum_transpose, symplecticSum_mul,
      symplecticSum_mul, SymplecticGroup.mem_iff.1 γ.1.2, SymplecticGroup.mem_iff.1 γ.2.2]⟩
  map_one' := Subtype.ext symplecticSum_one
  map_mul' _ _ := Subtype.ext (symplecticSum_mul ..).symm

theorem act_directSum (γ : Sp g₁ × Sp g₂) {σ : Pt g₁} {τ : Pt g₂} (hσ : σ ∈ siegel g₁) (hτ : τ ∈ siegel g₂) :
    act (symplecticSumHom γ).1 (directSum σ τ) = directSum (act γ.1.1 σ) (act γ.2.1 τ) := by
  have := directSum_inv _ _ (((L2_holds g₁).2.1 γ.1).2 σ hσ).1.isUnit (((L2_holds g₂).2.1 γ.2).2 τ hτ).1.isUnit
  change act (symplecticSum γ.1.1 γ.2.1) _ = _
  simp only [act, den, symplecticSum_map _ _ _ (Int.cast_zero (R := ℂ))] at this ⊢
  simp only [symplecticSum, toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂, toBlocks_fromBlocks₂₁,
    toBlocks_fromBlocks₂₂, directSum_mul, directSum_add, this]

theorem directSum_mem {σ : Pt g₁} {τ : Pt g₂} (hσ : σ ∈ siegel g₁) (hτ : τ ∈ siegel g₂) :
    directSum σ τ ∈ siegel (g₁ + g₂) := by
  refine ⟨by rw [Matrix.IsSymm, directSum_transpose, hσ.1.eq, hτ.1.eq], ?_⟩
  rw [directSum_map _ _ _ Complex.zero_im]
  refine PosDef.submatrix ?_ finSumFinEquiv.symm.injective
  have := hσ.2.isUnit.invertible
  have h := (hσ.2.fromBlocks₁₁ 0 (τ.map Complex.im)).2 (by simpa using hτ.2.posSemidef)
  rw [conjTranspose_zero] at h
  exact h.posDef_iff_isUnit.2 (isUnit_fromBlocks_zero₂₁.2 ⟨hσ.2.isUnit, hτ.2.isUnit⟩)

theorem hasBlock_directSum (σ : Pt g₁) (τ : Pt g₂) : HasBlock (Fin.castAddEmb g₂) (directSum σ τ) := by
  intro i j hj
  cases j using Fin.addCases with
  | left j => exact (hj ⟨j, rfl⟩).elim
  | right j => simp [directSum]

theorem isUnit_det_sub_bar {σ τ : Pt g} (hσ : σ ∈ siegel g) (hτ : τ ∈ siegel g) : IsUnit (τ - bar σ).det := by
  have := ((L6_holds g σ hσ).2.1 _ ((L6_holds g σ hσ).1 τ hτ).1).2.2.isUnit
  rwa [co, add_sub_cancel, isUnit_nonsing_inv_det_iff] at this

theorem co_directSum {σ σ' : Pt g₁} {τ τ' : Pt g₂} (hσ : σ ∈ siegel g₁) (hσ' : σ' ∈ siegel g₁)
    (hτ : τ ∈ siegel g₂) (hτ' : τ' ∈ siegel g₂) :
    co (directSum σ τ) (directSum σ' τ') = directSum (co σ σ') (co τ τ') := by
  have hs : ∀ (A A' : Pt g₁) (B B' : Pt g₂), directSum A B - directSum A' B' = directSum (A - A') (B - B') :=
    fun _ _ _ _ => by simp only [sub_eq_add_neg, ← directSum_neg, directSum_add]
  have hb : bar (directSum σ τ) = directSum (bar σ) (bar τ) := directSum_map _ _ _ (map_zero _)
  simp only [co, hb, hs, directSum_inv _ _ (isUnit_det_sub_bar hσ hσ') (isUnit_det_sub_bar hτ hτ'),
    directSum_inv _ _ (isUnit_det_sub_bar hσ hσ) (isUnit_det_sub_bar hτ hτ)]

theorem analyticAt_submatrix (e : Fin g₁ → Fin g) (τ : Pt g) : AnalyticAt ℂ (fun τ : Pt g => τ.submatrix e e) τ :=
  analyticAt_matrix.2 fun i j => analyticAt_matrix.1 analyticAt_id (e i) (e j)

theorem analyticAt_directSum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {x : E} {A : E → Pt g₁}
    {B : E → Pt g₂} (hA : AnalyticAt ℂ A x) (hB : AnalyticAt ℂ B x) :
    AnalyticAt ℂ (fun x => directSum (A x) (B x)) x := by
  rw [analyticAt_matrix] at *
  intro i j
  simp only [directSum, submatrix_apply]
  cases finSumFinEquiv.symm i <;> cases finSumFinEquiv.symm j
  exacts [hA _ _, analyticAt_const (v := (0 : ℂ)), analyticAt_const (v := (0 : ℂ)), hB _ _]

theorem isOfFinOrder_of_act_eq {γ : Sp g} {τ : Pt g} (h : τ ∈ siegel g) (hγ : act γ.1 τ = τ) : IsOfFinOrder γ := by
  obtain ⟨c, hc, hco⟩ := eventually_coercive ((L1_holds g).1 τ h).2.2.1
  obtain ⟨N, hN⟩ := exists_int_gt (‖qf τ‖ / c)
  refine finite_powers.1 (((Set.Finite.pi' fun _ : SymplecticIndex g => Set.Finite.pi' fun _ : SymplecticIndex g =>
    Set.finite_Icc (-N) N).preimage (f := fun (γ : Sp g) i j => γ.1 i j)
      fun _ _ _ _ e => Subtype.ext e).subset fun δ hδ i j => ?_)
  replace hδ : act δ.1 τ = τ := by
    obtain ⟨n, rfl⟩ := hδ
    induction n with
    | zero => exact act_one τ
    | succ n ih => beta_reduce; rwa [pow_succ, act_mul _ _ h, hγ]
  have hb := hco.self_of_nhds fun k => intMatrixToReal δ.1 k j
  have he : (fun k => intMatrixToReal δ.1 k j) ⬝ᵥ qf τ *ᵥ (fun k => intMatrixToReal δ.1 k j) = qf τ j j := by
    conv_rhs => rw [← transpose_mul_hodgeMetric_act_mul δ h, hδ, mul_assoc]
    rfl
  have hi : (δ.1 i j : ℝ) ^ 2 ≤ ‖fun k => intMatrixToReal δ.1 k j‖ ^ 2 :=
    sq_le_sq.2 (by rw [abs_norm]; exact norm_le_pi_norm (fun k => intMatrixToReal δ.1 k j) i)
  have hj := (Real.le_norm_self _).trans (norm_entry_le_entrywise_sup_norm (qf τ) (i := j) (j := j))
  have : (δ.1 i j : ℝ) ^ 2 ≤ N := le_trans ((le_div_iff₀ hc).2 (by nlinarith)) hN.le
  have : δ.1 i j ^ 2 ≤ N := mod_cast this
  constructor <;> beta_reduce <;> nlinarith [Int.le_self_sq (δ.1 i j), Int.le_self_sq (-δ.1 i j)]

namespace PeriodMap
variable {P₁ : PeriodMap X₁ g₁} {P₂ : PeriodMap X g₂} {π : X → X₁}

variable (P₁ P₂ π) in
structure IsHolomorphic : Prop where
  continuous : Continuous π
  comp : ∀ x f, P₁.HolomorphicAt f (π x) → P₂.HolomorphicAt (f ∘ π) x

theorem IsHolomorphic.isImmersionAt (hπ : IsHolomorphic P₁ P₂ π) {x : X} {σ : X₁ → Pt g₁} {τ : X → Pt g₂}
    (hσ : P₁.IsBranch (π x) σ) (hτ : P₂.IsBranch x τ) :
    IsImmersionAt (fun y => directSum (σ (π y)) (τ y)) x := by
  obtain ⟨r, hr⟩ := hτ.2
  refine ⟨fun ρ => r (ρ.submatrix (Fin.natAdd g₁) (Fin.natAdd g₁)), ?_⟩
  filter_upwards [hr, (hπ.continuous.tendsto x).eventually hσ.eventually, hτ.eventually]
    with y ⟨h1, h2, h3, h4⟩ hσ hτ
  have hs := analyticAt_submatrix (Fin.natAdd g₁) (directSum (σ (π y)) (τ y))
  have h5 : AnalyticAt ℂ (fun ρ => σ (π (r ρ))) (τ y) := analyticAt_matrix.2 fun i j => by
    obtain ⟨F, hF, e⟩ := (hπ.comp y (fun y => σ y i j)
      ⟨σ, fun ρ => ρ i j, hσ, analyticAt_matrix.1 analyticAt_id i j, .rfl⟩).exists_eq hτ
    exact (hF.comp_of_eq h4 (congrArg τ h2)).congr
      (e.comp_tendsto (h3.tendsto.mono_right (congrArg 𝓝 h2).le)).symm
  refine ⟨?_, by simpa using h2, h3.comp_of_eq hs.continuousAt (directSum_right ..),
    (analyticAt_directSum h5 h4).comp_of_eq hs (directSum_right ..)⟩
  exact ((continuous_fst.matrix_fromBlocks continuous_const continuous_const
    continuous_snd).matrix_submatrix _ _).continuousAt.comp (f := fun y => (σ (π y), τ y))
      ((hσ.continuousAt.comp hπ.continuous.continuousAt).prodMk h1)

def IsHolomorphic.prod (hπ : IsHolomorphic P₁ P₂ π) : PeriodMap X (g₁ + g₂) where
  Γ := (P₁.Γ.prod P₂.Γ).map symplecticSumHom
  periods x := Set.image2 directSum (P₁.periods (π x)) (P₂.periods x)
  free := by
    rintro x _ ⟨γ, hγ, rfl⟩ _ ⟨σ, hσ, τ, hτ, rfl⟩ h
    rw [act_directSum γ (mem_siegel hσ) (mem_siegel hτ)] at h
    rw [show γ = 1 from Prod.ext
      (P₁.free _ _ hγ.1 σ hσ (by simpa using congrArg (·.submatrix (Fin.castAdd g₂) (Fin.castAdd g₂)) h))
      (P₂.free _ _ hγ.2 τ hτ (by simpa using congrArg (·.submatrix (Fin.natAdd g₁) (Fin.natAdd g₁)) h)),
      map_one]
  orbit x := by
    obtain ⟨σ, hσ, e₁⟩ := P₁.orbit (π x)
    obtain ⟨τ, hτ, e₂⟩ := P₂.orbit x
    refine ⟨_, directSum_mem hσ hτ, Set.ext fun ρ => ?_⟩
    rw [e₁, e₂]
    constructor
    · rintro ⟨_, ⟨γ, hγ, _, rfl, rfl⟩, _, ⟨δ, hδ, _, rfl, rfl⟩, rfl⟩
      exact ⟨_, ⟨(γ, δ), ⟨hγ, hδ⟩, rfl⟩, _, rfl, (act_directSum (γ, δ) hσ hτ).symm⟩
    · rintro ⟨_, ⟨γ, hγ, rfl⟩, _, rfl, rfl⟩
      exact ⟨_, ⟨_, hγ.1, _, rfl, rfl⟩, _, ⟨_, hγ.2, _, rfl, rfl⟩, (act_directSum γ hσ hτ).symm⟩
  immersion x := by
    obtain ⟨σ, hσ⟩ := P₁.immersion (π x)
    obtain ⟨τ, hτ⟩ := P₂.immersion x
    refine ⟨_, ?_, hπ.isImmersionAt hσ hτ⟩
    filter_upwards [(hπ.continuous.tendsto x).eventually hσ.1, hτ.1] with y using Set.mem_image2_of_mem

theorem IsHolomorphic.holomorphicAt_prod (hπ : IsHolomorphic P₁ P₂ π) {f : X → ℂ} {x : X}
    (hf : P₂.HolomorphicAt f x) : hπ.prod.HolomorphicAt f x := by
  obtain ⟨σ, hσ⟩ := P₁.immersion (π x)
  obtain ⟨τ, F, hτ, hF, e⟩ := hf
  refine ⟨_, _, ⟨?_, hπ.isImmersionAt hσ hτ⟩,
    hF.comp_of_eq (analyticAt_submatrix (Fin.natAdd g₁) _) (directSum_right ..), e.mono fun y h => ?_⟩
  · filter_upwards [(hπ.continuous.tendsto x).eventually hσ.1, hτ.1] with y using Set.mem_image2_of_mem
  · simpa using h

theorem eventually_smul_mem_disc {τ B : Pt g} (hτ : τ ∈ siegel g) (hB : B.IsSymm) :
    ∀ᶠ s : ℂ in 𝓝 0, s • B ∈ disc τ := by
  obtain ⟨h1, -, h3, -, ⟨O, hO, e⟩, -⟩ := L6_holds g τ hτ
  have := (h1 τ hτ).1
  rw [h3, e] at this
  filter_upwards [((continuous_id.smul (continuous_const (y := B))).tendsto' (0 : ℂ) 0
    (zero_smul _ _)).eventually (hO.mem_nhds this.1)] with s hs
  exact e ▸ ⟨hs, hB.smul s⟩

theorem IsHolomorphic.isLine_comp (hπ : IsHolomorphic P₁ P₂ π) {φ : ℂ → X} (hφ : hπ.prod.IsLine φ) :
    P₁.IsLine (π ∘ φ) := by
  obtain ⟨hc, ρ, hρ, B, hB, h⟩ := hφ
  have h6 := L6_holds _ ρ hρ
  have h0 := h.self_of_nhds
  rw [zero_smul, ← h6.2.2.1, (h6.1 ρ hρ).2] at h0
  obtain ⟨σ, hσ, τ, hτ, rfl⟩ := h0
  refine ⟨hπ.continuous.continuousAt.comp hc, σ, mem_siegel hσ, _, hB.submatrix (Fin.castAdd g₂), ?_⟩
  filter_upwards [h, eventually_smul_mem_disc hρ hB] with s ⟨σ', hσ', τ', hτ', e⟩ hs
  have := (h6.2.1 _ hs).2.1
  rw [← e, co_directSum (mem_siegel hσ) (mem_siegel hσ') (mem_siegel hτ) (mem_siegel hτ')] at this
  change siegelChartInverse σ ((s • B).submatrix _ _) ∈ _
  rwa [← this, directSum_left, ((L6_holds _ σ (mem_siegel hσ)).1 σ' (mem_siegel hσ')).2]

theorem HolomorphicAt.analyticAt_comp {P : PeriodMap X g} {f : X → ℂ} {φ : ℂ → X} {T : ℂ → Pt g} {s : ℂ}
    (hf : P.HolomorphicAt f (φ s)) (hφ : ContinuousAt φ s) (hT : AnalyticAt ℂ T s)
    (h : ∀ᶠ s in 𝓝 s, T s ∈ P.periods (φ s)) : AnalyticAt ℂ (f ∘ φ) s := by
  obtain ⟨τ, hτ, e⟩ := exists_branch h.self_of_nhds
  obtain ⟨F, hF, hf⟩ := hf.exists_eq hτ
  refine (hF.comp_of_eq hT e.symm).congr ?_
  filter_upwards [h, hφ.eventually hf, (hφ.prodMk hT.continuousAt).eventually (e ▸ hτ.eventually_eq)]
    with t h1 h2 h3
  exact (congrArg F (h3 h1)).trans h2.symm

theorem IsLine.analyticAt_comp {P : PeriodMap X g} {f : X → ℂ} {φ : ℂ → X} (hφ : P.IsLine φ)
    (hf : P.HolomorphicAt f (φ 0)) : AnalyticAt ℂ (f ∘ φ) 0 := by
  obtain ⟨hc, ρ, hρ, B, hB, h⟩ := hφ
  exact hf.analyticAt_comp hc ((analyticAt_siegelChartInverse hρ (eventually_smul_mem_disc hρ hB).self_of_nhds).comp
    (f := fun s : ℂ => s • B) (analyticAt_id.smul analyticAt_const)) h

end PeriodMap
end MainClauses.AnabelianReciprocity.Forms.Hecke
