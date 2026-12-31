import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.NormalizedTraces.Decomposition

namespace AbsoluteGrothendieck.SenDataFromTilt.TateSenCyclotomicTower

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenDataFromTilt.Arch AbsoluteGrothendieck.PadicGaloisTowers.CyclotomicTower₂ Filter Topology

noncomputable section

variable {p : ℕ} [hp : Fact p.Prime]

def cyclotomicTowerUnion {ζ : ℕ → ℂ_[p]} (hc : ∀ j, ζ (j + 1) ^ p = ζ j) (l : ℕ) : AddSubgroup ℂ_[p] where
  carrier := {y | ∃ n, l ≤ n ∧ y ∈ cyclotomicLayer p (ζ n)}
  zero_mem' := ⟨l, le_rfl, zero_mem _⟩
  add_mem' := by
    rintro x y ⟨n, hn, hx⟩ ⟨m, hm, hy⟩
    exact ⟨max n m, le_trans hn (le_max_left _ _),
      add_mem (cyclotomicLevel_mono hc (le_max_left n m) hx) (cyclotomicLevel_mono hc (le_max_right n m) hy)⟩
  neg_mem' := by
    rintro x ⟨n, hn, hx⟩
    exact ⟨n, hn, neg_mem hx⟩

def cyclotomicClosureAddSubgroup : AddSubgroup ℂ_[p] := (cyclotomicClosureSubfield (p := p)).toAddSubgroup

def IsLevelComponent (ζ : ℕ → ℂ_[p]) (l : ℕ) (y z : ℂ_[p]) : Prop :=
  z ∈ cyclotomicLayer p (ζ l) ∧ ∃ n, l ≤ n ∧ ∃ M, IsBoundedComponentSum ζ l n M (y - z)

section Zeta

variable {ζ : ℕ → ℂ_[p]}

theorem isLevelComponent_uniq (hζ : ∀ j, IsPrimitiveRoot (ζ j) (p ^ j)) (hc : ∀ j, ζ (j + 1) ^ p = ζ j)
    {l : ℕ} (hl : 1 ≤ l) {y z z' : ℂ_[p]} (h : IsLevelComponent ζ l y z) (h' : IsLevelComponent ζ l y z') :
    z = z' := by
  obtain ⟨hz, n, hn, M, hX⟩ := h
  obtain ⟨hz', n', hn', M', hX'⟩ := h'
  have h1 := isBoundedComponentSum_mono hζ hc hl hn (le_max_left n n') hX
  have h2 := isBoundedComponentSum_neg (isBoundedComponentSum_mono hζ hc hl hn' (le_max_right n n') hX')
  have h3 := isBoundedComponentSum_add h1 h2
  have e : y - z + -(y - z') = z' - z := by ring
  rw [e] at h3
  have := isBoundedComponentSum_Kl hζ hc hl (le_trans hn (le_max_left _ _)) (sub_mem hz' hz) h3
  exact (sub_eq_zero.1 this).symm

theorem isLevelComponent_add (hζ : ∀ j, IsPrimitiveRoot (ζ j) (p ^ j)) (hc : ∀ j, ζ (j + 1) ^ p = ζ j)
    {l : ℕ} (hl : 1 ≤ l) {y y' z z' : ℂ_[p]} (h : IsLevelComponent ζ l y z) (h' : IsLevelComponent ζ l y' z') :
    IsLevelComponent ζ l (y + y') (z + z') := by
  obtain ⟨hz, n, hn, M, hX⟩ := h
  obtain ⟨hz', n', hn', M', hX'⟩ := h'
  refine ⟨add_mem hz hz', max n n', le_trans hn (le_max_left _ _), max M M', ?_⟩
  have h3 := isBoundedComponentSum_add (isBoundedComponentSum_mono hζ hc hl hn (le_max_left n n') hX)
    (isBoundedComponentSum_mono hζ hc hl hn' (le_max_right n n') hX')
  have e : y + y' - (z + z') = (y - z) + (y' - z') := by ring
  rw [e]; exact h3

theorem isLevelComponent_self {l : ℕ} {z : ℂ_[p]} (hz : z ∈ cyclotomicLayer p (ζ l)) : IsLevelComponent ζ l z z :=
  ⟨hz, l, le_rfl, 0, by rw [sub_self]; exact isBoundedComponentSum_zero le_rfl⟩

theorem isLevelComponent_smul (hζ : ∀ j, IsPrimitiveRoot (ζ j) (p ^ j)) (hc : ∀ j, ζ (j + 1) ^ p = ζ j)
    {l : ℕ} (hl : 1 ≤ l) (σ : baseGaloisGroup p) (hσ : ‖cyclotomicCharValue p σ - 1‖ ≤ (p : ℝ) ^ (-(l : ℤ)))
    {y z : ℂ_[p]} (h : IsLevelComponent ζ l y z) : IsLevelComponent ζ l (σ • y) z := by
  obtain ⟨hz, n, hn, M, hX⟩ := h
  refine ⟨hz, n, hn, M, ?_⟩
  have e : σ • y - z = σ • (y - z) := by
    rw [AbsoluteGrothendieck.PadicGaloisTowers.TateBoundCyclotomicTower.inertia_smul_sub, smul_eq_of_mem_cyclotomicLayer_of_level hζ σ hσ hz]
  rw [e]; exact isBoundedComponentSum_smul hζ hc hl hn σ hσ hX

theorem levelComponentHom_ex (hζ : ∀ j, IsPrimitiveRoot (ζ j) (p ^ j)) (hc : ∀ j, ζ (j + 1) ^ p = ζ j)
    {l : ℕ} (hl : 1 ≤ l) (y : cyclotomicTowerUnion hc l) :
    ∃ z, IsLevelComponent ζ l y z ∧ ‖z‖ ≤ tateSenTraceConstant p l * ‖(y : ℂ_[p])‖ := by
  obtain ⟨n, hn, hy⟩ := y.2
  obtain ⟨z, hz, hb, hX⟩ := exists_isBoundedComponentSum_sub hζ hc hl hn hy
  exact ⟨z, ⟨hz, n, hn, _, hX⟩, hb⟩

def levelComponentHom (hζ : ∀ j, IsPrimitiveRoot (ζ j) (p ^ j)) (hc : ∀ j, ζ (j + 1) ^ p = ζ j)
    {l : ℕ} (hl : 1 ≤ l) : cyclotomicTowerUnion hc l →+ ℂ_[p] where
  toFun y := Classical.choose (levelComponentHom_ex hζ hc hl y)
  map_zero' := isLevelComponent_uniq hζ hc hl (Classical.choose_spec (levelComponentHom_ex hζ hc hl 0)).1
    (isLevelComponent_self (zero_mem _))
  map_add' y y' := isLevelComponent_uniq hζ hc hl (Classical.choose_spec (levelComponentHom_ex hζ hc hl (y + y'))).1
    (isLevelComponent_add hζ hc hl (Classical.choose_spec (levelComponentHom_ex hζ hc hl y)).1
      (Classical.choose_spec (levelComponentHom_ex hζ hc hl y')).1)

theorem isLevelComponent_levelComponentHom (hζ : ∀ j, IsPrimitiveRoot (ζ j) (p ^ j)) (hc : ∀ j, ζ (j + 1) ^ p = ζ j)
    {l : ℕ} (hl : 1 ≤ l) (y : cyclotomicTowerUnion hc l) : IsLevelComponent ζ l y (levelComponentHom hζ hc hl y) :=
  (Classical.choose_spec (levelComponentHom_ex hζ hc hl y)).1

theorem levelComponentHom_bd (hζ : ∀ j, IsPrimitiveRoot (ζ j) (p ^ j)) (hc : ∀ j, ζ (j + 1) ^ p = ζ j)
    {l : ℕ} (hl : 1 ≤ l) (y : cyclotomicTowerUnion hc l) :
    ‖levelComponentHom hζ hc hl y‖ ≤ tateSenTraceConstant p l * ‖(y : ℂ_[p])‖ :=
  (Classical.choose_spec (levelComponentHom_ex hζ hc hl y)).2

theorem cyclotomicTowerUnion_le_closure (hζ : ∀ j, IsPrimitiveRoot (ζ j) (p ^ j)) (hc : ∀ j, ζ (j + 1) ^ p = ζ j)
    (l : ℕ) : cyclotomicTowerUnion hc l ≤ cyclotomicClosureAddSubgroup (p := p) := by
  rintro y ⟨n, -, hy⟩
  exact cyclotomicLayer_zeta_mem_cyclotomicTowerClosure hζ hy

def towerUnionInclusion (hζ : ∀ j, IsPrimitiveRoot (ζ j) (p ^ j)) (hc : ∀ j, ζ (j + 1) ^ p = ζ j)
    (l : ℕ) : cyclotomicTowerUnion hc l →L[ℤ] cyclotomicClosureAddSubgroup (p := p) :=
  ⟨(AddSubgroup.inclusion (cyclotomicTowerUnion_le_closure hζ hc l)).toIntLinearMap,
    Continuous.subtype_mk continuous_subtype_val _⟩

theorem towerUnionInclusion_val (hζ : ∀ j, IsPrimitiveRoot (ζ j) (p ^ j)) (hc : ∀ j, ζ (j + 1) ^ p = ζ j)
    (l : ℕ) (y : cyclotomicTowerUnion hc l) : ((towerUnionInclusion hζ hc l y : cyclotomicClosureAddSubgroup (p := p)) : ℂ_[p]) = y := rfl

def levelComponentCLM (hζ : ∀ j, IsPrimitiveRoot (ζ j) (p ^ j)) (hc : ∀ j, ζ (j + 1) ^ p = ζ j)
    {l : ℕ} (hl : 1 ≤ l) : cyclotomicTowerUnion hc l →L[ℤ] ℂ_[p] :=
  ⟨(levelComponentHom hζ hc hl).toIntLinearMap,
    AddMonoidHomClass.continuous_of_bound (levelComponentHom hζ hc hl) (tateSenTraceConstant p l)
      (fun y => levelComponentHom_bd hζ hc hl y)⟩

theorem denseRange_towerUnionInclusion (hζ : ∀ j, IsPrimitiveRoot (ζ j) (p ^ j)) (hc : ∀ j, ζ (j + 1) ^ p = ζ j)
    (l : ℕ) : DenseRange (towerUnionInclusion hζ hc l) := by
  rw [Metric.denseRange_iff]
  intro x r hr
  obtain ⟨m, -, z, hz, hxz⟩ :=
    AbsoluteGrothendieck.SenDataFromTilt.CyclotomicKernelFixedField₂.ax_exists_cyclotomic_approx_of_fixed ζ (fun m _ => hζ m) (x : ℂ_[p]) x.2 (r / 2) (by positivity)
  refine ⟨⟨z, max m l, le_max_right _ _, cyclotomicLevel_mono hc (le_max_left m l) hz⟩, ?_⟩
  rw [Subtype.dist_eq, towerUnionInclusion_val, dist_eq_norm]
  exact lt_of_le_of_lt hxz (by linarith)

theorem isUniformInducing_towerUnionInclusion (hζ : ∀ j, IsPrimitiveRoot (ζ j) (p ^ j)) (hc : ∀ j, ζ (j + 1) ^ p = ζ j)
    (l : ℕ) : IsUniformInducing (towerUnionInclusion hζ hc l) := by
  have h := (isUniformEmbedding_subtype_val (p := fun x : ℂ_[p] => x ∈ cyclotomicClosureAddSubgroup (p := p))).isUniformInducing
  rw [← h.of_comp_iff]
  exact (isUniformEmbedding_subtype_val (p := fun x : ℂ_[p] => x ∈ cyclotomicTowerUnion hc l)).isUniformInducing

def levelComponentExtension (hζ : ∀ j, IsPrimitiveRoot (ζ j) (p ^ j)) (hc : ∀ j, ζ (j + 1) ^ p = ζ j)
    {l : ℕ} (hl : 1 ≤ l) : cyclotomicClosureAddSubgroup (p := p) →L[ℤ] ℂ_[p] :=
  (levelComponentCLM hζ hc hl).extend (towerUnionInclusion hζ hc l)

theorem levelComponentExtension_e (hζ : ∀ j, IsPrimitiveRoot (ζ j) (p ^ j)) (hc : ∀ j, ζ (j + 1) ^ p = ζ j)
    {l : ℕ} (hl : 1 ≤ l) (y : cyclotomicTowerUnion hc l) :
    levelComponentExtension hζ hc hl (towerUnionInclusion hζ hc l y) = levelComponentHom hζ hc hl y :=
  ContinuousLinearMap.extend_eq _ (denseRange_towerUnionInclusion hζ hc l) (isUniformInducing_towerUnionInclusion hζ hc l) y

theorem levelComponentExtension_Kl (hζ : ∀ j, IsPrimitiveRoot (ζ j) (p ^ j)) (hc : ∀ j, ζ (j + 1) ^ p = ζ j)
    {l : ℕ} (hl : 1 ≤ l) (u : cyclotomicClosureAddSubgroup (p := p)) : levelComponentExtension hζ hc hl u ∈ cyclotomicLevelClosure p l := by
  refine (denseRange_towerUnionInclusion hζ hc l).induction_on (p := fun u => levelComponentExtension hζ hc hl u ∈ cyclotomicLevelClosure p l) u
    ((isClosed_cyclotomicLevelClosure l).preimage (levelComponentExtension hζ hc hl).continuous) ?_
  intro y
  show levelComponentExtension hζ hc hl (towerUnionInclusion hζ hc l y) ∈ cyclotomicLevelClosure p l
  rw [levelComponentExtension_e]
  exact Kl_Kl hζ (isLevelComponent_levelComponentHom hζ hc hl y).1

theorem levelComponentExtension_bd (hζ : ∀ j, IsPrimitiveRoot (ζ j) (p ^ j)) (hc : ∀ j, ζ (j + 1) ^ p = ζ j)
    {l : ℕ} (hl : 1 ≤ l) (u : cyclotomicClosureAddSubgroup (p := p)) :
    ‖levelComponentExtension hζ hc hl u‖ ≤ tateSenTraceConstant p l * ‖(u : ℂ_[p])‖ := by
  refine (denseRange_towerUnionInclusion hζ hc l).induction_on
    (p := fun u : cyclotomicClosureAddSubgroup (p := p) => ‖levelComponentExtension hζ hc hl u‖ ≤ tateSenTraceConstant p l * ‖(u : ℂ_[p])‖) u
    (isClosed_le (continuous_norm.comp (levelComponentExtension hζ hc hl).continuous)
      (continuous_const.mul (continuous_norm.comp continuous_subtype_val))) ?_
  intro y
  show ‖levelComponentExtension hζ hc hl (towerUnionInclusion hζ hc l y)‖ ≤
    tateSenTraceConstant p l * ‖((towerUnionInclusion hζ hc l y : cyclotomicClosureAddSubgroup (p := p)) : ℂ_[p])‖
  rw [levelComponentExtension_e, towerUnionInclusion_val]
  exact levelComponentHom_bd hζ hc hl y

theorem levelComponentExtension_smul (hζ : ∀ j, IsPrimitiveRoot (ζ j) (p ^ j)) (hc : ∀ j, ζ (j + 1) ^ p = ζ j)
    {l : ℕ} (hl : 1 ≤ l) (γ : baseGaloisGroup p) (hγ : ‖cyclotomicCharValue p γ - 1‖ ≤ (p : ℝ) ^ (-(l : ℤ)))
    (u : cyclotomicClosureAddSubgroup (p := p)) :
    levelComponentExtension hζ hc hl ⟨γ • (u : ℂ_[p]), cyclotomicTowerClosure_smul_mem γ u.2⟩ = γ • levelComponentExtension hζ hc hl u := by
  have hcont : Continuous fun u : cyclotomicClosureAddSubgroup (p := p) =>
      (⟨γ • (u : ℂ_[p]), cyclotomicTowerClosure_smul_mem γ u.2⟩ : cyclotomicClosureAddSubgroup (p := p)) :=
    Continuous.subtype_mk ((continuous_baseGaloisGroup_smul_padicComplex γ).comp continuous_subtype_val) _
  refine (denseRange_towerUnionInclusion hζ hc l).induction_on
    (p := fun u : cyclotomicClosureAddSubgroup (p := p) =>
      levelComponentExtension hζ hc hl ⟨γ • (u : ℂ_[p]), cyclotomicTowerClosure_smul_mem γ u.2⟩ = γ • levelComponentExtension hζ hc hl u) u
    (isClosed_eq ((levelComponentExtension hζ hc hl).continuous.comp hcont)
      ((continuous_baseGaloisGroup_smul_padicComplex γ).comp (levelComponentExtension hζ hc hl).continuous)) ?_
  intro y
  obtain ⟨n, hn, hy⟩ := y.2
  set yγ : cyclotomicTowerUnion hc l := ⟨γ • (y : ℂ_[p]), n, hn, smul_mem_cyclotomicLayer hζ hc hl hn γ hγ hy⟩
  have e1 : (⟨γ • ((towerUnionInclusion hζ hc l y : cyclotomicClosureAddSubgroup (p := p)) : ℂ_[p]),
      cyclotomicTowerClosure_smul_mem γ (towerUnionInclusion hζ hc l y).2⟩ : cyclotomicClosureAddSubgroup (p := p)) = towerUnionInclusion hζ hc l yγ :=
    Subtype.ext rfl
  show levelComponentExtension hζ hc hl ⟨γ • ((towerUnionInclusion hζ hc l y : cyclotomicClosureAddSubgroup (p := p)) : ℂ_[p]),
      cyclotomicTowerClosure_smul_mem γ (towerUnionInclusion hζ hc l y).2⟩ = γ • levelComponentExtension hζ hc hl (towerUnionInclusion hζ hc l y)
  rw [e1, levelComponentExtension_e, levelComponentExtension_e]
  have hR := isLevelComponent_levelComponentHom hζ hc hl y
  have h2 : IsLevelComponent ζ l (yγ : ℂ_[p]) (levelComponentHom hζ hc hl y) := isLevelComponent_smul hζ hc hl γ hγ hR
  rw [isLevelComponent_uniq hζ hc hl (isLevelComponent_levelComponentHom hζ hc hl yγ) h2, smul_eq_of_mem_cyclotomicLayer_of_level hζ γ hγ hR.1]

theorem levelComponentExtension_id (hζ : ∀ j, IsPrimitiveRoot (ζ j) (p ^ j)) (hc : ∀ j, ζ (j + 1) ^ p = ζ j)
    {l : ℕ} (hl : 1 ≤ l) {x : ℂ_[p]} (hx : x ∈ cyclotomicLevelClosure p l) (hxI : x ∈ cyclotomicClosureAddSubgroup (p := p)) :
    levelComponentExtension hζ hc hl ⟨x, hxI⟩ = x := by
  apply eq_of_forall_dist_le
  intro ε hε
  have hC := tateSenTraceConstant_ge1 (p := p) l
  have hp2 : (0 : ℝ) < (p : ℝ) ^ 2 := by have := one_lt_cast_prime_real (p := p); positivity
  set ε' := ε / (tateSenTraceConstant p l * (p : ℝ) ^ 2) with hε'd
  have hε' : 0 < ε' := div_pos hε (mul_pos (by linarith) hp2)
  obtain ⟨hfd, -⟩ := (AbsoluteGrothendieck.PadicGaloisTowers.CyclotomicTower₂.cyclotomicTowerProperties_holds p).2.1 l hl (ζ l) (hζ l)
  obtain ⟨z, hz, hxz⟩ := AbsoluteGrothendieck.PadicGaloisTowers.TateBoundApproximation.axApproximationFiniteExtension_holds p (AbsoluteGrothendieck.PadicGaloisTowers.Gal.conjugateInducedByInertia_holds p)
    (AbsoluteGrothendieck.PadicGaloisTowers.SpectralNorms.axLemmaMinpolyRoots_holds p) _ hfd x ε' hε' (by
      intro σ hσ
      have hfz : σ • ζ l = ζ l := hσ _ (IntermediateField.mem_adjoin_simple_self _ _)
      have hb := (AbsoluteGrothendieck.PadicGaloisTowers.TateBoundOpenSubgroup.fixesRootOfUnityIff_holds (p := p) l (ζ l) (hζ l) σ).1 hfz
      rw [show σ • x = x from hx σ hb, sub_self, norm_zero]
      exact hε'.le)
  set zD : cyclotomicTowerUnion hc l := ⟨z, l, le_rfl, hz⟩
  have hfz : levelComponentExtension hζ hc hl (towerUnionInclusion hζ hc l zD) = z := by
    rw [levelComponentExtension_e]
    exact isLevelComponent_uniq hζ hc hl (isLevelComponent_levelComponentHom hζ hc hl zD) (isLevelComponent_self hz)
  have hd : (⟨x, hxI⟩ : cyclotomicClosureAddSubgroup (p := p)) - towerUnionInclusion hζ hc l zD = ⟨x - z, sub_mem hxI
      (cyclotomicTowerUnion_le_closure hζ hc l zD.2)⟩ := Subtype.ext rfl
  have h1 : ‖levelComponentExtension hζ hc hl ⟨x, hxI⟩ - levelComponentExtension hζ hc hl (towerUnionInclusion hζ hc l zD)‖ ≤
      tateSenTraceConstant p l * ‖x - z‖ := by
    rw [← map_sub, hd]
    exact levelComponentExtension_bd hζ hc hl _
  rw [hfz] at h1
  rw [dist_eq_norm]
  have e : levelComponentExtension hζ hc hl ⟨x, hxI⟩ - x = (levelComponentExtension hζ hc hl ⟨x, hxI⟩ - z) + (z - x) := by ring
  rw [e]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
  · refine h1.trans ?_
    calc tateSenTraceConstant p l * ‖x - z‖ ≤ tateSenTraceConstant p l * ((p : ℝ) ^ 2 * ε') :=
          mul_le_mul_of_nonneg_left hxz (by linarith)
      _ = ε := by
        have hp0 : (p : ℝ) ≠ 0 := by have := one_lt_cast_prime_real (p := p); positivity
        rw [hε'd]; field_simp
  · rw [norm_sub_rev]
    calc ‖x - z‖ ≤ (p : ℝ) ^ 2 * ε' := hxz
      _ ≤ tateSenTraceConstant p l * ((p : ℝ) ^ 2 * ε') := le_mul_of_one_le_left (by positivity) hC
      _ = ε := by
        have hp0 : (p : ℝ) ≠ 0 := by have := one_lt_cast_prime_real (p := p); positivity
        rw [hε'd]; field_simp

theorem exists_additive_projection_cyclotomicLayer (hζ : ∀ j, IsPrimitiveRoot (ζ j) (p ^ j)) (hc : ∀ j, ζ (j + 1) ^ p = ζ j)
    {l : ℕ} (hl : 1 ≤ l) (γ : baseGaloisGroup p) (hγ : ‖cyclotomicCharValue p γ - 1‖ ≤ (p : ℝ) ^ (-(l : ℤ))) :
    ∃ F : ℂ_[p] →+ ℂ_[p],
      (∀ x ∈ cyclotomicTowerClosure p, F x ∈ cyclotomicLevelClosure p l) ∧ (∀ x ∈ cyclotomicLevelClosure p l, F x = x) ∧
      (∀ x ∈ cyclotomicTowerClosure p, F (γ • x) = γ • F x) ∧
      (∀ x ∈ cyclotomicTowerClosure p, ‖F x‖ ≤ tateSenTraceConstant p l * ‖x‖) ∧
      ∀ n, l ≤ n → ∀ y ∈ cyclotomicLayer p (ζ n), IsBoundedComponentSum ζ l n (tateSenTraceConstant p l * ‖y‖) (y - F y) := by
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective
    (Algebra.linearMap (cyclotomicClosureSubfield (p := p)) ℂ_[p])
    (LinearMap.ker_eq_bot.mpr (fun a b h => Subtype.ext h))
  have hgx : ∀ x (hx : x ∈ cyclotomicTowerClosure p), g x = ⟨x, hx⟩ := by
    intro x hx
    have h := LinearMap.congr_fun hg ⟨x, hx⟩
    simp only [LinearMap.comp_apply, LinearMap.id_apply] at h
    exact h
  let gA : ℂ_[p] →+ cyclotomicClosureAddSubgroup (p := p) :=
    { toFun := fun x => ⟨((g x : cyclotomicClosureSubfield (p := p)) : ℂ_[p]), (g x).2⟩
      map_zero' := Subtype.ext (by simp only [map_zero]; rfl)
      map_add' := fun x y => Subtype.ext (by simp only [map_add]; rfl) }
  let F : ℂ_[p] →+ ℂ_[p] := (levelComponentExtension hζ hc hl).toLinearMap.toAddMonoidHom.comp gA
  have hF : ∀ x (hx : x ∈ cyclotomicTowerClosure p), F x = levelComponentExtension hζ hc hl ⟨x, hx⟩ := by
    intro x hx
    show levelComponentExtension hζ hc hl (gA x) = _
    congr 1
    exact Subtype.ext (congrArg Subtype.val (hgx x hx))
  have hKlI : ∀ x ∈ cyclotomicLevelClosure p l, x ∈ cyclotomicTowerClosure p :=
    fun x hx σ hσ => hx σ (HH0_chi hσ l)
  refine ⟨F, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_, ?_⟩
  · rw [hF x hx]; exact levelComponentExtension_Kl hζ hc hl _
  · rw [hF x (hKlI x hx)]; exact levelComponentExtension_id hζ hc hl hx _
  · rw [hF x hx, hF _ (cyclotomicTowerClosure_smul_mem γ hx)]
    exact levelComponentExtension_smul hζ hc hl γ hγ ⟨x, hx⟩
  · rw [hF x hx]; exact levelComponentExtension_bd hζ hc hl _
  · intro n hn y hy
    obtain ⟨z, hz, -, hX⟩ := exists_isBoundedComponentSum_sub hζ hc hl hn hy
    set yD : cyclotomicTowerUnion hc l := ⟨y, n, hn, hy⟩
    have e1 : F y = levelComponentExtension hζ hc hl (towerUnionInclusion hζ hc l yD) := hF y (cyclotomicLayer_zeta_mem_cyclotomicTowerClosure hζ hy)
    rw [e1, levelComponentExtension_e, isLevelComponent_uniq hζ hc hl (isLevelComponent_levelComponentHom hζ hc hl yD) ⟨hz, n, hn, _, hX⟩]
    exact hX

end Zeta

end

end AbsoluteGrothendieck.SenDataFromTilt.TateSenCyclotomicTower
