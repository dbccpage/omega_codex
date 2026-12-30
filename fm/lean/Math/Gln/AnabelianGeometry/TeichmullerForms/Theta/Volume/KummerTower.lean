import Gln.AnabelianGeometry.TeichmullerForms.Theta.Volume.AbelianFunctions
import Gln.AnabelianGeometry.TeichmullerForms.Theta.TheoremOfTheCube.Field

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Theta.Volume
open Module MomentField Filter Topology IntermediateField

variable {p : ℕ} [Fact p.Prime] {U : Type} [NormedAddCommGroup U] [NormedSpace ℚ_[p] U]
  [FiniteDimensional ℚ_[p] U] {F f : MomentField p U} {r r' : ℝ}

variable (p U r) in
def lattice : Set U := {a | ‖(finBasis ℚ_[p] U).equivFunL a‖ ≤ r}

theorem add_mem_lattice {a b : U} (ha : a ∈ lattice p U r) (hb : b ∈ lattice p U r) : a + b ∈ lattice p U r :=
  (congrArg norm (map_add _ a b)).trans_le ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le ha hb))

variable (F r) in
def levelField : IntermediateField Qbar (MomentField p U) := adjoin Qbar (F.cocycle '' lattice p U r)

theorem levelField_mono (h : r ≤ r') : levelField F r ≤ levelField F r' :=
  adjoin.mono _ _ _ (Set.image_mono fun _ ha => le_trans ha h)

theorem cocycle_mem_levelField {a : U} (h : a ∈ lattice p U r) : F.cocycle a ∈ levelField F r :=
  subset_adjoin _ _ ⟨a, h, rfl⟩

theorem eventually_mem_levelField (h : f ∈ F.cocycleField) : ∀ᶠ r in atTop, f ∈ levelField F r := by
  unfold cocycleField at h
  induction h using adjoin_induction with
  | mem _ h =>
    obtain ⟨a, rfl⟩ := h
    exact (eventually_ge_atTop ‖(finBasis ℚ_[p] U).equivFunL a‖).mono fun _ h => cocycle_mem_levelField h
  | algebraMap c => exact .of_forall fun _ => IntermediateField.algebraMap_mem _ c
  | add _ _ _ _ h h' => exact (h.and h').mono fun _ h => add_mem h.1 h.2
  | mul _ _ _ _ h h' => exact (h.and h').mono fun _ h => mul_mem h.1 h.2
  | inv _ _ h => exact h.mono fun _ h => inv_mem h

theorem map_levelField_le {φ : MomentField p U →ₐ[Qbar] MomentField p U}
    (h : ∀ a ∈ lattice p U r, φ (F.cocycle a) ∈ levelField F r') : (levelField F r).map φ ≤ levelField F r' :=
  map_le_iff_le_comap.2 (adjoin_le_iff.2 (Set.image_subset_iff.2 h))

theorem map_dilate_levelField_le (F0 : F ≠ 0) {α : ℚ_[p]} {hα : α ≠ 0} (h : dilate U α hα F / F ∈ levelField F r')
    (hr : r ≤ ‖α‖ * r') : (levelField F r).map (dilate U α hα) ≤ levelField F r' := map_levelField_le fun a ha => by
  obtain ⟨b, rfl⟩ : ∃ b, α • b = a := ⟨_, smul_inv_smul₀ hα a⟩
  have hb : b ∈ lattice p U r' := le_of_mul_le_mul_left
    (by rw [← norm_smul, ← map_smul]; exact le_trans ha hr) (norm_pos_iff.2 hα)
  have ht : MomentField.translate b (dilate U α hα F / F) ∈ levelField F r' :=
    map_levelField_le (φ := MomentField.translate b) (fun c hc => F.translate_cocycle b c ▸
      div_mem (cocycle_mem_levelField (add_mem_lattice hb hc)) (cocycle_mem_levelField hb)) ⟨_, h, rfl⟩
  have := div_mem (mul_mem ht (cocycle_mem_levelField hb)) h
  rwa [map_div₀, cocycle, div_mul_div_cancel₀ ((map_ne_zero _).2 F0), div_div_div_cancel_right₀ F0,
    ← AlgHom.comp_apply, translate_dilate, AlgHom.comp_apply, ← map_div₀] at this

theorem exists_finrank_le (F0 : F ≠ 0) : ∃ C : ℝ, ∀ r ≥ 1, ∃ E : IntermediateField F.cubeField (MomentField p U),
    FiniteDimensional F.cubeField E ∧ finrank F.cubeField E ≤ C * r ^ finrank ℚ_[p] U ∧
      levelField F r ≤ E.restrictScalars Qbar := by
  classical
  let e := (finBasis ℚ_[p] U).equivFunL
  obtain ⟨ε, hε, per⟩ := Metric.eventually_nhds_iff.1
    ((e.symm.continuous.tendsto' 0 0 (map_zero _)).eventually F.isFraction.periodic)
  refine (exists_cover_ball p (finrank ℚ_[p] U) hε).imp fun C hC r hr => ?_
  obtain ⟨S, card, hS⟩ := hC r hr
  obtain ⟨fin, le⟩ := finrank_adjoin_radicals_le (K := F.cubeField) (B := F.cocycle '' lattice p U r)
    (S := S.image fun s => F.cocycle (e.symm s))
    ⟨0, show ‖e 0‖ ≤ r by simpa using zero_le_one.trans hr, by simp [cocycle, F0]⟩
    (by
      rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
      have : F.cocycle a * F.cocycle b = ((F.cocycle a).cocycle b)⁻¹ * F.cocycle (a + b) := by
        rw [cocycle_cocycle, inv_div, div_mul_cancel₀ _ (cocycle_ne_zero F0 _)]
      rw [this]
      exact Submodule.smul_mem _ (⟨_, inv_mem (F.cocycle_cocycle_mem a b)⟩ : F.cubeField)
        (Submodule.subset_span (Set.mem_image_of_mem F.cocycle (add_mem_lattice ha hb))))
    (by
      rintro _ ⟨a, ha, rfl⟩
      obtain ⟨s, hs, h⟩ := hS (e a) ha
      refine Finset.mem_image.2 ⟨s, hs, congrArg (· / F) (MomentField.ext ?_)⟩
      filter_upwards [F.coe_translate a, F.coe_translate (e.symm s)] with y h₁ h₂
      rw [h₁, h₂, ← per ((dist_zero_right _).trans_lt h)]
      simp)
  exact ⟨_, fin, (Nat.cast_le.2 (le.trans Finset.card_image_le)).trans card,
    adjoin_le_iff.2 (subset_adjoin F.cubeField _)⟩

theorem trdeg_cubeField_le (F0 : F ≠ 0) (hK : IsAbelianField F.cubeField) {δ : ℚ_[p]} {s : ℚ} (hs : |s| < 2)
    (hδ : δ ^ 2 - s * δ + 1 = 0) (δ1 : ‖δ‖ < 1) {δ0 : δ ≠ 0} (even : dilate U (-1) (by simp) F = F)
    (h : dilate U δ δ0 F / F ∈ F.cocycleField) : Algebra.trdeg Qbar F.cubeField ≤ finrank ℚ_[p] U := by
  have hq := one_le_norm_mul_den δ1 hδ
  have q1 : (1 : ℝ) < s.den := hq.trans_lt (mul_lt_of_lt_one_left (by positivity) δ1)
  obtain ⟨u, hu⟩ := hK.fg
  obtain ⟨r₀, r1, h, gen⟩ := ((eventually_ge_atTop 1).and ((eventually_mem_levelField h).and (u.eventually_all.2
    fun f hf => eventually_mem_levelField (F.cubeField_le (hu.le (subset_adjoin _ _ hf)))))).exists
  have mul {α β : ℚ_[p]} {hβ : β ≠ 0} {r r'} (h : ∀ h, F.cubeField.map (dilate U α h) ≤ levelField F r)
      (h' : (levelField F r).map (dilate U β hβ) ≤ levelField F r') (h0 : α * β ≠ 0) :
      F.cubeField.map (dilate U (α * β) h0) ≤ levelField F r' := by
    rw [← show (dilate U β hβ).comp (dilate U α (left_ne_zero_of_mul h0)) = dilate U _ h0 from
      comp_eq (by simp [smul_smul, mul_comm]), ← IntermediateField.map_map]
    exact (IntermediateField.map_mono _ (h _)).trans h'
  let Λ (n : ℕ) : AddSubgroup ℚ_[p] :=
    { carrier := {α | ∀ h, F.cubeField.map (dilate U α h) ≤ levelField F (r₀ * s.den ^ n)}
      zero_mem' := fun h => (h rfl).elim
      add_mem' := fun {α β} h₁ h₂ => by
        by_cases hα : α = 0
        · rwa [hα, zero_add]
        by_cases hβ : β = 0
        · rwa [hβ, add_zero]
        exact fun h => map_dilate_add_le α β hα hK.comul_le hβ h (h₁ _) (h₂ _)
      neg_mem' := fun {α} h => by
        rw [← mul_neg_one]
        exact mul h (map_dilate_levelField_le F0 (by rw [even, div_self F0]; exact one_mem _) (by simp)) }
  have base n : r₀ ≤ r₀ * s.den ^ n := le_mul_of_one_le_right (by positivity) (one_le_pow₀ q1.le)
  have one : 1 ∈ Λ 0 := fun _ => by
    rw [dilate_one, IntermediateField.map_le_iff_le_comap, ← hu, adjoin_le_iff]
    exact fun f hf => levelField_mono (base 0) (gen f hf)
  have mono {n α} (hα : α ∈ Λ n) : α ∈ Λ (n + 1) := fun h => (hα h).trans
    (levelField_mono (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ q1.le n.le_succ) (by positivity)))
  have step {n α} (hα : α ∈ Λ n) : α * δ ∈ Λ (n + 1) := mul hα (map_dilate_levelField_le F0
    (levelField_mono (base _) h) ((le_mul_of_one_le_right (by positivity) hq).trans_eq (by ring)))
  have key (j : ℕ) : (δ / s.den) ^ j ∈ Λ (2 * j) := by
    induction j with
    | zero => simpa using one
    | succ j ih =>
      obtain ⟨a, b, e⟩ := s.isCoprime_num_den
      have e : (a * s.num + b * s.den : ℚ_[p]) = 1 := mod_cast e
      have e' : (s * s.den : ℚ_[p]) = s.num := mod_cast s.mul_den_eq_num
      have : δ / s.den = a * (1 + δ * δ) + b * δ := by
        rw [div_eq_iff (by simp)]
        linear_combination -δ * e - a * δ * e' - a * s.den * hδ
      have mem := add_mem (zsmul_mem (add_mem (mono (mono ih)) (step (step ih))) a) (zsmul_mem (mono (step ih)) b)
      refine Set.mem_of_eq_of_mem (s := (Λ (2 * j + 1 + 1) : Set ℚ_[p])) ?_ mem
      rw [pow_succ, zsmul_eq_mul, zsmul_eq_mul]
      linear_combination (δ / s.den) ^ j * this
  obtain ⟨C, hC⟩ := exists_finrank_le F0
  refine hK.trdeg_le hs hδ δ0 (fun f hf => isAlgebraic_of_mem_cocycleField F0 ?_) (q := s.den) (mod_cast q1)
    (C := C * r₀ ^ finrank ℚ_[p] U) fun j => ?_
  · have : δ ∈ Λ 1 := one_mul δ ▸ step one
    exact adjoin.mono _ _ _ (Set.image_subset_range _ _) (this δ0 ⟨f, hf, rfl⟩)
  · obtain ⟨E, fin, le, mem⟩ := hC _ (r1.trans (base (2 * j)))
    exact ⟨E, fin, le.trans_eq (by ring), fun h f hf => mem (key j h ⟨f, hf, rfl⟩)⟩

end MainClauses.AnabelianReciprocity.Forms.Theta.Volume
