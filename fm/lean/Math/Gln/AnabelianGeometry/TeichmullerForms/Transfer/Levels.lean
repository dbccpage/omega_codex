import Gln.AnabelianGeometry.TeichmullerForms.Transfer.DivisionStatement
import Gln.AnabelianGeometry.TeichmullerForms.Transfer.Inertia
import Gln.AnabelianGeometry.TeichmullerForms.Transfer.MinkowskiSerre

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Transfer
open Inertia

variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra Qbar F] {W : IntermediateField Qbar F}
  {s f : F} {z z' : Point F} {d n : ℕ}

namespace PeriodMap
variable (A : PeriodMap p F)

instance instIsGaloisSubtypeMemIntermediateFieldQbarX : IsGalois A.X F := A.isGalois

theorem isSmoothLevel : IsSmoothLevel A.X A.t := by
  refine ⟨A.fg, A.isLinearSystem, fun s hs => ?_, A.smooth⟩
  have le : IntermediateField.adjoin Qbar A.t ≤ .adjoin Qbar ((· / s) '' A.t) :=
    IntermediateField.adjoin_le_iff.2 fun s' hs' => by
      simpa [A.isLinearSystem.ne_zero hs] using
        div_mem (IntermediateField.subset_adjoin Qbar ((· / s) '' A.t) ⟨s', hs', rfl⟩)
          (IntermediateField.subset_adjoin Qbar _ ⟨1, A.one_mem, rfl⟩)
  exact ⟨fun f => (A.isAlgebraic.isAlgebraic f).ringHom_of_comp_eq (IntermediateField.inclusion le).toRingHom
    (RingHom.id F) (RingHom.injective _) rfl⟩

include A in
theorem countable : Countable F := by
  obtain ⟨d, C, -⟩ := A.isSmoothLevel.exists_coordinates
  exact C.countable

theorem exists_isEtaleAt (C : Coordinates F d) (hs : z.InChart A.t s) :
    ∃ C' : Coordinates F d, C'.IsEtaleAt A.X A.t z ∧ ∀ i, C'.x i * s ∈ A.t := by
  obtain ⟨C', h, hx⟩ := A.isSmoothLevel.exists_isEtaleAt_of_span C hs (A.unramified s hs.1)
  exact ⟨C', h, fun i => (hx i).elim fun _ e => e.2 ▸ e.1⟩

theorem mem_level : f ∈ A.level n ↔ ∀ σ, (∀ i j, (p : ℤ_[p]) ^ n ∣ (A.ρ σ - 1) i j) → σ f = f :=
  ⟨fun h σ hσ => (IntermediateField.adjoin_le_iff.2 fun _ hf => hf σ hσ : A.level n ≤ fixedBy σ) h,
    fun h => IntermediateField.subset_adjoin _ _ h⟩

def congruence (n : ℕ) : Subgroup (F ≃ₐ[A.X] F) := ((Minkowski.reduce _ p n).toMonoidHom.comp A.ρ).ker

theorem mem_congruence {σ : F ≃ₐ[A.X] F} :
    σ ∈ A.congruence n ↔ ∀ i j, (p : ℤ_[p]) ^ n ∣ (A.ρ σ - 1) i j := Minkowski.reduce_eq_one_iff

theorem isOpen_congruence (n : ℕ) : IsOpen (A.congruence n : Set (F ≃ₐ[A.X] F)) := by
  change IsOpen {σ | σ ∈ A.congruence n}
  simp only [mem_congruence, ← Ideal.mem_span_singleton, ← PadicInt.norm_le_pow_iff_mem_span_pow,
    PadicInt.norm_le_pow_iff_norm_lt_pow_add_one, Set.ofPred_forall]
  exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
    isOpen_lt ((A.continuous.sub continuous_const).matrix_elem i j).norm continuous_const

theorem fixingSubgroup_congruence (n : ℕ) :
    (IntermediateField.fixedField (A.congruence n)).fixingSubgroup = A.congruence n :=
  InfiniteGalois.fixingSubgroup_fixedField ⟨_, Subgroup.isClosed_of_isOpen _ (A.isOpen_congruence n)⟩

theorem level_eq_fixedField (n : ℕ) :
    A.level n = (IntermediateField.fixedField (A.congruence n)).restrictScalars Qbar := by
  ext f
  simp only [mem_level, IntermediateField.mem_restrictScalars, IntermediateField.mem_fixedField_iff,
    mem_congruence]

theorem level_mono : Monotone A.level := fun _ _ h _ hf =>
  A.mem_level.2 fun σ hσ => A.mem_level.1 hf σ fun i j => (pow_dvd_pow _ h).trans (hσ i j)

theorem le_level (n : ℕ) : A.X ≤ A.level n := fun f hf => A.mem_level.2 fun σ _ => σ.commutes ⟨f, hf⟩

theorem level_eq_of_le (hn : n ≤ 2) : A.level n = A.X :=
  (A.le_level n).antisymm' fun _ hf =>
    mem_of_forall_apply_eq fun σ => A.mem_level.1 (A.level_mono hn hf) σ (A.congruent σ)

theorem level_le_tower (n : ℕ) : A.level n ≤ A.tower := le_iSup A.level n

theorem le_tower : A.X ≤ A.tower := (A.le_level 0).trans (A.level_le_tower 0)

theorem mem_tower : f ∈ A.tower ↔ ∃ n, f ∈ A.level n := by
  rw [tower, ← SetLike.mem_coe, IntermediateField.coe_iSup_of_directed A.level_mono.directed_le]
  exact Set.mem_iUnion

theorem mem_sup_tower : f ∈ W ⊔ A.tower ↔ ∃ n, f ∈ W ⊔ A.level n := by
  rw [tower, sup_iSup, ← SetLike.mem_coe, IntermediateField.coe_iSup_of_directed
    (Monotone.directed_le fun _ _ h => sup_le_sup_left (A.level_mono h) W)]
  exact Set.mem_iUnion

theorem mem_tower_iff_fixed : f ∈ A.tower ↔ ∀ σ, A.ρ σ = 1 → σ f = f := by
  simp only [mem_tower, mem_level]
  refine ⟨fun ⟨n, h⟩ σ hσ => h σ (by simp [hσ]), fun h => ?_⟩
  obtain ⟨n, hn⟩ := exists_subset_nhds_of_compactSpace (V := fun n => (A.congruence n : Set (F ≃ₐ[A.X] F)))
    (U := {σ | σ f = f}) (Antitone.directed_ge fun _ _ h _ hσ =>
      A.mem_congruence.2 fun i j => (pow_dvd_pow _ h).trans (A.mem_congruence.1 hσ i j))
    (fun n => Subgroup.isClosed_of_isOpen _ (A.isOpen_congruence n)) <|
      ((isLocallyConstant_apply f).isOpen_fiber f).mem_nhdsSet.2 fun σ hσ => h σ <| Matrix.ext fun i j =>
        PadicInt.ext_of_toZModPow.1 fun n =>
          congrFun₂ (Eq.trans (Set.mem_iInter.1 hσ n) (Minkowski.reduce _ p n).map_one.symm) i j
  exact ⟨n, fun σ hσ => hn (A.mem_congruence.2 hσ)⟩

theorem θ_mem_tower (y) : A.θ y ∈ A.tower :=
  A.mem_tower_iff_fixed.2 fun σ h => by rw [A.map_θ, h, Minkowski.act_one]

theorem map_mem_level (σ : F ≃ₐ[A.X] F) : σ f ∈ A.level n ↔ f ∈ A.level n := by
  have key (σ : F ≃ₐ[A.X] F) {f : F} (hf : f ∈ A.level n) : σ f ∈ A.level n :=
    A.mem_level.2 fun τ hτ => σ.symm_apply_eq.1 <| A.mem_level.1 hf (σ⁻¹ * τ * σ) <|
      A.mem_congruence.1 ((MonoidHom.normal_ker _).conj_mem' τ (A.mem_congruence.2 hτ) σ)
  exact ⟨fun h => σ.symm_apply_apply f ▸ key σ.symm h, key σ⟩

theorem map_mem_tower (σ : F ≃ₐ[A.X] F) : σ f ∈ A.tower ↔ f ∈ A.tower := by
  simp only [mem_tower, map_mem_level]

theorem level_fg (n : ℕ) : (A.level n).FG := by
  have := (InfiniteGalois.isOpen_iff_finite (.fixedField (A.congruence n))).1
    (by rw [fixingSubgroup_congruence]; exact A.isOpen_congruence n)
  obtain ⟨S, hS⟩ := (IntermediateField.essFiniteType_iff (K := .fixedField (A.congruence n))).1 inferInstance
  rw [level_eq_fixedField, ← hS, IntermediateField.restrictScalars_adjoin_eq_sup]
  exact IntermediateField.fg_sup A.fg (IntermediateField.fg_adjoin_finset S)

theorem fixes_level_iff (σ : F ≃ₐ[A.X] F) :
    (∀ f ∈ A.level n, σ f = f) ↔ ∀ i j, (p : ℤ_[p]) ^ n ∣ (A.ρ σ - 1) i j := by
  rw [← mem_congruence, ← fixingSubgroup_congruence, IntermediateField.mem_fixingSubgroup_iff,
    level_eq_fixedField]
  rfl

section uniqueness
variable (hU : Siegel.Uniqueness p (Fin A.genus))
include hU

theorem eq_one_of_fixes (hs : z.InChart A.t s) {u : Matrix _ _ ℤ_[p]}
    (hu : ∀ i j, (p : ℤ_[p]) ^ 2 ∣ (u - 1) i j)
    (h : ∀ y, z (A.θ (Siegel.act u y) / s) = z (A.θ y / s)) : u = 1 := by
  let ι : Qbar →+* ℂ := (IsAlgClosed.lift : Qbar →ₐ[ℚ] ℂ)
  refine Minkowski.eq_one_of_fixes hU ((A.isThetaNull z s hs).2 ι) (fun e => ?_) hu fun y => congrArg ι (h y)
  obtain ⟨y, hy⟩ := A.subset_range hs.1
  simpa [hy, A.isLinearSystem.ne_zero hs.1] using congrFun e y

theorem rho_eq_one {σ : F ≃ₐ[A.X] F} (h : z.IsFixedBy A.tower A.t σ) : A.ρ σ = 1 := by
  obtain ⟨s, hs⟩ := A.isLinearSystem.exists_inChart z
  have hX := A.isLinearSystem.subset hs.1
  refine A.eq_one_of_fixes hU hs (A.congruent σ) fun y => ?_
  rw [← value_apply A.isLinearSystem hs h (f := A.θ y / s)
    (mem_chart.2 ⟨div_mem (A.θ_mem_tower y) (A.le_tower hX), (A.θ_mem s hs.1 y).2⟩), map_div₀, A.map_θ,
    show σ s = s from σ.commutes ⟨s, hX⟩]

theorem tower_eq : A.tower = A.X ⊔ IntermediateField.adjoin Qbar (Set.range A.θ) := by
  refine (sup_le A.le_tower (IntermediateField.adjoin_le_iff.2
    (Set.range_subset_iff.2 A.θ_mem_tower))).antisymm' fun f hf => ?_
  have le : A.X ≤ A.X ⊔ IntermediateField.adjoin Qbar (Set.range A.θ) := le_sup_left
  have := isGalois_of_le le
  obtain ⟨s, hs⟩ := A.isLinearSystem.exists_inChart (Classical.arbitrary _)
  refine mem_of_forall_apply_eq fun σ => A.mem_tower_iff_fixed.1 hf (restrictBase le σ) <|
    A.eq_one_of_fixes hU hs (A.congruent _) fun y => ?_
  rw [← A.map_θ, show restrictBase le σ (A.θ y) = A.θ y from
    σ.commutes ⟨_, SetLike.le_def.1 le_sup_right (IntermediateField.subset_adjoin _ _ ⟨y, rfl⟩)⟩]

theorem isUnramified_tower (z : Point F) : z.IsUnramified A.X A.tower A.t := fun σ hσ _ hf =>
  A.mem_tower_iff_fixed.1 hf σ (A.rho_eq_one hU fun s hs f hf => hσ s hs f (chart_mono le_top hf))

theorem isSmoothLevel_sup (hW : IsSmoothLevel W A.t) (hX : A.X ≤ W) (n : ℕ) :
    IsSmoothLevel (W ⊔ A.level n) A.t :=
  have := isGalois_of_le hX
  hW.of_isUnramified le_sup_left (IntermediateField.fg_sup hW.fg (A.level_fg n)) fun z =>
    .sup (.of_le le_rfl) ((A.isUnramified_tower hU z).mono hX (A.level_le_tower n))

theorem isSmoothLevel_level (n : ℕ) : IsSmoothLevel (A.level n) A.t := by
  simpa only [sup_eq_right.2 (A.le_level n)] using A.isSmoothLevel_sup hU A.isSmoothLevel le_rfl n

end uniqueness
end PeriodMap

namespace Tower
variable (T : Tower p F)

instance instIsGaloisSubtypeMemSubfieldX₀ : IsGalois T.X₀ F := T.isGalois₀

theorem isUnramified_top (hz : z ∈ T.interior) : z.IsUnramified T.X ⊤ T.t := fun σ hσ f _ =>
  DFunLike.congr_fun (T.free z hz σ hσ) f

theorem exists_domain_subset (hz : z ∈ T.interior) :
    ∃ u : Set F, u.Finite ∧ z ∈ T.domain u ∧ T.domain u ⊆ T.interior := by
  obtain ⟨s, hs, h, hh, h₀, H⟩ := T.isOpen z hz
  refine ⟨insert h⁻¹ ((· / s) '' T.t), (T.isLinearSystem.finite.image _).insert _,
    Set.insert_subset (Point.inv_mem_stalk (hs.mem_stalk hh) h₀)
      (Set.image_subset_iff.2 fun _ hs' => hs.mem_stalk (div_mem_chart T.isLinearSystem hs.1 hs')),
    fun z' hz' => ?_⟩
  have hs' : z'.InChart T.t s := ⟨hs.1, fun s' h => Point.mem_ring_of_mem_stalk (hz' (.inr ⟨s', h, rfl⟩))⟩
  exact H z' hs' (z'.value_ne_zero_iff.2
    ⟨z.ne_zero_of_value_ne_zero h₀, hs'.chart_le hh, Point.mem_ring_of_mem_stalk (hz' (.inl rfl))⟩)

theorem mem_interior (hz : z ∈ T.interior) (h : Point.SameCentre T.X T.t z z') : z' ∈ T.interior := by
  obtain ⟨u, -, hu, H⟩ := T.exists_domain_subset hz
  exact H (Set.Subset.trans hu (h.stalk_eq T.isLinearSystem).subset)

theorem exists_periodMap (hW : W.FG) : ∃ A : PeriodMap p F, W ≤ A.X ∧ T.X ≤ A.X ∧ IsSmoothLevel A.X T.t ∧
    ∀ K, A.X ≤ K → ∀ z : Point F, z.stalk K A.t = z.stalk K T.t := by
  obtain ⟨S, hS⟩ := IntermediateField.fg_sup hW T.fg
  obtain ⟨A, le, e⟩ := T.cofinal S
  obtain ⟨hW, hX⟩ := sup_le_iff.1 (hS ▸ IntermediateField.adjoin_le_iff.2 le)
  obtain ⟨d, C, -⟩ := A.isSmoothLevel.exists_coordinates
  have ht := T.isLinearSystem.mono hX
  exact ⟨A, hW, hX, isSmoothLevel_of_isEtaleAt A.fg ht fun z =>
    (A.isSmoothLevel.exists_isEtaleAt C z).imp fun _ h => ⟨e z ▸ h.x_mem, e z ▸ h.D_mem⟩,
    fun K hK z => Point.stalk_eq_of_le A.isLinearSystem ht hK (e z)⟩

end Tower
end MainClauses.AnabelianReciprocity.Forms.Transfer
