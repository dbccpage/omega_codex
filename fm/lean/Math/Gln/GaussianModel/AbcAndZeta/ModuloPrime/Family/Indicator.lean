import Gln.GaussianModel.AbcAndZeta.ModuloPrime.Family.Lattice
import Gln.ForMathlib.ValuedLattice.Basic
later_mathlib

open Function Filter Topology Discrete CatZeroCone EuclideanCone MetricLattice
open scoped NNReal RealInnerProductSpace

noncomputable section

namespace ModP

open CenteredFamily IsSelfAbsorbing

variable {X : Type*} [CatZeroCone X] [MulAction LocalPerm X] [EntropyCone X] {Γ Δ Θ : Type}
  [Finite Γ] [Finite Δ] [Finite Θ] [AddCommGroup Γ] [AddCommGroup Δ] [AddCommGroup Θ]

variable (X Γ) in
@[ext] structure Indicator where
  family : CenteredFamily X Γ
  protected le_self : family ≤ family
  protected le_one : family ≤ 1
  protected inner_one : ⟪1, family⟫ = ‖family‖ ^ 2

namespace Indicator

variable {e e' : Indicator X Γ} {w : Indicator X Δ} {g : Δ →+ Γ} {u : CenteredFamily X Γ}
  {θ : ℝ≥0}

theorem le_smul_one : e.family ≤ (1 : ℝ≥0) • 1 := by simpa using e.le_one

instance : e.family.IsSelfAbsorbing := ⟨e.le_self, 1, le_smul_one⟩

variable (e θ) in
protected theorem smul_le : θ • e.family ≤ θ • 1 := smul_le_smul e.le_one θ

theorem joinAlong_le_one : e.family.joinAlong w.family g ≤ 1 :=
  joinAlong_leAlong (by simpa using leAlong_smul_one le_smul_one _) w.le_one

theorem inner_one_meetAlong_and_joinAlong :
    ⟪1, e.family.meetAlong w.family g⟫ = ‖e.family.meetAlong w.family g‖ ^ 2 ∧
      ⟪1, e.family.joinAlong w.family g⟫ = ‖e.family.joinAlong w.family g‖ ^ 2 := by
  set m := e.family.meetAlong w.family g
  set j := e.family.joinAlong w.family g
  have total : ⟪1, m⟫ + ⟪1, j⟫ = ‖m‖ ^ 2 + ‖j‖ ^ 2 := by
    rw [inner_one_meetAlong_add, norm_meetAlong_sq_add, e.inner_one, w.inner_one]
  have meet : ⟪m, m⟫ ≤ ⟪m, 1⟫ := inner_le_inner (meetAlong_le e.le_one)
  have join : ⟪j, j⟫ ≤ ⟪j, 1⟫ := inner_le_inner joinAlong_le_one
  rw [inner_self, inner_comm] at meet join
  constructor <;> linarith

variable (e w g) in
protected abbrev meetAlong : Indicator X Γ :=
  ⟨e.family.meetAlong w.family g, le_self, meetAlong_le e.le_one,
    inner_one_meetAlong_and_joinAlong.1⟩

variable (e w g) in
protected abbrev joinAlong : Indicator X Δ :=
  ⟨e.family.joinAlong w.family g, le_self, joinAlong_le_one, inner_one_meetAlong_and_joinAlong.2⟩

instance : Lattice (Indicator X Γ) where
  le e e' := e.family ≤ e'.family
  le_refl := Indicator.le_self
  le_trans _ _ _ := CenteredFamily.le_trans
  le_antisymm _ _ le ge := Indicator.ext (eq_of_le_of_ge le ge)
  sup e e' := e.joinAlong e' (.id Γ)
  le_sup_left _ _ := leAlong_joinAlong_left
  le_sup_right _ _ := le_joinAlong_right
  sup_le _ _ _ := joinAlong_leAlong
  inf e e' := e.meetAlong e' (.id Γ)
  inf_le_left _ _ := meet_le_left
  inf_le_right _ _ := meet_le_right
  le_inf _ _ _ := le_meet

instance : BoundedOrder (Indicator X Γ) where
  top := ⟨1, le_self, le_self, inner_self _⟩
  le_top := Indicator.le_one
  bot := ⟨0, le_self, CenteredFamily.zero_le _, by simp⟩
  bot_le _ := CenteredFamily.zero_le _

@[gcongr] theorem family_mono (le : e ≤ e') : e.family ≤ e'.family := le

@[simp] theorem family_top : (⊤ : Indicator X Γ).family = 1 := rfl

@[simp] theorem family_bot : (⊥ : Indicator X Γ).family = 0 := rfl

instance : ValuedLattice (Indicator X Γ) where
  val e := ⟪1, e.family⟫
  val_sup_add_val_inf e e' := (add_comm ..).trans (inner_one_meetAlong_add e.family e'.family _)
  val_strictMono _ _ lt :=
    lt_of_not_ge fun ge => lt.ne (Indicator.ext (eq_of_le_of_inner_one_le lt.le ge))

theorem val_eq_norm_sq : val e = ‖e.family‖ ^ 2 := e.inner_one

theorem inner_family_one : ⟪e.family, 1⟫ = val e := inner_comm ..

section Bounded

variable [u.IsSelfAbsorbing] (bounded : u ≤ θ • 1)
include bounded

theorem inner_le_inner_one_meet : ⟪e.family, u⟫ ≤ ⟪1, u.meet (θ • e.family)⟫ := by
  set m := u.meet (θ • e.family)
  have excess : (u ∔ θ • e.family).excess θ ≤ m := le_meet (excess_le (by grw [← e.le_one]))
    (excess_le (by grw [← bounded, coneAdd_comm]))
  have paired : ⟪e.family, u⟫ + ⟪e.family, θ • e.family⟫ ≤ ⟪e.family, m ∔ θ • 1⟫ := by
    grw [inner_add_inner_le, ← excess, ← le_excess_add]
  rw [inner_add_smul_one, EuclideanCone.inner_smul_right, inner_family_one, val_eq_norm_sq,
    inner_self, add_le_add_iff_right] at paired
  grw [paired, inner_comm, e.le_one, inner_comm]

theorem le_smul_of_inner_le (seen : ⟪1, u⟫ ≤ ⟪e.family, u⟫) : u ≤ θ • e.family :=
  le_of_meet_eq <|
    eq_of_le_of_inner_one_le meet_le_left (seen.trans (inner_le_inner_one_meet bounded))

theorem smul_le_of_inner_le (full : θ * val e ≤ ⟪e.family, u⟫) : θ • e.family ≤ u := by
  have mass : ⟪1, θ • e.family⟫ ≤ ⟪1, u.meet (θ • e.family)⟫ := by
    rw [EuclideanCone.inner_smul_right]
    exact full.trans (inner_le_inner_one_meet bounded)
  exact eq_of_le_of_inner_one_le meet_le_right mass ▸ meet_le_left

end Bounded

theorem inner_family : ⟪e.family, e'.family⟫ = val (e ⊓ e') := by
  refine le_antisymm ?_ ?_
  · simpa [inner_comm e.family] using! inner_le_inner_one_meet (e := e') e.le_smul_one
  · grw [val_eq_norm_sq, ← inner_self, inner_le_inner (family_mono inf_le_left), inner_comm,
      inf_le_right]

theorem dist_family_sq : dist e.family e'.family ^ 2 = relVal e e' + relVal e' e := by
  rw [dist_sq_eq, inner_family, ← val_eq_norm_sq, ← val_eq_norm_sq, relVal, relVal,
    inf_comm e']
  ring

instance : MetricLattice (Indicator X Γ) where
  dist e e' := dist e.family e'.family ^ 2
  dist_self := by simp
  dist_comm := by simp [dist_comm]
  dist_triangle a b c := by
    simp only [dist_family_sq]
    linarith [relVal_triangle a b c, relVal_triangle c b a]
  eq_of_dist_eq_zero zero := Indicator.ext (by simpa using zero)
  dist_eq a b := by
    rw [dist_family_sq, relVal_eq_val_sup_sub, relVal, inf_comm]
    ring

theorem isUniformEmbedding_family : IsUniformEmbedding (family : Indicator X Γ → _) :=
  Metric.isUniformEmbedding_iff'.2
    ⟨fun ε pos => ⟨ε ^ 2, by positivity, fun lt => lt_of_pow_lt_pow_left₀ 2 pos.le lt⟩,
      fun δ pos => ⟨√δ, by positivity, fun lt => (Real.lt_sqrt dist_nonneg).1 lt⟩⟩

instance instCompleteSpace : CompleteSpace (Indicator X Γ) := by
  refine isUniformEmbedding_family.isUniformInducing.completeSpace (IsClosed.isComplete ?_)
  have range_eq : Set.range (family : Indicator X Γ → _) =
      {x | x ≤ x} ∩ {x | x ≤ 1} ∩ {x | ⟪1, x⟫ = ‖x‖ ^ 2} :=
    Set.ext fun x => ⟨fun ⟨e, eq⟩ => eq ▸ ⟨⟨e.le_self, e.le_one⟩, e.inner_one⟩,
      fun ⟨⟨self, le⟩, mass⟩ => ⟨⟨x, self, le, mass⟩, rfl⟩⟩
  rw [range_eq]
  refine .inter (.inter ?_ ?_) (isClosed_eq (by fun_prop) ?_)
  · exact isClosed_leAlong.preimage (continuous_id.prodMk continuous_id)
  · exact isClosed_leAlong.preimage (.prodMk_left 1)
  · simp only [← inner_self]
    fun_prop

instance : CompleteMetricLattice (Indicator X Γ) := .ofBounded _ (inner_zero_right _)

variable (e g) in
def restrict : Indicator X Δ := e.joinAlong ⊥ g

variable (w g) in
def preimage : Indicator X Γ := .meetAlong ⊤ w g

theorem restrict_le_iff : e.restrict g ≤ w ↔ LeAlong g e.family w.family := restrict_leAlong_iff

theorem le_preimage_iff : e ≤ w.preimage g ↔ LeAlong g e.family w.family :=
  ⟨fun le => .of_le_left le (meetAlong_leAlong_right le_self), le_meetAlong e.le_one⟩

variable (X g) in
theorem gc_restrict_preimage :
    GaloisConnection (restrict · g : Indicator X Γ → _) (preimage · g) :=
  fun _ _ => restrict_le_iff.trans le_preimage_iff.symm

@[gcongr] theorem restrict_mono (le : e ≤ e') : e.restrict g ≤ e'.restrict g :=
  (gc_restrict_preimage X g).monotone_l le

theorem restrict_sup : (e ⊔ e').restrict g = e.restrict g ⊔ e'.restrict g :=
  (gc_restrict_preimage X g).l_sup

theorem restrict_restrict (f : Θ →+ Δ) : (e.restrict g).restrict f = e.restrict (g.comp f) :=
  eq_of_forall_ge_iff fun _ =>
    (restrict_le_iff.trans restrict_leAlong_iff).trans restrict_le_iff.symm

@[simp] theorem restrict_id : e.restrict (.id Γ) = e :=
  eq_of_forall_ge_iff fun _ => restrict_le_iff

@[simp] theorem restrict_zero : e.restrict (0 : Δ →+ Γ) = ⊥ :=
  bot_unique (restrict_le_iff.2 .zero)

variable (e g) in
theorem val_inf_preimage_add : val (e ⊓ preimage ⊥ g) + val (e.restrict g) = val e := by
  have kernel : e ⊓ preimage ⊥ g = e.meetAlong ⊥ g :=
    le_antisymm (le_meetAlong (family_mono inf_le_left) (le_preimage_iff.1 inf_le_right))
      (le_inf (meetAlong_le le_self) (le_preimage_iff.2 (meetAlong_leAlong_right le_self)))
  simpa [kernel] using! inner_one_meetAlong_add e.family 0 g

theorem continuous_restrict : Continuous (restrict · g : Indicator X Γ → _) :=
  (lipschitzWith_of_val_sub_le (C := 1) (fun _ _ => restrict_mono) fun a b le => by
    linarith [val_inf_preimage_add a g, val_inf_preimage_add b g,
      val_mono (inf_le_inf_right (preimage ⊥ g) le)]).continuous

theorem restrict_inf_restrict :
    e.restrict g ⊓ e'.restrict g = (e' ⊓ (preimage ⊥ g ⊔ e)).restrict g := by
  set K : Indicator X Γ := preimage ⊥ g
  have image (u) : (K ⊔ u).restrict g = u.restrict g := by
    rw [restrict_sup, (gc_restrict_preimage X g).l_u_bot, bot_sup_eq]
  have above (u) : val (K ⊔ u) = val K + val (u.restrict g) := by
    rw [← val_inf_preimage_add _ g, inf_of_le_right le_sup_left, image]
  have modular : val (K ⊔ (e ⊔ e')) + val (K ⊔ e' ⊓ (K ⊔ e)) = val (K ⊔ e) + val (K ⊔ e') := by
    rw [sup_sup_distrib_left, ← sup_inf_assoc_of_le _ le_sup_left, inf_comm, val_sup_add_val_inf]
  have ge : (e' ⊓ (K ⊔ e)).restrict g ≤ e.restrict g ⊓ e'.restrict g :=
    le_inf (by grw [inf_le_right, image]) (by grw [inf_le_left])
  simp only [above, restrict_sup] at modular
  refine (eq_of_le_of_val_le ge ?_).symm
  linarith [val_sup_add_val_inf (e.restrict g) (e'.restrict g)]

local notation "fst " U:max => restrict U (AddMonoidHom.inl Γ Γ)
local notation "snd " U:max => restrict U (AddMonoidHom.inr Γ Γ)
local notation "K" => preimage ⊥ (AddMonoidHom.inl Γ Γ)

theorem restrict_inl_inf_restrict_inl_le {U V A B : Indicator X (Γ × Γ)}
    (left : A ≤ U) (right : A ≤ V) (left' : B.restrict (shearHom (.id Γ)) ≤ U) (right' : B ≤ V) :
    fst A ⊓ fst B ≤ snd (U ⊓ K) ⊔ snd (V ⊓ K) := by
  let C := B ⊓ (K ⊔ A)
  have pair : C ≤ V ⊓ K ⊔ U := by grw [← left, inf_sup_assoc_of_le _ right, ← right']
  have sheared : C.restrict (shearHom (.id Γ)) ≤ V ⊓ K ⊔ U :=
    le_sup_of_le_right ((restrict_mono inf_le_left).trans left')
  let δ := (AddMonoidHom.inl Γ Γ).comp (.snd Γ Γ)
  have difference : C.restrict δ ≤ V ⊓ K ⊔ U :=
    restrict_le_iff.2 (((restrict_le_iff.1 sheared).sub pair).congr (by simp [δ]))
  have killed : C.restrict δ ≤ K :=
    (gc_restrict_preimage ..).1 (by simp [restrict_restrict, δ, AddMonoidHom.comp_assoc])
  calc fst A ⊓ fst B = fst C := restrict_inf_restrict
    _ = snd (C.restrict δ) := (restrict_restrict (g := δ) (.inr Γ Γ)).symm
    _ ≤ snd ((V ⊓ K ⊔ U) ⊓ K) := restrict_mono (le_inf difference killed)
    _ = _ := by rw [sup_inf_assoc_of_le _ inf_le_right, sup_comm, restrict_sup]

local notation:70 k:71 " ⋆ " e:71 => restrict e (nsmulAddMonoidHom k)

@[simp] theorem restrict_nsmul_one : 1 ⋆ e = e := by
  rw [show nsmulAddMonoidHom 1 = AddMonoidHom.id Γ by ext; simp, restrict_id]

theorem restrict_nsmul_restrict_nsmul (k l : ℕ) : l ⋆ (k ⋆ e) = (k * l) ⋆ e := by
  rw [restrict_restrict]
  congr 1
  ext
  simp [mul_smul]

theorem restrict_nsmul_le (k : ℕ) : k ⋆ e ≤ e :=
  restrict_le_iff.2 ((le_self.zsmul k).congr (by simp))

theorem restrict_nsmul_eq_bot {k : ℕ} (zero : ∀ d : Γ, k • d = 0) : k ⋆ e = ⊥ := by
  rw [show nsmulAddMonoidHom k = (0 : Γ →+ Γ) from AddMonoidHom.ext zero, restrict_zero]

theorem val_restrict (hg : IsBalanced g) : val (e.restrict g) = val e := by
  simp only [val_eq_norm_sq, restrict, family_bot, restrict_eq_comap hg, norm_comap]

end Indicator

end ModP
