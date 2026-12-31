import Gln.AnabelianGeometry.TeichmullerForms.Defs

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Rigidity.Transport
open IntermediateField

def series (σ : Qbar ≃+* Qbar) : LaurentSeries Qbar ≃+* LaurentSeries Qbar where
  toFun a := a.map σ
  invFun a := a.map σ.symm
  left_inv a := by ext; simp
  right_inv a := by ext; simp
  map_add' a b := by ext; simp
  map_mul' _ _ := HahnSeries.map_mul σ.toNonUnitalRingHom

variable {F F' : Type} [Field F] [Algebra Qbar F] [Field F'] [Algebra Qbar F'] {e : F ≃+* F'}
  {σ : Qbar ≃+* Qbar}

@[simp] theorem coeff_series (a : LaurentSeries Qbar) (n : ℤ) :
    (series σ a).coeff n = σ (a.coeff n) := rfl

theorem series_C (c : Qbar) : series σ (HahnSeries.C c) = HahnSeries.C (σ c) :=
  HahnSeries.map_C c σ.toRingHom

theorem series_derivative (a : LaurentSeries Qbar) :
    series σ (LaurentSeries.derivative Qbar a) = LaurentSeries.derivative Qbar (series σ a) := by
  ext; simp

variable (he : ∀ c, e (algebraMap Qbar F c) = algebraMap Qbar F' (σ c))
include he

theorem symm_algebraMap (c : Qbar) : e.symm (algebraMap Qbar F' c) = algebraMap Qbar F (σ.symm c) := by
  rw [e.symm_apply_eq, he, σ.apply_symm_apply]

def arc (φ : Arc F' (.id Qbar)) : Arc F (.id Qbar) :=
  ⟨(series σ.symm).toRingHom.comp (φ.1.comp e.toRingHom), fun c => by
    change series σ.symm (φ.1 (e _)) = _
    rw [he, φ.2, series_C]
    simp⟩

theorem series_arc (φ : Arc F' (.id Qbar)) (y : F) : series σ ((arc he φ).1 y) = φ.1 (e y) :=
  (series σ).apply_symm_apply _

theorem arc_surjective : Function.Surjective (arc he) := fun φ =>
  ⟨arc (symm_algebraMap he) φ, Subtype.ext <| RingHom.ext fun y =>
    (series_arc (symm_algebraMap he) φ (e y)).trans (by simp)⟩

def map : (Arc F (.id Qbar) → LaurentSeries Qbar) →ₛₗ[(σ : Qbar →+* Qbar)]
    Arc F' (.id Qbar) → LaurentSeries Qbar where
  toFun ω φ := series σ (ω (arc he φ))
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

theorem map_apply (ω : Arc F (.id Qbar) → LaurentSeries Qbar) (φ : Arc F' (.id Qbar)) :
    map he ω φ = series σ (ω (arc he φ)) := rfl

theorem map_injective : Function.Injective (map he) := fun _ _ h =>
  funext <| (arc_surjective he).forall.2 fun φ => (series σ).injective (congrFun h φ)

@[simp] theorem map_differential (m : ℕ) (u x : F) :
    map he (differential _ m u x) = differential _ m (e u) (e x) := by
  funext φ
  simp only [map_apply, differential, map_mul, map_pow, series_derivative, series_arc]

theorem map_holomorphic (m : ℕ) : (holomorphic F m).map (map he) = holomorphic F' m := by
  rw [holomorphic, Submodule.map_span, holomorphic]
  congr 1
  ext ω
  constructor
  · rintro ⟨_, ⟨⟨u, x, rfl⟩, h⟩, rfl⟩
    exact ⟨⟨_, _, map_differential he m u x⟩, fun φ n hn => by
      rw [map_apply, coeff_series, h _ n hn, map_zero]⟩
  · rintro ⟨⟨u, x, rfl⟩, h⟩
    refine ⟨_, ⟨⟨e.symm u, e.symm x, rfl⟩, fun φ n hn => ?_⟩, by simp⟩
    rw [← map_differential (symm_algebraMap he), map_apply, coeff_series, h _ n hn, map_zero]

theorem rank_holomorphic (m : ℕ) :
    Module.rank Qbar (holomorphic F' m) = Module.rank Qbar (holomorphic F m) := by
  rw [← map_holomorphic he]
  exact (rank_eq_of_equiv_equiv σ (.ofBijective ((map he).submoduleMap (holomorphic F m))
    ⟨LinearMap.submoduleMap_injective (map_injective he) _, LinearMap.submoduleMap_surjective _ _⟩)
    σ.bijective ((map he).submoduleMap _).map_smulₛₗ).symm

theorem exists_transcendental (h : ∃ x : F, Transcendental Qbar x ∧ FiniteDimensional Qbar⟮x⟯ F) :
    ∃ x : F', Transcendental Qbar x ∧ FiniteDimensional Qbar⟮x⟯ F' := by
  obtain ⟨x, hx, _⟩ := h
  refine ⟨e x, (transcendental_ringHom_iff_of_comp_eq σ e e.injective
    (RingHom.ext fun c => (he c).symm)).2 hx, ?_⟩
  have h : Qbar⟮x⟯.toSubfield ≤ Qbar⟮e x⟯.toSubfield.comap e.toRingHom :=
    adjoin_le_subfield _ _ (Set.range_subset_iff.2 fun c => by simp [he, -adjoin_toSubfield])
      (Set.singleton_subset_iff.2 (mem_adjoin_simple_self Qbar (e x)))
  exact Module.Finite.of_surjective (σ := e.toRingHom.restrict Qbar⟮x⟯ Qbar⟮e x⟯ h)
    { toFun := e, map_add' := map_add e, map_smul' c := map_mul e c.1 } e.surjective

end MainClauses.AnabelianReciprocity.Forms.Rigidity.Transport
