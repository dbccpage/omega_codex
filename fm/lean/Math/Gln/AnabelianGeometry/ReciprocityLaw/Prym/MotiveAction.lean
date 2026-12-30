import Gln.AnabelianGeometry.ReciprocityLaw.Prym.Basic
import Gln.AnabelianGeometry.ReciprocityLaw.Layers.Existence

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Prym.Motive
open Filter Topology Subgroup Module Matrix

section
variable (C : Type) {G : Type} [Group G] [TopologicalSpace G] [Field C] [TopologicalSpace C]
  [IsTopologicalRing C] (N : Subgroup G)

def cohomology : Submodule C (G → C) where
  carrier := {l : G → C | (∀ x ∉ N, l x = 0) ∧ IsAdditiveOn (N : Set G) l}
  zero_mem' := ⟨by simp, continuousOn_const, by simp⟩
  add_mem' hf hg := ⟨fun x h => by simp [hf.1 x h, hg.1 x h], hf.2.add hg.2⟩
  smul_mem' c _ hf := ⟨fun x h => by simp [hf.1 x h], hf.2.smul c⟩

variable [ContinuousMul G] {e e' : G}

theorem conj_mem_cohomology (he : e ∈ normalizer N) :
    ∀ l ∈ cohomology C N, conj e l ∈ cohomology C N := fun l hl => by
  have := hl.2.comp_conj (e := e⁻¹) (B := N) fun x => (inv_mem he x).1
  rw [inv_inv] at this
  exact ⟨fun x hx => hl.1 _ (mt (mem_normalizer_iff''.1 he x).2 hx), this⟩

open Classical in
def action (e : G) : End C (cohomology C N) :=
  if h : e ∈ normalizer N then (conj e).restrict (conj_mem_cohomology C N h) else 0

variable {C N}

theorem coe_action (he : e ∈ normalizer N) (l : cohomology C N) :
    (action C N e l).1 = conj e l.1 := by
  simp only [action, he, ↓reduceDIte]
  rfl

theorem action_mul (he : e ∈ normalizer N) (he' : e' ∈ normalizer N) :
    action C N (e * e') = action C N e * action C N e' :=
  LinearMap.ext fun l => Subtype.ext <| by
    simp only [End.mul_apply, coe_action, he, he', mul_mem he he', map_mul]

theorem action_of_mem (he : e ∈ N) : action C N e = 1 := by
  ext l x
  rw [coe_action (le_normalizer he)]
  by_cases hx : x ∈ N
  · simpa using l.2.2.map_conj (inv_mem he) hx
  · exact ((conj_mem_cohomology C N (le_normalizer he) _ l.2).1 x hx).trans (l.2.1 x hx).symm

theorem action_pow (he : e ∈ normalizer N) (n : ℕ) : action C N (e ^ n) = action C N e ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, action_of_mem N.one_mem]
  | succ n ih => rw [pow_succ, action_mul (pow_mem he n) he, ih, pow_succ]

theorem action_congr (he : e ∈ normalizer N) (h : e⁻¹ * e' ∈ N) : action C N e' = action C N e := by
  rw [← mul_inv_cancel_left e e', action_mul he (le_normalizer h), action_of_mem h, mul_one]

end

variable {K : Type} [Field K] {X : Extension K} {Y : X.Level} {p : ℕ} [Fact p.Prime]

theorem mem_normalizer_geom {e : X.E} (he : e ∈ Y.R) : e ∈ normalizer Y.geom := fun x =>
  and_congr (le_normalizer (H := Y.R.toSubgroup) he x) (by simp)

theorem exists_level_geom_eq [NumberField K] {N : Subgroup X.E} (hN : X.IsCover N) :
    ∃ Y : X.Level, Y.geom = N := by
  obtain ⟨R, rfl⟩ := hN
  obtain ⟨Y, rfl⟩ := X.exists_level R
  exact ⟨Y, rfl⟩

theorem layer_eq_one {Y' : X.Level} (V : Y.Layer p) (V' : Y'.Layer p) (h : Y'.geom = Y.geom)
    (r : Y'.R) (hr : r.1 ∈ Y.R) (h₁ : V.ρ (Y.proj ⟨r, hr⟩) = 1) : V'.ρ (Y'.proj r) = 1 := by
  obtain ⟨q, hq⟩ := Layers.Classes.exists_linearMap_cls V' V h.ge
  refine Units.ext (toLin'.injective (Layers.Classes.linearMap_ext_cls V' fun x hx => ?_))
  rw [h] at hx
  rw [toLin'_apply, ← V'.cls_conj, ← hq _ ((mem_normalizer_geom hr x).1 hx), V.cls_conj ⟨r, hr⟩, h₁]
  simp [hq x hx]

variable (hX : X.IsHyperbolic) (hc : X.cuspGroups = ∅)
include hX hc

theorem exists_equiv_cohomology (V : Y.Layer p) :
    ∃ ι : (Fin V.N → ℂ_[p]) ≃ₗ[ℂ_[p]] cohomology ℂ_[p] Y.geom,
      ∀ c x, (ι c).1 x = c ⬝ᵥ algebraMap ℚ_[p] ℂ_[p] ∘ V.cls x := by
  let A : Matrix (Fin V.N) X.E ℂ_[p] := .of fun i x => algebraMap ℚ_[p] ℂ_[p] (V.cls x i)
  let φ := (Pi.basisFun ℚ_[p] (Fin V.N)).constr (M' := ℂ_[p]) ℚ_[p]
  have hA (c) : A.vecMulLinear c = fun x => φ c (V.cls x) := by
    ext x
    simp [A, φ, vecMul, dotProduct, Algebra.smul_def, mul_comm]
  have zero (c) (x) (hx : x ∉ Y.geom) : φ c (V.cls x) = 0 := by
    rw [Layers.Classes.cls_of_notMem V hx, map_zero]
  have mem (c) : A.vecMulLinear c ∈ cohomology ℂ_[p] Y.geom := hA c ▸ ⟨zero c,
    (φ c).continuous_of_finiteDimensional.comp_continuousOn V.continuousOn_cls,
    fun x hx y hy => by rw [V.cls_mul hx hy, map_add]⟩
  refine ⟨.ofBijective (A.vecMulLinear.codRestrict _ mem) ⟨fun c d h => ?_, fun l => ?_⟩,
    fun _ _ => rfl⟩
  · exact φ.injective (Layers.Classes.linearMap_ext_cls V fun x _ =>
      congrFun ((hA c).symm.trans ((congrArg Subtype.val h).trans (hA d))) x)
  · obtain ⟨c, h⟩ := φ.surjective.exists.1 <|
      V.exists_linearMap hX l.1 l.2.2.1 l.2.2.2 (by simp [Extension.cuspidal, hc])
    refine ⟨c, Subtype.ext ((hA c).trans (funext fun x => ?_))⟩
    by_cases hx : x ∈ Y.geom
    exacts [(h x hx).symm, (zero c x hx).trans (l.2.1 x hx).symm]

theorem exists_transpose (V : Y.Layer p) :
    ∃ Φ : Matrix (Fin V.N) (Fin V.N) ℚ_[p] →ₛₗ[algebraMap ℚ_[p] ℂ_[p]]
        End ℂ_[p] (cohomology ℂ_[p] Y.geom),
      Function.Injective Φ ∧ (∀ M M', Φ (M * M') = Φ M' * Φ M) ∧
      (∀ M, (Φ M).trace _ _ = algebraMap ℚ_[p] ℂ_[p] M.trace) ∧
      (∀ r : Y.R, Φ (V.ρ (Y.proj r)⁻¹) = action ℂ_[p] Y.geom r) ∧
      ∀ e ∈ normalizer Y.geom, ∃ M, Φ M = action ℂ_[p] Y.geom e := by
  obtain ⟨ι, hι⟩ := exists_equiv_cohomology hX hc V
  let T : Matrix (Fin V.N) (Fin V.N) ℚ_[p] →ₛₗ[algebraMap ℚ_[p] ℂ_[p]]
      Matrix (Fin V.N) (Fin V.N) ℂ_[p] :=
    ⟨⟨fun M => (M.map (algebraMap _ _))ᵀ,
      fun _ _ => Matrix.ext fun _ _ => map_add (algebraMap ℚ_[p] ℂ_[p]) _ _⟩,
      fun _ _ => Matrix.ext fun _ _ => map_mul (algebraMap ℚ_[p] ℂ_[p]) _ _⟩
  have hT (M) : T M = (M.map (algebraMap _ _))ᵀ := rfl
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : Matrix (Fin V.N) (Fin V.N) ℚ_[p] →ₛₗ[algebraMap ℚ_[p] ℂ_[p]]
      End ℂ_[p] (cohomology ℂ_[p] Y.geom), ∀ M, Φ M = ι.conj (toLin' (T M)) :=
    ⟨(toLin'.trans ι.conj).toLinearMap.comp T, fun _ => rfl⟩
  have acts (e) (he : e ∈ normalizer Y.geom) (M)
      (h : ∀ x ∈ Y.geom, V.cls (e⁻¹ * x * e) = M *ᵥ V.cls x) : Φ M = action ℂ_[p] Y.geom e := by
    refine LinearMap.ext (ι.surjective.forall.2 fun c => Subtype.ext (funext fun x => ?_))
    by_cases hx : x ∈ Y.geom
    · rw [coe_action he, hΦ, ι.conj_apply_apply, ι.symm_apply_apply, conj_apply, hι, hι, h x hx,
        toLin'_apply, hT, mulVec_transpose, ← dotProduct_mulVec]
      exact congrArg _ (funext fun i => (RingHom.map_mulVec _ _ _ i).symm)
    · exact ((Φ M (ι c)).2.1 x hx).trans ((action ℂ_[p] Y.geom e (ι c)).2.1 x hx).symm
  refine ⟨Φ, fun M M' h => ?_, fun M M' => ?_, fun M => ?_,
    fun r => acts r (mem_normalizer_geom r.2) _ fun x _ => ?_, fun e he => ?_⟩
  · rw [hΦ, hΦ] at h
    exact Matrix.map_injective (algebraMap ℚ_[p] ℂ_[p]).injective
      (transpose_injective (toLin'.injective (ι.conj.injective h)))
  · simp only [hΦ, hT, Matrix.map_mul, transpose_mul, toLin'_mul, ι.conj_comp, End.mul_eq_comp]
  · rw [hΦ, LinearMap.trace_conj', trace_toLin'_eq, hT, trace_transpose, AddMonoidHom.map_trace]
  · rw [← map_inv Y.proj, ← V.cls_conj]
    simp
  · have h (i) := conj_mem_cohomology ℚ_[p] Y.geom he (V.cls · i)
      ⟨fun x hx => congrFun (Layers.Classes.cls_of_notMem V hx) i,
        continuousOn_pi.1 V.continuousOn_cls i, fun x hx y hy => congrFun (V.cls_mul hx hy) i⟩
    choose c hc using fun i =>
      V.exists_dotProduct_cls _ (h i).2.1 (h i).2.2 (by simp [Extension.cuspidal, hc])
    exact ⟨of c, acts e he _ fun x hx => funext fun i => hc i x hx⟩

variable [NumberField K] {N : Subgroup X.E} (hN : X.IsCover N)
include hN

variable (p) in
theorem finiteDimensional_cohomology : FiniteDimensional ℂ_[p] (cohomology ℂ_[p] N) := by
  obtain ⟨Y, rfl⟩ := exists_level_geom_eq hN
  obtain ⟨V⟩ := hX.nonempty_layer Y p
  obtain ⟨ι, -⟩ := exists_equiv_cohomology hX hc V
  exact ι.finiteDimensional

variable (p) in
theorem continuousAt_trace_action {e : X.E} (he : e ∈ normalizer N) :
    ContinuousAt (fun e => (action ℂ_[p] N e).trace _ _) e := by
  obtain ⟨Y, rfl⟩ := exists_level_geom_eq hN
  obtain ⟨V⟩ := hX.nonempty_layer Y p
  obtain ⟨Φ, -, mul, trace, level, range⟩ := exists_transpose hX hc V
  obtain ⟨M, hM⟩ := range e he
  have open_ : IsOpenEmbedding fun r : Y.R => e * r.1 :=
    (Homeomorph.mulLeft e).isOpenEmbedding.comp Y.R.isOpen.isOpenEmbedding_subtypeVal
  have : Continuous fun r : Y.R => algebraMap ℚ_[p] ℂ_[p] ((V.ρ (Y.proj r)⁻¹).val * M).trace :=
    (continuous_algebraMap _ _).comp ((Units.continuous_val.comp
      (V.ρ.continuous.comp Y.continuous_proj.inv)).mul continuous_const).matrix_trace
  rw [← mul_one e]
  refine (open_.continuousAt_iff (x := 1)).1 (this.congr fun r => ?_).continuousAt
  rw [← trace, mul, hM, level, ← action_mul he (mem_normalizer_geom r.2)]
  rfl

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Prym.Motive
