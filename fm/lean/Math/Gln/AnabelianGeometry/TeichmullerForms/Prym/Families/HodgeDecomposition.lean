import Gln.AnabelianGeometry.TeichmullerForms.Prym.Families.Normalisation
import Gln.AnabelianGeometry.TeichmullerForms.Prym.Periods

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Prym.Families
open Moduli Series Polynomial Rigidity RiemannSurface ComplexConjugate
open scoped InnerProductSpace

variable {G : Type} [Group G] [Fintype G] {n g : ℕ} {W : Cover G n ℂ} {Δ : ℂ[X]}

variable (W Δ) in
structure Jacobian where
  V : Type
  [normed : NormedAddCommGroup V]
  [inner : InnerProductSpace ℂ V]
  [finite : FiniteDimensional ℂ V]
  expand : V →ₗ[ℂ] Series G n ℂ
  injective : Function.Injective expand
  mem_range : ∀ u, u ∈ LinearMap.range expand ↔
    u ∈ W.differentials 1 ∧ ∀ w ∈ W.fractions, IsIntegral W.ring w → Series.residue (u * w) = 0
  hodge_eq : ∀ v w, hodge W Δ (expand v) (expand w) = ⟪v, w⟫_ℂ
  harmonic : cocycles W Δ →+ V
  principal : AbcNumberFields.Torelli.Principal harmonic.range
  period_eq : ∀ (α : cocycles W Δ) v, period α.1 (expand v) = ⟪harmonic α, v⟫_ℂ
  cup_eq : ∀ α β : cocycles W Δ, cup α.1 β.1 = (⟪harmonic α, harmonic β⟫_ℂ).im

attribute [instance] Jacobian.normed Jacobian.inner Jacobian.finite

theorem HodgeLattice.exists_linearMap {K : Type} [Field K] [Algebra ℂ K] [IsFunctionField ℂ K] {x : K}
    (H : HodgeLattice (surface K)) (hx : Transcendental ℂ x) : ∃ e : H.V →ₗ[ℂ] K, Function.Injective e ∧
      (∀ u, (∃ v, e v = u) ↔ u ∈ sections (canonicalDivisor ℂ x)) ∧ ∀ v, RiemannSurface.form x (e v) = H.form v := by
  choose e he hf using fun v => exists_form_eq hx ((H.mem_range _).1 ⟨v, rfl⟩)
  refine ⟨⟨⟨e, fun v w => RiemannSurface.form_injective hx ?_⟩, fun c v => RiemannSurface.form_injective hx ?_⟩,
    fun v w (h : e v = e w) => ext_inner_left ℂ fun z => ?_, fun u => ⟨?_, fun hu => ?_⟩, hf⟩
  · rw [hf, map_add, ← hf, ← hf]
    exact ((formMap x).map_add ⟨_, he v⟩ ⟨_, he w⟩).symm
  · dsimp only [RingHom.id_apply]
    rw [hf, map_smul, ← hf]
    exact ((formMap x).map_smul c ⟨_, he v⟩).symm
  · simp only [H.inner_eq, ← hf, h]
  · rintro ⟨v, rfl⟩
    exact he v
  · exact ((H.mem_range _).2 (holAt_form hu)).imp fun v hv => RiemannSurface.form_injective hx ((hf v).trans hv)

open AbcNumberFields.Torelli in
theorem principal_pi {ι : Type} [Fintype ι] {V : ι → Type} [∀ i, NormedAddCommGroup (V i)]
    [∀ i, InnerProductSpace ℂ (V i)] {Λ : ∀ i, AddSubgroup (V i)} (h : ∀ i, Principal (Λ i))
    {L : AddSubgroup (PiLp 2 V)} (hL : ∀ v, v ∈ L ↔ ∀ i, v i ∈ Λ i) : Principal L := by
  classical
  have (i : ι) := (h i).1
  have sum (v w : PiLp 2 V) : sy v w = ∑ i, sy (v i) (w i) := by simp [sy, PiLp.inner_apply]
  refine ⟨.of_continuous_injective (f := fun (v : L) i => (⟨v.1 i, (hL _).1 v.2 i⟩ : Λ i)) (by fun_prop)
    fun v w e => Subtype.ext (PiLp.ext fun i => congrArg Subtype.val (congrFun e i)),
    fun v => ⟨fun hv w hw => ?_, fun hv => (hL v).2 fun i => ((h i).2 _).2 fun w hw => ?_⟩⟩
  · choose m hm using fun i => ((h i).2 _).1 ((hL v).1 hv i) _ ((hL w).1 hw i)
    exact ⟨∑ i, m i, by simp [sum, hm]⟩
  · have := hv (WithLp.toLp 2 (Pi.single i w)) ((hL _).2 fun l => by
      rcases eq_or_ne l i with rfl | hl
      · simpa using hw
      · simp [hl])
    rw [sum, Finset.sum_eq_single i (fun l _ hl => by simp [sy, hl]) (by simp)] at this
    simpa using this

namespace Normalisation
open Nodal (Coordinate Gluing Component IsFunctionRing)
variable {E : Type} [CommRing E] [Algebra ℂ E] [IsFunctionRing ℂ E] [MulSemiringAction G E]
  [SMulCommClass G ℂ E] {j : Coordinate ℂ G n E} {Y : Gluing ℂ E}

theorem nonempty_jacobian (h : Y.Models j W Δ) : Nonempty (Jacobian W Δ) := by
  obtain ⟨A, hA, hmem⟩ := exists_atlas h (fun c : Component ℂ E => c.restrict) Nodal.exists_restrict_eq
    IsFunctionRing.eq_zero
  have H (c : Component ℂ E) := (nonempty_hodgeLattice (surface c.F)).some
  choose e inj range hform using fun c => (H c).exists_linearMap (j.isNonconstant c)
  obtain ⟨L, hL⟩ : ∃ L : PiLp 2 (fun c => (H c).V) →ₗ[ℂ] E, ∀ v c, c.restrict (L v) = e c (v c) := by
    choose L hL using fun v : PiLp 2 (fun c => (H c).V) => Nodal.exists_restrict_eq fun c => e c (v c)
    refine ⟨⟨⟨L, fun _ _ => ?_⟩, fun _ _ => ?_⟩, hL⟩ <;> exact Nodal.ext_restrict ℂ fun c => by simp [hL]
  have hol (v) (c : Component ℂ E) := (range c _).1 ⟨_, (hL v c).symm⟩
  have mem (v) := hmem _ (hol v)
  have res (v c) : A.restrict c ⟨_, mem v⟩ = c.restrict (L v) := by rw [hA, lift_expand]
  have per {α b} (hb : A.Matches α b) (v) :
      period α (j.expand (L v)) = ⟪WithLp.toLp 2 fun c => (H c).harmonic (b c), v⟫_ℂ := by
    refine (hb.period_eq ⟨_, mem v⟩).trans ?_
    simp only [res, hL, hform, PiLp.inner_apply, fun c => (H c).period_eq _ _ (hb.unit c)]
  choose b hb using fun α : cocycles W Δ => A.exists_units α.2
  refine ⟨{
    V := PiLp 2 fun c => (H c).V
    expand := j.expand.toLinearMap ∘ₗ L
    injective := j.injective.comp fun v w hv => PiLp.ext fun c => inj c (by rw [← hL, ← hL]; exact congrArg _ hv)
    mem_range := fun u => ⟨?_, fun hu => ?_⟩
    hodge_eq := fun v w => ?_
    harmonic := .mk' (fun α => WithLp.toLp 2 fun c => (H c).harmonic (b α c)) fun α β =>
      ext_inner_right ℂ fun v => by
        rw [inner_add_left, ← per (hb _), ← per (hb _), ← per (hb _)]
        exact (hb α).period_add (hb β) ⟨_, mem v⟩
    principal := principal_pi (fun c => (H c).principal) fun v => ⟨?_, fun hv => ?_⟩
    period_eq := fun α => per (hb α)
    cup_eq := fun α β => ?_ }⟩
  · rintro ⟨v, rfl⟩
    exact (forall_mem_stalk_iff h).1 fun P => hol v P.component P.place
  · obtain ⟨f, rfl⟩ : u ∈ j.expand.range := h.range_eq ▸ W.dualizing_le_fractions (by simpa using hu.1.1)
    choose v hv using fun c => (range c (c.restrict f)).2 fun P => (forall_mem_stalk_iff h).2 hu ⟨c, P⟩
    exact ⟨WithLp.toLp 2 v, congrArg j.expand (Nodal.ext_restrict ℂ fun c => (hL _ c).trans (hv c))⟩
  · refine (A.hodge_eq (u := ⟨_, mem v⟩) (u' := ⟨_, mem w⟩) (by simpa only [res] using hol v)
      (by simpa only [res] using hol w)).trans ?_
    simp only [res, hL, hform, PiLp.inner_apply, HodgeLattice.inner_eq]
  · rintro ⟨α, rfl⟩ c
    exact (H c).harmonic_mem _ _ ((hb α).unit c)
  · choose a ha hav using fun c => (H c).exists_unit _ (Filter.mem_cofinite.1 (A.cofinite_mem c)) _ (hv c)
    obtain ⟨α, hα, hαa⟩ := A.exists_cocycle ha
    refine ⟨⟨α, hα⟩, ext_inner_right ℂ fun w => (per (hb ⟨α, hα⟩) w).symm.trans ((per hαa w).trans ?_)⟩
    simp only [hav]
  · rw [(hb α).cup_eq (hb β)]
    simp only [fun c => (H c).cup_eq _ _ _ ((hb α).unit c) ((hb β).unit c), ← Finset.mul_sum]
    simp [PiLp.inner_apply]

theorem exists_deriv_eq (h : Y.Models j W Δ) (u u' : etaleRing W Δ)
    (hu : ∀ α ∈ cocycles W Δ, period α u = period α u') : ∃ f ∈ W.fractions, Series.deriv f = u - u' := by
  classical
  obtain ⟨A, hA, -⟩ := exists_atlas h (fun c : Component ℂ E => c.restrict) Nodal.exists_restrict_eq
    IsFunctionRing.eq_zero
  have key (c : Component ℂ E) : ∃ f, Rigidity.derivative ℂ (c.restrict j.x) f = A.restrict c (u - u') := by
    by_cases h₀ : A.restrict c (u - u') = 0
    · exact ⟨0, by rw [h₀, map_zero]⟩
    obtain ⟨f, hf, hd⟩ := exists_del_eq (surface c.F) (Filter.mem_cofinite.1 (A.cofinite_mem c))
      (isDiv_form (j.isNonconstant c) h₀).1
      (fun P hP => Families.holAt_form_of_mem (not_not.1 hP).1 (A.mem (not_not.1 hP) _)) fun a ha => by
        obtain ⟨α, hα, hm⟩ := A.exists_cocycle (b := Function.update (fun _ _ => 1) c a) fun l => by
          rcases eq_or_ne l c with rfl | hl
          · simpa using ha
          · simpa [hl] using IsTestUnit.one
        have := hm.period_eq (u - u')
        rw [hm.period_sub, hu α hα, sub_self, Finset.sum_eq_single c (fun l _ hl => by
          have z (P) := IsTestUnit.log_eq_zero (S := surface l.F) (a := fun _ => 1) (P := P) (by simp)
          simp [hl, unitPeriod, z, AbcNumberFields.Torelli.Surf.int_zero]) (by simp), Function.update_self] at this
        exact this.symm
    obtain ⟨w, hw⟩ := exists_eval_eq hf
    refine ⟨w, eq_of_frequently_eval_eq (k := ℂ) (Filter.Eventually.frequently ?_)⟩
    filter_upwards [hd, hw, A.cofinite_mem c, eventually_cofinite_mem ℂ w,
      eventually_cofinite_mem ℂ (Rigidity.derivative ℂ (c.restrict j.x) w)] with P h₁ h₂ hP h₃ h₄
    refine mul_right_cancel₀ (A.form_coord_ne_zero_of_mem_etaleLocus hP) ?_
    rw [← form_eq_mul hP.1 h₄, ← form_eq_mul hP.1 (A.mem hP _), ← h₁, ← one_mul (Rigidity.derivative ℂ _ w),
      form_mul_derivative (j.isNonconstant c), ← del_eval h₃]
    exact AbcNumberFields.Torelli.Surf.del_congr
      (eventuallyEq_nhds_of_eventuallyEq_nhdsNE (hw.filter_mono (nhdsNE_le_cofinite P)) h₂)
  choose a ha using key
  obtain ⟨f, hf⟩ := Nodal.exists_restrict_eq a
  refine ⟨j.expand f, h.range_eq ▸ ⟨f, rfl⟩, ?_⟩
  rw [← j.expand_derivation, show Nodal.derivation ℂ j.x f = lift h (u - u') from
    Nodal.ext_restrict ℂ fun c => by rw [Nodal.restrict_derivation, hf, ha, hA], expand_lift]
  rfl

theorem exists_models (hW : W.IsStable g Δ) :
    ∃ (j : Coordinate ℂ G n W.fractions) (Y : Gluing ℂ W.fractions), Y.Models j W Δ := by
  obtain ⟨j, hj⟩ := W.exists_coordinate W.fractions.val Subtype.val_injective (fun _ _ => rfl) W.fractions.range_val
  obtain ⟨Y, h, -⟩ := hW.exists_models j (hj ▸ W.fractions.range_val)
  exact ⟨j, Y, h⟩

end Normalisation

theorem nonempty_jacobian (hW : W.IsStable g Δ) : Nonempty (Jacobian W Δ) := by
  obtain ⟨j, Y, h⟩ := Normalisation.exists_models hW
  exact Normalisation.nonempty_jacobian h

theorem exists_deriv_eq (hW : W.IsStable g Δ) {u u' : Series G n ℂ} (hu : u ∈ etaleRing W Δ)
    (hu' : u' ∈ etaleRing W Δ) (h : ∀ α ∈ cocycles W Δ, period α u = period α u') :
    ∃ f ∈ W.fractions, Series.deriv f = u - u' := by
  obtain ⟨j, Y, hY⟩ := Normalisation.exists_models hW
  exact Normalisation.exists_deriv_eq hY ⟨u, hu⟩ ⟨u', hu'⟩ h

variable {C : GaloisCurve ℂ g G} (j : C.Presentation W) {x : C.F}

theorem exists_atlas_of_presentation (hW : W.IsStable g Δ) (hx : j.expand x = coord) :
    ∃ A : Atlas W Δ (fun _ : Unit => C.F) fun _ => x, ∀ v ∈ sections (canonicalDivisor ℂ x),
      ∃ h : j.expand v ∈ etaleRing W Δ, ∀ i, A.restrict i ⟨_, h⟩ = v := by
  obtain ⟨φ, hG, hφ⟩ := j
  have : Nontrivial (Series G n ℂ) := (sheet (A := ℂ) ((1 : G), (⟨0, hW.pos⟩ : Fin n))).domain_nontrivial
  obtain ⟨j, rfl⟩ := W.exists_coordinate φ φ.toRingHom.injective hG hφ
  obtain ⟨Y, h, -⟩ := hW.exists_models j hφ
  obtain rfl : x = j.x := j.injective (hx.trans j.expand_x.symm)
  obtain ⟨A, hA, hmem⟩ := Normalisation.exists_atlas h (fun _ : Unit => AlgHom.id ℂ C.F)
    (fun a => ⟨a (), fun _ => rfl⟩) fun _ hf => hf ()
  exact ⟨A, fun v hv => ⟨hmem v fun _ => hv, fun i => (hA i _).trans (Normalisation.lift_expand h _)⟩⟩

theorem hodge_expand (hW : W.IsStable g Δ) (hx : j.expand x = coord) {v w : C.F}
    (hv : v ∈ sections (canonicalDivisor ℂ x)) (hw : w ∈ sections (canonicalDivisor ℂ x)) :
    hodge W Δ (j.expand w) (j.expand v) = (surface C.F).int fun P => form x v P * conj (form x w P) := by
  obtain ⟨A, hA⟩ := exists_atlas_of_presentation j hW hx
  obtain ⟨mv, ev⟩ := hA v hv
  obtain ⟨mw, ew⟩ := hA w hw
  simpa [ev, ew, mul_comm] using
    A.hodge_eq (u := ⟨_, mw⟩) (u' := ⟨_, mv⟩) (fun _ => by rwa [ew]) fun _ => by rwa [ev]

theorem exists_isAbelMap (hW : W.IsStable g Δ) (hx : j.expand x = coord) {ι : Type} [Fintype ι] {v : ι → C.F}
    (hv : ∀ i, v i ∈ sections (canonicalDivisor ℂ x)) (τ : Matrix ι ι ℂ)
    (h : ∀ α ∈ cocycles W Δ, (fun i => period α (j.expand (v i))) ∈ (periodVector τ).range) :
    ∃ φ, IsAbelMap x v τ φ := by
  obtain ⟨A, hA⟩ := exists_atlas_of_presentation j hW hx
  obtain ⟨H⟩ := nonempty_hodgeLattice (surface C.F)
  choose w hw using fun i => (H.mem_range _).2 (holAt_form (hv i))
  obtain ⟨φ, hφ⟩ := H.exists_abelMap ι w
  refine ⟨φ, fun P => ?_⟩
  obtain ⟨f, h₁, h₂, h₃⟩ := hφ P
  simp only [pt_eq_zero, hw] at h₁ h₂
  refine ⟨f, h₁, h₂, h₃.mono fun Q ⟨l, hl, e⟩ => ?_⟩
  obtain ⟨a, ha, rfl⟩ := H.exists_unit _ (Filter.mem_cofinite.1 (A.cofinite_mem ())) l hl
  obtain ⟨α, hα, hm⟩ := A.exists_cocycle (b := fun _ => a) fun _ => ha
  have (i : ι) : period α (j.expand (v i)) = ⟪H.harmonic a, w i⟫_ℂ := by
    obtain ⟨mv, ev⟩ := hA _ (hv i)
    simpa [ev, ← hw, H.period_eq _ _ ha] using hm.period_eq ⟨_, mv⟩
  rw [← chartAt_apply, e]
  simpa only [this] using h α hα

end MainClauses.AnabelianReciprocity.Forms.Prym.Families
