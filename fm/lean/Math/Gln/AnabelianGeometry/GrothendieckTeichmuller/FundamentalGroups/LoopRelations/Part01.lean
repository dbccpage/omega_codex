import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.LoopLemmas.Cut
import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.GrothendieckTeichmuller.Lemmas
noncomputable section
open Polynomial Filter Topology Set
namespace PadicSections.GrothendieckTeichmullerTheory.X

theorem unitCirclePoint_apply_zero : unitCirclePoint₂ 0 = 1 := by simp [unitCirclePoint₂]
theorem unitCirclePoint_apply_one : unitCirclePoint₂ 1 = 1 := by simp [unitCirclePoint₂]
theorem xa_norm (s : ℝ) : ‖unitCirclePoint₂ s‖ = 1 := by
  have : unitCirclePoint₂ s = Complex.exp ((2 * Real.pi * s : ℝ) * Complex.I) := by
    unfold unitCirclePoint₂; congr 1; push_cast; ring
  rw [this, Complex.norm_exp_ofReal_mul_I]
@[fun_prop] theorem xa_cont : Continuous unitCirclePoint₂ := by unfold unitCirclePoint₂; fun_prop
theorem xa_inv (s : ℝ) : unitCirclePoint₂ (1 - s) = (unitCirclePoint₂ s)⁻¹ := by
  unfold unitCirclePoint₂; push_cast
  rw [mul_sub, mul_one, Complex.exp_sub, Complex.exp_two_pi_mul_I, one_div]

section
variable {Y Y' : Type} [TopologicalSpace Y] [TopologicalSpace Y']
theorem clc_mem_p {x y : Y} (γ : C(unitInterval, Y)) (h0 : γ 0 = x) (h1 : γ 1 = y) : curveClass₂ γ ∈ P x y := by
  subst h0 h1; exact cls_mem _
theorem profinitePathMap_clc_of_apply_eq (f : C(Y, Y')) (γ : C(unitInterval, Y)) (δ : C(unitInterval, Y'))
    (h : ∀ s, f (γ s) = δ s) : profinitePathMap f (curveClass₂ γ) = curveClass₂ δ := by
  unfold curveClass₂; rw [gmap_cls_eq_cls_map]; exact cls_congr _ _ h
theorem xa_cls {x y : Y} (p : Path x y) : cls p = curveClass₂ p.toContinuousMap := cls_congr _ _ fun _ => rfl
theorem xa_const (γ : C(unitInterval, Y)) (x : Y) (h : ∀ s, γ s = x) : curveClass₂ γ = 1 := by
  unfold curveClass₂; rw [cls_congr _ (Path.refl x) h, cls_refl]
theorem xa_rev (γ δ : C(unitInterval, Y)) (h : ∀ s, δ s = γ (unitInterval.symm s)) :
    curveClass₂ δ = (curveClass₂ γ)⁻¹ := by
  unfold curveClass₂; rw [← cls_symm]; exact cls_congr _ _ h
theorem xa_ne [PathConnectedSpace Y] (x y : Y) : ∃ g, g ∈ P x y :=
  ⟨_, cls_mem (PathConnectedSpace.somePath x y)⟩
theorem xa_hom (sq : SquarePathsHomotopic) (F : C(unitInterval × unitInterval, Y)) (l r : C(unitInterval, Y))
    (hl : ∀ s, l s = F (0, s)) (hr : ∀ s, r s = F (1, s)) (x y : Y) (h0 : ∀ h, F (h, 0) = x)
    (h1 : ∀ h, F (h, 1) = y) : curveClass₂ l = curveClass₂ r := by
  have := sq Y F (.const _ x) r (.const _ y) l fun s => ⟨(h0 s).symm, (h1 s).symm, hl s, hr s⟩
  rwa [xa_const (.const _ x) x fun _ => rfl, xa_const (.const _ y) y fun _ => rfl, one_mul, mul_one] at this

theorem xa_ext [PathConnectedSpace Y] (b : Y) : ∃ R : G Y →ₜ* G Y, (∀ g, R g ∈ ProfiniteFundamentalGroup b) ∧
    ∀ x, ∀ π ∈ P b x, ∃ z ∈ ProfiniteFundamentalGroup b, ∀ g ∈ P x x, π⁻¹ * g * π = z⁻¹ * R g * z := by
  choose u hu using fun x => xa_ne b x
  refine ⟨gauge (ContinuousMonoidHom.id _) fun x => (u x)⁻¹, fun g => ?_, fun x π hπ =>
    ⟨(u x)⁻¹ * π, mem_Pi.2 (P.mul (P.inv (hu x)) hπ), fun g hg => ?_⟩⟩
  · set R := gauge (ContinuousMonoidHom.id (G Y)) fun x => (u x)⁻¹
    have hc : IsClosed {g | R g ∈ ProfiniteFundamentalGroup b} :=
      (Subgroup.isClosed_topologicalClosure _).preimage R.continuous
    refine Hat.dense.induction_on g hc fun v => ?_
    have := PresentedGroup.generated_by (pRel Y) ((ProfiniteFundamentalGroup b).comap (R.toMonoidHom.comp Hat.of))
      (fun ⟨x, y, p⟩ => by
        show R (cls p) ∈ ProfiniteFundamentalGroup b
        rw [gauge_P _ _ (cls_mem p), inv_inv]
        exact mem_Pi.2 (P.mul (P.mul (P.inv (hu y)) (cls_mem p)) (hu x))) v
    exact this
  · rw [gauge_P _ _ hg]; simp only [ContinuousMonoidHom.id_toFun, inv_inv]; group
end

theorem xa_fill (b : Base) {I J : Type} [Finite I] (a : PlaneConfiguration I) (c : PlaneConfiguration J) (i : C(PuncturedLine a, PuncturedLine c))
    (hi : ∀ z, (i z).1 = z.1) (x y : PuncturedLine a) : SurjOn (profinitePathMap i) (P x y) (P (i x) (i y)) := by
  have h : ∀ k, ∃ m, a.1 m = c.1 k := fun k => by
    by_contra h
    exact (i ⟨c.1 k, h⟩).2 ⟨k, (hi ⟨c.1 k, h⟩).symm⟩
  choose j hj using h
  have hji : Function.Injective j := fun k l e => c.2 (by rw [← hj, e, hj])
  obtain rfl : c = forgetConfiguration ⟨j, hji⟩ a := Subtype.ext (funext fun k => (hj k).symm)
  obtain rfl : i = fill ⟨j, hji⟩ a := by ext z; exact hi z
  exact (b.fi I J _ a x y).1

section
variable {I A : Type} [CommGroup A] {a : PlaneConfiguration I}
def IsCircleAboutPoint (a : PlaneConfiguration I) (i : I) (γ : C(unitInterval, PuncturedLine a)) : Prop :=
  ∃ η : ℂ, (∀ k, k ≠ i → ‖η‖ < ‖a.1 k - a.1 i‖) ∧ ∀ s, (γ s).1 = a.1 i + η * unitCirclePoint₂ s
def PuncturedLineCurveCondition (a : PlaneConfiguration I) (γ : C(unitInterval, PuncturedLine a)) : Prop :=
  ∃ η : ℂ, (∀ k, ‖a.1 k‖ < ‖η‖) ∧ ∀ s, (γ s).1 = η * unitCirclePoint₂ s
theorem hom_cuspLoop_eq_hom_clc_circle [Finite I] (b : Base) (κ : G (PuncturedLine a) →* A) {i : I} {γ : C(unitInterval, PuncturedLine a)}
    (h : IsCircleAboutPoint a i γ) {x : PuncturedLine a} {g : G (PuncturedLine a)} (hg : IsCuspLoop a i x g) : κ g = κ (curveClass₂ γ) := by
  obtain ⟨η, h1, h2⟩ := h
  have := (b.cn I).2.2 a
  obtain ⟨t, ht⟩ := xa_ne (γ 0) x
  have e0 : (γ 0).1 - a.1 i = η := by simp [h2, unitCirclePoint_apply_zero]
  have e1 : γ 1 = γ 0 := Subtype.ext (by simp [h2, unitCirclePoint_apply_zero, unitCirclePoint_apply_one])
  have hc : IsCuspLoop a i x (t * curveClass₂ γ * t⁻¹) := ⟨γ 0, ⟨γ, rfl, e1⟩, by simpa [e0] using h1,
    fun s => by rw [e0, mul_comm]; exact h2 s, t, ht, by rw [xa_cls]⟩
  obtain ⟨g0, -, h0⟩ := ((b.on I).2 a x).1 i
  obtain ⟨c, -, rfl⟩ := (h0 _).1 hg
  obtain ⟨c', -, e⟩ := (h0 _).1 hc
  have := congrArg κ e
  simpa using this.symm
theorem hom_eq_hom_clc_of_isO [Finite I] (b : Base) (κ : G (PuncturedLine a) →* A) {γ : C(unitInterval, PuncturedLine a)}
    (h : PuncturedLineCurveCondition a γ) {x : PuncturedLine a} {g : G (PuncturedLine a)} (hg : IsO a x g) : κ g = κ (curveClass₂ γ) := by
  obtain ⟨η, h1, h2⟩ := h
  have := (b.cn I).2.2 a
  obtain ⟨t, ht⟩ := xa_ne (γ 0) x
  have e0 : (γ 0).1 = η := by simp [h2, unitCirclePoint_apply_zero]
  have e1 : γ 1 = γ 0 := Subtype.ext (by simp [h2, unitCirclePoint_apply_zero, unitCirclePoint_apply_one])
  have hc : IsO a x (t * curveClass₂ γ * t⁻¹) := ⟨γ 0, ⟨γ, rfl, e1⟩, by simpa [e0] using h1,
    fun s => by rw [e0, mul_comm]; exact h2 s, t, ht, by rw [xa_cls]⟩
  obtain ⟨g0, -, h0⟩ := ((b.on I).2 a x).2.1
  obtain ⟨c, -, rfl⟩ := (h0 _).1 hg
  obtain ⟨c', -, e⟩ := (h0 _).1 hc
  have := congrArg κ e
  simpa using this.symm
theorem xa_prod [Fintype I] (b : Base) (κ : G (PuncturedLine a) →* A) (γ0 : C(unitInterval, PuncturedLine a))
    (γ : I → C(unitInterval, PuncturedLine a)) (h0 : PuncturedLineCurveCondition a γ0) (h : ∀ i, IsCircleAboutPoint a i (γ i)) :
    κ (curveClass₂ γ0) = ∏ i, κ (curveClass₂ (γ i)) := by
  let e := (Fintype.equivFin I).symm
  let a' : PlaneConfiguration (Fin _) := forgetConfiguration e.toEmbedding a
  let i : C(PuncturedLine a', PuncturedLine a) := ⟨fun z => ⟨z.1, fun ⟨k, hk⟩ => z.2 ⟨e.symm k, by
    simpa [a', forgetConfiguration] using hk⟩⟩, by fun_prop⟩
  let κ' := κ.comp (profinitePathMap i).toMonoidHom
  have hk : ∀ δ : C(unitInterval, PuncturedLine a), κ' (curveClass₂ ((fill e.toEmbedding a).comp δ)) = κ (curveClass₂ δ) :=
    fun δ => congrArg κ (profinitePathMap_clc_of_apply_eq i _ δ fun _ => rfl)
  obtain ⟨c, hc, ho, -⟩ := b.fr _ a' (fill _ a (γ0 0))
  obtain ⟨η, h1, h2⟩ := h0
  rw [← hk, ← hom_eq_hom_clc_of_isO b κ' ⟨η, fun k => h1 _, h2⟩ ho, map_list_prod, List.map_ofFn, List.prod_ofFn,
    ← e.prod_comp]
  refine Finset.prod_congr rfl fun k _ => ?_
  obtain ⟨η, h1, h2⟩ := h (e k)
  rw [← hk]
  exact hom_cuspLoop_eq_hom_clc_circle b κ' ⟨η, fun m hm => h1 _ (e.injective.ne hm), h2⟩ (hc k).2
end

end PadicSections.GrothendieckTeichmullerTheory.X
