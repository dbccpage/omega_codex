import Gln.AnabelianGeometry.TeichmullerForms.LGroup.Line.Betti
import Gln.AnabelianGeometry.TeichmullerForms.LGroup.Line.Action
import Gln.AnabelianGeometry.TeichmullerForms.LGroup.Line.Existence

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.HyperbolicCurveLGroup.Line
open Function Polynomial SurfaceGroup Filter Topology Markings
open scoped unitInterval

variable {k Ω : Type} [Field k] [Field Ω] [Algebra k[X] Ω] [Algebra (RatFunc k) Ω]
  [IsScalarTower k[X] (RatFunc k) Ω] [IsAlgClosure (RatFunc k) Ω] [IsAlgClosed k] [CharZero k]
  {k' Ω' : Type} [Field k'] [Field Ω'] [Algebra k'[X] Ω'] [Algebra (RatFunc k') Ω']
  [IsScalarTower k'[X] (RatFunc k') Ω'] [IsAlgClosure (RatFunc k') Ω'] [IsAlgClosed k'] [CharZero k']
  {r : ℕ} {j : k →+* ℂ} {j' : k' →+* ℂ} {S : Fin r → k} {ι : k →+* k'} {J : Ω →+* Ω'}
  {μ ν : (Ω ≃ₐ[RatFunc k] Ω) →ₜ* ProSurface 0 (r + 1)}

set_option linter.unusedSectionVars false

def onIntegral (h : Semilinear ι J) : integralClosure k[X] Ω →+* integralClosure k'[X] Ω' :=
  J.restrict _ _ fun _ hx => IsIntegral.map_of_comp_eq (mapRingHom ι) J (RingHom.ext fun p => (h p).symm) hx

@[simp] theorem coe_onIntegral (h : Semilinear ι J) (f) : (onIntegral h f : Ω') = J f := rfl

@[simp] theorem onIntegral_algebraMap (h : Semilinear ι J) (p : k[X]) :
    onIntegral h (algebraMap _ _ p) = algebraMap _ _ (p.map ι) := Subtype.ext (h p)

theorem onIntegral_smul (h : Semilinear ι J) (γ : Ω' ≃ₐ[RatFunc k'] Ω') (f) :
    onIntegral h (h.restrict γ • f) = γ • onIntegral h f := Subtype.ext (h.apply_restrict γ f)

variable (j S μ) in
structure IsTopological : Prop where
  two_le : 2 ≤ r
  injective : Injective S
  marking : IsMarking (withInfinity S) μ
  betti : ∃ p, IsBetti j S μ p

namespace IsTopological

theorem injective' (T : IsTopological j S μ) : Injective (withInfinity S) :=
  Fin.cons_injective_iff.2 ⟨by simp, (Option.some_injective _).comp T.injective⟩

theorem comp_restrict [RiemannLine] (T : IsTopological (j'.comp ι) S μ) (h : Semilinear ι J) :
    IsTopological j' (ι ∘ S) (μ.comp h.restrict) := by
  refine ⟨T.two_le, ι.injective.comp T.injective, ?_, T.betti.choose_spec.comap (.of_isMarking T.marking)
    h.restrict_surjective (F := fun p => ⟨p.hom.comp (onIntegral h)⟩)
    (Point.continuous_iff.2 fun _ => Point.continuous_hom _) (fun p => by ext; simp [Point.const])
    (by simp [Point.coord]) fun γ p => by ext; simp [← onIntegral_smul]⟩
  convert T.marking.comp_restrict (Nat.succ_le_succ T.two_le) T.injective' h using 1
  exact funext (Fin.cases rfl fun _ => rfl)

theorem fill (T : IsTopological j S μ) {n : ℕ} (hn : 2 ≤ n) (h : n ≤ r) :
    IsTopological j (S ∘ Fin.castLE h) ((hat (fill (Nat.add_le_add_right h 1))).comp μ) := by
  have H := T.marking.fill T.injective' (Nat.add_le_add_right h 1)
  rw [show withInfinity S ∘ Fin.castLE (Nat.add_le_add_right h 1) = withInfinity (S ∘ Fin.castLE h) from
    funext (Fin.cases rfl fun _ => rfl)] at H
  exact ⟨hn, T.injective.comp (Fin.castLE_injective h), H, T.betti.imp fun _ B => B.fill h (.of_isMarking H)⟩

theorem change (T : IsTopological j S μ) {f} (hf : f ∈ PureAut 0 (r + 1)) (d) :
    IsTopological j S ((inn d * hatAut f).hom.comp μ) := by
  have keeps (i) := (mapsCusp_innerAut d i).mul (mapsCusp_hatAut (hf i))
  refine ⟨T.two_le, T.injective, ?_, ?_⟩
  · generalize inn d * hatAut f = α at keeps
    refine ⟨(EquivLike.surjective α).comp T.marking.surjective,
      (μ.1.ker_comp_of_injective α.hom.1 (EquivLike.injective α)).trans T.marking.ker, fun i V hV => ?_⟩
    obtain ⟨x, hx⟩ := T.marking.cusp i V hV
    refine ((keeps i).mul (mapsCusp_innerAut x i)).imp fun y => .trans ((Set.image_comp α μ _).trans ?_)
    rw [hx, ← Set.image_comp]
    rfl
  · obtain ⟨p, B⟩ := T.betti
    obtain ⟨δ, rfl⟩ := (EquivLike.surjective (hatAut f)).comp T.marking.surjective d
    exact ⟨δ⁻¹ • p, IsBetti.conj (μ := (hatAut f).hom.comp μ) (δ := δ) (by simpa using B.mappingClass hf)⟩

theorem compare (T : IsTopological j S μ) (T' : IsTopological j S ν) :
    ∃ f ∈ PureAut 0 (r + 1), ∃ d, ν = (inn d * hatAut f).hom.comp μ := by
  have : IsGalois (RatFunc k) Ω := {}
  obtain ⟨F, hF⟩ : ∃ F : ProSurface 0 (r + 1) →* ProSurface 0 (r + 1), F ∘ μ = ν :=
    ⟨μ.1.liftOfSurjective T.marking.surjective ⟨ν.1, (T.marking.ker.trans T'.marking.ker.symm).le⟩,
      funext (μ.1.liftOfRightInverse_comp_apply _ _ _)⟩
  have hc : Continuous F := ((map_continuous μ).isClosedMap.isQuotientMap (map_continuous μ)
    T.marking.surjective).continuous_iff.2 (hF ▸ map_continuous ν)
  have hs : Surjective F := .of_comp (g := μ) (hF ▸ T'.marking.surjective)
  obtain ⟨α, rfl⟩ : ∃ α : Aut _, α.hom.comp μ = ν :=
    ⟨.ofBijective ⟨F, hc⟩ ⟨Completion.injective_of_surjective _ hs, hs⟩, DFunLike.coe_injective hF⟩
  obtain ⟨f, hf, e⟩ := T.betti.choose_spec.exists_mappingClass (.of_isMarking T.marking) η_injective T'.betti.choose_spec
  obtain ⟨d, rfl⟩ := outer_eq_outer.1 e
  exact ⟨f, hf, d, rfl⟩

theorem exists_acts (T : IsTopological j S μ) {τ : k ≃+* k} {e : Ω ≃+* Ω}
    (he : Semilinear (τ : k →+* k) (e : Ω →+* Ω)) (h : ∀ i, τ (S i) ∈ Set.range S) :
    ∃ α, Acts μ τ e α ∧ PermutesCusps α ∧ MapsCusp α 0 0 ∧ ∀ i, τ (S i) = S i → MapsCusp α i.succ i.succ := by
  have : ∀ i, ∃ n, (withInfinity S i).map τ = withInfinity S n :=
    Fin.cases ⟨0, rfl⟩ fun i => ⟨(h i).choose.succ, congrArg some (h i).choose_spec.symm⟩
  choose π hπ using this
  obtain ⟨α, hc, hα⟩ := T.marking.exists_aut he (.ofBijective π (Finite.injective_iff_bijective.1
    fun x y e => T.injective' (Option.map_injective τ.injective (by rw [hπ, hπ, e])))) hπ
  have fixed (i) (hi : (withInfinity S i).map τ = withInfinity S i) : MapsCusp α i i := by
    simpa [T.injective' ((hπ i).symm.trans hi)] using hc i
  exact ⟨α, ⟨he, hα⟩, ⟨_, hc⟩, fixed 0 rfl, fun i hi => fixed _ (congrArg some hi)⟩

end IsTopological

end MainClauses.AnabelianReciprocity.Forms.HyperbolicCurveLGroup.Line
