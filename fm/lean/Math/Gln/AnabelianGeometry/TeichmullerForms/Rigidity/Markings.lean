import Gln.AnabelianGeometry.TeichmullerForms.Rigidity.Frames
import Gln.AnabelianGeometry.TeichmullerForms.Rigidity.SurfaceGroups
import Gln.AnabelianGeometry.TeichmullerForms.Rigidity.Unramified

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms
open Rigidity
open scoped Pointwise

class Rigidity.RiemannExistence : Prop where
  exists_presentation (k F Ω : Type) [Field k] [IsAlgClosed k] [CharZero k] [Field F] [Algebra k F]
    [IsFunctionField k F] [Field Ω] [Algebra k Ω] [Algebra F Ω] [IsScalarTower k F Ω] [IsAlgClosure F Ω] :
    ∃ (G : ProfiniteGrp.{0}) (ρ : (Ω ≃ₐ[F] Ω) →ₜ* G) (a b : Fin (genus k F) → G),
      Function.Surjective ρ ∧ AnabelianReciprocityLaw.IsSurfacePresentation a b ![] ∧
      ρ.toMonoidHom.ker = (⨆ w : Place k Ω, MulAction.stabilizer (Ω ≃ₐ[F] Ω) w.ring).topologicalClosure

variable {p g : ℕ} {P : ProfiniteGrp.{0}}

namespace MarkedCurve

instance instIsFunctionFieldQbarSubtypeEMemIntermediateFieldFCover (X : MarkedCurve g P) (N : OpenSubgroup P) : IsFunctionField Qbar (X.cover N.toSubgroup) :=
  .of_finite Qbar X.F _

theorem isUnramifiedCover (X : MarkedCurve g P) : IsUnramifiedCover Qbar X.F X.E :=
  let ⟨ψ, hψ⟩ := X.exists_galoisEquiv
  killsInertia_of_mulEquiv ψ.toMulEquiv hψ fun w γ h => by
    simp [X.unramified w.ring w.ne_top w.algebraMap_mem γ h]

theorem isProPGroup (hP : IsProSurfaceGroup p g P) (X : MarkedCurve g P) :
    IsProPGroup p (X.E ≃ₐ[X.F] X.E) :=
  let ⟨ψ, _⟩ := X.exists_galoisEquiv
  .of_surjective hP.1 ψ ψ.surjective

theorem ramificationIndex_cover (X : MarkedCurve g P) (N : OpenSubgroup P)
    (w : Place Qbar (X.cover N.toSubgroup)) : w.ramificationIndex (IsScalarTower.toAlgHom Qbar X.F _) = 1 :=
  X.isUnramifiedCover.ramificationIndex_eq_one _ w

theorem genus_cover (X : MarkedCurve g P) (N : OpenSubgroup P) :
    (Rigidity.genus Qbar (X.cover N.toSubgroup) : ℤ) - 1 = N.index * (g - 1) := by
  obtain ⟨R, hR, h⟩ := riemannHurwitz Qbar X.F (X.cover N.toSubgroup)
  obtain rfl : R = 0 := by ext w; simp [hR, X.ramificationIndex_cover]
  rw [X.finrank_cover, X.genus_eq, map_zero] at h
  linarith

end MarkedCurve

variable [RiemannExistence]

theorem Rigidity.exists_fundamentalGroup (k F : Type) [Field k] [IsAlgClosed k] [CharZero k] [Field F]
    [Algebra k F] [IsFunctionField k F] :
    ∃ (G : ProfiniteGrp.{0}) (ρ : AnabelianReciprocityLaw.GaloisGroup F →ₜ* G) (a b : Fin (genus k F) → G),
      Function.Surjective ρ ∧ AnabelianReciprocityLaw.IsSurfacePresentation a b ![] ∧ KillsInertia k ρ ∧
      ∀ (Q : Type) [Group Q] [TopologicalSpace Q] [T1Space Q] (f : AnabelianReciprocityLaw.GaloisGroup F →ₜ* Q),
        KillsInertia k f → ∃ f' : G →ₜ* Q, f'.comp ρ = f := by
  have := Algebra.charZero_of_charZero k F
  obtain ⟨G, ρ, a, b, hρ, hab, hker⟩ := RiemannExistence.exists_presentation k F (AlgebraicClosure F)
  exact ⟨G, ρ, a, b, hρ, hab,
    fun w σ h => hker.ge (Subgroup.le_topologicalClosure _ (Subgroup.mem_iSup_of_mem w h)),
    fun Q _ _ _ f hf => exists_factor_of_ker_le hρ f <| hker.trans_le <|
      Subgroup.topologicalClosure_minimal (t := f.toMonoidHom.ker) _ (iSup_le hf)
        (isClosed_singleton.preimage (map_continuous f))⟩

theorem Curve.exists_proPFundamentalGroup (hP : IsProSurfaceGroup p g P) (C : Curve g) :
    ∃ π : AnabelianReciprocityLaw.GaloisGroup C.F →ₜ* P, Function.Surjective π ∧ KillsInertia Qbar π ∧
      ∀ Q : ProfiniteGrp.{0}, IsProPGroup p Q → ∀ f : AnabelianReciprocityLaw.GaloisGroup C.F →ₜ* Q,
        KillsInertia Qbar f → ∃ f' : P →ₜ* Q, f'.comp π = f := by
  obtain ⟨G, ρ, a, b, hρ, hab, inertia, factor⟩ := exists_fundamentalGroup Qbar C.F
  rw [← C.genus_eq] at hP
  obtain ⟨π, hπ, maximal⟩ := (IsProPresentation.of_isSurfacePresentation p hab).exists_maximalQuotient hP
  refine ⟨π.comp ρ, hπ.comp hρ, fun w σ h => by simp [inertia w σ h], fun Q hQ f hf => ?_⟩
  obtain ⟨f, rfl⟩ := factor Q f hf
  obtain ⟨f, rfl⟩ := maximal Q hQ f
  exact ⟨f, rfl⟩

theorem Rigidity.exists_generators_of_unramified (k F E G : Type) [Field k] [IsAlgClosed k] [CharZero k]
    [Field F] [Algebra k F] [IsFunctionField k F] [Field E] [Algebra k E] [Algebra F E]
    [IsScalarTower k F E] [Group G] [Finite G] [MulSemiringAction G E] [IsGaloisGroup G F E]
    {Q : Type} [Group Q] (f : G →* Q) (hf : Function.Surjective f)
    (h : ∀ (w : Place k E) (γ : G), γ • w.ring = w.ring → f γ = 1) :
    ∃ a b : Fin (genus k F) → Q, AnabelianReciprocityLaw.surfaceWord a b ![] = 1 ∧
      Subgroup.closure (Set.range a ∪ Set.range b) = ⊤ := by
  have := IsGaloisGroup.isGalois G F E
  have := IsGaloisGroup.finiteDimensional G F E
  have := Finite.of_surjective f hf
  let _ : TopologicalSpace Q := ⊥
  have : DiscreteTopology Q := ⟨rfl⟩
  obtain ⟨Γ, ρ, a, b, -, hab, -, factor⟩ := exists_fundamentalGroup k F
  obtain ⟨r, hr, -, inertia⟩ := exists_galoisRestriction k (IsAlgClosed.lift : E →ₐ[F] AlgebraicClosure F)
  let ψ := IsGaloisGroup.mulEquivAlgEquiv G F E
  let φ : (E ≃ₐ[F] E) →ₜ* Q := ⟨f.comp ψ.symm.toMonoidHom, continuous_of_discreteTopology⟩
  obtain ⟨f', hf'⟩ := factor Q (φ.comp r) <| inertia (f ∘ ψ.symm) <|
    killsInertia_of_mulEquiv ψ (fun _ _ => rfl) (by simpa using h)
  refine ⟨_, _, surfaceWord_comp_eq_one hab.1 f'.toMonoidHom, eq_top_iff.2 fun x _ => ?_⟩
  obtain ⟨σ, rfl⟩ : ∃ σ, f'.comp ρ σ = x := hf' ▸ (hf.comp ψ.symm.surjective).comp hr x
  exact (IsProPresentation.of_isSurfacePresentation _ hab).mem_closure IsPGroup.card
    ((IsLocallyConstant.iff_continuous _).2 (map_continuous f')) (ρ σ)

theorem Curve.exists_marking (hP : IsProSurfaceGroup p g P) (C : Curve g) :
    ∃ X : MarkedCurve g P, X.toCurve = C := by
  have := Algebra.charZero_of_charZero Qbar C.F
  obtain ⟨π, hπ, inertia, -⟩ := C.exists_proPFundamentalGroup hP
  let H : ClosedSubgroup (AnabelianReciprocityLaw.GaloisGroup C.F) :=
    ⟨π.toMonoidHom.ker, isClosed_singleton.preimage (map_continuous π)⟩
  have : H.Normal := π.toMonoidHom.normal_ker
  let E := IntermediateField.fixedField H.1
  have hker : (AlgEquiv.restrictNormalHom E).ker = H.1 :=
    E.restrictNormalHom_ker.trans (InfiniteGalois.fixingSubgroup_fixedField H)
  obtain ⟨ψ, hψ⟩ := exists_factor_of_ker_le hπ ⟨_, InfiniteGalois.restrictNormalHom_continuous E⟩ hker.ge
  replace hψ : ∀ σ, ψ (π σ) = AlgEquiv.restrictNormalHom E σ := DFunLike.congr_fun hψ
  have injective : ∀ γ, ψ γ = 1 → γ = 1 := hπ.forall.2 fun σ h => hker.le ((hψ σ).symm.trans h)
  have surjective : Function.Surjective ψ :=
    (AlgEquiv.restrictNormalHom_surjective _).forall.2 fun σ => ⟨_, hψ σ⟩
  have unramified : IsUnramifiedCover Qbar C.F E :=
    isUnramifiedCover_of_fixed E fun w σ h _ hy => hy ⟨σ, inertia w σ h⟩
  let _ : MulSemiringAction P E := .compHom E ψ.toMonoidHom
  have : IsGaloisGroup P C.F E :=
    .of_mulEquiv (.ofBijective ψ ⟨(injective_iff_map_eq_one ψ).2 injective, surjective⟩) fun _ _ => rfl
  exact ⟨⟨C, E, fun y => (stabilizer_isOpen_of_isIntegral y).preimage (map_continuous ψ),
    fun V hV hc γ h => injective γ (unramified ⟨V, hV, hc⟩ (ψ γ) h)⟩, rfl⟩

namespace MarkedCurve

theorem nonempty_algHom_of_isProPGroup (hP : IsProSurfaceGroup p g P) (X : MarkedCurve g P) (L : Type)
    [Field L] [Algebra Qbar L] [Algebra X.F L] [IsScalarTower Qbar X.F L] [IsGalois X.F L]
    (hL : IsProPGroup p (L ≃ₐ[X.F] L)) (h : IsUnramifiedCover Qbar X.F L) :
    Nonempty (L →ₐ[X.F] X.E) := by
  have := Algebra.charZero_of_charZero Qbar X.F
  obtain ⟨π, -, -, factor⟩ := X.exists_proPFundamentalGroup hP
  let i : X.E →ₐ[X.F] AlgebraicClosure X.F := IsAlgClosed.lift
  let j : L →ₐ[X.F] AlgebraicClosure X.F := IsAlgClosed.lift
  obtain ⟨r, onto, hi, hr⟩ := exists_galoisRestriction Qbar i
  obtain ⟨s, -, hj, hs⟩ := exists_galoisRestriction Qbar j
  obtain ⟨r, rfl⟩ := factor (.of _) (X.isProPGroup hP) r (hr _ X.isUnramifiedCover)
  obtain ⟨s, rfl⟩ := factor (.of _) hL s (hs _ h)
  obtain ⟨ψ, -⟩ := X.exists_galoisEquiv
  have injective : Function.Injective r := .of_comp (f := ψ.symm) <| hP.injective_of_surjective hP
    (.comp ⟨ψ.symm.toMonoidHom, ψ.symm.continuous⟩ r)
    (ψ.symm.surjective.comp (.of_comp (g := π) onto))
  have le (y : L) : j y ∈ i.fieldRange := by
    refine (InfiniteGalois.fixedField_fixingSubgroup _).le fun ⟨σ, hσ⟩ => ?_
    have : π σ = 1 := (map_eq_one_iff r injective).1 <|
      AlgEquiv.ext fun x => i.injective ((hi σ x).trans (hσ ⟨_, x, rfl⟩))
    simpa [this] using (hj σ y).symm
  exact ⟨(AlgEquiv.ofInjectiveField i).symm.toAlgHom.comp (j.codRestrict i.range le)⟩

theorem nonempty_algHom (hP : IsProSurfaceGroup p g P) (X : MarkedCurve g P) (L G : Type) [Field L]
    [Algebra Qbar L] [Algebra X.F L] [IsScalarTower Qbar X.F L] [Group G] [Finite G]
    [MulSemiringAction G L] [IsGaloisGroup G X.F L] (hG : IsPGroup p G)
    (h : ∀ (w : Place Qbar L) (γ : G), γ • w.ring = w.ring → γ = 1) : Nonempty (L →ₐ[X.F] X.E) :=
  have := IsGaloisGroup.isGalois G X.F L
  let ψ := IsGaloisGroup.mulEquivAlgEquiv G X.F L
  X.nonempty_algHom_of_isProPGroup hP L (fun _ => (hG.of_equiv ψ).to_quotient _)
    (killsInertia_of_mulEquiv ψ (fun _ _ => rfl) (by simpa using h))

theorem exists_ringHom_over (hP : IsProSurfaceGroup p g P) (X Y : MarkedCurve g P) (e : X.F ≃+* Y.F) :
    ∃ f : X.E →+* Y.E, ∀ y, f (algebraMap X.F _ y) = algebraMap Y.F _ (e y) := by
  obtain ⟨σ, hσ, -⟩ := Curve.existsUnique_constants e
  let _ : Algebra X.F Y.E := ((algebraMap Y.F Y.E).comp e.toRingHom).toAlgebra
  have : IsGaloisGroup P X.F Y.E := .of_ringEquiv P Y.F X.F Y.E e.symm fun y => by
    simp [RingHom.algebraMap_toAlgebra]
  let Z : MarkedCurve g P := ⟨X.toCurve, Y.E, Y.isOpen, fun V hV hc =>
    Y.unramified V hV (σ.surjective.forall.2 fun c => hσ c ▸ hc c)⟩
  let _ : Algebra Z.F X.E := X.coverAlgebra
  have : IsScalarTower Qbar Z.F X.E := X.isScalarTower
  have : IsGalois Z.F X.E := X.isGalois
  obtain ⟨f⟩ := Z.nonempty_algHom_of_isProPGroup hP X.E (X.isProPGroup hP) X.isUnramifiedCover
  exact ⟨f.toRingHom, f.commutes⟩

theorem exists_induces (hP : IsProSurfaceGroup p g P) (X Y : MarkedCurve g P) (e : X.F ≃+* Y.F) :
    ∃ α σ, X.Induces Y e α σ := by
  obtain ⟨σ, hσ, -⟩ := Curve.existsUnique_constants e
  obtain ⟨f, hf⟩ := exists_ringHom_over hP X Y e
  obtain ⟨f', hf'⟩ := exists_ringHom_over hP Y X e.symm
  have : Function.Bijective (f ∘ f') :=
    Algebra.IsAlgebraic.algHom_bijective (K := Y.F) ⟨f.comp f', by simp [hf, hf']⟩
  let ε : X.E ≃+* Y.E := .ofBijective f ⟨f.injective, this.2.of_comp⟩
  obtain ⟨α, hα⟩ := exists_equivariant (e := e) ε hf
  exact ⟨α, σ, hσ, ε, hf, hα⟩

end MarkedCurve
end MainClauses.AnabelianReciprocity.Forms
