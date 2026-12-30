import Gln.AnabelianGeometry.ReciprocityLaw.Layers.RiemannExistence
import Gln.AnabelianGeometry.ReciprocityLaw.HodgeTateWeights.CurvePlaceFields
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroup.Defs

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Local.Ascent
open AbsoluteGrothendieck.ResiduesAndForms.C
open AbsoluteGrothendieck.ClassGroupPTorsion (GaM)
open AbsoluteGrothendieck.CurveSurfaceGroup (Ine)
open ProPGrothendieck.CurvesBelowTowersStatements (GeometricFunctionField geometricFunctionFieldInclusion)

theorem exists_ratFunc {κ k : Type} [Field κ] [Field k] [CharZero k] [IsAlgClosed k] (φ : κ ≃+* k)
    {M : Type} [Field M] [Algebra k M] {g : ℕ} (h : ProPGrothendieck.IsFunctionFieldOfGenus k M g) :
    ∃ (_ : Algebra κ M) (_ : Algebra (RatFunc κ) M), FiniteDimensional (RatFunc κ) M ∧
      IsScalarTower κ (RatFunc κ) M ∧ ∀ c, algebraMap κ M c = algebraMap k M (φ c) := by
  obtain ⟨_, _, _, -⟩ := h
  let ψ : RatFunc κ ≃+* RatFunc k := IsFractionRing.ringEquivOfRingEquiv (Polynomial.mapEquiv φ)
  have hψ (c : κ) : ψ (algebraMap κ _ c) = algebraMap k _ (φ c) := by
    rw [IsScalarTower.algebraMap_apply κ (Polynomial κ) (RatFunc κ),
      IsFractionRing.ringEquivOfRingEquiv_algebraMap]
    simp
  let A : Algebra κ M := ((algebraMap k M).comp φ.toRingHom).toAlgebra
  let B : Algebra (RatFunc κ) M := ((algebraMap (RatFunc k) M).comp ψ.toRingHom).toAlgebra
  refine ⟨A, B, Module.Finite.of_equiv_equiv ψ.symm (RingEquiv.refl M) (RingHom.ext fun u => ?_),
    IsScalarTower.of_algebraMap_eq fun c => ?_, fun _ => rfl⟩
  · exact congrArg (algebraMap (RatFunc k) M) (ψ.apply_symm_apply u)
  · exact (IsScalarTower.algebraMap_apply k (RatFunc k) M (φ c)).trans
      (congrArg (algebraMap (RatFunc k) M) (hψ c).symm)

theorem nonempty_equiv_algebraicClosure (M Ω : Type) [Field M] [Field Ω] [Algebra M Ω] [IsAlgClosed Ω]
    (h : Algebra.IsAlgebraic M Ω) : Nonempty (AlgebraicClosure M ≃ₐ[M] Ω) :=
  have : IsAlgClosure M Ω := ⟨inferInstance, h⟩
  ⟨IsAlgClosure.equiv M _ _⟩

variable {L κ : Type} [Field L] [Field κ] (C : FieldCurve L) (θ : κ →+* C.Ω)

structure GeometricField (M : Type) [Field M] [Algebra κ M] where
  e : AlgebraicClosure M ≃+* C.Ω
  constants : ∀ c, e (algebraMap M _ (algebraMap κ M c)) = θ c
  r : GaM M →* C.Ω ≃ₐ[C.F] C.Ω
  continuous : Continuous r
  apply : ∀ δ z, r δ (e z) = e (δ z)
  mem_geometric : ∀ s, s ∈ C.geometric ↔ ∃ δ, r δ = s
  mem_places : ∀ W : ValuationSubring C.Ω, W ∈ C.places ↔
    ∃ V : Res.Place κ M, (W.comap e.toRingHom).comap (algebraMap M _) = V.1
  mem_inertia : ∀ W ∈ C.places, ∀ δ, r δ ∈ C.inertia W ↔ ∀ z, z ∈ W ↔ r δ z ∈ W
  S : Finset (Res.Place κ M)
  mem_S : ∀ (W : ValuationSubring C.Ω) (V : Res.Place κ M),
    (W.comap e.toRingHom).comap (algebraMap M _) = V.1 →
      (V ∈ S ↔ W.comap (algebraMap C.F C.Ω) ∈ C.cusps)

theorem exists_geometricField [CharZero L] (hθ : ∀ x, IsAlgebraic L x ↔ ∃ c, θ c = x) :
    ∃ (M : Type) (_ : Field M) (_ : Algebra κ M) (_ : Algebra (RatFunc κ) M),
      FiniteDimensional (RatFunc κ) M ∧ IsScalarTower κ (RatFunc κ) M ∧
        Nonempty (GeometricField C θ M) := by
  have : IsAlgClosed (algebraicClosure L C.Ω) := IsAlgClosure.isAlgClosed L
  obtain ⟨φ, hφ⟩ : ∃ φ : κ ≃+* algebraicClosure L C.Ω, ∀ c, (φ c).1 = θ c :=
    ⟨.ofBijective (θ.codRestrict (algebraicClosure L C.Ω) fun c =>
      mem_algebraicClosure_iff.2 ((hθ _).2 ⟨c, rfl⟩)) ⟨RingHom.injective _, fun x =>
        ((hθ _).1 (mem_algebraicClosure_iff.1 x.2)).imp fun _ h => Subtype.ext h⟩, fun _ => rfl⟩
  obtain ⟨⟨g, hg⟩, halg, -, hin, ψ, S, hψ, -, hψx, hS, -⟩ :=
    ProPGrothendieck.geometricGroup_comparison 2 L C.Ω C.F C.cusps ⟨C.fg, C.trdeg, C.constants, C.algebraic, C.finite⟩
  change _ ≃* C.geometric at ψ
  obtain ⟨A, B, hfin, htower, hA⟩ := exists_ratFunc φ hg
  obtain ⟨e⟩ := nonempty_equiv_algebraicClosure (GeometricFunctionField C.F) C.Ω halg
  obtain ⟨q, hq⟩ : ∃ q : Res.Place (algebraicClosure L C.Ω) (GeometricFunctionField C.F) ≃ Res.Place κ (GeometricFunctionField C.F),
      ∀ V, (q V).1 = V.1 :=
    ⟨Equiv.subtypeEquivRight fun V => and_congr_left' <|
      φ.surjective.forall.trans (forall_congr' fun c => by rw [hA]), fun _ => rfl⟩
  have he (W : ValuationSubring C.Ω) :
      (W.comap e.toRingEquiv.toRingHom).comap (algebraMap (GeometricFunctionField C.F) _) =
        W.comap (algebraMap (GeometricFunctionField C.F) C.Ω) :=
    ValuationSubring.ext _ _ fun z => iff_of_eq (congrArg (· ∈ W) (e.commutes z))
  refine ⟨GeometricFunctionField C.F, inferInstance, A, B, hfin, htower, ⟨{
    e := e.toRingEquiv
    constants := fun c => (e.commutes _).trans ((congrArg Subtype.val (hA c)).trans (hφ c))
    r := C.geometric.subtype.comp (ψ.toMonoidHom.comp e.autCongr.toMonoidHom)
    continuous := continuous_subtype_val.comp (hψ.comp (AbsoluteGrothendieck.CurveSurfaceGroup.continuous_autCongr₂ e))
    apply := fun δ z => (hψx _ _).trans (congrArg (fun y => e (δ y)) (e.symm_apply_apply z))
    mem_geometric := fun s => ⟨fun h => ?_, fun ⟨δ, h⟩ => h ▸ (ψ (e.autCongr δ)).2⟩
    mem_places := fun W => ?_
    mem_inertia := fun W hW δ => (hin W hW (ψ (e.autCongr δ))).symm
    S := S.map q.toEmbedding
    mem_S := fun W V h => ?_ }⟩⟩
  · obtain ⟨δ, hδ⟩ := (e.autCongr.trans ψ).surjective ⟨s, h⟩
    exact ⟨δ, congrArg Subtype.val hδ⟩
  · rw [he, C.mem_places_iff_exists_geometric, q.surjective.exists]
    exact exists_congr fun V => by rw [hq]
  · obtain ⟨V, rfl⟩ := q.surjective V
    rw [he, hq] at h
    exact (Finset.mem_map' q.toEmbedding).trans
      ((hS V).trans (iff_of_eq (congrArg (·.comap (geometricFunctionFieldInclusion C.F) ∈ C.cusps) h.symm)))

namespace GeometricField
variable {C θ} {M : Type} [Field M] [Algebra κ M] (D : GeometricField C θ M)

theorem exists_comap (O : ValuationSubring (AlgebraicClosure M)) :
    ∃ W : ValuationSubring C.Ω, W.comap D.e.toRingHom = O :=
  ⟨O.comap D.e.symm.toRingHom,
    ValuationSubring.ext _ _ fun z => iff_of_eq (congrArg (· ∈ O) (D.e.symm_apply_apply z))⟩

theorem injective : Function.Injective D.r := fun γ δ h =>
  AlgEquiv.ext fun z => D.e.injective (by rw [← D.apply, h, D.apply])

theorem image_inertia {W : ValuationSubring C.Ω} {V : Res.Place κ M}
    (h : (W.comap D.e.toRingHom).comap (algebraMap M _) = V.1) :
    D.r '' {γ | Ine V (W.comap D.e.toRingHom) γ} = C.inertia W := by
  have hW := (D.mem_places W).2 ⟨V, h⟩
  have key (γ) : D.r γ ∈ C.inertia W ↔ Ine V (W.comap D.e.toRingHom) γ := by
    rw [D.mem_inertia W hW, D.e.surjective.forall]
    simp only [D.apply]
    exact (and_iff_right h).symm
  refine Set.ext fun s => ⟨?_, fun hs => ?_⟩
  · rintro ⟨γ, hγ, rfl⟩
    exact (key γ).2 hγ
  · obtain ⟨γ, rfl⟩ := (D.mem_geometric s).1 (C.inertia_subset_geometric hW hs)
    exact ⟨γ, (key γ).1 hs, rfl⟩

theorem mem_kernel [CharZero L] [CharZero M] (γ : GaM M) :
    D.r γ ∈ C.kernel ↔ AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.InAll D.S γ := by
  refine ⟨fun h N _ hN hI => ?_, fun h => ?_⟩
  · refine (Subgroup.mem_map_iff_mem D.injective).1 <| Subgroup.topologicalClosure_minimal _
      (t := N.map D.r) ((Subgroup.closure_le _).2 ?_)
      ((N.isClosed_of_isOpen hN).isCompact.image D.continuous).isClosed h
    rintro s ⟨W, hW, hc, hs⟩
    obtain ⟨V, hV⟩ := (D.mem_places W).1 hW
    obtain ⟨δ, hδ, rfl⟩ := (D.image_inertia hV).ge hs
    exact ⟨δ, hI V _ δ (mt (D.mem_S W V hV).1 hc) hδ, rfl⟩
  · refine Weights.CurvePlace.mem_of_forall_open_normal C.kernel
      (Subgroup.isClosed_topologicalClosure _) fun U hn ho hU =>
      h (U.comap D.r) (hn.comap _) (ho.preimage D.continuous) fun V O δ hV hδ => ?_
    obtain ⟨W, rfl⟩ := D.exists_comap O
    exact hU (Subgroup.le_topologicalClosure _ (Subgroup.subset_closure
      ⟨W, (D.mem_places W).2 ⟨V, hδ.1⟩, mt (D.mem_S W V hδ.1).2 hV,
        (D.image_inertia hδ.1).le ⟨δ, hδ, rfl⟩⟩))

end GeometricField
end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Local.Ascent
