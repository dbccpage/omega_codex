import Gln.AnabelianGeometry.ReciprocityLaw.DeRham.Restriction
import Gln.AnabelianGeometry.ReciprocityLaw.DeRham.GlobalStatements
import Gln.AnabelianGeometry.ProPReciprocityLaw.Motives.GlobalMembersConstituent
import Gln.AnabelianGeometry.ProPReciprocityLaw.Motives.GlobalMembersLevel
import Gln.AnabelianGeometry.ProPReciprocityLaw.Motives.Steps

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Motives
open Filter Topology Matrix Module AnabelianReciprocityLaw AnabelianReciprocityLaw.DeRham

variable {p : ℕ} [Fact p.Prime]

namespace GlobalMembers.LevelAction
variable {K : Type} [Field K] {X : Extension K} {P : Type} [Group P] [TopologicalSpace P]
  {m : Marking X P} {t : Character p P} (Y : LevelAction m t.ker) {g n N : ℕ}

theorem comp_mem_cohomology (r : Y.R) : ∀ f ∈ cohomology t, f ∘ Y.aut r ∈ cohomology t :=
  fun f hf => ⟨Y.isClass_comp hf.1 r, fun γ x => by
    have h : t (Y.aut r γ) = t γ := by simpa [mul_inv_eq_one] using Y.mul_inv_mem r γ
    simp [hf.2, h]⟩

variable {b : Basis (Fin n) (PadicAlgCl p) (cohomology t)} {s : AbelianCuspForms.Rep Y.L p n}
  (hs : ∀ r x, (s (Y.proj r)).val *ᵥ coordinates b x = coordinates b (Y.aut r x))

include hs in
theorem toMatrix_memberAction (r : Y.R) :
    LinearMap.toMatrix b.dualBasis b.dualBasis (memberAction t (Y.aut r)) = (s (Y.proj r)).val := by
  ext i j
  have h : pullback t t (Y.aut r) (b i) = b.equivFun.symm ((s (Y.proj r)).val i) := by
    refine Subtype.ext (funext fun x => ?_)
    rw [equivFun_symm_apply, pullback, dite_eq_left (Y.comp_mem_cohomology r)]
    exact (congrFun (hs r x) i).symm
  rw [LinearMap.toMatrix_apply, Basis.dualBasis_repr, memberAction, LinearMap.dualMap_apply, h,
    Basis.dualBasis_apply, ← Basis.equivFun_apply, LinearEquiv.apply_symm_apply]

include hs in
theorem span_eq_top {k : Type} [Field k] {ι : AlgebraicClosure K →+* k} {l : Filter (k ≃+* k)}
    {Ψ : (k ≃+* k) → MulAut P} (hΨ : m.Induces ι l Ψ) (h : ActsIrreducibly t l Ψ) :
    ∀ S ∈ 𝓝 1, Submodule.span (PadicAlgCl p) ((fun σ => (s σ).val) '' S) = ⊤ := fun S hS => by
  rw [eq_top_iff, ← (LinearMap.toMatrix b.dualBasis b.dualBasis).range, ← Submodule.map_top,
    ← h _ (Y.eventually_exists_aut hΨ hS), Submodule.map_span_le]
  rintro _ ⟨σ, ⟨r, hr, -, hσ⟩, rfl⟩
  exact Submodule.subset_span ⟨_, hr, by simp only [← hσ]; exact (Y.toMatrix_memberAction hs r).symm⟩

variable [IsTopologicalGroup P] [CompactSpace P] [TotallyDisconnectedSpace P]
  (hP : IsProSurfaceGroup p g P) (ht : IsOpen (t.ker : Set P))
  {a : Basis (Fin N) ℚ_[p] (rationalLayer p t.ker)} {ρ : GaloisGroup Y.L →ₜ* GL (Fin N) ℚ_[p]}
  (hρ : ∀ r x, (ρ (Y.proj r)).val *ᵥ coordinates a x = coordinates a (Y.aut r x))
include hP ht hρ

include hs in
theorem isSubquotient : Galois.IsSubquotient s (Galois.extend ρ) := by
  let h (x : P) := algebraMap ℚ_[p] (PadicAlgCl p) ∘ coordinates a x
  have hh (r x) : (Galois.extend ρ (Y.proj r)).val *ᵥ h x = h (Y.aut r x) := by
    simp only [h, ← hρ]
    exact funext fun i => (RingHom.map_mulVec _ _ _ i).symm
  obtain ⟨π, hπ⟩ : ∃ π : (Fin N → PadicAlgCl p) →ₗ[PadicAlgCl p] Fin n → PadicAlgCl p,
      ∀ x, π (h x) = coordinates b x := by
    choose c hc using fun i => exists_dotProduct hP ht a (b i).2.1
    exact ⟨(of c).mulVecLin, fun x => funext fun i => (hc i x).symm⟩
  refine ⟨.span _ (Set.range h), π, Y.surjective.forall.2 fun r => ?_, ?_,
    Y.surjective.forall.2 fun r => ?_⟩
  · exact (Submodule.span_le (p := .comap (Galois.extend ρ (Y.proj r)).val.mulVecLin
      (.span _ (Set.range h)))).2 <| Set.range_subset_iff.2 fun x =>
        Submodule.subset_span (s := Set.range h) ⟨_, (hh r x).symm⟩
  · rw [Submodule.map_span, ← Set.range_comp, show π ∘ h = _ from funext hπ, span_coordinates]
  · refine LinearMap.eqOn_span (f := π ∘ₗ (Galois.extend ρ (Y.proj r)).val.mulVecLin)
      (g := (s (Y.proj r)).val.mulVecLin ∘ₗ π) (Set.forall_mem_range.2 fun x => ?_)
    simp only [LinearMap.comp_apply, mulVecLin_apply, hh, hπ, hs]

theorem isLevelRep [T2Space P] [NumberField K] (hm : IsGeometricMarking p m)
    (e : AlgebraicClosure Y.L →+* PadicAlgCl p) : IsLevelRep (localRep ρ e) := by
  obtain ⟨C, hC⟩ := hm.exists_curve (e.comp Y.τ.symm.toRingEquiv.toRingHom)
  refine ⟨g, P, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, C, ⟨t.ker, ht⟩, _, hP, isHomologyBasis_coordinates ht a, ?_⟩
  filter_upwards [eventually_map.1 (Y.eventually_exists_aut hC univ_mem)] with σ ⟨r, _, hσ, hr⟩ x _
  rw [localRep_eq ρ (σ := Y.proj r) (by simpa using hσ), hρ, hr]

end GlobalMembers.LevelAction

open GlobalMembers in
theorem globalMembersAreAbelian (B : DeRhamRing p) (fontaineMazur : FontaineMazur B)
    (subquotients : SubquotientsAreDeRham B) (levels : LevelsAreDeRham B) :
    GlobalMembersAreAbelian p := by
  intro g P _ _ _ _ _ _ K _ _ X m ι Ψ t hP hm hΨ ht rank irreducible
  rw [Subspace.dual_finrank_eq] at rank
  have pos := zero_lt_one.trans rank
  have := Module.finite_of_finrank_pos pos
  have := finiteDimensional_rationalLayer hP ht
  obtain ⟨Y⟩ := nonempty_levelAction m ht
  let b := finBasis (PadicAlgCl p) (cohomology t)
  obtain ⟨s, hs⟩ := Y.exists_rep b (fun _ hf => hf.1) Y.comp_mem_cohomology
  obtain ⟨ρ, hρ⟩ := Y.exists_rep (finBasis ℚ_[p] (rationalLayer p t.ker)) (fun _ => id)
    fun r _ hf => Y.isClass_comp hf r
  have near := Y.span_eq_top hs hΨ irreducible
  have span := near _ univ_mem
  rw [Set.image_univ] at span
  have unramified : ∀ᶠ w : Place Y.L in cofinite, ∀ σ, IsInertia w σ → s σ = 1 := by
    filter_upwards [Y.eventually_exists_aut_eq_one hm.center_eq_bot hm.unramified] with w hw σ hσ
    obtain ⟨r, rfl, hr⟩ := hw σ hσ
    exact Units.ext (eq_of_mulVec_coordinates b fun x => by simp [hs, hr])
  obtain ⟨deRham, weights⟩ := subquotients _ _ _ ρ s
    (fun e => levels _ _ (Y.isLevelRep hP ht hρ hm e)) (Y.isSubquotient hs hP ht hρ)
  obtain ⟨U, _, w, -, scalar⟩ | abelian := fontaineMazur _ _ s
    (irreducible_of_span (s := s.toMonoidHom) pos span) unramified deRham weights
  · exact (not_scalar rank near U _ scalar).elim
  obtain ⟨A, T, i, simple, injective, hi⟩ := exists_tate pos span abelian
  refine ⟨Y.L, inferInstance, inferInstance, ι.comp Y.τ.toRingEquiv.toRingHom, A, T,
    i ∘ₗ b.dualBasis.equivFun.toLinearMap, simple, injective.comp b.dualBasis.equivFun.injective, ?_⟩
  filter_upwards [Y.eventually_exists_aut hΨ univ_mem] with σ ⟨r, _, hσ, hr⟩
  refine ⟨Y.proj r, hσ, fun v => (congrArg i ?_).trans (hi _ _)⟩
  rw [← hr, ← Y.toMatrix_memberAction hs]
  exact (LinearMap.toMatrix_mulVec_repr b.dualBasis b.dualBasis _ v).symm

end MainClauses.AnabelianReciprocity.ProP.Motives
