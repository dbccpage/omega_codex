import Mathlib
import Gln.AnabelianGeometry.Foundations.EllipticCurves.TraceAlongCover.Statement
import Gln.AnabelianGeometry.Foundations.Curves.PlacesInCover.PullbackCount
import Gln.AnabelianGeometry.Foundations.Curves.EmbeddingCount.FunctionFieldMapFinite
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.PlaceComapCount
theorem pushforward_pullback_eq_card_embeddings : ∀ (Ω F F' F'' : Type) [Field Ω] [IsAlgClosed Ω] [CharZero Ω] [Field F] [Field F'] [Field F''] [Algebra Ω F] [Algebra Ω F'] [Algebra Ω F'']
  (q : F →ₐ[Ω] F') (q₀ : F →ₐ[Ω] F'') (d : ℕ) (e : Fin d → (F' →ₐ[Ω] F'')), 0 < d → IsFunField Ω F → IsFunField Ω F' → IsFunField Ω F'' →
  (∀ k, (e k).comp q = q₀) → Function.Injective e → (∀ φ : F' →ₐ[Ω] F'', φ.comp q = q₀ → ∃ k, e k = φ) →
  (∀ a : F'', (∀ g : F'' ≃ₐ[Ω] F'', (g : F'' →ₐ[Ω] F'').comp q₀ = q₀ → g a = a) → a ∈ Set.range q₀) →
  ∀ᶠ Q : HPlace Ω F in Filter.cofinite, ∀ R : HPlace Ω F'', R.1.comap q₀.toRingHom = Q.1 →
    Function.Injective (fun k => R.1.comap (e k).toRingHom) ∧ ∀ E, ZarhinThetaJacobians.IsDivisorPullback₂ q (Finsupp.single Q 1) E →
      ∀ Q' : HPlace Ω F', E Q' = ((Finset.univ.filter fun k => R.1.comap (e k).toRingHom = Q'.1).card : ℤ) := by
  intro Ω F F' F'' _ _ _ _ _ _ _ _ _ q q₀ d e hd hF hF' hF'' hcomp hinj hsurj hfix
  let _ : Algebra F F' := q.toRingHom.toAlgebra
  let _ : Algebra F F'' := q₀.toRingHom.toAlgebra
  have : IsScalarTower Ω F F' := IsScalarTower.of_algebraMap_eq fun c => (q.commutes c).symm
  have : IsScalarTower Ω F F'' := IsScalarTower.of_algebraMap_eq fun c => (q₀.commutes c).symm
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap Ω F).injective
  have : FiniteDimensional F F' := PadicSections.G.FunctionFieldMapFinite.fin_of hF hF'
  have : FiniteDimensional F F'' := PadicSections.G.FunctionFieldMapFinite.fin_of hF hF''
  have : Algebra.IsAlgebraic F F'' := Algebra.IsAlgebraic.of_finite F F''
  let eF : Fin d → (F' →ₐ[F] F'') := fun k =>
    { (e k).toRingHom with commutes' := fun x => congrArg (fun g : F →ₐ[Ω] F'' => g x) (hcomp k) }
  have hbij : Function.Bijective eF := by
    refine ⟨fun i j h => hinj (AlgHom.ext fun x => congrArg (fun f : F' →ₐ[F] F'' => f x) h), fun φ => ?_⟩
    obtain ⟨k, hk⟩ := hsurj (φ.restrictScalars Ω) (AlgHom.ext fun x => φ.commutes x)
    exact ⟨k, AlgHom.ext fun x => congrArg (fun f : F' →ₐ[Ω] F'' => f x) hk⟩
  have hdeq : d = Module.finrank F F' := card_eq eF hbij hd fun a ha => by
    obtain ⟨b, hb⟩ := hfix a fun g hg => ha (AlgEquiv.ofRingEquiv (f := g.toRingEquiv)
      fun x => congrArg (fun f : F →ₐ[Ω] F'' => f x) hg)
    exact ⟨b, hb⟩
  obtain ⟨θ, hθ⟩ := Field.exists_primitive_element F F'
  have hadj : Algebra.adjoin F {θ} = ⊤ := by
    rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic (Algebra.IsAlgebraic.isAlgebraic θ), hθ,
      IntermediateField.top_toSubalgebra]
  have hval : ∀ k j, e k θ = e j θ → k = j := fun k j h => hbij.1
    (AlgHom.ext_of_adjoin_eq_top hadj fun x hx => by rw [Set.mem_singleton_iff.1 hx]; exact h)
  let B : Set (HPlace Ω F'') := (⋃ k, {R | e k θ ∉ R.1}) ∪
    ⋃ k, ⋃ j, {R | k ≠ j ∧ R.1.valuation (e k θ - e j θ) ≠ 1}
  have hB : B.Finite := by
    refine Set.Finite.union (Set.finite_iUnion fun k => fin_pole hF'' _)
      (Set.finite_iUnion fun k => Set.finite_iUnion fun j => ?_)
    by_cases hkj : k = j
    · subst hkj; simp
    · exact (fin_ne hF'' (sub_ne_zero.2 fun h => hkj (hval k j h))).subset fun R hR => hR.2
  rw [Filter.eventually_cofinite]
  refine (hB.image fun R => PadicSections.G.PlaceRestriction₂.res (F := F) R).subset fun Q hQ => ?_
  by_contra hQB
  apply hQ
  intro R hRQ
  have hRB : R ∉ B := fun h => hQB ⟨R, h, Subtype.ext hRQ⟩
  have h1 : ∀ k, e k θ ∈ R.1 := fun k => by
    by_contra h; exact hRB (Or.inl (Set.mem_iUnion.2 ⟨k, h⟩))
  have h2 : ∀ k j, k ≠ j → R.1.valuation (e k θ - e j θ) = 1 := fun k j hkj => by
    by_contra h
    exact hRB (Or.inr (Set.mem_iUnion.2 ⟨k, Set.mem_iUnion.2 ⟨j, ⟨hkj, h⟩⟩⟩))
  have hcq : ∀ k, (R.1.comap (e k).toRingHom).comap (algebraMap F F') = Q.1 := fun k => by
    rw [ValuationSubring.comap_comap, ← hRQ]
    exact congrArg R.1.comap (congrArg AlgHom.toRingHom (hcomp k))
  let W : Fin d → HPlace Ω F' := fun k => ⟨R.1.comap (e k).toRingHom, fun c => by
      rw [ValuationSubring.mem_comap]; simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.commutes]
      exact R.2.1 c,
    fun htop => Q.2.2 (by rw [← hcq k, htop]; rfl)⟩
  have hinjR := dist hF' e θ R.1 h1 h2 W fun _ => rfl
  refine ⟨hinjR, fun E hE Q' => ?_⟩
  have hWinj : Function.Injective W := fun i j h => hinjR (congrArg Subtype.val h)
  rw [count hF hF' q (fun _ => rfl) hdeq Q W hWinj hcq E hE Q']
  congr 2
  ext k
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact Subtype.ext_iff

end PadicSections.G.LocalCurveModels
