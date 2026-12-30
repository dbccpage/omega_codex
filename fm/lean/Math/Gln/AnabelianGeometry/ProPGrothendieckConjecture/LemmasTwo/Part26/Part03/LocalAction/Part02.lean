import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part03.Reduction.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Lemmas.Part01

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.C
open Polynomial IntermediateField ProPGrothendieck.CurveTowers
open AbsoluteGrothendieck.L0 (Qb)
theorem mobius_exists_ringHom_extending_constants_map {k k' W Ω : Type} [Field k] [Field k'] [Field W] [Algebra k W] [Field Ω] [Algebra k' Ω] [IsAlgClosed Ω] (ι : k →+* k') {u : W} (tu : Transcendental k u)
    (al : Algebra.IsAlgebraic k⟮u⟯ W) {x : Ω} (tx : Transcendental k' x) : ∃ J : W →+* Ω, (∀ c, J (algebraMap k W c) = algebraMap k' Ω (ι c)) ∧ J u = x := by
  let a1 : Algebra k[X] W := (aeval u).toRingHom.toAlgebra
  let f : k[X] →+* Ω := eval₂RingHom ((algebraMap k' Ω).comp ι) x
  let a2 : Algebra k[X] Ω := f.toAlgebra
  have i1 : Function.Injective (algebraMap k[X] W) := transcendental_iff_injective.1 tu
  have i2 : Function.Injective (algebraMap k[X] Ω) := (injective_iff_map_eq_zero _).2 fun P o => by
    have : aeval x (P.map ι) = 0 := by rw [aeval_def, eval₂_map]; exact o
    exact (Polynomial.map_eq_zero_iff ι.injective).1 (transcendental_iff.1 tx _ this)
  have : Module.IsTorsionFree k[X] W := (Module.isTorsionFree_iff_algebraMap_injective).2 i1
  have : Module.IsTorsionFree k[X] Ω := (Module.isTorsionFree_iff_algebraMap_injective).2 i2
  have b : Algebra.IsAlgebraic (Algebra.adjoin k ({u} : Set W)) W := isAlgebraic_adjoin_iff_top.1 al
  have : Algebra.IsAlgebraic k[X] W := ⟨fun w => (b.isAlgebraic w).ringHom_of_comp_eq (algEquivOfTranscendental k u tu).symm.toRingHom (RingHom.id W)
    (algEquivOfTranscendental k u tu).symm.injective (RingHom.ext ((algEquivOfTranscendental k u tu).surjective.forall.2 fun P => by
      simp [algEquivOfTranscendental, RingHom.algebraMap_toAlgebra]))⟩
  let J : W →ₐ[k[X]] Ω := IsAlgClosed.lift
  refine ⟨J.toRingHom, fun c => ?_, ?_⟩
  · have := J.commutes (C c)
    simpa [RingHom.algebraMap_toAlgebra, f] using this
  · have := J.commutes X
    simpa [RingHom.algebraMap_toAlgebra, f] using this
theorem mobius_exists_ringHom_algebraicClosure_section {K κ W : Type} [Field K] [Field κ] [Algebra K κ] [IsAlgClosure K κ] [Field W] [Algebra K W] (θ : κ →ₐ[K] W) :
    ∃ e : algebraicClosure K W →+* κ, ∀ c, θ (e c) = c := by
  have := IsAlgClosure.isAlgClosed K (K := κ)
  have ie := θ.toRingHom.injective
  choose f hf using fun c : algebraicClosure K W => show ∃ y, θ y = c from by
    have a := mem_algebraicClosure_iff'.1 c.2
    have := ((IsAlgClosed.splits ((minpoly K (c : W)).map (algebraMap K κ))).image_rootSet θ).ge (by
      rw [Polynomial.mem_rootSet_of_ne (minpoly.ne_zero a)]; exact minpoly.aeval _ _)
    exact this.imp fun y o => o.2
  exact ⟨{ toFun := f, map_one' := ie (by simp [hf]), map_mul' := fun _ _ => ie (by simp [hf]), map_zero' := ie (by simp [hf]), map_add' := fun _ _ => ie (by simp [hf]) }, hf⟩
theorem mobius_exists_group_of_complete_curve {p : ℕ} {K W : Type} [Field K] [CharZero K] [Field W] [Algebra K W] [IsAlgClosed W] {X : IntermediateField K W} (cv : Cv X ∅)
    (na : ∃ x y : Ge X, x * y * x⁻¹ * y⁻¹ ∉ NuS X ∅ {p}) :
    ∃ (Q : Type) (_ : Group Q) (_ : TopologicalSpace Q) (_ : MeasureValuedCocycles.Pf Q) (_ : T2Space Q) (h : Ge X →* Q), SurfaceActionLimitTower.IsHyperbolicCurveProGroup p .univ {{1}} X ∅ h := by
  have := cv.2.2.2.1
  have := compactSpace_Ge X
  have : IsAlgClosed (algebraicClosure K W) := IsAlgClosure.isAlgClosed K
  have : (NuS X ∅ .univ).Normal := ProSigmaSurfaceGroups.NuS_normal _ _ _
  have : IsClosed (NuS X ∅ .univ : Set (Ge X)) := ProSigmaSurfaceGroups.isClosed_NuS X ∅ .univ
  let h := QuotientGroup.mk' (NuS X ∅ .univ)
  have h1 : Continuous h := QuotientGroup.continuous_mk
  have h2 : Function.Surjective h := QuotientGroup.mk'_surjective _
  have hk : h.ker = NuS X ∅ .univ := QuotientGroup.ker_mk' _
  obtain ⟨⟨c1, c2, -⟩, -⟩ := ProSigmaSurfaceGroups.res_main K W X ∅ cv .univ _ h h1 h2 hk.ge
  obtain ⟨u, hu⟩ := (trdeg_ne_zero_iff.1 (cv.2.1 ▸ one_ne_zero : Algebra.trdeg K X ≠ 0)).transcendental
  obtain ⟨V₀, v0⟩ : ∃ V, IsPlaceTrivialOnConstants K V := by
    have : IsIntegrallyClosedIn (integralClosure K W).toSubring W := inferInstanceAs (IsIntegrallyClosedIn (integralClosure K W) W)
    obtain ⟨V, a, b⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn (x := (u : W)) (R := (integralClosure K W).toSubring) fun o =>
      hu (IntermediateField.isAlgebraic_iff.2 (IsIntegral.isAlgebraic o))
    exact ⟨V, fun o => b (o ▸ trivial), fun z o => a o.isIntegral⟩
  have i0 : ∀ V, IsPlaceTrivialOnConstants K V → h '' {s | ∀ x ∈ V, V.valuation (s.1 x - x) < 1} = {1} := fun V v => Set.eq_singleton_iff_unique_mem.2 ⟨⟨1, by simp, map_one _⟩, by
    rintro _ ⟨u, l, rfl⟩
    exact hk.ge (Subgroup.mem_sInf.2 fun U w => w.2.2.2 V v id u l)⟩
  have pf : MeasureValuedCocycles.Pf (Ge X ⧸ NuS X ∅ .univ) := {}
  exact ⟨_, _, _, pf, inferInstance, h, cv, h1, h2, hk, na, Set.ext fun _ => ⟨fun o => ⟨V₀, v0, o.trans (i0 _ v0).symm⟩, fun ⟨V, v, o⟩ => o.trans (i0 V v)⟩⟩
theorem mobius_exists_algEquiv_of_fixing_curve_key {p : ℕ} [Fact p.Prime] {K κ W Ω : Type} [Field K] [Field κ] [Algebra K κ] [Field W] [Algebra K W] [Field Ω] [Algebra (Qb p) Ω] [IsAlgClosed W] {X : IntermediateField K W} [Algebra.IsAlgebraic X W]
    {t : Set W} (ht : adjoin K t = X) (ι : κ →+* Qb p) (θ : κ →ₐ[K] W) (J : W →+* Ω) (hJ : ∀ y, J (θ y) = algebraMap _ Ω (ι y)) (γ : RingAut Ω) (g : RingAut (Qb p))
    (c : ∀ c, γ (algebraMap _ Ω c) = algebraMap _ Ω (g c)) (f : ∀ z ∈ t, γ (J z) = J z) (k : ∀ d : K, g (ι (algebraMap K κ d)) = ι (algebraMap K κ d)) :
    ∃ s : W ≃ₐ[X] W, (∀ z, J (s z) = γ (J z)) ∧ ∀ y y', θ y' = s (θ y) → ι y' = g (ι y) := by
  have : IsAlgClosure X W := ⟨‹_›, ‹_›⟩
  obtain ⟨s, hs⟩ := AbsoluteGenusZero.f0_res (K := X) J γ fun x => em_eq (k := K) (γ.toRingHom.comp J) J (fun d => by
    show γ (J _) = J _
    rw [← θ.commutes, hJ, c, k]) f (ht.ge x.2)
  exact ⟨s, hs, fun y y' o => (algebraMap _ Ω).injective (by rw [← hJ, o, hs, hJ, c])⟩
end ProPGrothendieck.MotivicMarkedExtensions.T1.C
