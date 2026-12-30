import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.SectionOne.Part39
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.ProSigmaFreeGroups.NumberFieldCase
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.ProSigmaSurfaceGroups.GeometricQuotientTowers
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.ProSigmaSurfaceGroups.SurfaceGroupPresentation

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.K
open ProPGrothendieck.AbsoluteGenusZero IntermediateField ProPGrothendieck.SurfaceActionLimitTower Filter Topology
open ProPGrothendieck.MeasureValuedCocycles (Pf)
theorem exists_curve_group_extension {p : ℕ} [hp : Fact p.Prime] (P : Set ℕ) {k Ω F : Type} [Field k] [CharZero k] [Field Ω] [Algebra k Ω] [IsAlgClosure k Ω] [Field F] [Algebra k F] [IsAlgClosed F] {M : IntermediateField k F} {C} (θ : Ω →ₐ[k] F) (cv : Cv M C)
    (na : ¬ commutator (Ge M) ≤ MaxProPUnramifiedKernel M C p) :
    ∃ (Q E : Type) (_ : Group Q) (_ : TopologicalSpace Q) (_ : Pf Q) (_ : Group E) (_ : TopologicalSpace E) (_ : Pf E) (j : Q →* E) (π : E →* (Ω ≃ₐ[k] Ω)) (h : Ge M →* Q) (i : (F ≃ₐ[M] F) →* E) (𝓘 : _), Continuous j ∧ Function.Injective j ∧
      Continuous π ∧ Function.Surjective π ∧ π.ker = j.range ∧ IsHyperbolicCurveProGroup p P 𝓘 M C h ∧ Continuous i ∧ Function.Surjective i ∧ (∀ s, j (h s) = i s.1) ∧ ∀ s y, θ (π (i s) y) = s (θ y) := by
  classical
  have : IsAlgClosed Ω := IsAlgClosure.isAlgClosed k
  have := cv.2.2.2.1
  have := isGalois_of_isAlgClosed_of_charZero M
  have := compactSpace_Ge M
  have := ProSigmaFreeGroups.normal_map_unramifiedKernel M C P
  have : IsAlgClosed (algebraicClosure k F) := IsAlgClosure.isAlgClosed k
  have : CharZero (algebraicClosure k F) := charZero_of_injective_algebraMap (algebraMap k _).injective
  choose r hr using fun s : F ≃ₐ[M] F => f0_res (K := k) θ.toRingHom s.toRingEquiv fun a => (congrArg s (θ.commutes a)).trans ((s.commutes (algebraMap k M a)).trans (θ.commutes a).symm)
  replace hr : ∀ s y, θ (r s y) = s (θ y) := hr
  let π₀ : (F ≃ₐ[M] F) →* (Ω ≃ₐ[k] Ω) := .mk' r fun a b => AlgEquiv.ext fun y => θ.injective (by simp [hr])
  have c₀ : Continuous π₀ := continuous_of_continuousAt_one _ fun W o => ((mem_nhds_one_galois_iff_exists_finset W).1 (map_one π₀ ▸ o)).elim fun S w => (mem_nhds_one_galois_iff_exists_finset _).2 ⟨S.image θ, fun s u => w _ fun y m => θ.injective ((hr s y).trans (u _ (Finset.mem_image_of_mem θ m)))⟩
  obtain ⟨ε, hε⟩ := SurfaceActionWeightCriterion.exists_algEquiv_algebraicClosure_eq_algHom θ
  have s₀ : Function.Surjective π₀ := fun σ => ((restrictionToConstantsOpenSurjective_holds k F M C cv).2.2.2.1 (ε.autCongr σ)).imp fun s u => AlgEquiv.ext fun y => θ.injective ((hr s y).trans (by simpa [hε] using u (ε y)))
  have k₀ : ∀ s, π₀ s = 1 ↔ s ∈ Ge M := fun s => ⟨fun o => (mem_Ge_iff_fixes_algebraic M s).2 fun x a => (ε.surjective ⟨x, mem_algebraicClosure_iff.2 a⟩).elim fun y e => by
    rw [← show θ y = x from (hε y).symm.trans (congrArg _ e), ← hr]; exact congrArg θ (DFunLike.congr_fun o y), fun o => AlgEquiv.ext fun y => θ.injective ((hr s y).trans ((mem_Ge_iff_fixes_algebraic M s).1 o _ ((Algebra.IsAlgebraic.isAlgebraic y).algHom θ)))⟩
  let N := (NuS M C P).map (Ge M).subtype
  have : IsClosed (N : Set (F ≃ₐ[M] F)) := ((ProSigmaSurfaceGroups.isClosed_NuS M C P).isCompact.image continuous_subtype_val).isClosed
  let π := QuotientGroup.lift N π₀ fun s o => (k₀ s).2 (Subgroup.map_subtype_le _ o)
  have cπ : Continuous π := (QuotientGroup.isQuotientMap_mk N).continuous_iff.2 c₀
  let h : Ge M →* π.ker := ((QuotientGroup.mk' N).comp (Ge M).subtype).codRestrict _ fun s => (k₀ s).2 s.2
  have hc : Continuous h := (QuotientGroup.continuous_mk.comp continuous_subtype_val).subtype_mk _
  have hs : Function.Surjective h := fun ⟨e, o⟩ => (QuotientGroup.mk_surjective e).elim fun s w => ⟨⟨s, (k₀ s).1 (by subst w; exact o)⟩, Subtype.ext w⟩
  have hk : h.ker = NuS M C P := Subgroup.ext fun s => Subtype.ext_iff.trans ((QuotientGroup.eq_one_iff _).trans (Subgroup.mem_map_iff_mem Subtype.val_injective))
  obtain ⟨⟨_, _, -⟩, -⟩ := ProSigmaSurfaceGroups.res_main k F M C cv P π.ker h hc hs hk.ge
  have := SurfaceActionWeightCriterion.totallyDisconnectedSpace_of_extension π.ker.subtype π continuous_subtype_val Subtype.val_injective cπ π.ker.range_subtype.symm
  have : Pf π.ker := {}
  have : Pf ((F ≃ₐ[M] F) ⧸ N) := {}
  exact ⟨π.ker, _, _, _, ‹_›, _, _, ‹_›, π.ker.subtype, π, h, QuotientGroup.mk' N, _, continuous_subtype_val, Subtype.val_injective, cπ, fun σ => (s₀ σ).elim fun s e => ⟨s, e⟩, π.ker.range_subtype.symm,
    ⟨cv, hc, hs, hk, by_contra fun o => na (Subgroup.commutator_le.2 fun x _ y _ => proSigmaKernel_singleton_eq_maxProPUnramifiedKernel M C hp.1 ▸ by_contra fun w => o ⟨x, y, w⟩), rfl⟩, QuotientGroup.continuous_mk, QuotientGroup.mk_surjective, fun _ => rfl, hr⟩
end ProPGrothendieck.MotivicMarkedExtensions.T1.K
