import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OpenImageStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FunctionFieldTowers.ConstantExtension.Part02

noncomputable section
namespace ProPGrothendieck.OpenSubgroupCriterionFirstCase
open IntermediateField ProPGrothendieck.SenTheoryCharts
open scoped TensorProduct
theorem exists_algEquiv_extend_over_indep_constants {k L N Ω ι : Type} [Field k] [Field L] [Field N] [Field Ω] [IsAlgClosed k] [IsAlgClosed Ω] [Algebra k L] [Algebra k N] [Algebra L Ω] [Algebra k Ω] [IsScalarTower k L Ω]
    (J : N →ₐ[k] Ω) (t : ι → N) (ha : ∀ S : Subring N, (∀ c, algebraMap k N c ∈ S) → (∀ l, t l ∈ S) → ∀ z : N, IsAlgebraic S z) (ht : IsTranscendenceBasis L (J ∘ t)) (φ : N ≃ₐ[k] N) :
    ∃ s : Ω ≃ₐ[L] Ω, ∀ z, s (J z) = J (φ z) := by
  have := isDomain_tensorProduct_fields k L N
  let ψ : L ⊗[k] N →ₐ[L] Ω := Algebra.TensorProduct.lift (Algebra.ofId L Ω) J fun _ _ => Commute.all _ _
  have p : ∀ z, ψ (1 ⊗ₜ z) = J z := fun z => by simp [ψ]
  let G : N →+* L ⊗[k] N := (Algebra.TensorProduct.includeRight (R := k) (A := L) (B := N) : N →+* L ⊗[k] N)
  let S := Algebra.adjoin L (Set.range (G ∘ t))
  have hz : ∀ z : N, IsAlgebraic S ((1 : L) ⊗ₜ[k] z) := fun z =>
    (ha (S.toSubring.comap G) (fun c => by
        show G _ ∈ S
        simp only [G]
        rw [RingHom.coe_coe, AlgHom.commutes, IsScalarTower.algebraMap_apply k L (L ⊗[k] N)]
        exact S.algebraMap_mem _) (fun l => Algebra.subset_adjoin (R := L) ⟨l, rfl⟩) z).ringHom_of_comp_eq
      ((G.comp (S.toSubring.comap G).subtype).codRestrict S fun y => y.2) G (fun y y' h => Subtype.ext (G.injective (congrArg Subtype.val h))) (by ext y; rfl)
  have hw : ∀ w : L ⊗[k] N, IsAlgebraic S w := by
    intro w
    induction w with
    | zero => exact isAlgebraic_zero
    | add y y' h h' => exact h.add h'
    | tmul c z =>
      have := (isAlgebraic_algebraMap (A := L ⊗[k] N) (algebraMap L S c)).mul (hz z)
      simpa using this
  have q : ∀ f : MvPolynomial ι L, ψ (MvPolynomial.aeval (G ∘ t) f) = MvPolynomial.aeval (J ∘ t) f := fun f => by
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
    exact congrArg (fun v => MvPolynomial.aeval v f) (funext fun l => p (t l))
  have inj : Function.Injective ψ := by
    rw [injective_iff_map_eq_zero]
    intro w h0
    by_contra hne
    refine Ideal.comap_ne_bot_of_algebraic_mem (I := RingHom.ker ψ) hne h0 (hw w) ?_
    rw [eq_bot_iff]
    rintro ⟨y, hy⟩ hk
    obtain ⟨f, rfl⟩ : ∃ f, MvPolynomial.aeval (R := L) (G ∘ t) f = y := by
      have : y ∈ Algebra.adjoin L (Set.range (G ∘ t)) := hy
      rwa [Algebra.adjoin_range_eq_range_aeval] at this
    obtain rfl := ht.1.eq_zero_of_aeval_eq_zero f ((q f).symm.trans hk)
    exact Subtype.ext (map_zero _)
  let _ : Algebra (L ⊗[k] N) Ω := ψ.toRingHom.toAlgebra
  have := (faithfulSMul_iff_algebraMap_injective (L ⊗[k] N) Ω).2 inj
  let a := ht.1.aevalEquiv
  have r : ∀ y, ψ (MvPolynomial.aeval (G ∘ t) (a.symm y)) = y.1 := fun y => by
    rw [q, ← ht.1.algebraMap_aevalEquiv, AlgEquiv.apply_symm_apply]; rfl
  have : IsAlgClosure (L ⊗[k] N) Ω := ⟨inferInstance, ⟨fun z => (ht.isAlgebraic.1 z).ringHom_of_comp_eq
    ((MvPolynomial.aeval (R := L) (G ∘ t)).comp a.symm.toAlgHom).toRingHom (RingHom.id Ω)
    (fun y y' h => Subtype.ext ((r y).symm.trans ((congrArg ψ h).trans (r y')))) (RingHom.ext r)⟩⟩
  let e : L ⊗[k] N ≃ₐ[L] L ⊗[k] N := Algebra.TensorProduct.congr AlgEquiv.refl φ
  have g : ∀ w, IsAlgClosure.equivOfEquiv Ω Ω e.toRingEquiv (ψ w) = ψ (e w) := IsAlgClosure.equivOfEquiv_algebraMap Ω Ω e.toRingEquiv
  refine ⟨AlgEquiv.ofRingEquiv (f := IsAlgClosure.equivOfEquiv Ω Ω e.toRingEquiv) fun c => ?_, fun z => ?_⟩
  · rw [← ψ.commutes, g, e.commutes]
  · rw [← p, ← p]; exact g _
theorem geometricElementsLift_holds : OpenSubgroupCriterionFirstCase.GeometricElementsLift := by
  intro p _ Y E _ _ _ _ _ _ j κ W _ _ _ ι Z V i y ⟨hc, ht, _, _⟩ _ e he
  let k := algebraicClosure W.K W.N
  have : IsAlgClosed k := IsAlgClosure.isAlgClosed W.K
  have m : ∀ c : k, i c ∈ (algebraMap (Qb p) V.Ω).fieldRange := fun c => by
    have := (IsAlgebraic.ringHom_of_comp_eq (ι.comp (algebraMap W.K W.k)) i (mem_algebraicClosure_iff.1 c.2) (RingHom.injective _)
      (RingHom.ext fun c => (hc c).symm) : IsAlgebraic (Qb p) (i c)).isIntegral
    exact minpoly.mem_range_of_degree_eq_one _ _ (IsAlgClosed.degree_eq_one_of_irreducible _ (minpoly.irreducible this))
  let a := (algebraMap (Qb p) V.Ω).rangeRestrictFieldEquiv
  let f : k →+* Qb p := a.symm.toRingHom.comp ((i.comp (algebraMap k W.N)).codRestrict _ m)
  let _ := f.toAlgebra
  let _ := (i.comp (algebraMap k W.N)).toAlgebra
  have : IsScalarTower k (Qb p) V.Ω := .of_algebraMap_eq fun c => (congrArg Subtype.val (a.apply_symm_apply ⟨_, m c⟩)).symm
  choose t h1 h2 using fun l => ht.le ⟨l, rfl⟩
  refine exists_algEquiv_extend_over_indep_constants (k := k) ⟨i, fun _ => rfl⟩ t (fun S s1 s2 z => ?_) (by have := V.tb; rwa [← show i ∘ t = V.t from funext h2] at this)
    (AlgEquiv.ofRingEquiv (f := (W.Φ e).toRingEquiv) fun c => he c (mem_algebraicClosure_iff.1 c.2))
  have le : Algebra.adjoin W.K (Set.range W.t) ≤ { S with algebraMap_mem' := fun c => s1 (algebraMap W.K k c) } := Algebra.adjoin_le fun x hx => by
    obtain ⟨l, hl⟩ := ht.ge ⟨x, hx, rfl⟩
    exact i.injective ((h2 l).trans hl) ▸ s2 l
  exact (W.tb.isAlgebraic.1 z).tower_top_of_subalgebra_le le
end ProPGrothendieck.OpenSubgroupCriterionFirstCase
