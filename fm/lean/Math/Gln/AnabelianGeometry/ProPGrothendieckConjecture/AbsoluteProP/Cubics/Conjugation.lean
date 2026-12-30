import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteProP.CubicSteps
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteProP.Families.BaseChange

noncomputable section
namespace ProPGrothendieck.ForallProSigmaSurfaceQuotients
open Polynomial IntermediateField
section
variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]
theorem map_mem_adjoin_of_semilinear (s : Ω ≃+* Ω) (σ : K → K) (h : ∀ c, s (algebraMap K Ω c) = algebraMap K Ω (σ c)) (t : Ω) : ∀ x ∈ K⟮t⟯, s x ∈ K⟮s t⟯ := fun x m => by
  induction m using adjoin_induction with
  | mem x m => exact (show x = t from m) ▸ mem_adjoin_simple_self K _
  | algebraMap c => exact h c ▸ IntermediateField.algebraMap_mem _ _
  | add x y _ _ a b => exact map_add s x y ▸ add_mem a b
  | inv x _ a => exact map_inv₀ s x ▸ inv_mem a
  | mul x y _ _ a b => exact map_mul s x y ▸ mul_mem a b
theorem pl_comap_of_isAlgebraic_map (s : Ω ≃+* Ω) (al : ∀ x : Ω, IsAlgebraic K x → IsAlgebraic K (s x)) {V : ValuationSubring Ω} (v : IsPlaceTrivialOnConstants K V) : IsPlaceTrivialOnConstants K (V.comap s.toRingHom) :=
  ⟨fun e => v.1 (eq_top_iff.2 fun x _ => by
    have : s.symm x ∈ V.comap s.toRingHom := e ▸ ValuationSubring.mem_top _
    simpa using this), fun x a => v.2 _ (al x a)⟩
def geometricGroupConj {L L' : IntermediateField K Ω} (s : Ω ≃+* Ω) (hL : ∀ x ∈ L, s x ∈ L') (al : ∀ x : Ω, IsAlgebraic K x → IsAlgebraic K (s x)) : Ge L' →* Ge L :=
  .mk' (fun g => ⟨AlgEquiv.ofRingEquiv (f := (s.trans g.1.toRingEquiv).trans s.symm) fun x => s.symm_apply_eq.2 (g.1.commutes ⟨_, hL x x.2⟩),
    fun x => s.symm_apply_eq.2 (g.2 ⟨_, al _ x.2⟩)⟩) fun a b => Subtype.ext (AlgEquiv.ext fun x => by
      show s.symm (a.1 (b.1 (s x))) = s.symm (a.1 (s (s.symm (b.1 (s x)))))
      rw [s.apply_symm_apply])
theorem map_mem_proPTowerField (p : ℕ) [Fact p.Prime] (s : Ω ≃+* Ω) (t t' : Ω) [Algebra.IsAlgebraic K⟮t⟯ Ω] [Algebra.IsAlgebraic K⟮t'⟯ Ω]
    (hL : ∀ x ∈ K⟮t⟯, s x ∈ K⟮t'⟯) (hL' : ∀ x ∈ K⟮t'⟯, s.symm x ∈ K⟮t⟯) (al : ∀ x : Ω, IsAlgebraic K x → IsAlgebraic K (s x))
    (al' : ∀ x : Ω, IsAlgebraic K x → IsAlgebraic K (s.symm x)) {f f' : K[X]}
    (e : ∀ V : ValuationSubring Ω, IsPlaceTrivialOnConstants K V → V.valuation (aeval t' f') = 1 → V.valuation (s (aeval t f)) = 1) : ∀ z ∈ ProPTowerField p t f, s z ∈ ProPTowerField p t' f' := by
  rintro z h _ ⟨g, m, rfl⟩
  let φ : Ge K⟮t'⟯ →* Ge K⟮t⟯ := geometricGroupConj s hL al
  have hφ : ∀ g x, (φ g).1 x = s.symm (g.1 (s x)) := fun _ _ => rfl
  have c : Continuous φ := continuous_induced_rng.2 (AbsoluteGrothendieck.CurveSurfaceGroup.continuous_algEquiv_of_eventually_eq _ fun g x => Filter.mem_of_superset (continuous_subtype_val.continuousAt
    (((stabilizer_isOpen_of_isIntegral (K := K⟮t'⟯) (s x)).leftCoset g.1).mem_nhds (mem_own_leftCoset _ _)))
      fun y ⟨v, a, b⟩ => congrArg s.symm ((DFunLike.congr_fun b (s x)).symm.trans (congrArg g.1 a)))
  have k : ∀ (t : Ω) (f : K[X]) (V : ValuationSubring Ω), (V.comap (algebraMap K⟮t⟯ Ω)).valuation (aeval (AdjoinSimple.gen K t) f) = 1 ↔ V.valuation (aeval t f) = 1 := fun t f V =>
    (SurfaceActionWeightCriterion.valuation_comap_isEquiv _ V).eq_one_iff_eq_one.trans (by rw [Valuation.comap_apply, ← aeval_algebraMap_apply]; rfl)
  have su : Function.Surjective φ := fun u => ⟨geometricGroupConj s.symm hL' al' u, Subtype.ext (AlgEquiv.ext fun x => by
    show s.symm (s (u.1 (s.symm (s x)))) = u.1 x
    rw [s.symm_apply_apply, s.symm_apply_apply])⟩
  refine s.symm_apply_eq.1 (h _ ⟨φ g, Subgroup.mem_sInf.2 fun U ⟨a, b, ⟨n, d⟩, u⟩ => Subgroup.mem_sInf.1 m (U.comap φ)
    ⟨a.comap _, b.preimage c, ⟨n, (U.index_comap_of_surjective su).trans d⟩, fun V v w y o => ?_⟩, rfl⟩)
  have q := SurfaceActionWeightCriterion.valuation_comap_isEquiv s.toRingHom V
  refine u _ (pl_comap_of_isAlgebraic_map s al v) (fun r => r ((k t f _).2 (q.eq_one_iff_eq_one.2 (e V v ((k t' f' V).1 (not_not.1 w)))))) (φ y) fun x hx => q.lt_one_iff_lt_one.2 ?_
  have := o (s x) hx
  rw [hφ, Valuation.comap_apply]
  simpa using this
end
theorem towerDeterminedByCusps_holds : TowerDeterminedByCusps := by
  intro p _ K Ω _ _ _ _ _ t _ _ _ _ a _ s σ t' f f' h e hV
  have h' : ∀ c, s.symm (algebraMap K Ω c) = algebraMap K Ω (σ.symm c) := fun c => s.symm_apply_eq.2 (by rw [h, σ.apply_symm_apply])
  have hL : ∀ x ∈ K⟮t⟯, s x ∈ K⟮t'⟯ := e ▸ map_mem_adjoin_of_semilinear s σ h t
  have hL' : ∀ x ∈ K⟮t'⟯, s.symm x ∈ K⟮t⟯ := fun x m => by
    have := map_mem_adjoin_of_semilinear s.symm σ.symm h' (s t) x (e ▸ m)
    rwa [s.symm_apply_apply] at this
  have al : ∀ x : Ω, IsAlgebraic K x → IsAlgebraic K (s x) := fun x y =>
    y.ringHom_of_comp_eq σ.toRingHom s.toRingHom σ.injective (RingHom.ext fun c => (h c).symm)
  have al' : ∀ x : Ω, IsAlgebraic K x → IsAlgebraic K (s.symm x) := fun x y =>
    y.ringHom_of_comp_eq σ.symm.toRingHom s.symm.toRingHom σ.symm.injective (RingHom.ext fun c => (h' c).symm)
  have : Algebra.IsAlgebraic K⟮t'⟯ Ω := ⟨fun x => by
    let r : K⟮t⟯ →+* K⟮t'⟯ := (s.toRingHom.comp (algebraMap K⟮t⟯ Ω)).codRestrict K⟮t'⟯ fun y => hL y y.2
    have := (a.1 (s.symm x)).ringHom_of_comp_eq r s.toRingHom r.injective rfl
    simpa using this⟩
  refine Set.Subset.antisymm ?_ fun z m => ⟨s.symm z, map_mem_proPTowerField p s.symm t' t hL' hL al' al (fun V v o => ?_) z m, s.apply_symm_apply z⟩
  · rintro _ ⟨z, m, rfl⟩
    exact map_mem_proPTowerField p s t t' hL hL' al al' (fun V v => (hV V v).2) z m
  · have q := SurfaceActionWeightCriterion.valuation_comap_isEquiv s.symm.toRingHom V
    refine q.eq_one_iff_eq_one.1 ((hV _ (pl_comap_of_isAlgebraic_map s.symm al' v)).1 (q.eq_one_iff_eq_one.2 ?_))
    rw [Valuation.comap_apply]
    simpa using o
end ProPGrothendieck.ForallProSigmaSurfaceQuotients
