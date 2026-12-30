import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupTowers.Defs
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPCurveGroup.Assembly.GroupAction
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocal.Statement

noncomputable section
namespace ProPGrothendieck
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.NodalSurfaceGroup (ActsOnSecondHomologyBy)

theorem exists_ringEquiv_restrict_of_range_stable {M Ω : Type} [Field M] [Field Ω] (φ : M →+* Ω) (s : RingAut Ω)
    (h : ∀ w, s w ∈ Set.range φ ↔ w ∈ Set.range φ) : ∃ a : M ≃+* M, ∀ m, φ (a m) = s (φ m) := by
  choose a0 ha using fun m => (h (φ m)).2 ⟨m, rfl⟩
  let a1 : M →+* M :=
    { toFun := a0
      map_one' := φ.injective (by rw [ha]; simp)
      map_mul' := fun x y => φ.injective (by rw [map_mul, ha, ha, ha, map_mul, map_mul])
      map_zero' := φ.injective (by rw [ha]; simp)
      map_add' := fun x y => φ.injective (by rw [map_add, ha, ha, ha, map_add, map_add]) }
  refine ⟨RingEquiv.ofBijective a1 ⟨a1.injective, fun m => ?_⟩, ha⟩
  obtain ⟨x, hx⟩ := (h (s.symm (φ m))).1 ⟨m, by simp⟩
  exact ⟨x, φ.injective ((ha x).trans (by rw [hx]; simp))⟩

theorem exists_conj_fixesMaxProPUnramifiedOutside {p : ℕ} [Fact p.Prime] {k M : Type} [Field k] [Field M] [Algebra k M]
    (Ψ : AlgebraicClosure M ≃+* AlgebraicClosure M) (a : M ≃+* M)
    (ha : ∀ m, Ψ (algebraMap M _ m) = algebraMap M (AlgebraicClosure M) (a m))
    (hc : ∀ c : k, ∃ c' : k, a (algebraMap k M c') = algebraMap k M c) (γ : GaM M)
    (hγ : FixesMaxProPUnramifiedOutside p (∅ : Finset (Place k M)) γ) :
    ∃ γ' : GaM M, FixesMaxProPUnramifiedOutside p (∅ : Finset (Place k M)) γ' ∧ ∀ z, γ' (Ψ z) = Ψ (γ z) := by
  choose c0 hc0 using CurveSurfaceGroup.as_conj (M := M) Ψ fun z => ⟨a.symm z, by rw [ha]; simp⟩
  let c : GaM M →* GaM M := MonoidHom.mk' c0 fun γ δ => AlgEquiv.ext fun z => by
    obtain ⟨z, rfl⟩ := Ψ.surjective z
    rw [hc0, AlgEquiv.mul_apply, AlgEquiv.mul_apply, hc0, hc0]
  have hs : Function.Surjective c := fun δ => by
    obtain ⟨δ', h⟩ := CurveSurfaceGroup.as_conj (M := M) Ψ.symm (fun z => ⟨a z, by rw [← ha]; simp⟩) δ
    refine ⟨δ', AlgEquiv.ext fun z => ?_⟩
    have := hc0 δ' (Ψ.symm z)
    rw [h] at this
    show c0 δ' z = δ z
    simpa using this
  have hk : Continuous c := CurveSurfaceGroup.continuous_algEquiv_of_eventually_eq _ fun x z => by
    obtain ⟨w, rfl⟩ := Ψ.surjective z
    refine Filter.mem_of_superset ((CurveSurfaceGroup.isOpen_setOf_algEquiv_apply_eq w (x w)).mem_nhds rfl) fun y hy => ?_
    show c0 y (Ψ w) = c0 x (Ψ w)
    rw [hc0, hc0, show y w = x w from hy]
  refine ⟨c γ, fun N hN hNo hi hU => ?_, hc0 γ⟩
  refine hγ (N.comap c) (hN.comap _) (hNo.preimage hk)
    (by rwa [Subgroup.index_comap_of_surjective _ hs]) fun V O _ hO δ hδ => ?_
  let W : Place k M := ⟨V.1.comap a.symm.toRingHom, fun r => by
    obtain ⟨r', hr⟩ := hc r
    show a.symm _ ∈ V.1
    rw [← hr, a.symm_apply_apply]
    exact V.2.1 _, fun h => V.2.2 (by
      refine eq_top_iff.2 fun z _ => ?_
      obtain ⟨z, rfl⟩ := a.symm.surjective z
      have h' : z ∈ V.1.comap a.symm.toRingHom := by rw [h]; exact ValuationSubring.mem_top z
      exact h')⟩
  refine hU W (O.comap Ψ.symm.toRingHom) (by simp) ?_ (c δ) fun z => ?_
  · ext z
    obtain ⟨z, rfl⟩ := a.surjective z
    show Ψ.symm (algebraMap M _ (a z)) ∈ O ↔ a.symm (a z) ∈ V.1
    rw [← ha, Ψ.symm_apply_apply, a.symm_apply_apply, ← hO]
    rfl
  · obtain ⟨z, rfl⟩ := Ψ.surjective z
    show Ψ.symm (Ψ z) ∈ O ↔ Ψ.symm (c0 δ (Ψ z)) ∈ O
    rw [hc0, Ψ.symm_apply_apply, Ψ.symm_apply_apply]
    exact hδ z

theorem exists_algebraicClosure_ringEquiv_extending {M K Ω : Type} [Field M] [Field K] [Field Ω] (j : M →+* K) (ι : K →+* AlgebraicClosure M)
    (hι : ∀ m, ι (j m) = algebraMap M _ m) (e : K →+* Ω) (s : RingAut Ω) (a : M ≃+* M) (ha : ∀ m, e (j (a m)) = s (e (j m))) :
    ∃ Ψ : AlgebraicClosure M ≃+* AlgebraicClosure M, (∀ m, Ψ (algebraMap M _ m) = algebraMap M (AlgebraicClosure M) (a m)) ∧
      ∀ z z', Ψ (ι z) = ι z' → s (e z) = e z' := by
  let i := algebraMap Ω (AlgebraicClosure Ω)
  obtain ⟨f, hf⟩ : ∃ f : AlgebraicClosure M →+* AlgebraicClosure Ω, ∀ z, f (ι z) = i (e z) := by
    let := j.toAlgebra
    let := ι.toAlgebra
    let : Algebra K (AlgebraicClosure Ω) := (i.comp e).toAlgebra
    have : IsScalarTower M K (AlgebraicClosure M) := IsScalarTower.of_algebraMap_eq fun m => (hι m).symm
    have : Algebra.IsAlgebraic K (AlgebraicClosure M) := Algebra.IsAlgebraic.tower_top (K := M) K
    let f : AlgebraicClosure M →ₐ[K] AlgebraicClosure Ω := IsAlgClosed.lift
    exact ⟨f.toRingHom, f.commutes⟩
  let t := IsAlgClosure.equivOfEquiv (AlgebraicClosure Ω) (AlgebraicClosure Ω) s
  have ht : ∀ w, t (i w) = i (s w) := IsAlgClosure.equivOfEquiv_algebraMap _ _ s
  let Ψ0 := IsAlgClosure.equivOfEquiv (AlgebraicClosure M) (AlgebraicClosure M) a
  have h0 : ∀ m, Ψ0 (algebraMap M _ m) = algebraMap M _ (a m) := IsAlgClosure.equivOfEquiv_algebraMap _ _ a
  let := f.toAlgebra
  let : Algebra M (AlgebraicClosure Ω) := (f.comp (algebraMap M _)).toAlgebra
  have : IsScalarTower M (AlgebraicClosure M) (AlgebraicClosure Ω) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let φ : AlgebraicClosure M →ₐ[M] AlgebraicClosure Ω :=
    { t.toRingHom.comp (f.comp Ψ0.symm.toRingHom) with
      commutes' := fun m => by
        obtain ⟨m, rfl⟩ := a.surjective m
        show t (f (Ψ0.symm (algebraMap M _ (a m)))) = f (algebraMap M _ (a m))
        rw [← h0, Ψ0.symm_apply_apply, h0, ← hι, ← hι, hf, hf, ht, ha] }
  let δ := φ.restrictNormal' (AlgebraicClosure M)
  have hδ : ∀ x, f (δ x) = t (f (Ψ0.symm x)) := fun x => φ.restrictNormal_commutes (AlgebraicClosure M) x
  refine ⟨Ψ0.trans δ.toRingEquiv, fun m => ?_, fun z z' h => i.injective ?_⟩
  · show δ (Ψ0 _) = _
    rw [h0, δ.commutes]
  · have h' : δ (Ψ0 (ι z)) = ι z' := h
    rw [← ht, ← hf, ← hf, ← h', hδ, Ψ0.symm_apply_apply]

variable (p : ℕ) [Fact p.Prime] (Q : Type)
  [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q]
  {g : ℕ} (a b : Fin g → (⊤ : Subgroup Q))

theorem pi_eq_one_iff_fixesMaxProPUnramifiedOutside (hG : ClosedSurfaceTowers.QuotientBoundByGenus p) (hR : towerRepresentationExists p (Qb p) Q) (hS : IsOddProPSurfaceGroup p a b) (T : BranchedGaloisCover (Qb p) Q) (R : TowerInAlgebraicClosure₂ T) (hF : T.IsFreeOnPlacesWithGenus g)
    (γ : GaM R.M) : R.π γ = 1 ↔ FixesMaxProPUnramifiedOutside p (∅ : Finset (Place (Qb p) R.M)) γ := by
  obtain ⟨h1, h2⟩ := ((hR T).2 R hS.2.1).2 g hF
  exact ⟨(hG hS.1 R.M Q g a b R.π hS.2.1 hS.2.2 R.cont R.surj h2).2 h1.le γ, h2 γ⟩

theorem fullTowerSemilinearStable_of_genusBound (hG : ClosedSurfaceTowers.QuotientBoundByGenus p) (hR : towerRepresentationExists p (Qb p) Q) : fullTowerSemilinearStable p Q a b := by
  intro hS T Ω _ e s σ hF hc hs
  obtain ⟨R⟩ := (hR T).1
  have hk := pi_eq_one_iff_fixesMaxProPUnramifiedOutside p Q a b hG hR hS T R hF
  have hr : e '' fx (Qb p) T.af ⊤ = Set.range (e.comp R.j.toRingHom) := by
    rw [← R.rng]
    ext w
    constructor
    · rintro ⟨_, ⟨m, rfl⟩, rfl⟩
      exact ⟨m, rfl⟩
    · rintro ⟨m, rfl⟩
      exact ⟨_, ⟨m, rfl⟩, rfl⟩
  rw [hr] at hs
  obtain ⟨α, hα⟩ := exists_ringEquiv_restrict_of_range_stable _ s hs
  obtain ⟨Ψ, h1, h2⟩ := exists_algebraicClosure_ringEquiv_extending R.j.toRingHom R.ι R.ovr e s α hα
  have hαc : ∀ c, α (algebraMap (Qb p) R.M c) = algebraMap (Qb p) R.M (σ c) := fun c =>
    (e.comp R.j.toRingHom).injective (by
      rw [hα]
      show s (e (R.j _)) = e (R.j _)
      rw [R.j.commutes, R.j.commutes, hc])
  have key : ∀ (Φ : AlgebraicClosure R.M ≃+* AlgebraicClosure R.M) (β : R.M ≃+* R.M),
      (∀ m, Φ (algebraMap R.M _ m) = algebraMap R.M _ (β m)) →
      (∀ c : Qb p, ∃ c' : Qb p, β (algebraMap _ R.M c') = algebraMap _ R.M c) →
      ∀ z, Φ.symm (R.ι z) ∈ Set.range R.ι := fun Φ β hΦ hβ z => by
    refine (R.img _).2 fun γ hγ => ?_
    obtain ⟨γ', h3, h4⟩ := exists_conj_fixesMaxProPUnramifiedOutside Φ β hΦ hβ γ ((hk γ).1 hγ)
    apply Φ.injective
    rw [← h4, Φ.apply_symm_apply]
    exact (R.img _).1 ⟨z, rfl⟩ γ' ((hk γ').2 h3)
  intro w
  constructor
  · rintro ⟨z, hz⟩
    obtain ⟨z', hz'⟩ := key Ψ α h1 (fun c => ⟨σ.symm c, by rw [hαc]; simp⟩) z
    exact ⟨z', s.injective (by rw [← hz]; exact h2 _ _ (by rw [hz']; simp))⟩
  · rintro ⟨z, rfl⟩
    obtain ⟨z', hz'⟩ := key Ψ.symm α.symm (fun m => by rw [Ψ.symm_apply_eq, h1]; simp)
      (fun c => ⟨σ c, by rw [← hαc]; simp⟩) z
    exact ⟨z', (h2 _ _ hz'.symm).symm⟩
end ProPGrothendieck
