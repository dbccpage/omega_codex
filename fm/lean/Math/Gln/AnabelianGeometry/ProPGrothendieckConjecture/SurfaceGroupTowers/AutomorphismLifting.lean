import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupTowers.Defs
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FunctionFieldTowers.FaithfulCompactAction

noncomputable section
namespace ProPGrothendieck
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion

theorem exists_ringAut_restrict_range {K Ω : Type} [Field K] [Field Ω] (ι : K →+* Ω) (s : RingAut Ω)
    (hs : ∀ w, s w ∈ Set.range ι ↔ w ∈ Set.range ι) : ∃ τ : RingAut K, ∀ z, ι (τ z) = s (ι z) := by
  choose t ht using fun z => (hs (ι z)).2 ⟨z, rfl⟩
  let f : K →+* K :=
    { toFun := t
      map_one' := ι.injective (by rw [ht, map_one, map_one])
      map_mul' := fun x y => ι.injective (by rw [ht, map_mul, map_mul, map_mul, ht, ht])
      map_zero' := ι.injective (by rw [ht, map_zero, map_zero])
      map_add' := fun x y => ι.injective (by rw [ht, map_add, map_add, map_add, ht, ht]) }
  refine ⟨RingEquiv.ofBijective f ⟨f.injective, fun y => ?_⟩, ht⟩
  obtain ⟨x, hx⟩ := (hs (s.symm (ι y))).1 ⟨y, (s.apply_symm_apply _).symm⟩
  exact ⟨x, ι.injective ((ht x).trans (by rw [hx, s.apply_symm_apply]))⟩

theorem mem_range_iff_of_ringAut_lift {K Ω : Type} [Field K] [Field Ω] (ι : K →+* Ω) (s : RingAut Ω) (τ : RingAut K)
    (h : ∀ z, s (ι z) = ι (τ z)) (w : Ω) : s w ∈ Set.range ι ↔ w ∈ Set.range ι := by
  refine ⟨fun ⟨z, hz⟩ => ⟨τ.symm z, s.injective ?_⟩, fun ⟨z, hz⟩ => ⟨τ z, by rw [← h, hz]⟩⟩
  rw [h, τ.apply_symm_apply, hz]

section
variable {k Q : Type} [Field k] [CharZero k] [IsAlgClosed k] [Group Q] [TopologicalSpace Q] {T T' : BranchedGaloisCover k Q}

theorem isAlgebraic_algebraicClosure_over_towerField (R : TowerInAlgebraicClosure₂ T) : @Algebra.IsAlgebraic T.KK (AlgebraicClosure R.M) _ _ R.ι.toAlgebra := by
  let _ : Algebra T.KK (AlgebraicClosure R.M) := R.ι.toAlgebra
  let _ : Algebra R.M T.KK := (R.j : R.M →+* T.KK).toAlgebra
  have : IsScalarTower R.M T.KK (AlgebraicClosure R.M) := IsScalarTower.of_algebraMap_eq fun m => (R.ovr m).symm
  exact Algebra.IsAlgebraic.tower_top (K := R.M) T.KK

theorem exists_algebraicClosure_equiv_of_towerField_equiv (R : TowerInAlgebraicClosure₂ T) (R' : TowerInAlgebraicClosure₂ T') (e : T.KK ≃+* T'.KK) :
    ∃ Ψ : AlgebraicClosure R.M ≃+* AlgebraicClosure R'.M, ∀ z, Ψ (R.ι z) = R'.ι (e z) := by
  let _ : Algebra T.KK (AlgebraicClosure R.M) := R.ι.toAlgebra
  let _ : Algebra T'.KK (AlgebraicClosure R'.M) := R'.ι.toAlgebra
  have : IsAlgClosure T.KK (AlgebraicClosure R.M) := ⟨inferInstance, isAlgebraic_algebraicClosure_over_towerField R⟩
  have : IsAlgClosure T'.KK (AlgebraicClosure R'.M) := ⟨inferInstance, isAlgebraic_algebraicClosure_over_towerField R'⟩
  exact ⟨IsAlgClosure.equivOfEquiv _ _ e, IsAlgClosure.equivOfEquiv_algebraMap _ _ e⟩

theorem fixed_iff_mem_base_range (R : TowerInAlgebraicClosure₂ T) (z : T.KK) :
    (∀ d, T.af d z = z) ↔ R.ι z ∈ (algebraMap R.M (AlgebraicClosure R.M)).range := by
  rw [← R.fix]
  exact ⟨fun ⟨m, e⟩ => ⟨m, by rw [← e, R.ovr]⟩, fun ⟨m, e⟩ => ⟨m, R.ι.injective (by rw [R.ovr, e])⟩⟩
end

variable (k Q : Type) [Field k] [CharZero k] [IsAlgClosed k]
  [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q]

omit [T2Space Q] [TotallyDisconnectedSpace Q] in
theorem towerMapsRestrictExtend_holds : towerMapsRestrictExtend k Q := fun T T' R R' => by
  refine ⟨fun s hM hs => ?_, fun s τ κ _ h w => ?_, exists_algebraicClosure_equiv_of_towerField_equiv R R'⟩
  · obtain ⟨τ, hτ⟩ := exists_ringAut_restrict_range R.ι s hs
    obtain ⟨κ, hκ⟩ := exists_mulAut_of_preserves_fixedField T.inj T.lin.2 τ fun z => by rw [fixed_iff_mem_base_range R, fixed_iff_mem_base_range R, hτ, hM]
    refine ⟨τ, κ, hτ, hκ, fun γ γ' h => T.inj (RingEquiv.ext fun y => R.ι.injective ?_)⟩
    obtain ⟨z, rfl⟩ := τ.surjective y
    rw [← hκ, R.eqv, hτ, hτ, h, R.eqv]
  · obtain ⟨Ψ, hΨ⟩ := exists_algebraicClosure_equiv_of_towerField_equiv R R τ
    let γ : GaM R.M := AlgEquiv.ofRingEquiv (f := s.trans Ψ.symm) fun m => by
      show Ψ.symm (s _) = _
      rw [← R.ovr, h, ← hΨ, Ψ.symm_apply_apply]
    refine mem_range_iff_of_ringAut_lift R.ι s (τ * T.af (R.π γ)) (fun z => ?_) w
    show _ = R.ι (τ (T.af (R.π γ) z))
    rw [← hΨ, R.eqv]
    exact (Ψ.apply_symm_apply _).symm

end ProPGrothendieck
