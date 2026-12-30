import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupTowers.Defs
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CurveGroupIsomorphisms.Statement

noncomputable section
namespace ProPGrothendieck
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.NodalSurfaceGroup (ActsOnSecondHomologyBy)

theorem iso_fac {A B C : Type} [Ring A] [Ring B] [Ring C] (f : A →+* C) (g : B →+* C) (hg : Function.Injective g)
    (h : ∀ x, f x ∈ Set.range g) : ∃ u : A →+* B, ∀ x, g (u x) = f x := by
  choose u hu using h
  exact ⟨⟨⟨⟨u, hg (by simp [hu])⟩, fun x y => hg (by simp [hu])⟩, hg (by simp [hu]), fun x y => hg (by simp [hu])⟩, hu⟩

theorem iso_conj {M M' : Type} [Field M] [Field M'] (ψ : M ≃+* M') (Ψ : AlgebraicClosure M ≃+* AlgebraicClosure M')
    (h : ∀ z, Ψ (algebraMap M _ z) = algebraMap M' _ (ψ z)) (γ : GaM M) : ∃ γ' : GaM M', ∀ z, γ' (Ψ z) = Ψ (γ z) := by
  refine ⟨{ (Ψ.symm.trans γ.toRingEquiv).trans Ψ with commutes' := fun m => ?_ }, fun z => ?_⟩
  · obtain ⟨m, rfl⟩ := ψ.surjective m
    show Ψ (γ (Ψ.symm _)) = _
    rw [← h, Ψ.symm_apply_apply, γ.commutes]
  · show Ψ (γ (Ψ.symm _)) = _
    rw [Ψ.symm_apply_apply]

theorem iso_conj' {M M' : Type} [Field M] [Field M'] (ψ : M ≃+* M') (Ψ : AlgebraicClosure M ≃+* AlgebraicClosure M')
    (h : ∀ z, Ψ (algebraMap M _ z) = algebraMap M' _ (ψ z)) (γ' : GaM M') : ∃ γ : GaM M, ∀ z, γ' (Ψ z) = Ψ (γ z) := by
  obtain ⟨γ, hγ⟩ := iso_conj ψ.symm Ψ.symm (fun z => Ψ.injective (by rw [h]; simp)) γ'
  refine ⟨γ, fun z => ?_⟩
  have := hγ (Ψ z)
  rw [Ψ.symm_apply_apply] at this
  rw [this, Ψ.apply_symm_apply]

section
variable {k Q : Type} [Field k] [CharZero k] [IsAlgClosed k] [Group Q] [TopologicalSpace Q] {T T' : BranchedGaloisCover k Q} (R : TowerInAlgebraicClosure₂ T) (R' : TowerInAlgebraicClosure₂ T')

theorem iso_ex (ψ : R.M ≃+* R'.M) (Ψ : AlgebraicClosure R.M ≃+* AlgebraicClosure R'.M)
    (hs : ∀ c, ψ (algebraMap k _ c) = algebraMap k _ c) (hI : ProPCurveIsomorphisms.Ind R.π R'.π ψ Ψ (MulEquiv.refl Q)) :
    ∃ θ, T.Mor T' θ ∧ ∀ z, R'.ι (θ z) = Ψ (R.ι z) := by
  obtain ⟨u, hu⟩ := iso_fac (Ψ.toRingHom.comp R.ι) R'.ι R'.ι.injective (fun z => (R'.img _).2 fun γ' h1 => by
    obtain ⟨γ, hγ⟩ := iso_conj' ψ Ψ hI.1 γ'
    have h2 : R.π γ = 1 := (hI.2 γ γ' hγ).symm.trans h1
    show γ' (Ψ (R.ι z)) = Ψ (R.ι z)
    rw [hγ, (R.img _).1 ⟨z, rfl⟩ γ h2])
  have hu' : ∀ z, R'.ι (u z) = Ψ (R.ι z) := hu
  refine ⟨{ u with commutes' := fun c => R'.ι.injective ?_ }, fun d z => R'.ι.injective ?_, hu'⟩
  · show R'.ι (u _) = _
    rw [hu', ← R.j.commutes, ← R'.j.commutes, R.ovr, R'.ovr, hI.1, hs]
  · show R'.ι (u _) = R'.ι (T'.af d (u z))
    obtain ⟨γ, rfl⟩ := R.surj d
    obtain ⟨γ', hγ⟩ := iso_conj ψ Ψ hI.1 γ
    have h2 : R'.π γ' = R.π γ := hI.2 γ γ' hγ
    rw [hu', R.eqv, ← h2, R'.eqv, hu', hγ]

theorem iso_ind (θ : T.KK →ₐ[k] T'.KK) (hm : T.Mor T' θ) (ho : Function.Surjective θ)
    (Ψ : AlgebraicClosure R.M ≃+* AlgebraicClosure R'.M) (hΨ : ∀ z, Ψ (R.ι z) = R'.ι (θ z)) :
    ∃ ψ : R.M ≃+* R'.M, (∀ c, ψ (algebraMap k _ c) = algebraMap k _ c) ∧ ProPCurveIsomorphisms.Ind R.π R'.π ψ Ψ (MulEquiv.refl Q) := by
  obtain ⟨u, hu⟩ := iso_fac (θ.comp R.j).toRingHom R'.j.toRingHom R'.j.toRingHom.injective (fun m => (R'.fix _).2 fun d => by
    show T'.af d (θ (R.j m)) = θ (R.j m)
    rw [← hm, (R.fix _).1 ⟨m, rfl⟩])
  have hu' : ∀ m, R'.j (u m) = θ (R.j m) := hu
  have hb : Function.Bijective u := by
    refine ⟨u.injective, fun m' => ?_⟩
    obtain ⟨z, hz⟩ := ho (R'.j m')
    obtain ⟨m, rfl⟩ := (R.fix z).2 fun d => θ.toRingHom.injective (by
      show θ _ = θ _
      rw [hm, hz, (R'.fix _).1 ⟨m', rfl⟩])
    exact ⟨m, R'.j.toRingHom.injective ((hu' m).trans hz)⟩
  refine ⟨RingEquiv.ofBijective u hb, fun c => R'.j.toRingHom.injective ?_, fun m => ?_, fun γ γ' hγ => ?_⟩
  · show R'.j (u _) = R'.j _
    rw [hu', R.j.commutes, R'.j.commutes, θ.commutes]
  · show _ = algebraMap _ _ (u m)
    rw [← R.ovr, ← R'.ovr, hΨ, hu']
  · show R'.π γ' = R.π γ
    refine T'.inj (RingEquiv.ext fun z => R'.ι.injective ?_)
    obtain ⟨z, rfl⟩ := ho z
    rw [R'.eqv, ← hm, ← hΨ, ← hΨ, R.eqv, hγ]
end

variable (p : ℕ) [Fact p.Prime] (Q : Type)
  [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q]
  {g : ℕ} (a b : Fin g → (⊤ : Subgroup Q))

theorem iso_cut (hC : CurveGroupIsomorphisms.IsomTheoremCompleteCurves p) (hO : openSubgroupsFiniteConstants p) (hN : liftsDifferByInner p (Qb p) Q a b) (hR : towerRepresentationExists p (Qb p) Q) (hL : towerMapsRestrictExtend (Qb p) Q)
    (hU : fullTowerOfCompleteCurve p Q a b) (hF : FullTowerSolutionEqTop (Qb p) Q) : SurfaceTowerUniqueMorphism p Q a b := by
  intro hS T T' hT hT' hSt
  obtain ⟨R⟩ := (hR T).1
  obtain ⟨R'⟩ := (hR T').1
  obtain ⟨B, -, hB⟩ := hN T
  obtain ⟨B', -, hB'⟩ := hN T'
  obtain ⟨G1, ρ1, α, ε, hG, hW, hv⟩ := hU hS T R B hT
  obtain ⟨G1', ρ1', α', ε', hG', hW', hv'⟩ := hU hS T' R' B' hT'
  obtain ⟨c, hc⟩ := hSt B B'
  obtain ⟨U, hUo, hUc⟩ := hO.1 c
  have hg : 2 ≤ g := hS.2.2.1
  have hM : ProPCurveIsomorphisms.IsOpenOuterEquivariant p 1 ρ1 ρ1' (MulEquiv.refl Q) := by
    refine ⟨U, hUo, fun σ σ' hσ he => ?_⟩
    have he' : (σ' : padicAbsGaloisGroup p) = σ := by simpa using he
    obtain ⟨τ, τ', κ, h1, h2, -⟩ := hc σ ((hUc _).1 hσ)
    obtain ⟨s, hs⟩ := hv σ
    obtain ⟨s', hs'⟩ := hv' σ'
    rw [he'] at hs'
    obtain ⟨⟨u, -, hu⟩, -⟩ := hB _ _ _ _ _ h1 hs
    obtain ⟨⟨u', -, hu'⟩, -⟩ := hB' _ _ _ _ _ hs' h2
    refine ⟨u * u', fun y => ?_⟩
    show ρ1 σ y = u * u' * ρ1' σ' y * (u * u')⁻¹
    rw [hu, hu']; group
  obtain ⟨⟨ψ, Ψ, hψ, hI⟩, hq⟩ := hC hS.1 G1 Q ρ1 g _ R.M _ _ R.π α ε G1' Q ρ1' g _ R'.M _ _ R'.π α' ε' 1 (MulEquiv.refl Q)
    hW hW' hG hG' hg hg continuous_id hM
  obtain ⟨θ, hθ, hι⟩ := iso_ex R R' ψ Ψ hψ hI
  refine ⟨θ, hθ, fun θ1 h1 => AlgHom.ext fun z => R'.ι.injective ?_⟩
  have ho : Function.Surjective θ1 := AlgHom.fieldRange_eq_top.1 (hF T' g _ hg hT' ⟨T, θ1, hT, h1, rfl⟩)
  obtain ⟨Ψ1, hΨ1⟩ := (hL T T' R R').2.2 (RingEquiv.ofBijective θ1.toRingHom ⟨θ1.toRingHom.injective, ho⟩)
  have hΨ1' : ∀ z, Ψ1 (R.ι z) = R'.ι (θ1 z) := hΨ1
  obtain ⟨ψ1, hψ1, hI1⟩ := iso_ind R R' θ1 h1 ho Ψ1 hΨ1'
  rw [hι, ← hΨ1']
  exact (hq ψ ψ1 Ψ Ψ1 hψ hI hψ1 hI1 ⟨R.ι z, (IntermediateField.mem_fixedField_iff _ _).2 fun γ hγ =>
    (R.img _).1 ⟨z, rfl⟩ γ hγ⟩).symm
end ProPGrothendieck
