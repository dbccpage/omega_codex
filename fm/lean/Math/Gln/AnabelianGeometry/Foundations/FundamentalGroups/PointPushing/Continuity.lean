import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.PointPushing.GenericLifts

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.V

variable {k L A F AA : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] [Algebra k A]
  [IsScalarTower k L A] [Field F] [Algebra A F] [Algebra L F] [Field AA] [Algebra F AA] {l : ℕ}
  {S : Set (HPlace k L)} {x : HPlace k L} {z : ℕ → k} {W : towerPlace k L A l (insert x S)} {r : ℕ}
  {Wc : Fin r → towerPlace k L A l (insert x S)} {D : SdDatum l} {e : D.E ≃ₜ* towerGaloisGroup₂ k L A l (insert x S)}
  {hr : D.r = r} {eb : DatumQuotientGroup D ≃ₜ* towerGaloisGroup₂ k L A l S}

theorem liftFactorizationHyp_of_algebraMap_compat (hSmoothWhittakerFactorisation : TrivialLiftActsInner) (hFB : IsBaseChangeFunctionField k L A F) (hAAc : IsAlgClosed AA)
    (hAAa : Algebra.IsAlgebraic F AA) (hl : l.Prime) (hl0 : (l : k) ≠ 0) (hCI : PadicSections.V.IsAlgebraicOverFiniteField k)
    (hS : twHypS S) (io : twT k L A l S →+* twT A F AA l (ConstantAndGenericPlaces k L A F S))
    (hioL : ∀ a : L, io (algebraMap L _ a) = algebraMap F _ (algebraMap L F a)) :
    LiftFactorizationHyp io := by
  intro si h τ hh hsi hl'
  have hsiL : ∀ a : L, si (algebraMap L A a) = algebraMap L A a := fun a => hsi (algebraMap L _ a)
  let siL : A ≃ₐ[L] A := AlgEquiv.ofRingEquiv hsiL
  obtain ⟨j, hj, hj'⟩ := hSmoothWhittakerFactorisation k L A F AA l hFB hAAc hAAa hl hl0 hCI S hS io hioL siL hsi τ
    (fun y => by rw [hl'.1, hh]) hl'.2
  exact ⟨j, hj, hj'⟩

theorem genericLift_cont (hCont : LiftActionContinuous) (hResOpen : RestrictionOpenSubgroup)
    (hKeepF : LiftPreservesFunctionField) (hAd : GaloisConjHomeomorphism) (hdat : isTowerDatum z W Wc D e hr eb)
    (hFB : IsBaseChangeFunctionField k L A F) (hAAc : IsAlgClosed AA)
    (hAAa : Algebra.IsAlgebraic F AA) (hl : l.Prime) (hl0 : (l : k) ≠ 0) (hSf : S.Finite)
    (io : twT k L A l S →+* twT A F AA l (ConstantAndGenericPlaces k L A F S))
    (hioL : ∀ a : L, io (algebraMap L _ a) = algebraMap F _ (algebraMap L F a))
    (hFac : LiftFactorizationHyp io)
    (red' : towerGaloisGroup₂ A F AA l (ConstantAndGenericPlaces k L A F S) ≃ₜ* towerGaloisGroup₂ k L A l (insert x S))
    (hred : ∀ γ (y y₁ : twT k L A l S), γ (io y) = io y₁ →
      red' γ (TowerInclusionOfSubset (Set.subset_insert x S) y) = TowerInclusionOfSubset (Set.subset_insert x S) y₁)
    (si : towerGaloisGroup₂ k L A l S → (A ≃+* A))
    (ta : towerGaloisGroup₂ k L A l S → (twT A F AA l (ConstantAndGenericPlaces k L A F S) ≃+* twT A F AA l (ConstantAndGenericPlaces k L A F S)))
    (c : towerGaloisGroup₂ k L A l S → (towerGaloisGroup₂ A F AA l (ConstantAndGenericPlaces k L A F S) ≃ₜ* towerGaloisGroup₂ A F AA l (ConstantAndGenericPlaces k L A F S)))
    (hlg : ∀ g, IsLiftToGenericTower io (si g) g.toRingEquiv (ta g))
    (hsT : ∀ g (y : twT k L A l S), si g (y : A) = (g y : A))
    (hc : ∀ g γ, twIsConj (ta g) γ (c g γ)) :
    ∀ U : Subgroup (towerGaloisGroup₂ k L A l (insert x S)), U.Normal →
      IsOpen (U : Set (towerGaloisGroup₂ k L A l (insert x S))) →
      ∃ V : Set (towerGaloisGroup₂ k L A l S), IsOpen V ∧ (1 : towerGaloisGroup₂ k L A l S) ∈ V ∧ ∀ g ∈ V,
        ∃ j ∈ (Subgroup.normalClosure (twStab W : Set (towerGaloisGroup₂ k L A l (insert x S)))).topologicalClosure,
          ∀ σ, TransportContinuousAut red' (c g) σ * (j * σ * j⁻¹)⁻¹ ∈ U := by
  intro U hU hUo
  have hn : (U.map red'.symm.toMulEquiv.toMonoidHom).Normal := Subgroup.Normal.map hU _ red'.symm.surjective
  have ho : IsOpen ((U.map red'.symm.toMulEquiv.toMonoidHom : Subgroup _) :
      Set (towerGaloisGroup₂ A F AA l (ConstantAndGenericPlaces k L A F S))) := by
    rw [Subgroup.coe_map]
    exact red'.symm.toHomeomorph.isOpenMap _ hUo
  obtain ⟨V, hVo, hV⟩ := hCont k L A F AA l hFB hAAc hAAa hl hl0 S hSf io hioL _ hn ho
  have : IsAlgClosed A := hFB.2.2.1
  obtain ⟨U0, hU0o, h1, hU0⟩ := hResOpen k L A l S hFB.2.2.1 hFB.2.2.2.1 V hVo
  refine ⟨U0, hU0o, h1, fun g hg => ?_⟩
  obtain ⟨si', hsi'V, hsi'⟩ := hU0 g hg
  obtain ⟨τ', hlift', hτ'U⟩ := hV si' hsi'V
  have hl' : IsLiftToGenericTower io si'.toRingEquiv g.toRingEquiv τ' :=
    ⟨fun y => hlift'.1 y (g y) (hsi' y).symm, hlift'.2⟩
  have hl5 := isLiftToGenericTower_trans (isLiftToGenericTower_symm hl') (hlg g)
  have hid : ∀ y, (g.toRingEquiv.trans g.toRingEquiv.symm) y = y := fun y => by simp
  have hfix : ∀ y : twT k L A l S, ((si g).trans si'.toRingEquiv.symm) (y : A) = (y : A) := by
    intro y
    simp only [RingEquiv.trans_apply]
    rw [hsT, RingEquiv.symm_apply_eq]
    exact (hsi' y).symm
  obtain ⟨j5, hyp430, hj5⟩ := hFac _ _ _ hid hfix hl5
  have hgL : ∀ a : L, g.toRingEquiv (algebraMap L _ a) = algebraMap L _ a := fun a => g.commutes a
  have hgL' : ∀ a : L, g.toRingEquiv.symm (algebraMap L _ a) = algebraMap L _ a := fun a => g.symm.commutes a
  obtain ⟨hF1, hF2⟩ := hKeepF k L A F AA l hFB hAAc hAAa hl hl0 S hSf io hioL si'.toRingEquiv
    g.toRingEquiv τ' (fun a => ⟨a, hgL a⟩) (fun a => ⟨a, hgL' a⟩) hl'.1 hl'.2
  obtain ⟨c', hc'⟩ := hAd F _ τ' hF1 hF2
  refine ⟨red' j5, mem_inertia_normalClosure_of_fixes_lower hdat _ (fun y => hred _ _ _ (hyp430 y)), fun σ => ?_⟩
  set γ := red'.symm σ
  set X := c'.symm (c g γ)
  have hX : twIsConj ((ta g).trans τ'.symm) γ X :=
    twIsConj_trans (hc g γ) (twIsConj_symm_equiv_symm c' (fun γ m => hc' γ m) (c g γ))
  have hXe := hj5 γ X hX
  have hU' := hτ'U X (c' X) (fun m => hc' X m)
  rw [ContinuousMulEquiv.apply_symm_apply] at hU'
  obtain ⟨u, hu, hu'⟩ := hU'
  have : u = red' (c g γ * X⁻¹) := by
    rw [← hu']
    show u = red' (red'.symm u)
    rw [ContinuousMulEquiv.apply_symm_apply]
  have e7 : red' (c g γ) * (red' j5 * σ * (red' j5)⁻¹)⁻¹ = u := by
    rw [this, map_mul, map_inv, hXe, map_mul, map_mul, map_inv, ContinuousMulEquiv.apply_symm_apply]
  show red' (c g γ) * (red' j5 * σ * (red' j5)⁻¹)⁻¹ ∈ U
  rw [e7]; exact hu

end G
end PadicSections
