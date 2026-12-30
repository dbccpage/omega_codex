import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.PointPushing.ConjugationRelation
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.PointPushing.FrobeniusPowers

noncomputable section

namespace PadicSections
namespace G

open B

def TransportContinuousAut {G₁ G₂ : Type} [Group G₁] [TopologicalSpace G₁] [Group G₂] [TopologicalSpace G₂]
    (red' : G₁ ≃ₜ* G₂) (c : G₁ ≃ₜ* G₁) : G₂ ≃ₜ* G₂ :=
  red'.symm.trans (c.trans red')

theorem transportContinuousAut_apply {G₁ G₂ : Type} [Group G₁] [TopologicalSpace G₁] [Group G₂]
    [TopologicalSpace G₂] (red' : G₁ ≃ₜ* G₂) (c : G₁ ≃ₜ* G₁) (σ : G₂) :
    TransportContinuousAut red' c σ = red' (c (red'.symm σ)) := rfl

section
variable {k L A F AA : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
  [Field F] [Algebra A F] [Algebra L F] [Field AA] [Algebra F AA] {l : ℕ} {S : Set (HPlace k L)}
  {x : HPlace k L}

theorem liftConjTransport_res (io : twT k L A l S →+* twT A F AA l (ConstantAndGenericPlaces k L A F S))
    (hio : ∀ (γ : towerGaloisGroup₂ A F AA l (ConstantAndGenericPlaces k L A F S)) (y : twT k L A l S), ∃ y', γ (io y) = io y')
    (red' : towerGaloisGroup₂ A F AA l (ConstantAndGenericPlaces k L A F S) ≃ₜ* towerGaloisGroup₂ k L A l (insert x S))
    (hred : ∀ γ (y y₁ : twT k L A l S), γ (io y) = io y₁ →
      red' γ (TowerInclusionOfSubset (Set.subset_insert x S) y) = TowerInclusionOfSubset (Set.subset_insert x S) y₁)
    (si : A ≃+* A) (g : towerGaloisGroup₂ k L A l S)
    (τ : twT A F AA l (ConstantAndGenericPlaces k L A F S) ≃+* twT A F AA l (ConstantAndGenericPlaces k L A F S))
    (hl : IsLiftToGenericTower io si g.toRingEquiv τ)
    (c : towerGaloisGroup₂ A F AA l (ConstantAndGenericPlaces k L A F S) ≃ₜ* towerGaloisGroup₂ A F AA l (ConstantAndGenericPlaces k L A F S))
    (hc : ∀ γ, twIsConj τ γ (c γ)) (σ : towerGaloisGroup₂ k L A l (insert x S)) (y w : twT k L A l S)
    (hw : σ (TowerInclusionOfSubset (Set.subset_insert x S) (g.symm y)) = TowerInclusionOfSubset (Set.subset_insert x S) w) :
    TransportContinuousAut red' c σ (TowerInclusionOfSubset (Set.subset_insert x S) y) =
      TowerInclusionOfSubset (Set.subset_insert x S) (g w) := by
  rw [transportContinuousAut_apply]
  obtain ⟨y₂, hy₂⟩ := hio (red'.symm σ) (g.toRingEquiv.symm y)
  have h1 := hred _ _ _ hy₂
  rw [ContinuousMulEquiv.apply_symm_apply] at h1
  have h2 : w = y₂ := by
    have := hw.symm.trans h1
    exact Subtype.ext (by simpa using congrArg (fun v : twT k L A l (insert x S) => (v : A)) this)
  subst h2
  have h3 := isLiftToGenericTower_conj hl _ _ (hc (red'.symm σ)) y w hy₂
  exact hred _ _ _ h3

end

end G
end PadicSections

namespace PadicSections
namespace G

open B

section
variable {k L A F AA : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
  [Field F] [Algebra A F] [Algebra L F] [Field AA] [Algebra F AA] {l : ℕ} {S : Set (HPlace k L)}
  {x : HPlace k L} {z : ℕ → k} {W : towerPlace k L A l (insert x S)} {r : ℕ}
  {Wc : Fin r → towerPlace k L A l (insert x S)} {D : SdDatum l} {e : D.E ≃ₜ* towerGaloisGroup₂ k L A l (insert x S)}
  {hr : D.r = r} {eb : DatumQuotientGroup D ≃ₜ* towerGaloisGroup₂ k L A l S}

def LiftFactorizationHyp (io : twT k L A l S →+* twT A F AA l (ConstantAndGenericPlaces k L A F S)) : Prop :=
  ∀ (si : A ≃+* A) (h : twT k L A l S ≃+* twT k L A l S)
    (τ : twT A F AA l (ConstantAndGenericPlaces k L A F S) ≃+* twT A F AA l (ConstantAndGenericPlaces k L A F S)),
    (∀ y, h y = y) → (∀ y : twT k L A l S, si (y : A) = (y : A)) → IsLiftToGenericTower io si h τ →
    ∃ j : towerGaloisGroup₂ A F AA l (ConstantAndGenericPlaces k L A F S), (∀ y, j (io y) = io y) ∧
      ∀ γ γ', twIsConj τ γ γ' → γ' = j * γ * j⁻¹

theorem liftConjTransport_fixJ (hdat : isTowerDatum z W Wc D e hr eb)
    (io : twT k L A l S →+* twT A F AA l (ConstantAndGenericPlaces k L A F S))
    (red' : towerGaloisGroup₂ A F AA l (ConstantAndGenericPlaces k L A F S) ≃ₜ* towerGaloisGroup₂ k L A l (insert x S))
    (hred : ∀ γ (y y₁ : twT k L A l S), γ (io y) = io y₁ →
      red' γ (TowerInclusionOfSubset (Set.subset_insert x S) y) = TowerInclusionOfSubset (Set.subset_insert x S) y₁)
    (si : A ≃+* A) (g : towerGaloisGroup₂ k L A l S)
    (τ : twT A F AA l (ConstantAndGenericPlaces k L A F S) ≃+* twT A F AA l (ConstantAndGenericPlaces k L A F S))
    (hl : IsLiftToGenericTower io si g.toRingEquiv τ)
    (c : towerGaloisGroup₂ A F AA l (ConstantAndGenericPlaces k L A F S) ≃ₜ* towerGaloisGroup₂ A F AA l (ConstantAndGenericPlaces k L A F S))
    (hc : ∀ γ, twIsConj τ γ (c γ)) (j : towerGaloisGroup₂ A F AA l (ConstantAndGenericPlaces k L A F S)) (hj : ∀ y, j (io y) = io y) :
    red' (c j) ∈ (Subgroup.normalClosure (twStab W : Set (towerGaloisGroup₂ k L A l (insert x S)))).topologicalClosure := by
  refine mem_inertia_normalClosure_of_fixes_lower hdat _ (fun y => hred _ _ _ ?_)
  have := isLiftToGenericTower_conj hl j (c j) (hc j) y (g.toRingEquiv.symm y) (hj _)
  rwa [RingEquiv.apply_symm_apply] at this

theorem liftConjTransport_p1 (hdat : isTowerDatum z W Wc D e hr eb)
    (io : twT k L A l S →+* twT A F AA l (ConstantAndGenericPlaces k L A F S)) (hFac : LiftFactorizationHyp io)
    (red' : towerGaloisGroup₂ A F AA l (ConstantAndGenericPlaces k L A F S) ≃ₜ* towerGaloisGroup₂ k L A l (insert x S))
    (hred : ∀ γ (y y₁ : twT k L A l S), γ (io y) = io y₁ →
      red' γ (TowerInclusionOfSubset (Set.subset_insert x S) y) = TowerInclusionOfSubset (Set.subset_insert x S) y₁)
    (siA siB siC : A ≃+* A) (gA gB gC : towerGaloisGroup₂ k L A l S)
    (taA taB taC : twT A F AA l (ConstantAndGenericPlaces k L A F S) ≃+* twT A F AA l (ConstantAndGenericPlaces k L A F S))
    (hlA : IsLiftToGenericTower io siA gA.toRingEquiv taA) (hlB : IsLiftToGenericTower io siB gB.toRingEquiv taB)
    (hlC : IsLiftToGenericTower io siC gC.toRingEquiv taC)
    (hsA : ∀ y : twT k L A l S, siA (y : A) = (gA y : A)) (hsB : ∀ y : twT k L A l S, siB (y : A) = (gB y : A))
    (hsC : ∀ y : twT k L A l S, siC (y : A) = (gC y : A)) (hC : gC = gA * gB)
    (cA cB cC : towerGaloisGroup₂ A F AA l (ConstantAndGenericPlaces k L A F S) ≃ₜ* towerGaloisGroup₂ A F AA l (ConstantAndGenericPlaces k L A F S))
    (hcA : ∀ γ, twIsConj taA γ (cA γ)) (hcB : ∀ γ, twIsConj taB γ (cB γ)) (hcC : ∀ γ, twIsConj taC γ (cC γ)) :
    ∃ j ∈ (Subgroup.normalClosure (twStab W : Set (towerGaloisGroup₂ k L A l (insert x S)))).topologicalClosure,
      ∀ σ, TransportContinuousAut red' cA (TransportContinuousAut red' cB σ) = j * TransportContinuousAut red' cC σ * j⁻¹ := by
  have hl := isLiftToGenericTower_trans (isLiftToGenericTower_symm hlC) (isLiftToGenericTower_trans hlA hlB)
  have hid : ∀ y, ((gB.toRingEquiv.trans gA.toRingEquiv).trans gC.toRingEquiv.symm) y = y := by
    intro y
    simp only [RingEquiv.trans_apply]
    rw [RingEquiv.symm_apply_eq]
    show gA (gB y) = gC y
    rw [hC]; rfl
  have hfix : ∀ y : twT k L A l S, ((siB.trans siA).trans siC.symm) (y : A) = (y : A) := by
    intro y
    simp only [RingEquiv.trans_apply]
    rw [hsB, hsA, RingEquiv.symm_apply_eq, hsC, hC]; rfl
  obtain ⟨j, hjio, hj⟩ := hFac _ _ _ hid hfix hl
  refine ⟨red' (cC j), liftConjTransport_fixJ hdat io red' hred siC gC taC hlC cC hcC j hjio, fun σ => ?_⟩
  have hconj := twIsConj_trans (twIsConj_trans (hcB (red'.symm σ)) (hcA _))
    (twIsConj_symm_equiv_symm cC hcC (cA (cB (red'.symm σ))))
  have h1 := hj _ _ hconj
  have h2 : cA (cB (red'.symm σ)) = cC (j * red'.symm σ * j⁻¹) := by
    rw [← h1, ContinuousMulEquiv.apply_symm_apply]
  simp only [transportContinuousAut_apply, ContinuousMulEquiv.symm_apply_apply]
  rw [h2, map_mul, map_mul, map_inv, map_mul, map_mul, map_inv]

end

end G
end PadicSections

namespace PadicSections
namespace G

open B

section
variable {k L A F AA : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
  [Field F] [Algebra A F] [Algebra L F] [Field AA] [Algebra F AA] {l : ℕ} {S : Set (HPlace k L)}
  {x : HPlace k L} {z : ℕ → k} {W : towerPlace k L A l (insert x S)} {r : ℕ}
  {Wc : Fin r → towerPlace k L A l (insert x S)} {D : SdDatum l} {e : D.E ≃ₜ* towerGaloisGroup₂ k L A l (insert x S)}
  {hr : D.r = r} {eb : DatumQuotientGroup D ≃ₜ* towerGaloisGroup₂ k L A l S}

theorem liftConjTransport_p5 (hdat : isTowerDatum z W Wc D e hr eb)
    (io : twT k L A l S →+* twT A F AA l (ConstantAndGenericPlaces k L A F S)) (hFac : LiftFactorizationHyp io)
    (red' : towerGaloisGroup₂ A F AA l (ConstantAndGenericPlaces k L A F S) ≃ₜ* towerGaloisGroup₂ k L A l (insert x S))
    (hred : ∀ γ (y y₁ : twT k L A l S), γ (io y) = io y₁ →
      red' γ (TowerInclusionOfSubset (Set.subset_insert x S) y) = TowerInclusionOfSubset (Set.subset_insert x S) y₁)
    (φ : twT k L A l S ≃+* twT k L A l S) (si0 siB siC : A ≃+* A) (gB gC : towerGaloisGroup₂ k L A l S)
    (ta0 taB taC : twT A F AA l (ConstantAndGenericPlaces k L A F S) ≃+* twT A F AA l (ConstantAndGenericPlaces k L A F S))
    (hl0 : IsLiftToGenericTower io si0 φ ta0) (hlB : IsLiftToGenericTower io siB gB.toRingEquiv taB)
    (hlC : IsLiftToGenericTower io siC gC.toRingEquiv taC)
    (hs0 : ∀ y : twT k L A l S, si0 (y : A) = (φ y : A)) (hsB : ∀ y : twT k L A l S, siB (y : A) = (gB y : A))
    (hsC : ∀ y : twT k L A l S, siC (y : A) = (gC y : A))
    (hC : ∀ y : twT k L A l S, (gC y : A) = (φ (gB (φ.symm y)) : A))
    (c0 cB cC : towerGaloisGroup₂ A F AA l (ConstantAndGenericPlaces k L A F S) ≃ₜ* towerGaloisGroup₂ A F AA l (ConstantAndGenericPlaces k L A F S))
    (hc0 : ∀ γ, twIsConj ta0 γ (c0 γ)) (hcB : ∀ γ, twIsConj taB γ (cB γ)) (hcC : ∀ γ, twIsConj taC γ (cC γ))
    (Φ : towerGaloisGroup₂ k L A l (insert x S) ≃ₜ* towerGaloisGroup₂ k L A l (insert x S))
    (kk : towerGaloisGroup₂ k L A l (insert x S))
    (hk : kk ∈ (Subgroup.normalClosure (twStab W : Set (towerGaloisGroup₂ k L A l (insert x S)))).topologicalClosure)
    (hbar : ∀ γ, red' (c0 γ) = kk * Φ (red' γ) * kk⁻¹)
    (hpres : ∀ σ ∈ (Subgroup.normalClosure (twStab W : Set (towerGaloisGroup₂ k L A l (insert x S)))).topologicalClosure,
      TransportContinuousAut red' cC σ ∈
        (Subgroup.normalClosure (twStab W : Set (towerGaloisGroup₂ k L A l (insert x S)))).topologicalClosure) :
    ∃ j ∈ (Subgroup.normalClosure (twStab W : Set (towerGaloisGroup₂ k L A l (insert x S)))).topologicalClosure,
      ∀ σ, Φ (TransportContinuousAut red' cB (Φ.symm σ)) = j * TransportContinuousAut red' cC σ * j⁻¹ := by
  set J := (Subgroup.normalClosure (twStab W : Set (towerGaloisGroup₂ k L A l (insert x S)))).topologicalClosure
  have hl := isLiftToGenericTower_trans (isLiftToGenericTower_symm hlC)
    (isLiftToGenericTower_trans hl0 (isLiftToGenericTower_trans hlB (isLiftToGenericTower_symm hl0)))
  have hid : ∀ y, (((φ.symm.trans gB.toRingEquiv).trans φ).trans gC.toRingEquiv.symm) y = y := by
    intro y
    simp only [RingEquiv.trans_apply]
    rw [RingEquiv.symm_apply_eq]
    exact Subtype.ext (hC y).symm
  have hs0' : ∀ y : twT k L A l S, si0.symm (y : A) = (φ.symm y : A) := by
    intro y
    rw [RingEquiv.symm_apply_eq, hs0, RingEquiv.apply_symm_apply]
  have hfix : ∀ y : twT k L A l S, (((si0.symm.trans siB).trans si0).trans siC.symm) (y : A) = (y : A) := by
    intro y
    simp only [RingEquiv.trans_apply]
    rw [hs0', hsB, hs0, RingEquiv.symm_apply_eq, hsC, hC]
  obtain ⟨j, hjio, hj⟩ := hFac _ _ _ hid hfix hl
  have hjJ := liftConjTransport_fixJ hdat io red' hred siC gC taC hlC cC hcC j hjio
  have e2 : ∀ δ, c0 (cB (c0.symm δ)) = cC (j * δ * j⁻¹) := by
    intro δ
    have hconj := twIsConj_trans (twIsConj_trans (twIsConj_trans
      (twIsConj_symm_equiv_symm c0 hc0 δ) (hcB _)) (hc0 _)) (twIsConj_symm_equiv_symm cC hcC (c0 (cB (c0.symm δ))))
    rw [← hj _ _ hconj, ContinuousMulEquiv.apply_symm_apply]
  have eΦ : ∀ σ', Φ σ' = kk⁻¹ * red' (c0 (red'.symm σ')) * kk := by
    intro σ'
    rw [hbar, ContinuousMulEquiv.apply_symm_apply]; group
  have eΦs : ∀ σ, red'.symm (Φ.symm σ) = c0.symm (red'.symm (kk * σ * kk⁻¹)) := by
    intro σ
    apply c0.injective
    rw [ContinuousMulEquiv.apply_symm_apply]
    apply red'.injective
    rw [ContinuousMulEquiv.apply_symm_apply, hbar, ContinuousMulEquiv.apply_symm_apply,
      ContinuousMulEquiv.apply_symm_apply]
  refine ⟨kk⁻¹ * red' (cC j) * TransportContinuousAut red' cC kk,
    J.mul_mem (J.mul_mem (J.inv_mem hk) hjJ) (hpres kk hk), fun σ => ?_⟩
  rw [eΦ, transportContinuousAut_apply, ContinuousMulEquiv.symm_apply_apply, eΦs, e2]
  have e6 : red' (cC (j * red'.symm (kk * σ * kk⁻¹) * j⁻¹)) =
      red' (cC j) * red' (cC (red'.symm (kk * σ * kk⁻¹))) * (red' (cC j))⁻¹ := by
    simp only [map_mul, map_inv]
  have e5 : red' (cC (red'.symm (kk * σ * kk⁻¹))) = TransportContinuousAut red' cC kk *
      TransportContinuousAut red' cC σ * (TransportContinuousAut red' cC kk)⁻¹ := by
    rw [← transportContinuousAut_apply, map_mul, map_mul, map_inv]
  rw [e6, e5]
  group

end

end G
end PadicSections
