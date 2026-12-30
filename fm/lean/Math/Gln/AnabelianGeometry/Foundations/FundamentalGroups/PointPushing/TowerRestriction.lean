import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.PointPushing.GenericPointLemmas

noncomputable section

namespace PadicSections
namespace G

open B

variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l : ℕ}

def RestrictRingAutLowerTower {S S' : Set (HPlace k L)} (h : S ⊆ S') (ψ : twT k L A l S' ≃+* twT k L A l S')
    (hk : ∀ y : twT k L A l S', (y : A) ∈ twT k L A l S →
      ((ψ y : twT k L A l S') : A) ∈ twT k L A l S ∧ ((ψ.symm y : twT k L A l S') : A) ∈ twT k L A l S) :
    twT k L A l S ≃+* twT k L A l S where
  toFun y := ⟨(ψ (TowerInclusionOfSubset h y) : A), (hk _ (by simp)).1⟩
  invFun y := ⟨(ψ.symm (TowerInclusionOfSubset h y) : A), (hk _ (by simp)).2⟩
  left_inv y := by
    apply Subtype.ext
    have : TowerInclusionOfSubset h (⟨(ψ (TowerInclusionOfSubset h y) : A), (hk _ (by simp)).1⟩ : twT k L A l S) =
        ψ (TowerInclusionOfSubset h y) := Subtype.ext (by simp)
    simp only [this, RingEquiv.symm_apply_apply, towerInclusionOfSubset_val]
  right_inv y := by
    apply Subtype.ext
    have : TowerInclusionOfSubset h (⟨(ψ.symm (TowerInclusionOfSubset h y) : A), (hk _ (by simp)).2⟩ : twT k L A l S) =
        ψ.symm (TowerInclusionOfSubset h y) := Subtype.ext (by simp)
    simp only [this, RingEquiv.apply_symm_apply, towerInclusionOfSubset_val]
  map_mul' a b := by
    apply Subtype.ext
    simp [TowerInclusionOfSubset]
  map_add' a b := by
    apply Subtype.ext
    simp [TowerInclusionOfSubset]

theorem restrictRingAutLowerTower_incl {S S' : Set (HPlace k L)} (h : S ⊆ S') (ψ : twT k L A l S' ≃+* twT k L A l S')
    (hk : ∀ y : twT k L A l S', (y : A) ∈ twT k L A l S →
      ((ψ y : twT k L A l S') : A) ∈ twT k L A l S ∧ ((ψ.symm y : twT k L A l S') : A) ∈ twT k L A l S)
    (y : twT k L A l S) : TowerInclusionOfSubset h (RestrictRingAutLowerTower h ψ hk y) = ψ (TowerInclusionOfSubset h y) :=
  Subtype.ext (by simp [RestrictRingAutLowerTower])

theorem restrictRingAutLowerTower_symm_incl {S S' : Set (HPlace k L)} (h : S ⊆ S')
    (ψ : twT k L A l S' ≃+* twT k L A l S')
    (hk : ∀ y : twT k L A l S', (y : A) ∈ twT k L A l S →
      ((ψ y : twT k L A l S') : A) ∈ twT k L A l S ∧ ((ψ.symm y : twT k L A l S') : A) ∈ twT k L A l S)
    (y : twT k L A l S) :
    TowerInclusionOfSubset h ((RestrictRingAutLowerTower h ψ hk).symm y) = ψ.symm (TowerInclusionOfSubset h y) :=
  Subtype.ext (by simp [RestrictRingAutLowerTower])


section
variable {S : Set (HPlace k L)} {x : HPlace k L} {z : ℕ → k} {W : towerPlace k L A l (insert x S)} {r : ℕ}
  {Wc : Fin r → towerPlace k L A l (insert x S)} {D : SdDatum l} {e : D.E ≃ₜ* towerGaloisGroup₂ k L A l (insert x S)}
  {hr : D.r = r} {eb : DatumQuotientGroup D ≃ₜ* towerGaloisGroup₂ k L A l S}

theorem quotient_action_eq_towerInclusion_action (hdat : isTowerDatum z W Wc D e hr eb) (u : D.E) (y : twT k L A l S) :
    ((eb (u : DatumQuotientGroup D) y : twT k L A l S) : A) =
      ((e u (TowerInclusionOfSubset (Set.subset_insert x S) y) : twT k L A l (insert x S)) : A) :=
  hdat.1 u y _ (towerInclusionOfSubset_val _ y)

theorem apply_towerInclusion_eq_of_mem_closure (hdat : isTowerDatum z W Wc D e hr eb) (σ : towerGaloisGroup₂ k L A l (insert x S))
    (hσ : σ ∈ (Subgroup.normalClosure (twStab W : Set (towerGaloisGroup₂ k L A l (insert x S)))).topologicalClosure)
    (y : twT k L A l S) :
    σ (TowerInclusionOfSubset (Set.subset_insert x S) y) = TowerInclusionOfSubset (Set.subset_insert x S) y := by
  rw [← hdat.2.2.2.2.2] at hσ
  obtain ⟨u, hu, rfl⟩ := hσ
  have h1 : (u : DatumQuotientGroup D) = 1 := (QuotientGroup.eq_one_iff u).2 hu
  apply Subtype.ext
  show ((e u (TowerInclusionOfSubset (Set.subset_insert x S) y) : twT k L A l (insert x S)) : A) = _
  rw [← quotient_action_eq_towerInclusion_action hdat u y, h1, map_one, AlgEquiv.one_apply, towerInclusionOfSubset_val]

theorem mem_inertia_normalClosure_of_fixes_lower (hdat : isTowerDatum z W Wc D e hr eb) (σ : towerGaloisGroup₂ k L A l (insert x S))
    (hσ : ∀ y : twT k L A l S,
      σ (TowerInclusionOfSubset (Set.subset_insert x S) y) = TowerInclusionOfSubset (Set.subset_insert x S) y) :
    σ ∈ (Subgroup.normalClosure (twStab W : Set (towerGaloisGroup₂ k L A l (insert x S)))).topologicalClosure := by
  have h1 : eb ((e.symm σ : D.E) : DatumQuotientGroup D) = 1 := by
    refine AlgEquiv.ext fun y => Subtype.ext ?_
    rw [quotient_action_eq_towerInclusion_action hdat, ContinuousMulEquiv.apply_symm_apply, hσ, towerInclusionOfSubset_val,
      AlgEquiv.one_apply]
  have hu : ((e.symm σ : D.E) : DatumQuotientGroup D) = 1 := eb.injective (h1.trans (map_one eb).symm)
  rw [← hdat.2.2.2.2.2]
  exact ⟨e.symm σ, (QuotientGroup.eq_one_iff _).1 hu, e.apply_symm_apply σ⟩

theorem sdPi_transport_eq_conj (hdat : isTowerDatum z W Wc D e hr eb) (g : DatumQuotientGroup D)
    (ρ : towerGaloisGroup₂ k L A l (insert x S) → towerGaloisGroup₂ k L A l (insert x S))
    (hρ : ∀ σ (y : twT k L A l S),
      ((ρ σ (TowerInclusionOfSubset (Set.subset_insert x S) y) : twT k L A l (insert x S)) : A) =
        (((eb g * eb (sdPi D (e.symm σ)) * (eb g)⁻¹) y : twT k L A l S) : A))
    (y : D.E) : sdPi D (e.symm (ρ (e y))) = g * sdPi D y * g⁻¹ := by
  apply eb.injective
  rw [map_mul, map_mul, map_inv]
  refine AlgEquiv.ext fun w => Subtype.ext ?_
  rw [quotient_action_eq_towerInclusion_action hdat, ContinuousMulEquiv.apply_symm_apply, hρ, ContinuousMulEquiv.symm_apply_apply]

theorem datumQuotient_frobenius_apply_eq_conj (hdat : isTowerDatum z W Wc D e hr eb)
    (php : twT k L A l (insert x S) ≃+* twT k L A l (insert x S)) (phD : DatumQuotientGroup D ≃ₜ* DatumQuotientGroup D)
    (hph : ∀ g g' : D.E, twIsConj php (e g) (e g') → phD (g : DatumQuotientGroup D) = (g' : DatumQuotientGroup D))
    (Φ : towerGaloisGroup₂ k L A l (insert x S) ≃ₜ* towerGaloisGroup₂ k L A l (insert x S)) (hΦ : ∀ σ, twIsConj php σ (Φ σ))
    (φ : twT k L A l S ≃+* twT k L A l S)
    (hφ : ∀ y, TowerInclusionOfSubset (Set.subset_insert x S) (φ y) = php (TowerInclusionOfSubset (Set.subset_insert x S) y))
    (u : DatumQuotientGroup D) (y : twT k L A l S) :
    ((eb (phD u) y : twT k L A l S) : A) = ((φ (eb u (φ.symm y)) : twT k L A l S) : A) := by
  obtain ⟨w, rfl⟩ := QuotientGroup.mk_surjective u
  have h1 := hph w (e.symm (Φ (e w))) (by rw [e.apply_symm_apply]; exact hΦ _)
  rw [h1, quotient_action_eq_towerInclusion_action hdat, e.apply_symm_apply, hΦ (e w)]
  have h2 : php.symm (TowerInclusionOfSubset (Set.subset_insert x S) y) =
      TowerInclusionOfSubset (Set.subset_insert x S) (φ.symm y) := by
    rw [RingEquiv.symm_apply_eq, ← hφ, φ.apply_symm_apply]
  have h3 : (e w) (TowerInclusionOfSubset (Set.subset_insert x S) (φ.symm y)) =
      TowerInclusionOfSubset (Set.subset_insert x S) ((eb (w : DatumQuotientGroup D)) (φ.symm y)) :=
    Subtype.ext (by rw [towerInclusionOfSubset_val, ← quotient_action_eq_towerInclusion_action hdat])
  rw [h2, h3, ← hφ, towerInclusionOfSubset_val]

end

end G
end PadicSections
