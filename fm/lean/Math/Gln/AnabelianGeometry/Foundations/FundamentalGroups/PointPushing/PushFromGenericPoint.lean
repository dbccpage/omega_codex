import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.PointPushing.ConjugationTransport

noncomputable section

namespace PadicSections
namespace G

open B

variable {k L A F AA : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
  [Field F] [Algebra A F] [Algebra L F] [Field AA] [Algebra F AA] {l : ℕ} {S : Set (HPlace k L)}
  {x : HPlace k L} {z : ℕ → k} {W : towerPlace k L A l (insert x S)} {r : ℕ}
  {Wc : Fin r → towerPlace k L A l (insert x S)} {D : SdDatum l} {e : D.E ≃ₜ* towerGaloisGroup₂ k L A l (insert x S)}
  {hr : D.r = r} {eb : DatumQuotientGroup D ≃ₜ* towerGaloisGroup₂ k L A l S}

theorem tower_point_push_of_generic_lifts (hdat : isTowerDatum z W Wc D e hr eb) (Q : ℕ)
    (php : twT k L A l (insert x S) ≃+* twT k L A l (insert x S)) (phD : DatumQuotientGroup D ≃ₜ* DatumQuotientGroup D)
    (hph : ∀ g g' : D.E, twIsConj php (e g) (e g') → phD (g : DatumQuotientGroup D) = (g' : DatumQuotientGroup D))
    (Φ : towerGaloisGroup₂ k L A l (insert x S) ≃ₜ* towerGaloisGroup₂ k L A l (insert x S)) (hΦ : ∀ σ, twIsConj php σ (Φ σ))
    (pJΦ : ∀ σ ∈ (Subgroup.normalClosure (twStab W : Set (towerGaloisGroup₂ k L A l (insert x S)))).topologicalClosure,
      Φ σ ∈ (Subgroup.normalClosure (twStab W : Set (towerGaloisGroup₂ k L A l (insert x S)))).topologicalClosure)
    (pdΦ : Φ (e D.de) = (e D.de) ^ Q)
    (pcΦ : ∀ i, ∃ (i' : Fin r) (w : towerGaloisGroup₂ k L A l (insert x S)),
      (twStab (Wc i)).map Φ.toMulEquiv.toMonoidHom = (twStab (Wc i')).map (MulAut.conj w).toMonoidHom)
    (φ : twT k L A l S ≃+* twT k L A l S)
    (hφ : ∀ y, TowerInclusionOfSubset (Set.subset_insert x S) (φ y) = php (TowerInclusionOfSubset (Set.subset_insert x S) y))
    (io : twT k L A l S →+* twT A F AA l (ConstantAndGenericPlaces k L A F S))
    (hio : ∀ (γ : towerGaloisGroup₂ A F AA l (ConstantAndGenericPlaces k L A F S)) (y : twT k L A l S), ∃ y', γ (io y) = io y')
    (red' : towerGaloisGroup₂ A F AA l (ConstantAndGenericPlaces k L A F S) ≃ₜ* towerGaloisGroup₂ k L A l (insert x S))
    (hred : ∀ γ (y y₁ : twT k L A l S), γ (io y) = io y₁ →
      red' γ (TowerInclusionOfSubset (Set.subset_insert x S) y) = TowerInclusionOfSubset (Set.subset_insert x S) y₁)
    (Wη : towerPlace A F AA l (ConstantAndGenericPlaces k L A F S)) (hWη : ∀ σ ∈ twStab W, red'.symm σ ∈ twStab Wη)
    (si : towerGaloisGroup₂ k L A l S → (A ≃+* A))
    (ta : towerGaloisGroup₂ k L A l S → (twT A F AA l (ConstantAndGenericPlaces k L A F S) ≃+* twT A F AA l (ConstantAndGenericPlaces k L A F S)))
    (c : towerGaloisGroup₂ k L A l S → (towerGaloisGroup₂ A F AA l (ConstantAndGenericPlaces k L A F S) ≃ₜ* towerGaloisGroup₂ A F AA l (ConstantAndGenericPlaces k L A F S)))
    (hl : ∀ g, IsLiftToGenericTower io (si g) g.toRingEquiv (ta g))
    (hsT : ∀ g (y : twT k L A l S), si g (y : A) = (g y : A))
    (hc : ∀ g γ, twIsConj (ta g) γ (c g γ)) (hone : ∀ γ, c 1 γ = γ)
    (hIner : ∀ g γ, γ ∈ twStab Wη → c g γ = γ)
    (si0 : A ≃+* A) (ta0 : twT A F AA l (ConstantAndGenericPlaces k L A F S) ≃+* twT A F AA l (ConstantAndGenericPlaces k L A F S))
    (c0 : towerGaloisGroup₂ A F AA l (ConstantAndGenericPlaces k L A F S) ≃ₜ* towerGaloisGroup₂ A F AA l (ConstantAndGenericPlaces k L A F S))
    (hl0 : IsLiftToGenericTower io si0 φ ta0) (hs0 : ∀ y : twT k L A l S, si0 (y : A) = (φ y : A))
    (hc0 : ∀ γ, twIsConj ta0 γ (c0 γ)) (kk : towerGaloisGroup₂ k L A l (insert x S))
    (hk : kk ∈ (Subgroup.normalClosure (twStab W : Set (towerGaloisGroup₂ k L A l (insert x S)))).topologicalClosure)
    (hbar : ∀ γ, red' (c0 γ) = kk * Φ (red' γ) * kk⁻¹) (hFac : LiftFactorizationHyp io)
    (hcusp : ∀ g i, ∃ (i' : Fin r) (w : towerGaloisGroup₂ k L A l (insert x S)),
      (twStab (Wc i)).map (TransportContinuousAut red' (c g)).toMulEquiv.toMonoidHom =
        (twStab (Wc i')).map (MulAut.conj w).toMonoidHom)
    (hcont : ∀ U : Subgroup (towerGaloisGroup₂ k L A l (insert x S)), U.Normal →
      IsOpen (U : Set (towerGaloisGroup₂ k L A l (insert x S))) →
      ∃ V : Set (towerGaloisGroup₂ k L A l S), IsOpen V ∧ (1 : towerGaloisGroup₂ k L A l S) ∈ V ∧ ∀ g ∈ V,
        ∃ j ∈ (Subgroup.normalClosure (twStab W : Set (towerGaloisGroup₂ k L A l (insert x S)))).topologicalClosure,
          ∀ σ, TransportContinuousAut red' (c g) σ * (j * σ * j⁻¹)⁻¹ ∈ U) :
    ∃ rt, IsTowerPointPush W Wc D e Q php phD rt := by
  have hres : ∀ g σ (y w : twT k L A l S),
      σ (TowerInclusionOfSubset (Set.subset_insert x S) (g.symm y)) = TowerInclusionOfSubset (Set.subset_insert x S) w →
      TransportContinuousAut red' (c g) σ (TowerInclusionOfSubset (Set.subset_insert x S) y) =
        TowerInclusionOfSubset (Set.subset_insert x S) (g w) :=
    fun g => liftConjTransport_res io hio red' hred (si g) g (ta g) (hl g) (c g) (hc g)
  have hpres : ∀ g, ∀ σ ∈ (Subgroup.normalClosure (twStab W : Set (towerGaloisGroup₂ k L A l (insert x S)))).topologicalClosure,
      TransportContinuousAut red' (c g) σ ∈
        (Subgroup.normalClosure (twStab W : Set (towerGaloisGroup₂ k L A l (insert x S)))).topologicalClosure := by
    intro g σ hσ
    refine mem_inertia_normalClosure_of_fixes_lower hdat _ (fun y => ?_)
    have := hres g σ y (g.symm y) (apply_towerInclusion_eq_of_mem_closure hdat σ hσ _)
    rwa [AlgEquiv.apply_symm_apply] at this
  have hσr : ∀ σ (w : twT k L A l S), σ (TowerInclusionOfSubset (Set.subset_insert x S) w) =
      TowerInclusionOfSubset (Set.subset_insert x S) (eb (sdPi D (e.symm σ)) w) := by
    intro σ w
    apply Subtype.ext
    rw [towerInclusionOfSubset_val, quotient_action_eq_towerInclusion_action hdat, ContinuousMulEquiv.apply_symm_apply]
  refine tower_point_push_of_frobenius_conj W Wc D e Q php phD hph Φ hΦ (fun g => TransportContinuousAut red' (c (eb g)))
    ?_ ?_ ?_ pJΦ (fun g => hpres (eb g)) ?_ ?_ pdΦ (fun g => hcusp (eb g)) pcΦ ?_
  · intro σ
    show TransportContinuousAut red' (c (eb 1)) σ = σ
    rw [map_one, transportContinuousAut_apply, hone, ContinuousMulEquiv.apply_symm_apply]
  · intro g g'
    exact liftConjTransport_p1 hdat io hFac red' hred (si (eb g)) (si (eb g')) (si (eb (g * g')))
      (eb g) (eb g') (eb (g * g')) (ta (eb g)) (ta (eb g')) (ta (eb (g * g'))) (hl _) (hl _) (hl _)
      (hsT _) (hsT _) (hsT _) (map_mul eb g g') (c (eb g)) (c (eb g')) (c (eb (g * g'))) (hc _) (hc _) (hc _)
  · intro g
    exact liftConjTransport_p5 hdat io hFac red' hred φ si0 (si (eb g)) (si (eb (phD g))) (eb g) (eb (phD g))
      ta0 (ta (eb g)) (ta (eb (phD g))) hl0 (hl _) (hl _) hs0 (hsT _) (hsT _)
      (datumQuotient_frobenius_apply_eq_conj hdat php phD hph Φ hΦ φ hφ g) c0 (c (eb g)) (c (eb (phD g))) hc0 (hc _) (hc _)
      Φ kk hk hbar (hpres _)
  · intro g y
    refine sdPi_transport_eq_conj hdat g _ (fun σ w => ?_) y
    rw [hres (eb g) σ w _ (hσr σ _), towerInclusionOfSubset_val]
    rfl
  · intro g
    show TransportContinuousAut red' (c (eb g)) (e D.de) = e D.de
    rw [transportContinuousAut_apply, hIner _ _ (hWη _ hdat.2.1.1), ContinuousMulEquiv.apply_symm_apply]
  · intro U hU hUo
    obtain ⟨V, hV, h1, hV'⟩ := hcont U hU hUo
    exact ⟨eb ⁻¹' V, hV.preimage eb.continuous, by simpa using h1, fun g hg => hV' (eb g) hg⟩

end G
end PadicSections
