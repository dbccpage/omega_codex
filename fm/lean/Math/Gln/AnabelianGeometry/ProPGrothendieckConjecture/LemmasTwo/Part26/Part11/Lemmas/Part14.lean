import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part11.Lemmas.Part15

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.K
open AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal IntermediateField ProPGrothendieck.CurveTowers
open AbsoluteGrothendieck.L0 (Qb)
open ProPGrothendieck.MeasureValuedCocycles (Pf)
theorem lo_of (_ : CenterlessWithSurfaceGroupLayers) : LocalExtensionStatement := by
  rintro p _ g K κ P E _ _ _ _ _ _ _ _ _ _ _ j π a b - xt - pa ι N k hN kj ⟨k0, fd, W, _, _, _, M, C, θ, h, mc, cm⟩
  classical
  have : IsAlgClosure k0 (Qb p) := ⟨inferInstance, inferInstance⟩
  let _ : Algebra (Qb p) W := θ.toRingHom.toAlgebra
  have ist := IsScalarTower.of_algebraMap_eq (R := k0) (S := Qb p) (A := W) fun x => (θ.commutes x).symm
  have : CharZero k0 := charZero_of_injective_algebraMap (algebraMap ℚ_[p] k0).injective
  obtain ⟨t, ht⟩ := mc.1.1
  obtain ⟨C₁, ρ, mc₁, hρ⟩ := AbsoluteGenusZero.change_of_constants_adjoin (k' := Qb p) mc ht
  have mc₂ := lo_em mc₁
  obtain ⟨g', -, gn, -⟩ := AbsoluteGenusZero.completeCurveMapsFreeValues_holds p (Qb p) W (adjoin (Qb p) (t : Set W)) ⟨RingHom.id _⟩ mc₂.1
  obtain ⟨a', b', y', pa'⟩ := sq_pre gn mc₂
  obtain rfl : g = g' := genus_unique_of_presentation pa pa'
  obtain ⟨β, hβ⟩ := fg_top ℚ_[p] k0
  obtain ⟨δ, hδ⟩ := fg_top ℚ K
  refine ⟨W, _, _, ‹_›, _, _, gn, mc₂, t ∪ β.image (algebraMap k0 W) ∪ δ.image (fun x => algebraMap (Qb p) W (ι (algebraMap K κ x))), fun γ f c => ?_⟩
  have f1 : ∀ z ∈ (t : Set W), γ z = z := fun z hz => f _ (Finset.mem_union_left _ (Finset.mem_union_left _ hz))
  have jc : ∀ a : ℚ_[p], algebraMap k0 W (algebraMap _ _ a) = algebraMap (Qb p) W (algebraMap _ _ a) := fun a => (θ.commutes _).symm
  have fβ : ∀ d : k0, γ (algebraMap k0 W d) = algebraMap k0 W d := fun d =>
    em_eq (k := ℚ_[p]) (γ.toRingHom.comp (algebraMap k0 W)) (algebraMap k0 W) (fun a => (congrArg γ (jc a)).trans ((c a).trans (jc a).symm))
      (fun z hz => f _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hz)))) (hβ.ge trivial : d ∈ _)
  let s : W ≃ₐ[M] W := { γ with commutes' := fun x => em_eq (k := k0) γ.toRingHom (RingHom.id W) fβ f1 (ht.ge x.2) }
  obtain ⟨τ, hτ⟩ := AbsoluteGenusZero.f0_res (K := k0) θ.toRingHom γ fun x => (congrArg γ (θ.commutes x)).trans ((fβ x).trans (θ.commutes x).symm)
  obtain ⟨σ, hσ⟩ := AbsoluteGenusZero.f0_res (K := K) ι τ.toRingEquiv fun x =>
    em_eq (k := ℚ) ((τ.toRingEquiv.toRingHom.comp ι).comp (algebraMap K κ)) (ι.comp (algebraMap K κ)) (fun c => DFunLike.congr_fun (Subsingleton.elim (((τ.toRingEquiv.toRingHom.comp ι).comp (algebraMap K κ)).comp (algebraMap ℚ K)) ((ι.comp (algebraMap K κ)).comp (algebraMap ℚ K))) c)
      (fun z hz => θ.toRingHom.injective ((hτ _).trans (f _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hz))))) (hδ.ge trivial : x ∈ _)
  obtain ⟨e, rfl⟩ := xt.2.2.2.1 σ
  have m : ((e, τ.restrictScalars ℚ_[p]) : E × padicAbsGaloisGroup p) ∈ N := by
    rw [← SetLike.mem_coe, hN]
    exact fun y => hσ y
  have kj' : ∀ d, j (k ⟨_, m⟩ d) = e * j d * e⁻¹ := kj ⟨_, m⟩
  obtain ⟨q, hq⟩ := cm s τ (k ⟨_, m⟩) (fun y => hτ y) ⟨⟨_, m⟩, trivial, rfl, rfl⟩
  refine ⟨j q * e, ⟨τ.toRingEquiv, fun c => (hτ c).symm, fun y => ?_⟩, fun u => ?_⟩
  · rw [map_mul, show π (j q) = 1 from xt.2.2.2.2.ge ⟨q, rfl⟩, one_mul]
    exact hσ y
  obtain ⟨v, w⟩ := exists_galois_conj_adjoin γ τ.toRingEquiv (fun c => (hτ c).symm) f1 u
  refine ⟨v, w, ?_⟩
  show j (h (ρ v)) = j q * e * j (h (ρ u)) * (j q * e)⁻¹
  rw [hq (ρ u) (ρ v) (eq_mul_inv_of_mul_eq (AlgEquiv.ext fun z => ?_)), map_mul, map_mul, map_inv, kj']
  · group
  simp only [AlgEquiv.mul_apply, hρ]
  exact w z
end ProPGrothendieck.MotivicMarkedExtensions.T1.K
