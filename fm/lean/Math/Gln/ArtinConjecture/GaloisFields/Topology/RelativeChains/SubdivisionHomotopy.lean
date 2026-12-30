import Gln.ArtinConjecture.GaloisFields.Topology.RelativeChains.SubdivisionFaces
set_option autoImplicit false
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.v6_sub
open ArtinGalois.Z ArtinGalois.FineTriangulation ArtinGaloisProofs.SubdivisionArgument Filter ArtinGalois.SmallRelativeCycleSubdivision

variable {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N)

theorem main (U : X.Z → Set X.H) (hU : ∀ z : X.Z, z.1 ∈ X.cone → U z ∈ nhds z.1) (n m : ℕ) (e : n = m + 1)
    (D : (Fin n → X.Z) →₀ ℤ) (B : (Fin m → X.Z) →₀ ℤ)
    (hD : ∀ σ ∈ D.support, Ok X σ) (hB : ∀ τ ∈ B.support, Ok X τ)
    (hb : ∀ f : (Fin m → X.Z) → ℂ, IsInvariantCochain₂ X.vertexAction₂ f → ∑ σ ∈ D.support, (D σ : ℂ) * ∑ k : Fin (m + 1),
      (-1 : ℂ) ^ k.val * f (fun a => σ (e ▸ k.succAbove a)) = cs B f) :
    ∃ (D' : (Fin n → X.Z) →₀ ℤ) (B' : (Fin m → X.Z) →₀ ℤ) (Q : (Fin (n + 1) → X.Z) →₀ ℤ) (R₀ : (Fin n → X.Z) →₀ ℤ),
      (∀ σ ∈ D'.support, Ok X σ ∧ Tiny X U σ) ∧
      (∀ τ' ∈ B'.support, Ok X τ' ∧ Tiny X U τ' ∧ ∃ τ ∈ B.support, VerticesInHull X τ τ') ∧
      (∀ τ ∈ Q.support, Ok X τ) ∧ (∀ ρ ∈ R₀.support, Ok X ρ ∧ ∃ τ ∈ B.support, VerticesInHull X τ ρ) ∧
      (∀ f : (Fin m → X.Z) → ℂ, IsInvariantCochain₂ X.vertexAction₂ f → ∑ σ ∈ D'.support, (D' σ : ℂ) * ∑ k : Fin (m + 1),
        (-1 : ℂ) ^ k.val * f (fun a => σ (e ▸ k.succAbove a)) = cs B' f) ∧
      ∀ f, IsInvariantCochain₂ X.vertexAction₂ f → cs D f = cs D' f + bs Q f + cs R₀ f := by
  subst e
  cases m with
  | zero =>
    refine ⟨D, B, 0, 0, fun σ hσ => ⟨hD σ hσ, Or.inr ⟨σ 0, (hD σ hσ).1 0, fun i => ⟨(hD σ hσ).2 i 0, ?_⟩⟩⟩,
      fun τ hτ => ⟨hB τ hτ, Or.inl rfl, τ, hτ, fun i => i.elim0⟩, by simp, by simp, hb,
      fun f _ => by simp [bs, cs]⟩
    have hi : i = 0 := Fin.ext (by have := i.isLt; simp only [Fin.val_zero]; omega)
    subst hi
    exact mem_of_mem_nhds (hU _ ((hD σ hσ).1 0))
  | succ k =>
    have hevD : ∀ σ ∈ D.support, ∀ᶠ j in atTop, ForallSupport (fun s : Fin (k + 1 + 1) → X.H =>
        Tiny X U (lift X (σ 0).2 s) ∧ ∀ i, s i ∈ convexHull ℝ (Set.range (pts X σ)))
        ((sdM (k + 1) ^ j) (Finsupp.single (pts X σ) 1)) :=
      fun σ hσ => ev_fine X U hU (k + 1) (pts X σ) (hD σ hσ).1 (σ 0).2
    have hevB : ∀ τ ∈ B.support, ∀ᶠ j in atTop, ForallSupport (fun s : Fin (k + 1) → X.H =>
        Tiny X U (lift X (τ 0).2 s) ∧ ∀ i, s i ∈ convexHull ℝ (Set.range (pts X τ)))
        ((sdM k ^ j) (Finsupp.single (pts X τ) 1)) :=
      fun τ hτ => ev_fine X U hU k (pts X τ) (hB τ hτ).1 (τ 0).2
    obtain ⟨j, hjD, hjB⟩ :=
      (((eventually_all_finset D.support).2 hevD).and ((eventually_all_finset B.support).2 hevB)).exists
    have hcv := ArtinGaloisProofs.CapProductCycle.cone_convex X
    set D' := ∑ σ ∈ D.support, D σ • ComponentLiftOnChains X (σ 0).2 _ ((sdM (k + 1) ^ j) (Finsupp.single (pts X σ) 1)) with hD'
    set B' := ∑ τ ∈ B.support, B τ • ComponentLiftOnChains X (τ 0).2 _ ((sdM k ^ j) (Finsupp.single (pts X τ) 1)) with hB'
    set Q := -(∑ σ ∈ D.support, D σ • ComponentLiftOnChains X (σ 0).2 _
        (∑ i ∈ Finset.range j, hoM (k + 1) ((sdM (k + 1) ^ i) (Finsupp.single (pts X σ) 1)))) with hQ
    set R₀ := -(∑ τ ∈ B.support, B τ • ComponentLiftOnChains X (τ 0).2 _ (Phi X k j (Finsupp.single (pts X τ) 1))) with hR₀
    refine ⟨D', B', Q, R₀, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · refine forallSupport_sum _ _ fun σ hσ => forallSupport_smul _ ?_
      rw [Ml_eq_mapDomain_lift]
      refine forallSupport_mapDomain _ fun s hs => ?_
      obtain ⟨hT, hin⟩ := hjD σ hσ s hs
      exact ⟨⟨fun i => convexHull_subset_of_verticesIn hcv (t := pts X σ) (hD σ hσ).1 (hin i), fun i i' => rfl⟩, hT⟩
    · refine forallSupport_sum _ _ fun τ hτ => forallSupport_smul _ ?_
      rw [Ml_eq_mapDomain_lift]
      refine forallSupport_mapDomain _ fun s hs => ?_
      obtain ⟨hT, hin⟩ := hjB τ hτ s hs
      exact ⟨⟨fun i => convexHull_subset_of_verticesIn hcv (t := pts X τ) (hB τ hτ).1 (hin i), fun i i' => rfl⟩, hT, τ, hτ,
        fun i => ⟨fun j' => (hB τ hτ).2 0 j', hin i⟩⟩
    · refine forallSupport_neg (forallSupport_sum _ _ fun σ hσ => forallSupport_smul _ ?_)
      rw [Ml_eq_mapDomain_lift]
      refine forallSupport_mapDomain _ fun s hs => ⟨fun i => ?_, fun i i' => rfl⟩
      have hc : ForallSupport (VerticesIn X.cone) (Finsupp.single (pts X σ) (1 : ℤ)) := forallSupport_single (hD σ hσ).1
      exact forallSupport_sum _ _ (fun i _ => verticesIn_homotopyMap hcv _ (verticesIn_subdivisionMap_pow hcv _ _ hc)) s hs i
    · refine forallSupport_neg (forallSupport_sum _ _ fun τ hτ => forallSupport_smul _ ?_)
      rw [Ml_eq_mapDomain_lift]
      refine forallSupport_mapDomain _ fun s hs => ?_
      have hH : ForallSupport (VerticesIn (convexHull ℝ (Set.range (pts X τ)))) (Finsupp.single (pts X τ) (1 : ℤ)) :=
        forallSupport_single fun i => subset_convexHull ℝ _ ⟨i, rfl⟩
      rw [Phi_apply] at hs
      have hin := forallSupport_sum _ _ (fun i _ => verticesIn_homotopyMap (convex_convexHull ℝ _) _
        (verticesIn_subdivisionMap_pow (convex_convexHull ℝ _) _ i hH)) s hs
      exact ⟨⟨fun i => convexHull_subset_of_verticesIn hcv (t := pts X τ) (hB τ hτ).1 (hin i), fun i i' => rfl⟩, τ, hτ,
        fun i => ⟨fun j' => (hB τ hτ).2 0 j', hin i⟩⟩
    · intro F hF
      have hb2 := hb (gF X k j F) (faceFunction_translate_invariant X k j F hF)
      calc _ = prL X (dF X F) D' := (vertexChain_pairing_eq_sum X (dF X F) D').symm
        _ = ∑ σ ∈ D.support, (D σ : ℂ) * ∑ i : Fin (k + 2), (-1 : ℂ) ^ i.val *
              gF X k j F (fun x => σ (i.succAbove x)) := by
            rw [hD', map_sum]
            refine Finset.sum_congr rfl fun σ hσ => ?_
            rw [map_zsmul, zsmul_eq_mul, ← g_bd X k j F σ (hD σ hσ).2, ← boundaryMap_subdivisionMap_pow, bd_pair]
        _ = ∑ τ ∈ B.support, (B τ : ℂ) * gF X k j F τ := hb2
        _ = prL X F B' := by
            rw [hB', map_sum]
            refine Finset.sum_congr rfl fun τ _ => ?_
            rw [map_zsmul, zsmul_eq_mul]
            rfl
        _ = _ := vertexChain_pairing_eq_sum X F B'
    · intro F hF
      have hσeq : ∀ σ ∈ D.support, prL X F (ComponentLiftOnChains X (σ 0).2 (k + 1 + 1) (Finsupp.single (pts X σ) 1)) = F σ := by
        intro σ hσ
        rw [pairing_Ml_single, Int.cast_one, one_mul]
        congr 1
        funext i
        exact Prod.ext rfl ((hD σ hσ).2 0 i)
      have hper : ∀ σ ∈ D.support, F σ =
          prL X F (ComponentLiftOnChains X (σ 0).2 (k + 1 + 1) ((sdM (k + 1) ^ j) (Finsupp.single (pts X σ) 1))) -
          prL X (dF X F) (ComponentLiftOnChains X (σ 0).2 (k + 1 + 2) (∑ i ∈ Finset.range j,
            hoM (k + 1) ((sdM (k + 1) ^ i) (Finsupp.single (pts X σ) 1)))) -
          ∑ i : Fin (k + 2), (-1 : ℂ) ^ i.val * fF X k j F (fun x => σ (i.succAbove x)) := by
        intro σ hσ
        rw [← hσeq σ hσ, ← phi_bd X k j F σ (hD σ hσ).2, ← bd_pair]
        conv_lhs => rw [subdivision_homotopy_telescope k j (Finsupp.single (pts X σ) 1)]
        simp only [map_sub, Phi_apply]
      have hb2 : ∑ τ ∈ B.support, (B τ : ℂ) * prL X F (ComponentLiftOnChains X (τ 0).2 (k + 2) (Phi X k j (Finsupp.single (pts X τ) 1))) =
          ∑ σ ∈ D.support, (D σ : ℂ) * ∑ i : Fin (k + 2), (-1 : ℂ) ^ i.val * fF X k j F (fun x => σ (i.succAbove x)) :=
        (hb (fF X k j F) (fF_translate_invariant X k j F hF)).symm
      have key : prL X F D = prL X F D' + prL X (dF X F) Q + prL X F R₀ := by
        rw [hD', hQ, hR₀, map_neg, map_neg, map_sum (prL X F), map_sum (prL X (dF X F)), map_sum (prL X F)]
        simp only [map_zsmul, zsmul_eq_mul]
        rw [hb2, vertexChain_pairing_eq_sum X F D,
          Finset.sum_congr rfl fun σ hσ => congrArg (fun x => (D σ : ℂ) * x) (hper σ hσ),
          ← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun σ _ => by ring
      simpa only [cs, bs, vertexChain_pairing_eq_sum, dF] using key

end ArtinGaloisProofs.v6_sub
