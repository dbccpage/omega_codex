import Gln.ArtinConjecture.GaloisFields.Topology.Subdivision.GeometricHypotheses
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArtinGaloisProofs.SubdivisionArgument
open ArtinGalois.Z ArtinGalois.FineTriangulation Filter
open scoped Classical

variable {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N)

theorem core (hF4 : UniformLengthRatioContinuity) (hH4 : HullSmall4) (c : ℝ) (hS : X.Std) (n m : ℕ) (e : n = m + 1)
    (R : (Fin n → X.Z) →₀ ℤ) (B : (Fin m → X.Z) →₀ ℤ)
    (hR : ∀ σ ∈ R.support, (∀ i, (σ i).1 ∈ X.cone) ∧ (∀ i j, (σ i).2 = (σ j).2) ∧
      X.Bdc c (Finset.univ.image σ))
    (hB : ∀ τ ∈ B.support, (∀ i, (τ i).1 ∈ X.cone) ∧ (∀ i j, (τ i).2 = (τ j).2) ∧ ArtinGalois.SmallTriangulationOrientation.Small X τ ∧
      X.Bdc c (Finset.univ.image τ))
    (hb : ∀ f : (Fin m → X.Z) → ℂ, (∀ g t, f (ArtinGalois.SmallTriangulationOrientation.tr X g t) = f t) →
      ∑ σ ∈ R.support, (R σ : ℂ) * ∑ k : Fin (m + 1),
          (-1 : ℂ) ^ k.val * f (fun a => σ (e ▸ k.succAbove a)) =
        ∑ τ ∈ B.support, (B τ : ℂ) * f τ) :
    ∃ (Q : (Fin (n + 1) → X.Z) →₀ ℤ) (R' : (Fin n → X.Z) →₀ ℤ),
      (∀ τ ∈ Q.support, (∀ i, (τ i).1 ∈ X.cone) ∧ ∀ i j, (τ i).2 = (τ j).2) ∧
      (∀ σ ∈ R'.support, (∀ i, (σ i).1 ∈ X.cone) ∧ (∀ i j, (σ i).2 = (σ j).2) ∧ ArtinGalois.FactorFourRemainder.Small4 X σ ∧
        ∀ i, X.Short c (σ i)) ∧
      ∀ f : (Fin n → X.Z) → ℂ, (∀ g σ, f (ArtinGalois.SmallTriangulationOrientation.tr X g σ) = f σ) →
        ∑ σ ∈ R.support, (R σ : ℂ) * f σ =
          ∑ τ ∈ Q.support, (Q τ : ℂ) * ∑ k : Fin (n + 1),
            (-1 : ℂ) ^ k.val * f (fun i => τ (k.succAbove i)) +
          ∑ σ ∈ R'.support, (R' σ : ℂ) * f σ := by
  subst e
  cases m with
  | zero =>
    refine ⟨0, R, by simp, fun σ hσ => ?_, fun f _ => by simp⟩
    obtain ⟨hc, hu, hbd⟩ := hR σ hσ
    obtain ⟨δ, hδ, hδ'⟩ := hF4 K N X (0 + 1) (pts X σ) hc
    refine ⟨hc, hu, fun i i' v => ?_, fun i => short_hull X hS σ i hbd (subset_convexHull ℝ _ ⟨i, rfl⟩)⟩
    have hi : i = i' := Fin.ext (by have := i.isLt; have := i'.isLt; omega)
    subst hi
    have hy : (σ i).1 ∈ convexHull ℝ (Set.range (pts X σ)) := subset_convexHull ℝ _ ⟨i, rfl⟩
    exact hδ' _ hy _ hy (by simpa using hδ.le) (σ i).2 v
  | succ k =>
    have hr0 : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) / (((k + 1 : ℕ) : ℝ) + 1) := by positivity
    have hr1 : ((k + 1 : ℕ) : ℝ) / (((k + 1 : ℕ) : ℝ) + 1) < 1 := by
      rw [div_lt_one (by positivity)]; linarith
    have hev : ∀ σ ∈ R.support, ∀ᶠ j in atTop, ForallSupport (fun s : Fin (k + 1 + 1) → X.H =>
        ∀ i i' (q : FiniteAdelicGeneralLinear₂ K N ⧸ X.U) (v : Fin N → K), X.scaleFreeLength (s i, q) v ≤ 4 * X.scaleFreeLength (s i', q) v)
        ((sdM (k + 1) ^ j) (Finsupp.single (pts X σ) 1)) := by
      intro σ hσ
      obtain ⟨δ, hδ, hδ'⟩ := hF4 K N X (k + 1 + 1) (pts X σ) (hR σ hσ).1
      have hD : ForallSupport (MeshLe (∑ i, ∑ i', ‖pts X σ i - pts X σ i'‖)) (Finsupp.single (pts X σ) (1 : ℤ)) :=
        forallSupport_single fun i i' =>
          (Finset.single_le_sum (f := fun i' => ‖pts X σ i - pts X σ i'‖) (fun _ _ => norm_nonneg _)
            (Finset.mem_univ i')).trans
          (Finset.single_le_sum (f := fun i => ∑ i', ‖pts X σ i - pts X σ i'‖)
            (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ i))
      have hH : ForallSupport (VerticesIn (convexHull ℝ (Set.range (pts X σ)))) (Finsupp.single (pts X σ) (1 : ℤ)) :=
        forallSupport_single fun i => subset_convexHull ℝ _ ⟨i, rfl⟩
      have ht : Tendsto (fun j : ℕ => (((k + 1 : ℕ) : ℝ) / (((k + 1 : ℕ) : ℝ) + 1)) ^ j *
          ∑ i, ∑ i', ‖pts X σ i - pts X σ i'‖) atTop (nhds 0) := by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).mul_const
          (∑ i, ∑ i', ‖pts X σ i - pts X σ i'‖)
      filter_upwards [ht.eventually (Iic_mem_nhds hδ)] with j hj
      intro s hs i i' q v
      have hm := meshLe_subdivisionMap_pow (k + 1) j _ hD s hs i i'
      have hin := verticesIn_subdivisionMap_pow (convex_convexHull ℝ _) (k + 1) j hH s hs
      exact hδ' _ (hin i) _ (hin i') (hm.trans hj) q v
    obtain ⟨j, hj⟩ := ((eventually_all_finset R.support).2 hev).exists
    have hcv := ArtinGaloisProofs.CapProductCycle.cone_convex X
    refine ⟨-(∑ σ ∈ R.support, R σ • ComponentLiftOnChains X (σ 0).2 _
        (∑ i ∈ Finset.range j, hoM (k + 1) ((sdM (k + 1) ^ i) (Finsupp.single (pts X σ) 1)))),
      (∑ σ ∈ R.support, R σ • ComponentLiftOnChains X (σ 0).2 _ ((sdM (k + 1) ^ j) (Finsupp.single (pts X σ) 1))) -
        ∑ τ ∈ B.support, B τ • ComponentLiftOnChains X (τ 0).2 _ (Phi X k j (Finsupp.single (pts X τ) 1)), ?_, ?_, ?_⟩
    · refine forallSupport_neg (forallSupport_sum _ _ fun σ hσ => forallSupport_smul _ ?_)
      rw [Ml_eq_mapDomain_lift]
      refine forallSupport_mapDomain _ fun s hs => ⟨fun i => ?_, fun i i' => rfl⟩
      have hc : ForallSupport (VerticesIn X.cone) (Finsupp.single (pts X σ) (1 : ℤ)) := forallSupport_single (hR σ hσ).1
      exact forallSupport_sum _ _ (fun i _ => verticesIn_homotopyMap hcv _ (verticesIn_subdivisionMap_pow hcv _ _ hc)) s hs i
    · refine forallSupport_sub (forallSupport_sum _ _ fun σ hσ => forallSupport_smul _ ?_) (forallSupport_sum _ _ fun τ hτ => forallSupport_smul _ ?_)
      · rw [Ml_eq_mapDomain_lift]
        refine forallSupport_mapDomain _ fun s hs => ?_
        have hH : ForallSupport (VerticesIn (convexHull ℝ (Set.range (pts X σ)))) (Finsupp.single (pts X σ) (1 : ℤ)) :=
          forallSupport_single fun i => subset_convexHull ℝ _ ⟨i, rfl⟩
        have hin := verticesIn_subdivisionMap_pow (convex_convexHull ℝ _) (k + 1) j hH s hs
        exact ⟨fun i => convexHull_subset_of_verticesIn hcv (t := pts X σ) (hR σ hσ).1 (hin i), fun i i' => rfl,
          fun i i' v => hj σ hσ s hs i i' (σ 0).2 v, fun i => short_hull X hS σ 0 (hR σ hσ).2.2 (hin i)⟩
      · rw [Ml_eq_mapDomain_lift]
        refine forallSupport_mapDomain _ fun s hs => ?_
        have hH : ForallSupport (VerticesIn (convexHull ℝ (Set.range (pts X τ)))) (Finsupp.single (pts X τ) (1 : ℤ)) :=
          forallSupport_single fun i => subset_convexHull ℝ _ ⟨i, rfl⟩
        rw [Phi_apply] at hs
        have hin := forallSupport_sum _ _ (fun i _ => verticesIn_homotopyMap (convex_convexHull ℝ _) _
          (verticesIn_subdivisionMap_pow (convex_convexHull ℝ _) _ i hH)) s hs
        obtain ⟨hτc, hτu, hτs, hτb⟩ := hB τ hτ
        exact ⟨fun i => convexHull_subset_of_verticesIn hcv (t := pts X τ) hτc (hin i), fun i i' => rfl,
          fun i i' v => hH4 K N X (k + 1) τ (τ 0).2 hτc (fun i => hτu i 0) hτs _ (hin i) _ (hin i') v,
          fun i => short_hull X hS τ 0 hτb (hin i)⟩
    · intro F hF
      have hσeq : ∀ σ ∈ R.support, prL X F (ComponentLiftOnChains X (σ 0).2 (k + 1 + 1) (Finsupp.single (pts X σ) 1)) = F σ := by
        intro σ hσ
        rw [pairing_Ml_single, Int.cast_one, one_mul]
        congr 1
        funext i
        exact Prod.ext rfl ((hR σ hσ).2.1 0 i)
      have hper : ∀ σ ∈ R.support, F σ =
          prL X F (ComponentLiftOnChains X (σ 0).2 (k + 1 + 1) ((sdM (k + 1) ^ j) (Finsupp.single (pts X σ) 1))) -
          prL X (dF X F) (ComponentLiftOnChains X (σ 0).2 (k + 1 + 2) (∑ i ∈ Finset.range j,
            hoM (k + 1) ((sdM (k + 1) ^ i) (Finsupp.single (pts X σ) 1)))) -
          ∑ i : Fin (k + 2), (-1 : ℂ) ^ i.val * fF X k j F (fun x => σ (i.succAbove x)) := by
        intro σ hσ
        rw [← hσeq σ hσ, ← phi_bd X k j F σ (hR σ hσ).2.1, ← bd_pair]
        conv_lhs => rw [subdivision_homotopy_telescope k j (Finsupp.single (pts X σ) 1)]
        simp only [map_sub, Phi_apply]
      have hb2 : ∑ τ ∈ B.support, (B τ : ℂ) * prL X F (ComponentLiftOnChains X (τ 0).2 (k + 2) (Phi X k j (Finsupp.single (pts X τ) 1))) =
          ∑ σ ∈ R.support, (R σ : ℂ) * ∑ i : Fin (k + 2), (-1 : ℂ) ^ i.val * fF X k j F (fun x => σ (i.succAbove x)) :=
        (hb (fF X k j F) (fF_translate_invariant X k j F hF)).symm
      have e3 : ∀ c' : (Fin (k + 1 + 1 + 1) → X.Z) →₀ ℤ, ∑ τ ∈ c'.support, (c' τ : ℂ) *
          ∑ k' : Fin (k + 1 + 1 + 1), (-1 : ℂ) ^ k'.val * F (fun i => τ (k'.succAbove i)) = prL X (dF X F) c' :=
        fun c' => (vertexChain_pairing_eq_sum X _ c').symm
      rw [e3, ← vertexChain_pairing_eq_sum X F R, ← vertexChain_pairing_eq_sum X F, map_neg, map_sub, map_sum (prL X (dF X F)), map_sum (prL X F),
        map_sum (prL X F), vertexChain_pairing_eq_sum X F R]
      simp only [map_zsmul, zsmul_eq_mul]
      rw [Finset.sum_congr rfl fun σ hσ => congrArg (fun x => (R σ : ℂ) * x) (hper σ hσ), hb2,
        ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun σ _ => by ring
end ArtinGaloisProofs.SubdivisionArgument
