import Gln.ArtinConjecture.GaloisFields.LFunctions.RankinSelbergConvexity.MonodromyWeights
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology Complex Matrix
open scoped Classical TensorProduct
noncomputable section
namespace ArtinGaloisProofs.a12_ht
open LocalCorrespondence LocalCorrespondence.LF ArtinGaloisProofs.SmallParameterLocalFactorBounds
variable {x : LocalCorrespondence.LF} {k l m n : ℕ}

theorem weightBound_sum₂ {ι : Type} [Fintype ι] {d : ι → ℕ} {V : ∀ i, WD x (d i)} {t : ι → ℝ} {U : WD x n} {θ : ℝ}
    (hU : WD.IsSum V (fun i => (t i : ℂ)) U) {Φ : x.W} (hΦ : deg Φ = -1) (hV : ∀ i, Gd Φ 0 (V i))
    (ht : ∀ i, |t i| ≤ θ) : Gd Φ θ U := by
  obtain ⟨hn, j, hsp, hj⟩ := hU
  choose H E h1 h2 h3 b μ w hb using hV
  let T : ((i : ι) → Fin (d i) → ℂ) →ₗ[ℂ] Fin n → ℂ := ∑ i, (j i).mulVecLin ∘ₗ LinearMap.proj i
  have hT : ∀ i a, T (Pi.single i a) = j i *ᵥ a := fun i a => by
    simp only [T, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply, Matrix.mulVecLin_apply]
    rw [Finset.sum_eq_single i (fun o _ ho => by simp [ho]) (by simp)]
    simp
  have hs : Function.Surjective T := by
    rw [← LinearMap.range_eq_top, eq_top_iff, ← hsp]
    refine iSup_le fun i => ?_
    rintro _ ⟨a, rfl⟩
    exact ⟨Pi.single i a, hT i a⟩
  have hbi : Function.Bijective T :=
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp [Module.finrank_pi_fintype, hn])).2 hs, hs⟩
  let e := LinearEquiv.ofBijective T hbi
  let mk : (∀ i, ComplexEndomorphisms (d i)) → ComplexEndomorphisms n := fun f =>
    (∑ i, (j i).mulVecLin ∘ₗ f i ∘ₗ LinearMap.proj i) ∘ₗ e.symm.toLinearMap
  have hmk : ∀ f i a, mk f (j i *ᵥ a) = j i *ᵥ f i a := fun f i a => by
    have h : e (Pi.single i a) = j i *ᵥ a := hT i a
    simp only [mk, LinearMap.comp_apply, LinearEquiv.coe_coe, ← h, LinearEquiv.symm_apply_apply, LinearMap.sum_apply,
      LinearMap.proj_apply, Matrix.mulVecLin_apply]
    rw [Finset.sum_eq_single i (fun o _ ho => by simp [ho]) (by simp)]
    simp
  have hN : ∀ i a, U.N *ᵥ (j i *ᵥ a) = j i *ᵥ ((V i).N *ᵥ a) := fun i a => by
    simp only [Matrix.mulVec_mulVec, (hj i).1]
  refine Gd.intro (S := {c | ∃ i l, c = j i *ᵥ b i l}) (mk H) (mk E) ?_ ?_ ?_ ?_ ?_
  · rw [eq_top_iff, ← hsp]
    refine iSup_le fun i => ?_
    rw [LinearMap.range_eq_map, ← (b i).span_eq, Submodule.map_span]
    refine Submodule.span_mono ?_
    rintro _ ⟨_, ⟨l, rfl⟩, rfl⟩
    exact ⟨i, l, rfl⟩
  · rintro _ ⟨i, l, rfl⟩
    simp only [hN, hmk]
    rw [← Matrix.mulVec_sub, h1]
  · rintro _ ⟨i, l, rfl⟩
    simp only [hN, hmk]
    rw [← Matrix.mulVec_sub, h2, Matrix.mulVec_smul]
  · rintro _ ⟨i, l, rfl⟩
    simp only [hmk]
    rw [← Matrix.mulVec_sub, h3, Matrix.mulVec_smul]
  · rintro _ ⟨i, l, rfl⟩
    obtain ⟨b1, b2, b3, b4⟩ := hb i l
    have hq : (0 : ℝ) < x.q := by linarith [qR_one_lt x]
    refine ⟨nrm (t i : ℂ) Φ * μ i l, w i l, ?_, ?_, ?_, ?_⟩
    · rw [Matrix.mulVec_mulVec, (hj i).2 Φ, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, b1, Matrix.mulVec_smul,
        smul_smul]
    · rw [hmk, b2, Matrix.mulVec_smul]
    all_goals rw [norm_mul, norm_nrm, hΦ, ofReal_re]
    · refine le_trans ?_ (mul_le_mul_of_nonneg_left b3 (by positivity))
      rw [← Real.rpow_add hq]
      exact Real.rpow_le_rpow_of_exponent_le (qR_one_lt x).le (by push_cast; linarith [(abs_le.1 (ht i)).2])
    · refine (mul_le_mul_of_nonneg_left b4 (by positivity)).trans ?_
      rw [← Real.rpow_add hq]
      exact Real.rpow_le_rpow_of_exponent_le (qR_one_lt x).le (by push_cast; linarith [(abs_le.1 (ht i)).1])

theorem gd_add_of_isTen {V : WD x n} {V' : WD x m} {U : WD x l} (hU : V.IsTensorProductWD V' U) {Φ : x.W} {θ θ' : ℝ}
    (hV : Gd Φ θ V) (hV' : Gd Φ θ' V') : Gd Φ (θ + θ') U := by
  obtain ⟨hl, t, hsp, ht⟩ := hU
  obtain ⟨H, E, h1, h2, h3, b, μ, w, hb⟩ := hV
  obtain ⟨H', E', h1', h2', h3', b', μ', w', hb'⟩ := hV'
  let T := TensorProduct.lift t
  have hs : Function.Surjective T := by
    rw [← LinearMap.range_eq_top, eq_top_iff, ← hsp, Submodule.span_le]
    rintro _ ⟨a, c, rfl⟩
    exact ⟨a ⊗ₜ[ℂ] c, TensorProduct.lift.tmul a c⟩
  have hbi : Function.Bijective T :=
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp [hl])).2 hs, hs⟩
  let e := LinearEquiv.ofBijective T hbi
  let mk : ComplexEndomorphisms n → ComplexEndomorphisms m → ComplexEndomorphisms l := fun f g =>
    e.toLinearMap ∘ₗ (TensorProduct.map f 1 + TensorProduct.map 1 g) ∘ₗ e.symm.toLinearMap
  have hmk : ∀ f g a c, mk f g (t a c) = t (f a) c + t a (g c) := fun f g a c => by
    have h : e (a ⊗ₜ c) = t a c := TensorProduct.lift.tmul a c
    simp only [mk, LinearMap.comp_apply, LinearEquiv.coe_coe, ← h, LinearEquiv.symm_apply_apply, LinearMap.add_apply,
      TensorProduct.map_tmul, Module.End.one_apply, map_add]
    rfl
  have hN : ∀ a c, U.N *ᵥ t a c = t (V.N *ᵥ a) c + t a (V'.N *ᵥ c) := fun a c => (ht a c).1
  refine Gd.intro (S := {z | ∃ i i', z = t (b i) (b' i')}) (mk H H') (mk E E') ?_ ?_ ?_ ?_ ?_
  · rw [eq_top_iff, ← hsp, Submodule.span_le]
    rintro _ ⟨a, c, rfl⟩
    rw [SetLike.mem_coe, ← b.sum_repr a, ← b'.sum_repr c]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
    refine Submodule.sum_mem _ fun i' _ => Submodule.smul_mem _ _ (Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ?_))
    exact ⟨i, i', rfl⟩
  · rintro _ ⟨i, i', rfl⟩
    simp only [hmk, hN, map_add, Matrix.mulVec_add]
    rw [← h1 (b i), ← h1' (b' i')]
    simp only [map_sub, LinearMap.sub_apply]
    abel
  · rintro _ ⟨i, i', rfl⟩
    simp only [hmk, hN, map_add, Matrix.mulVec_add, smul_add]
    rw [← LinearMap.smul_apply, ← map_smul t, ← map_smul (t (b i)), ← h2 (b i), ← h2' (b' i')]
    simp only [map_sub, LinearMap.sub_apply]
    abel
  · rintro _ ⟨i, i', rfl⟩
    simp only [hmk, map_add, smul_add]
    rw [← LinearMap.smul_apply, ← map_smul t, ← map_smul (t (b i)), ← h3 (b i), ← h3' (b' i')]
    simp only [map_sub, LinearMap.sub_apply]
    abel
  · rintro _ ⟨i, i', rfl⟩
    obtain ⟨b1, b2, b3, b4⟩ := hb i
    obtain ⟨c1, c2, c3, c4⟩ := hb' i'
    have hq : (0 : ℝ) < x.q := by linarith [qR_one_lt x]
    refine ⟨μ i * μ' i', w i + w' i', ?_, ?_, ?_, ?_⟩
    · rw [((ht _ _).2 Φ), b1, c1]
      simp only [map_smul, LinearMap.smul_apply, smul_smul, mul_comm (μ' i')]
    · rw [hmk, b2, c2, map_smul, LinearMap.smul_apply, map_smul, ofReal_add, add_smul]
    all_goals rw [norm_mul]
    · rw [show (w i + w' i') / 2 - (θ + θ') = (w i / 2 - θ) + (w' i' / 2 - θ') by ring, Real.rpow_add hq]
      exact mul_le_mul b3 c3 (by positivity) (norm_nonneg _)
    · rw [show (w i + w' i') / 2 + (θ + θ') = (w i / 2 + θ) + (w' i' / 2 + θ') by ring, Real.rpow_add hq]
      exact mul_le_mul b4 c4 (norm_nonneg _) (by positivity)

theorem weightBound_dual {V U : WD x n} (hU : V.IsDual U) {Φ : x.W} {θ : ℝ} (hV : Gd Φ θ V) : Gd Φ θ U := by
  obtain ⟨B, hN, hρ⟩ := hU
  obtain ⟨H, E, h1, h2, h3, b, μ, w, hb⟩ := hV
  let P : (Fin n → ℂ) ≃ₗ[ℂ] Module.Dual ℂ (Fin n → ℂ) :=
    (LinearEquiv.ofBijective B.val.mulVecLin ⟨Matrix.mulVec_injective_iff_isUnit.2 B.isUnit,
      Matrix.mulVec_surjective_iff_isUnit.2 B.isUnit⟩).trans
      (dotProductEquiv ℂ (Fin n))
  have hP : ∀ a z, P a z = (B.val *ᵥ a) ⬝ᵥ z := fun a z => rfl
  let mk : ComplexEndomorphisms n → ComplexEndomorphisms n := fun f => P.symm.toLinearMap ∘ₗ (-f.dualMap) ∘ₗ P.toLinearMap
  have hmk : ∀ f a z, P (mk f a) z = -(P a (f z)) := fun f a z => by
    simp only [mk, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply, LinearMap.neg_apply,
      LinearMap.dualMap_apply]
  have hPN : ∀ a z, P (U.N *ᵥ a) z = -(P a (V.N *ᵥ z)) := fun a z => by
    rw [hP, hP, Matrix.mulVec_mulVec, ← neg_eq_iff_eq_neg.2 hN, Matrix.neg_mulVec, ← Matrix.mulVec_mulVec,
      neg_dotProduct, Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec]
  have hPρ : ∀ a z, P (U.ρ Φ *ᵥ a) (V.ρ Φ *ᵥ z) = P a z := fun a z => by
    rw [hP, hP, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      hρ Φ]
  have hq : (0 : ℝ) < x.q := by linarith [qR_one_lt x]
  have hμ : ∀ i, μ i ≠ 0 := fun i e => by
    have h := (hb i).2.2.1
    rw [e, norm_zero] at h
    linarith [Real.rpow_pos_of_pos hq (w i / 2 - θ)]
  refine Gd.intro (S := Set.range fun i => P.symm (b.coord i)) (mk H) (mk E) ?_ ?_ ?_ ?_ ?_
  · rw [eq_top_iff]
    intro a _
    have : a = ∑ i, P a (b i) • P.symm (b.coord i) := P.injective (by
      refine b.ext fun j => ?_
      simp)
    rw [this]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · rintro a -
    refine P.injective (LinearMap.ext fun z => ?_)
    simp only [map_sub, LinearMap.sub_apply, hmk, hPN, neg_neg, ← h1 z]
    ring
  · rintro a -
    refine P.injective (LinearMap.ext fun z => ?_)
    have h := congrArg (P a) (h2 z)
    simp only [map_sub, map_smul, smul_eq_mul] at h
    simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, hmk, hPN, neg_neg, smul_eq_mul]
    linear_combination -h
  · rintro a -
    refine P.injective (LinearMap.ext fun z => ?_)
    have h := congrArg (P a) (h3 z)
    simp only [map_sub, map_smul, smul_eq_mul] at h
    simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, hmk, neg_neg, smul_eq_mul]
    linear_combination -h
  · rintro _ ⟨i, rfl⟩
    obtain ⟨-, -, b3, b4⟩ := hb i
    refine ⟨(μ i)⁻¹, -w i, P.injective (b.ext fun j => ?_), P.injective (b.ext fun j => ?_), ?_, ?_⟩
    · have h := hPρ (P.symm (b.coord i)) (b j)
      rw [(hb j).1, map_smul, LinearEquiv.apply_symm_apply, smul_eq_mul] at h
      simp only [map_smul, LinearEquiv.apply_symm_apply, LinearMap.smul_apply, smul_eq_mul,
        Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply] at h ⊢
      rcases eq_or_ne j i with rfl | hne
      · rw [if_pos rfl] at h ⊢
        rw [mul_one]
        exact eq_inv_of_mul_eq_one_right h
      · rw [if_neg hne] at h ⊢
        rw [mul_zero]
        exact (mul_eq_zero.1 h).resolve_left (hμ j)
    · rw [hmk, (hb j).2.1, map_smul]
      simp only [map_smul, LinearEquiv.apply_symm_apply, LinearMap.smul_apply, smul_eq_mul,
        Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
      rcases eq_or_ne j i with rfl | hne
      · simp
      · simp [hne]
    all_goals rw [norm_inv]
    · rw [show -w i / 2 - θ = -(w i / 2 + θ) by ring, Real.rpow_neg hq.le]
      exact inv_anti₀ (norm_pos_iff.2 (hμ i)) b4
    · rw [show -w i / 2 + θ = -(w i / 2 - θ) by ring, Real.rpow_neg hq.le]
      exact inv_anti₀ (by positivity) b3

end ArtinGaloisProofs.a12_ht
