import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteProP.Cubics.PointFixedCharacters

noncomputable section
namespace ProPGrothendieck.ForallProSigmaSurfaceQuotients
open Subgroup Polynomial IntermediateField Filter Topology
set_option maxHeartbeats 1600000 in
theorem fibreTransport_of_tower_statements (pg : ProPGrothendieck.ForallProSigmaSurfaceQuotients.NormalClosedSubgroupCover) (_ : ProPGrothendieck.ForallProSigmaSurfaceQuotients.M1) (gq : ProPGrothendieck.ForallProSigmaSurfaceQuotients.GaloisGroupStatement) (bc : ProPGrothendieck.ForallProSigmaSurfaceQuotients.ConstantBaseChange₂) (kb : ProPGrothendieck.ForallProSigmaSurfaceQuotients.LinearFactorRootsInTower) (fx : ProPGrothendieck.ForallProSigmaSurfaceQuotients.FX) (mi : ProPGrothendieck.ForallProSigmaSurfaceQuotients.TowerDeterminedByCusps) (m5 : ProPGrothendieck.ForallProSigmaSurfaceQuotients.M5) : ProPGrothendieck.ForallProSigmaSurfaceQuotients.FT := by
  classical
  rintro p _ k _ _ _ S e ι q hp - ⟨-, i1, i2, -⟩ E _ _ _ j m - - -
  clear j m q
  have : CharZero k := charZero_of_injective_algebraMap (algebraMap ℚ_[p] k).injective
  have : CharZero (RatFuncAlgebraicClosure₃ k) := charZero_of_injective_algebraMap (algebraMap k _).injective
  obtain ⟨t1, t2⟩ := transcendental_coordinate_and_isAlgebraic k
  obtain ⟨g1, g2, g3, g4, f, g5⟩ := exists_map_eq_prod_affineNormalisedTriple k
  have ε : Nonempty (RatFuncAlgebraicClosure₃ k →+* Qb p) := (emb p (RatFuncAlgebraicClosure₃ k) k⟮tt k⟯ (OpenSubgroupCriterionThirdCase.oneFibre_SF_holds p k _ ⟨k, _, inferInstance, fg_of_noetherian ⊤, ⟨.id _⟩⟩ (fg_top_iff.2 (essFiniteType_iff.2 ⟨{tt k}, by simp⟩)))).1
  have ε' : Nonempty (k⟮jj k⟯ →+* Qb p) := ε.map (·.comp (algebraMap _ _))
  obtain ⟨f0, kj, pf, hy⟩ := isHyperbolicCurveProPGroup_of_map_eq_prod pg m5 IsAlgClosed.lift hp ε' g3 g5
  obtain ⟨M, _, _, pf, π, c, sj, g, -, Ω, _, _, _, t, h, u1, u2, h1, h0, h3, h4⟩ := generic_curve_automorphism_lift pg gq bc kb (RatFuncAlgebraicClosure₃ k) hp ε' f0 kj pf hy g5.symm
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (RatFuncAlgebraicClosure₃ k) p
  refine ⟨_, _, _, pf, π, c, sj, g, fun y m o u n => ?_, ?_⟩
  · obtain ⟨s, s1, s2, -, s4⟩ := h4 y
    obtain ⟨w, d⟩ := h0 ⟨u, n⟩
    obtain ⟨v, d1, d2⟩ := s4 w
    have := mul_inv_mem_characterKernelMod_of_fixes u1 u2 hp ε kb (B := Finset.univ.image (affineNormalisedTriple ![0, 1, tt k])) h1 (by rw [h3, pb, Finset.prod_image g3.injOn]) s s2 (fun b n => by
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 n
      rw [s1, show π y _ = _ from map_affineNormalisedTriple_zero_one (π y).toRingEquiv _ i, show (π y).toRingEquiv (tt k) = _ from m]) (fun z r => by
        obtain ⟨n, -, rfl⟩ := (hζ.map_of_injective (algebraMap _ Ω).injective).eq_pow_of_pow_eq_one r
        rw [map_pow, s1, o _ hζ.pow_eq_one]) d1
    rwa [d2, d] at this
  rintro K _ _ e' f' a V ι' q' ee ia fa ⟨v1, v2⟩ ⟨j0, j1, j2, j3, j4, j5⟩
  have : CharZero K := e'.charZero
  obtain ⟨w1, w2⟩ := transcendental_coordinate_and_isAlgebraic K
  obtain ⟨φ, a1, a2⟩ : ∃ φ : RatFuncAlgebraicClosure₃ k → Qb p, NodalCurveReduction.IsResidueMap₂ V φ ∧ ∀ x c, V.valuation (x - ι c) < 1 → x ∈ V ∧ φ x = c := by
    let _ := e.toRingHom.toAlgebra
    let _ := ι.toAlgebra
    have : IsScalarTower k (Qb p) (RatFuncAlgebraicClosure₃ k) := .of_algebraMap_eq fun c => (i2 c).symm
    have := isAlgebraic_adjoin_over_constants k (Qb p) (tt k)
    exact exists_residue_allPlacesRational₂ (tt k) (SurfaceActionLimitTower.A.place_of_ne_top_of_isAlgClosed v1.1 fun c => v1.2 _ ((i1 _).1 ⟨c, rfl⟩))
  have a3 := fun c => a2 (ι c) c (by simp)
  let _ := e'.toAlgebra
  let _ := ι'.toAlgebra
  have : IsScalarTower K (Qb p) (RatFuncAlgebraicClosure₃ K) := .of_algebraMap_eq fun c => (j2 c).symm
  have : Algebra.IsAlgebraic K (Qb p) := ⟨fun c => (isAlgebraic_algebraMap_iff ι'.injective).1 ((j1 _).1 ⟨c, rfl⟩)⟩
  obtain ⟨g0, kj', pf', hy'⟩ := isHyperbolicCurveProPGroup_of_map_eq_prod pg m5 (IsScalarTower.toAlgHom K (Qb p) (RatFuncAlgebraicClosure₃ K)) hp ⟨e'⟩ ia fa
  obtain ⟨h', h1', h2', h3', h4'⟩ := exists_geometric_hom_ker_eq_fixingSubgroup (Qb p) w1 hp ⟨e'⟩ hy'.2.1 kj' j4 pg bc g0 (congrArg (ProPTowerField p (tt K)) fa.symm)
  have w3 := isAlgebraic_adjoin_over_constants K (Qb p) (tt K)
  obtain ⟨τ, x1, x2, x3, x4⟩ := exists_coordinate_proPTowerField_eq u1 u2 hp ε mi g3
  obtain ⟨τ', y1, y2, y3, y4⟩ := exists_coordinate_proPTowerField_eq (w1.extendScalars (Qb p)) w3 hp ⟨.id _⟩ mi ia
  rw [g4] at x4
  rw [x4] at h3 h4
  rw [y4] at h3'
  obtain ⟨h, h1, h0, h3, h5⟩ := conj_equivariance_transfer x2 h h1 h0 h3
  obtain ⟨h', h1', h2', h3', h5'⟩ := conj_equivariance_transfer y2 h' h1' h2' h3'
  have b : ∀ i : Fin 3, V.valuation (![0, 1, tt k] i - ι (![0, 1, cr a] i)) < 1 := fun i => by fin_cases i <;> simp [v2]
  have ib := injective_zero_one_crossRatio ia
  have bx := triple_eq_affine_zero_one_cr g3
  have ax := triple_eq_affine_zero_one_cr ia
  rw [g4] at bx
  have bm := fun σ : Equiv.Perm (Fin 3) => affineNormalisedTriple_zero_one_cr (g2.comp σ.injective)
  have bp := affineNormalisedTriple_comp_perm ![0, 1, tt k]
  have bs := fun s => map_affineNormalisedTriple_zero_one s (tt k)
  generalize (![0, 1, cr a] : Fin 3 → Qb p) = α at *
  obtain ⟨T, T1, T2⟩ := fx p (RatFuncAlgebraicClosure₃ k) _ τ (Finset.univ.image ![0, 1, tt k]) hp ε x3 (x2 ▸ u2) p (Qb p) _ τ' (Finset.univ.image α) hp ⟨.id _⟩
    y3 (y2 ▸ w3) V φ rfl inferInstance inferInstance a1 (fun _ n => by obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 n; exact (a2 _ _ (b i)).1) (by
      rw [Finset.coe_image, Finset.coe_image]
      refine ⟨?_, ?_, ?_⟩
      · rintro _ ⟨c, m, rfl⟩; exact ⟨c, m, (a2 _ _ (b c)).2.symm⟩
      · rintro _ ⟨c, -, rfl⟩ _ ⟨d, -, rfl⟩ o
        rw [ib ((a2 _ _ (b c)).2.symm.trans (o.trans (a2 _ _ (b d)).2))]
      · rintro _ ⟨c, m, rfl⟩; exact ⟨_, ⟨c, m, rfl⟩, (a2 _ _ (b c)).2⟩) (Finset.univ_nonempty.image _)
  have := profinite_ker_of_continuous_galois_hom g1 c
  have := profinite_ker_of_continuous_galois_hom inferInstance j0
  obtain ⟨i, hi⟩ := T1 _ _ h h' h1 h1' h0 h2' h3 h3'
  refine ⟨i, fun y γ m kp ⟨i3, σ, z1, z2⟩ => ?_⟩
  obtain ⟨s, s1, s2, s3, s4⟩ := h4 y
  have sb : ∀ i, π y (affineNormalisedTriple ![0, 1, tt k] i) = affineNormalisedTriple ![0, 1, tt k] (σ i) := fun i => by
    rw [← bp, ← bm, ← z2]; exact bs (π y).toRingEquiv i
  have ns : σ 1 ≠ σ 0 := σ.injective.ne (by decide)
  have n1 := sub_ne_zero.2 (g3.ne (show 1 ≠ 0 by decide))
  have n2 := sub_ne_zero.2 (g2.ne ns)
  have n3 := sub_ne_zero.2 (ib.ne ns)
  clear bm bp bs z2 g4 g5
  generalize affineNormalisedTriple ![0, 1, tt k] = β at *
  generalize (![0, 1, tt k] : Fin 3 → RatFuncAlgebraicClosure₃ k) = x at *
  obtain ⟨k1, k2⟩ := a2 (x (σ 1) - x (σ 0)) (α (σ 1) - α (σ 0)) (by rw [map_sub ι, sub_sub_sub_comm]; exact Valuation.map_sub_lt _ (b _) (b _))
  obtain ⟨k3, k4⟩ := a2 (-x (σ 0)) (-α (σ 0)) (by rw [map_neg, neg_sub_neg, Valuation.map_sub_swap]; exact b _)
  have k5 : V.valuation (x (σ 1) - x (σ 0))⁻¹ = 1 := by
    rw [map_inv₀, inv_eq_one]
    exact ((V.valuation_le_one_iff _).2 k1).antisymm (not_lt.1 fun o => n3 (k2.symm.trans ((a1.ker _ k1).2 o)))
  have k6 := (V.valuation_le_one_iff _).1 k5.le
  have k7 : φ (x (σ 1) - x (σ 0))⁻¹ = (α (σ 1) - α (σ 0))⁻¹ := eq_inv_of_mul_eq_one_right (by
    rw [← k2, ← a1.mul _ k1 _ k6, mul_inv_cancel₀ n2]; exact (a2 1 1 (by simp)).2)
  obtain ⟨s₀, c1, c2, c3⟩ := T2 s (π y).toRingEquiv _ _ s1 kp k5 (mul_mem k3 k6) (by
    have o := congrArg s x1
    rw [s2, map_add, map_mul, s1, s1, map_sub (π y), sb, sb, bx (σ 1), bx (σ 0), x1] at o
    have n1 := (_root_.map_ne_zero (algebraMap _ Ω)).2 n1
    have n2 := (_root_.map_ne_zero (algebraMap _ Ω)).2 n2
    generalize β 1 - β 0 = κ at *
    simp only [map_sub, map_add, map_mul, map_neg, map_inv₀] at o n2 ⊢
    field_simp
    exact mul_left_cancel₀ n1 (by linear_combination -o)) s3
  replace c1 : ∀ z, s₀ (ι' z) = ι' (γ z) := fun z => by
    have := c1 _ (a3 z).1
    rwa [(a3 z).2, show (π y).toRingEquiv (ι z) = _ from i3 z, (a3 _).2] at this
  rw [a1.mul _ k3 _ k6, k4, k7] at c2
  obtain ⟨s', o⟩ := exists_algEquiv_adjoin_eq_ringEquiv (K := K) (t := tt K) s₀ (fun z => by rw [← j2, c1]; exact congrArg ι' ((_root_.mem_fixingSubgroup_iff _).1 m _ ⟨z, rfl⟩)) (by
    have c1 : ∀ z, s₀ (algebraMap _ _ z) = algebraMap _ _ (γ z) := c1
    have z1 : ∀ i, γ (a i) = a (σ i) := congrFun z1
    rw [y1, map_add, map_mul, c1, c1, map_sub γ, z1, z1, ax (σ 1), ax (σ 0), c2]
    have n3 := (_root_.map_ne_zero (algebraMap _ (RatFuncAlgebraicClosure₃ K))).2 n3
    generalize a 1 - a 0 = κ
    simp only [map_sub, map_add, map_mul, map_neg, map_inv₀] at n3 ⊢
    field_simp
    ring)
  refine ⟨mq p _ s', AlgEquiv.ext fun z => ι'.injective ((j3 _ z).trans ((o _).trans (c1 z))), fun u v r => ?_⟩
  obtain ⟨u, rfl⟩ := h0 u
  obtain ⟨u', d⟩ := h2' (i (h u))
  obtain ⟨w, d1, d2⟩ := h5 s y s4 u
  obtain ⟨w', d3, d4⟩ := h5' s' _ (h4' s').2 u'
  rw [show v = h w from Subtype.ext (r.trans d2.symm), (hi w w').1 (c3 u w u' w' d1 (by simpa only [o] using d3) ((hi u u').2 d.symm)), d4, d]
end ProPGrothendieck.ForallProSigmaSurfaceQuotients
