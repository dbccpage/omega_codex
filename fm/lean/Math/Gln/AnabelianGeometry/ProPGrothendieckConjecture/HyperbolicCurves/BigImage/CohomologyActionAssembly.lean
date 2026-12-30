import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.BigImage.CohomologyAction

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open scoped Matrix
theorem m6_of (pb : NormalSubgroupsOfBigGroup) (pl : IntertwinersOfPerfectCore) : M6 := by
  intro p _ Y St₀ O h x sx ch X A tg nc P E _ _ _ _ _ _ _ _ _ A₀ μ κ N tg₀ ⟨cμ, cκ, _, ea⟩ ⟨sN, cN, c0, c1, c2⟩ A₁ φ r i e ζ cφ cm iw en t ⟨x0, bg⟩ ⟨c₀, u₀, z₀, m₀, e₀, n₀⟩
  classical
  have hp := Y.odd
  have h2 : 2 ≤ h := let ⟨_, _, c⟩ := sx.2; c.1
  have r2 : 2 ≤ r := by
    have a : Finset.univ ⊆ insert i (insert i.swap (Finset.univ.image e)) := fun j _ => by
      have := (en.2 j).2
      simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and]
      tauto
    have b := (Finset.card_le_card a).trans ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ Finset.card_image_le))))
    simp at b
    omega
  have β := sub_ne_zero.2 x0
  have H := coordinate_system_of_en sx ch t St₀ characterDiscOfFreeGroup_holds en β
  obtain ⟨⟨d0, y0, b0, n0⟩, d1, y1, b1⟩ := exists_cocycle_bz_eq_zero_and_exists_bz_ne_zero sx ch t St₀ characterDiscOfFreeGroup_holds kernelValuesFinrank_holds A tg nc
  obtain ⟨m, tr⟩ := id t
  obtain ⟨t₁, B₁, J₁, π₁, mp₁⟩ := A₁
  obtain ⟨rfl, rfl, rfl, rfl⟩ : t₁ = A₀.t ∧ B₁ = A₀.B ∧ J₁ = A₀.J ∧ π₁ = φ ∘ A₀.π := cm
  obtain ⟨_, _⟩ : CompactSpace P ∧ TotallyDisconnectedSpace P := by
    obtain ⟨M, C, k, g, -⟩ := tg₀
    exact (existsUnramifiedContinuousMap_holds p X hp M C P k g).imp_right (·.1)
  obtain ⟨⟨_, _, _, p2⟩, -⟩ := exists_dualBasis_and_character_sub_one_bound characterDiscOfFreeGroup_holds Y St₀ sx ch
  obtain ⟨K₂, sm⟩ := exists_openSubgroup_trivialOnFrattini p2 sx.1 ch
  obtain ⟨K₀, hK₀⟩ := d1_ker ⟨O, sx.1⟩ ζ.2.1 tr
  obtain ⟨K₁, le, cK⟩ := ((galoisActionAndLayers_holds p X hp _ A tg).2.2.1 (K₀.toOpenSubgroup ⊓ K₂)).2.1
  obtain ⟨K₃, le', cK'⟩ := ((galoisActionAndLayers_holds p X hp P A₀ tg₀).2.2.1 (K₁.comap φ cφ)).2.1
  let K : OpenNormalSubgroup Y.Q := ⟨K₁, ⟨fun u hu q => (cK _ (continuous_mulAut_conj q) u).2 hu⟩⟩
  let K' : OpenNormalSubgroup P := ⟨K₃, ⟨fun u hu q => (cK' _ (continuous_mulAut_conj q) u).2 hu⟩⟩
  have hK : ∀ u ∈ K, u ∈ O ∧ ζ.1 u = 1 := fun u h => hK₀ u (le h).1
  have zK : ∀ {c}, NodalCurveWithGroup.IsCharacterCocyclePair O ζ.1 c → NodalCurveWithGroup.IsCharacterCocyclePair K.toSubgroup 1 c := fun z => d1_mono (fun u h => (hK u h).1) z fun u h => (hK u h).2.symm
  have zφ : ∀ {c}, NodalCurveWithGroup.IsCharacterCocyclePair K.toSubgroup (p := p) 1 c → NodalCurveWithGroup.IsCharacterCocyclePair K'.toSubgroup 1 (c ∘ φ) := fun z => continuousHom_comp_of_map_mul z cφ.continuousOn (fun _ _ _ _ => map_mul φ _ _) fun _ h => le' h
  obtain ⟨I, _, k, G, hk, E1, E2, E3, E4, E5⟩ := exists_weight_basis co_holds weightsZeroAndOne_holds hp A tg K
  obtain ⟨J, _, k', F, hk', F1, F2, F3, F4, F5⟩ := exists_weight_basis co_holds weightsZeroAndOne_holds hp A₀ tg₀ K'
  choose L hL using fun j => E2 _ (zK (H.zb j))
  choose M hM using fun i => F2 _ (zφ (E1 (Pi.single i 1)))
  replace hM : ∀ a, ∀ u ∈ K', F (a ᵥ* .of M) u = G a (φ u) := fun a u h => by
    rw [linearMap_vecMul_apply, G.pi_apply_eq_sum_univ, Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ => congrArg _ ((hM i u h).trans (congrFun (congrArg G ?_) _))
    ext j
    simp [Pi.single_apply, eq_comm]
  have f0 := fun c a => E5 ζ.1 c a fun u h => (hK u h).2
  obtain ⟨n, y, ρ', yK, cρ', gρ', aρ', iF⟩ := exists_rep_on_homs_galois_fixed_coordinates cμ cK' F F1 F2 F3
  have cv := fun {g} => quotientsConvergeUniformly_of_trivialOnFrattini (κ := g) characterDiscOfFreeGroup_holds j_p1 St₀ sx ch
  obtain ⟨W₁, w₁⟩ := iw K₁
  obtain ⟨W₂, w₂⟩ := exists_openSubgroup_inv_mul_action_mem cκ K₁
  have w₃ : ∀ g ∈ (W₁ ⊓ W₂).toSubgroup, κ g ∈ characterStabilizer₇ ζ := fun g a => mem_characterStabilizer_of_continuous H (continuous_action_aut cκ g) fun u hu => by
    rw [← mul_inv_cancel_left u (κ g u), (ζ.2.1.2.2.2 _ hu _ (hK _ (w₂ g a.2 u)).1).1, (hK _ (w₂ g a.2 u)).2, mul_one]
  obtain ⟨ρ, eρ, cρ, tρ⟩ := exists_continuous_rep_on_cohomology cκ H (W₁ ⊓ W₂).toSubgroup fun g a => ⟨w₃ g a, cv (sm _ (continuous_action_aut cκ g) fun u => (le (w₂ g a.2 u)).2)⟩
  have : CompactSpace (W₁ ⊓ W₂).toSubgroup := isCompact_iff_compactSpace.1 (W₁ ⊓ W₂).isClosed.isCompact
  have big : HasMaximalConjugationSpan (ρ '' N.subgroupOf (W₁ ⊓ W₂).toSubgroup) := by
    let D := N ⊓ (trivialOnHomsSubgroup₃ p ch).comap κ
    have tΓ : ∀ g, IsTrivialOnHoms p O g → g ∈ characterStabilizer₇ ζ := fun g h => mem_characterStabilizer_of_continuous H h.1 fun u hu => character_aut_apply_eq_of_tv sx ch t h hu
    obtain ⟨τ, eτ, cτ, tτ⟩ := exists_continuous_rep_on_cohomology cκ H D fun g a => ⟨tΓ _ a.2, cv ⟨a.2.1, ch _ a.2.1, fun u hu => ⟨1, O.one_mem, fun l z => by rw [a.2.2 l z u hu, dp_one z, mul_zero, add_zero]⟩⟩⟩
    have : CompactSpace D := isCompact_iff_compactSpace.1 (((c0 ▸ (c2 0).1).inter (by
      convert isClosed_iInter fun l : Y.Q → ℂ_[p] => isClosed_iInter fun z : NodalCurveWithGroup.IsCharacterCocyclePair O 1 l => isClosed_iInter fun u => isClosed_iInter fun hu : u ∈ O =>
        isClosed_eq ((continuous_cocycle_action_inv_apply cκ ch z hu).comp continuous_inv) (continuous_const (y := l u)) using 1
      ext g
      simp only [Set.mem_iInter, Set.mem_ofPred_eq, Function.comp_apply, inv_inv]
      exact and_iff_right (continuous_action_aut cκ g))).isCompact)
    have b := hasMaximalConjugationSpan_of_smul (S' := Set.range τ) (by
      rintro _ ⟨_, ⟨⟨g, a, rfl⟩, b⟩, rfl⟩
      refine ⟨(ζ.1 (x i) - 1) ^ 2, _, ⟨⟨g, a, b⟩, rfl⟩, ?_⟩
      rw [eτ, normalisedAutomorphismMatrix, smul_inv_smul₀ H.ne]
      beta_reduce
      rw [my, (tΓ _ b).2]; rfl) bg
    refine hasMaximalConjugationSpan_of_smul ?_ (((pb p r D τ r2 cτ tτ b ⊤ inferInstance isClosed_univ).resolve_right fun o => not_hasMaximalConjugationSpan_of_scalar r2 (by rintro _ ⟨g, rfl⟩; exact o g trivial) b) ((W₁ ⊓ W₂).comap D.subtype continuous_subtype_val))
    rintro _ ⟨g, a, rfl⟩
    exact ⟨1, _, ⟨⟨g, a.2⟩, g.2.1, rfl⟩, by rw [one_smul, eρ, eτ]⟩
  have gP : ∀ σ : padicAbsGaloisGroup p, (∀ u ∈ O, ζ.1 u = galoisRingHom₂ σ (ζ.1 u)) → ∀ c, cochainCoordinateMap x (symplecticCoordinateMap i e (ζ.1 ∘ x - 1)) (fun u => galoisRingHom₂ σ (c u)) = galoisRingHom₂ σ ∘ cochainCoordinateMap x (symplecticCoordinateMap i e (ζ.1 ∘ x - 1)) c := fun σ f c => funext fun j => by
    refine (sy_single_left _ _).trans (.trans ?_ (congrArg (galoisRingHom₂ σ) (sy_single_left _ _).symm))
    simp [← f _ (H.xo _)]
  have key : ∀ {c a}, NodalCurveWithGroup.IsCharacterCocyclePair O ζ.1 c → (∀ u ∈ K, G a u = c u) → cochainCoordinateMap x (symplecticCoordinateMap i e (ζ.1 ∘ x - 1)) c ᵥ* .of L = (ζ.1 (x i) - 1) ^ 2 • a := fun {c a} z f => sub_eq_zero.1 (E3 _ fun u n => by
    have := sum_cohomologyCoordMap_mul_koszulCocycle sx t en z (hK u n).1
    rw [(hK u n).2, sub_self, mul_zero, sub_zero] at this
    rw [map_sub, Pi.sub_apply, map_smul, Pi.smul_apply, f u n, linearMap_vecMul_apply, smul_eq_mul, ← this, sub_eq_zero]
    exact Finset.sum_congr rfl fun j _ => congrArg _ (hL j u n))
  generalize symplecticCoordinateMap i e (ζ.1 ∘ x - 1) = Λ at *
  let Φ : (I × J → ℂ_[p]) → Matrix (Fin n) (Fin r) ℂ_[p] := fun T => LinearMap.toMatrix' (LinearMap.funLeft _ _ y ∘ₗ F) * (Matrix.of L * Matrix.of T.curry)ᵀ
  have hΦ : ∀ T {c a}, NodalCurveWithGroup.IsCharacterCocyclePair O ζ.1 c → (∀ u ∈ K, G a u = c u) → Φ T *ᵥ cochainCoordinateMap x Λ c = (ζ.1 (x i) - 1) ^ 2 • F (a ᵥ* .of T.curry) ∘ y := fun T c a z f => by
    rw [← Matrix.mulVec_mulVec, Matrix.mulVec_transpose, ← Matrix.vecMul_vecMul, key z f, LinearMap.toMatrix'_mulVec, Matrix.smul_vecMul, map_smul]; rfl
  have h0 : ∀ {c}, NodalCurveWithGroup.IsCharacterCocyclePair O ζ.1 c → Φ (fun i => M i.1 i.2) *ᵥ cochainCoordinateMap x Λ c = (ζ.1 (x i) - 1) ^ 2 • (c ∘ φ) ∘ y := fun {c} z => by
    obtain ⟨a, f⟩ := E2 _ (zK z)
    exact (hΦ _ z f).trans (congrArg _ (funext fun j => (hM a _ (yK j)).trans (f _ (le' (yK j)))))
  obtain ⟨Z, W, z1, z2⟩ := pl p r _ ρ r2 cρ tρ n (ρ'.comp (Subgroup.subtype _)) _ (Φ fun i => M i.1 i.2) (cρ'.comp continuous_subtype_val)
    ⟨sN, fun j => (cN j).subgroupOf _, by simp only [c0], by simp [c1], fun j => ⟨(c2 j).1.preimage continuous_subtype_val, fun _ a => (c2 j).2.1 a, fun g a n b => (c2 j).2.2 _ a _ b⟩⟩ big
    fun g a => ⟨1, matrix_eq_of_mulVec_ringHom_comp_coordinates H (.id _) fun c z => by
      obtain ⟨q, q1, q2⟩ := w₁ _ (inv_mem a) (inv_mem g.2.1)
      simp only [RingHom.coe_id, Function.id_comp, one_smul, ← Matrix.mulVec_mulVec, eρ, ← coords_comp_inv_eq_rep_mulVec H (w₃ _ g.2) z, h0 z, h0 (twisted_cocycle_comp_aut H (inv_mem (w₃ _ g.2)) z), Matrix.mulVec_smul]
      refine congrArg _ ((aρ' _ _ (zφ (zK z))).trans (funext fun j => (congrArg c (q2 _)).trans ((additive_cocycle_conj (zK z) q1 ((cK _ (continuous_action_aut cκ _) _).2 (le' (yK j)))).trans ?_)))
      rw [map_inv]; rfl⟩
  obtain ⟨S, fS, hS⟩ := nearOne_and (nearOne_and E4 F4) (nearOne_and (ea ⟨W.toSubgroup.map (Subgroup.subtype _), (W₁ ⊓ W₂).isOpen.isOpenMap_subtype_val _ W.isOpen⟩) (nearOne_res_smul_eq (X.ζ m)))
  obtain ⟨V, v⟩ := (((ev_holds₂ p X hp).2 A.t A.mp.rc.1).2.1 0).1
  obtain ⟨U, hU⟩ := exists_openSubgroup_res_lift_stabilizer v.1 fS
  have st : ∀ σ ∈ U, ∃ g ∈ W, (∀ u ∈ O, ζ.1 u = galoisRingHom₂ σ (ζ.1 u)) ∧ (∀ a, ∀ u ∈ K, G (weightedGaloisAction k σ a) u = galoisRingHom₂ σ (G a ((κ g.1)⁻¹ u))) ∧ ∀ a, ∀ u ∈ K', F (weightedGaloisAction k' σ a) u = galoisRingHom₂ σ (F a (μ g.1⁻¹ u)) := fun σ s0 => by
    obtain ⟨s, s1, -, rfl⟩ := hU σ s0
    obtain ⟨⟨a, a'⟩, ⟨_, ⟨g, g0, rfl⟩, g1, g2⟩, d⟩ := hS s s1
    refine ⟨g, g0, fun u h => ?_, fun b u h => ?_, fun b u h => ?_⟩
    · obtain ⟨e, -, e2⟩ := exists_zeta_pow_eq_of_pow_eq_one X (tr u h)
      rw [← e2, map_pow]
      exact congrArg (· ^ e) d.symm
    · simpa [smul_eq_galoisRingHom] using a _ g2 b _ ((cK _ (continuous_mulAut_inv₃ g2.1) u).2 h)
    · simpa [smul_eq_galoisRingHom] using a' _ g1 b _ ((cK' _ (continuous_mulAut_inv₃ g1.1) u).2 h)
  have zg : ∀ {σ : padicAbsGaloisGroup p}, (∀ u ∈ O, ζ.1 u = galoisRingHom₂ σ (ζ.1 u)) → ∀ {c}, NodalCurveWithGroup.IsCharacterCocyclePair O ζ.1 c → NodalCurveWithGroup.IsCharacterCocyclePair O ζ.1 fun u => galoisRingHom₂ σ (c u) := fun f c z =>
    d1_mono le_rfl (dp_gal (σ := galoisRingHom₂ _) (galoisExtendCompletion_continuous _) z) f
  let R : Submodule ℂ_[p] (I → ℂ_[p]) := .ofLinearComb {a | ∃ c, NodalCurveWithGroup.IsCharacterCocyclePair O ζ.1 c ∧ ∀ u ∈ K, G a u = c u} ⟨0, 0, ζ.2.1, by simp⟩ (by
    rintro a ⟨c, z, f⟩ a' ⟨c', z', f'⟩ b b'
    exact ⟨_, dp_lin b (-b') z z', fun u m => by simp [f u m, f' u m]⟩)
  let R' : Submodule ℂ_[p] (I × J → ℂ_[p]) := .ofLinearComb {T | Φ T ∈ Z} ⟨_, z1⟩ fun T a T' a' b b' => by
    convert add_mem (Z.smul_mem b a) (Z.smul_mem b' a') using 1
    simp only [Set.mem_ofPred_eq, Φ, show Matrix.of (b • T + b' • T').curry = b • Matrix.of T.curry + b' • Matrix.of T'.curry from rfl, Matrix.mul_add, Matrix.mul_smul, Matrix.transpose_add, Matrix.transpose_smul]
  intro c z
  obtain ⟨a, ha⟩ := E2 _ (zK z)
  obtain ⟨a₀, ha₀⟩ := E2 _ (zK z₀)
  refine (f0 c a ha).trans ((weight_zero_iff_vecMul_weight_zero hp U k k' hk hk' R R' ?_ (fun σ s0 T a => ?_) ?_ (.of M) z1 ⟨a₀, ⟨c₀, z₀, ha₀⟩, fun h => n₀ ?_⟩ ?_ ?_ _ ⟨c, z, ha⟩).trans
    (F5 (ζ.1 ∘ φ) (c ∘ φ) _ (fun u h => (hK _ (le' h)).2) fun u h => (hM _ u h).trans (ha _ (le' h))).symm)
  · rintro σ s0 w ⟨c, z, hw⟩
    obtain ⟨g, -, f, a, -⟩ := st σ s0
    exact ⟨_, zg f (twisted_cocycle_comp_aut H (inv_mem (w₃ _ g.2)) z), fun u h => (a w u h).trans (congrArg _ (hw _ ((cK _ (continuous_mulAut_inv₃ (continuous_action_aut cκ _)) u).2 h)))⟩
  · obtain ⟨g, g0, f, b, b'⟩ := st σ s0
    have mv : ∀ {a b : ℕ} (B : Matrix (Fin a) (Fin b) ℂ_[p]) v, B.map (σ • ·) *ᵥ (galoisRingHom₂ σ ∘ v) = galoisRingHom₂ σ ∘ (B *ᵥ v) := fun B v => funext fun j => ((galoisRingHom₂ σ).map_mulVec B v j).symm
    have fρ : ∀ g, (ρ g).map (σ • ·) = ρ g := fun g => matrix_eq_of_mulVec_ringHom_comp_coordinates H (galoisRingHom₂ σ) fun c z => by
      rw [mv, ← gP σ f, eρ, ← coords_comp_inv_eq_rep_mulVec H (w₃ _ g.2) z, ← coords_comp_inv_eq_rep_mulVec H (w₃ _ g.2) (zg f z), ← gP σ f]; rfl
    have q : Φ (weightedGaloisAction (fun i : I × J => k' i.2 - k i.1) σ T) * ρ g = ρ' g * (Φ T).map (σ • ·) := matrix_eq_of_mulVec_ringHom_comp_coordinates H (galoisRingHom₂ σ) fun c z => by
      obtain ⟨w, hw⟩ := E2 _ (zK z)
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec _ (ρ' _), mv, hΦ T z hw, ← gρ' σ, mv, Matrix.mulVec_smul, aρ' _ _ (F1 _), ← gP σ f, eρ, ← coords_comp_inv_eq_rep_mulVec H (w₃ _ g.2) (zg f z),
        hΦ _ (twisted_cocycle_comp_aut H (inv_mem (w₃ _ g.2)) (zg f z)) fun u h => (b w u h).trans (congrArg _ (hw _ ((cK _ (continuous_mulAut_inv₃ (continuous_action_aut cκ _)) u).2 h))), weightedGaloisAction_vecMul₂]
      ext j
      simp [b' _ _ (yK j), ← f _ (H.xo _)]
    have := (z2 _ ((z2 _ a).2.2 σ fun g => ⟨fρ g, gρ' σ _⟩)).2.1 g g0
    rwa [MonoidHom.comp_apply, Subgroup.subtype_apply, ← q, Matrix.mul_assoc, ← map_mul, mul_inv_cancel, map_one, Matrix.mul_one] at this
  · rintro T a w ⟨c, z, f⟩ w0 o w' ⟨c', z', f'⟩
    have q := hΦ T z f
    rw [o, map_zero] at q
    have := hΦ T z' f'
    rw [(z2 _ a).1.resolve_right fun j => w0 ?_, Matrix.zero_mulVec] at this
    · exact iF _ ((smul_eq_zero.1 this.symm).resolve_left H.ne)
    have := key z f
    rw [j (q.trans ((smul_zero _).trans (Matrix.mulVec_zero _).symm)), Matrix.zero_vecMul] at this
    exact (smul_eq_zero.1 this.symm).resolve_left H.ne
  · have := K'.toSubgroup.quotient_finite_of_isOpen K'.isOpen
    obtain ⟨j, j0, -, b⟩ := K'.toSubgroup.exists_pow_mem_of_index_ne_zero Subgroup.index_ne_zero_of_finite u₀
    have := (hM a₀ _ b).trans (ha₀ _ (le' b))
    rw [h, map_zero, map_pow, cocycle_pow_of_character_eq_one z₀ m₀ e₀] at this
    exact (mul_eq_zero.1 this.symm).resolve_left (Nat.cast_ne_zero.2 j0.ne')
  · obtain ⟨a, f⟩ := E2 _ (zK y0)
    exact ⟨a, ⟨_, y0, f⟩, fun g => n0 (bo_of_vanish_on_openNormalSubgroup (H.xo i) β K y0 fun u b => (f u b).symm.trans (by simp [g])), (f0 _ a f).1 b0⟩
  · obtain ⟨a, f⟩ := E2 _ (zK y1)
    exact ⟨a, ⟨_, y1, f⟩, mt (f0 _ a f).2 b1⟩
end ProPGrothendieck.HyperbolicCurves
