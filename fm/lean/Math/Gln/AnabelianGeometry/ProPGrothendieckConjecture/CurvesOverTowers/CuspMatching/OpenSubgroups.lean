import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.CuspMatching.CompactAutomorphismGroup
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CoveringCorrespondences.CountRootOfUnity

noncomputable section
namespace ProPGrothendieck.CurvesOverTowers
open Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.HyperbolicCurves ProPGrothendieck.SurfaceActionLimitTower AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Topology
open scoped Matrix
variable {p : ℕ} [hp : Fact p.Prime]
theorem op_gal {k : ℕ} {a b : ℂ_[p]} (h : IsPrimitiveRoot a (p ^ (k + 1))) (h' : IsPrimitiveRoot b (p ^ (k + 1))) : ∃ σ : padicAbsGaloisGroup p, σ • a = b := by
  have : NeZero (p ^ (k + 1)) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  obtain ⟨ξ, z⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (PadicAlgCl p) (p ^ (k + 1))
  have i := (algebraMap (PadicAlgCl p) ℂ_[p]).injective
  have e : ∀ {a : ℂ_[p]}, IsPrimitiveRoot a (p ^ (k + 1)) → ∃ x : PadicAlgCl p, algebraMap _ _ x = a ∧ Polynomial.cyclotomic (p ^ (k + 1)) ℚ_[p] = minpoly ℚ_[p] x := fun h => by
    obtain ⟨j, -, rfl⟩ := (z.map_of_injective i).eq_pow_of_pow_eq_one h.pow_eq_one
    rw [← map_pow] at h ⊢
    exact ⟨_, rfl, (h.of_map_of_injective i).minpoly_eq_cyclotomic_of_irreducible (AbsoluteGenusZero.N.s1_irr p k)⟩
  obtain ⟨x, rfl, c⟩ := e h
  obtain ⟨y, rfl, d⟩ := e h'
  obtain ⟨σ, rfl⟩ := minpoly.exists_algEquiv_of_root' (Algebra.IsAlgebraic.isAlgebraic (R := ℚ_[p]) x) (x := y) (by rw [← c, d, minpoly.aeval])
  exact ⟨σ, padicAbsGalois_smul_coe σ x⟩
theorem op_row {K : Type} [Field K] {r : ℕ} (h : 2 ≤ r) {S : Set (Matrix (Fin r) (Fin r) K)} (b : HasMaximalConjugationSpan S) (v : Fin r → K) (c : ∀ s ∈ S, ∃ t : K, v ᵥ* s = t • v) : v = 0 := by
  rcases eq_zero_or_injective_of_intertwines h b (.of fun _ : Fin 1 => v) (fun s m => (c s m).elim fun t e => ⟨.of fun _ _ => t, by ext a k; simpa [Matrix.mul_apply, Matrix.vecMul, dotProduct] using (congrFun e k).symm⟩) with o | o
  · exact congrFun o 0
  · have := LinearMap.finrank_le_finrank_of_injective (f := Matrix.mulVecLin _) o
    simp at this; omega
theorem op_tw {Q : Type} [Group Q] [TopologicalSpace Q] {O : Subgroup Q} {N} {ψ φ : Q → ℂ_[p]} (τ : ℂ_[p] ≃+* ℂ_[p]) (c1 : Continuous τ) (c2 : Continuous τ.symm) (e : ∀ u ∈ O, τ (ψ u) = φ u) (h : KeepsNoFunctionalLine O N ψ) : KeepsNoFunctionalLine O N φ := fun f a b c z => by
  have k : ∀ (σ : ℂ_[p] ≃+* ℂ_[p]) {ψ φ c : Q → ℂ_[p]}, Continuous σ → (∀ u ∈ O, σ (ψ u) = φ u) → NodalCurveWithGroup.IsCharacterCocyclePair O ψ c → NodalCurveWithGroup.IsCharacterCocyclePair O φ (σ ∘ c) := fun σ ψ φ c s e z =>
    ⟨(s.comp_continuousOn z.1).congr fun u m => (e u m).symm, s.comp_continuousOn z.2.1, by rw [← e 1 O.one_mem, z.2.2.1, map_one],
      fun u m v n => by simp [← e, m, n, mul_mem m n, z.2.2.2 u m v n]⟩
  let g : (Q → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p] := ⟨⟨fun c => τ.symm (f (τ ∘ c)), fun c d => by rw [show τ ∘ (c + d) = τ ∘ c + τ ∘ d from funext fun u => map_add τ _ _, map_add, map_add]⟩, fun s c => by
    dsimp only
    rw [show τ ∘ (s • c) = τ s • τ ∘ c from funext fun u => map_mul τ s (c u), map_smul]; simp⟩
  have := h g (fun c ⟨s, o⟩ => (congrArg τ.symm (a _ ⟨τ s, fun u m => by simp [o u m, e u m]⟩)).trans (map_zero _))
    (fun n m t => (b n m t).elim fun μ o => ⟨τ.symm μ, fun c z => (congrArg τ.symm (o _ (k τ c1 e z))).trans (map_mul _ _ _)⟩) _ (k τ.symm c2 (fun u m => τ.symm_apply_eq.2 (e u m).symm) z)
  simpa [g, Function.comp_def] using this
theorem op_holds : OpenPartsConjugateCharacters := by
  intro p hp X Y S A tg nc
  have ga := galoisActionAndLayers_holds p X Y.odd _ A tg
  obtain ⟨T, E, _, _, _, _, _, ι, κ, fT, rg, hk, c, c', ev⟩ := ge_ex tg (ga.2.2.1 ⊤).1
  refine ⟨T, fT, fun B O h x r i e ζ T' j cB hs ch en ⟨m, tr⟩ ⟨o, bg⟩ fT' j0 => ?_⟩
  obtain ⟨a, pa⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot ℂ_[p] (p ^ (m + 1))
  obtain ⟨τ, t⟩ := op_gal pa (pa.pow_of_coprime j ((hp.out.coprime_iff_not_dvd.2 j0).symm.pow_right _))
  refine op_tw (ψ := ζ.1) (MulSemiringAction.toRingEquiv _ _ τ) (galoisExtendCompletion_continuous τ) (galoisExtendCompletion_continuous τ⁻¹) (fun u b => ?_) fun f f1 f2 => ?_
  · obtain ⟨k, -, d⟩ := pa.eq_pow_of_pow_eq_one (show ζ.1 u ^ p ^ (m + 1) = 1 by rw [pow_succ, pow_mul, tr u b, one_pow])
    rw [Pi.pow_apply, ← d, map_pow, pow_right_comm, ← t]; rfl
  have H := analyticCocycleFamilyData_of_analytic_koszulCocycle S characterDiscOfFreeGroup_holds properRingLawsAndGerms_holds properSmallGrowthVanishing_holds qc_holds hs ch (fun i j => (koszulCocycleRows_holds p Y S O h x hs ch X A i j).1) i
  have r2 := two_le_of_enumeratesComplementOfPair en (hs.2.elim fun _ z => z.2.1)
  have n' := pow_ne_zero 2 (sub_ne_zero.2 o)
  have K : ∀ c, NodalCurveWithGroup.IsCharacterCocyclePair O ζ.1 c → (ζ.1 (x i) - 1) ^ 2 * f c = ∑ k, signedCocycleCoordinates x i e ζ.1 c k * f (kc O x i ζ.1 (e k)) := fun c z => by
    have := f1 ((ζ.1 (x i) - 1) ^ 2 • c - ∑ k, signedCocycleCoordinates x i e ζ.1 c k • kc O x i ζ.1 (e k)) ⟨(ζ.1 (x i) - 1) * c (x i), fun u b => by
      simp only [Pi.sub_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, ← cocycle_eq_sum_coordinates_mul_koszulCocycle H.U en z b]; ring⟩
    simpa [sub_eq_zero] using this
  let G := B.comap (X.res.comp ι) ⊓ trivialOnHomsSubgroup p ch c
  have : CompactSpace G := isCompact_iff_compactSpace.1 ((cB.preimage c').inter (isClosed_trivialOnHomsSubgroup ch c)).isCompact
  obtain ⟨ρ, ρ1, ρ2, ρ3⟩ := exists_continuous_rep_eq_smul_actionMatrix S hs H en (κ := κ.comp G.subtype) (c.comp (continuous_subtype_val.prodMap continuous_id)) (fun g => g.2.2) ζ o
  have b : HasMaximalConjugationSpan (Set.range ρ) := bg_of_forall_exists_eq_smul bg (by
    rintro _ ⟨μ, ⟨⟨s, s1, s2, s3⟩, t⟩, rfl⟩
    obtain ⟨g, rfl⟩ := rg.ge s1
    obtain rfl := ga.2.1 _ _ _ s3 (hk g).2
    exact ⟨_, ⟨⟨g, s2, t⟩, rfl⟩, _, ((eq_inv_smul_iff₀ n').1 (ρ3 ⟨g, s2, t⟩)).symm⟩)
  let W : OpenSubgroup G := ⟨(X.PointwiseFixingSubgroup T').comap (ι.comp G.subtype), (Subgroup.isOpen_of_mem_nhds ((X.PointwiseFixingSubgroup T').comap ι) ((ev (ι · ∈ X.PointwiseFixingSubgroup T')).2 ⟨T', fT', fun s m g e => e ▸ m⟩)).preimage continuous_subtype_val⟩
  have v := op_row r2 ((normalSubgroupsOfBigGroup_holds p r G ρ r2 ρ1 ρ2 b ⊤ inferInstance isClosed_univ).resolve_right (fun s => by
    have := op_row r2 b 1 (by rintro _ ⟨g, rfl⟩; exact (s g trivial).imp fun t e => by simp [e, Matrix.vecMul_smul])
    simpa using congrFun this ⟨0, by omega⟩) W) (fun k => f (kc O x i ζ.1 (e k))) (by
      rintro _ ⟨g, w, rfl⟩
      obtain ⟨μ, u⟩ := f2 (κ g.1⁻¹) ⟨_, (W.toSubgroup.inv_mem w.2 :), g⁻¹.2.1, (hk _).2⟩ g⁻¹.2.2
      refine ⟨μ, funext fun k => mul_left_cancel₀ n' ?_⟩
      have z := dp_comp ch g⁻¹.2.2.1 (H.U.k ζ.2.1 i (e k))
      rw [character_comp_eq_of_tv H g⁻¹.2.2] at z
      have q := K _ z
      rw [ρ3, Matrix.vecMul_smul, Pi.smul_apply, smul_eq_mul, mul_inv_cancel_left₀ n', Pi.smul_apply, smul_eq_mul, ← u _ (H.U.k ζ.2.1 i (e k))]
      refine .trans ?_ q.symm
      simp only [Matrix.vecMul, dotProduct]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [mul_comm, my_apply, show ζ.1 ∘ (κ.comp G.subtype g) = ζ.1 from character_comp_eq_of_tv H g.2.2 ζ, show κ (g⁻¹ : G) = (κ g).symm from map_inv κ g.1]
      rfl)
  exact fun d z => (mul_eq_zero.1 ((K d z).trans (Finset.sum_eq_zero fun k _ => by rw [show f _ = 0 from congrFun v k, mul_zero]))).resolve_left n'
end ProPGrothendieck.CurvesOverTowers
