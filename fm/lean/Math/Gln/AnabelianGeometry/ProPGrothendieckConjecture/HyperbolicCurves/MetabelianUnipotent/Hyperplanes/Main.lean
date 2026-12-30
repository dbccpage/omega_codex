import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.Hyperplanes.DegreeOne
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.Hyperplanes.Degrees

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open scoped Matrix
theorem scalarOnFormsGeneral_of_existsOtherParameter (kt : ProPGrothendieck.HyperbolicCurves.NonhyperellipticGenusSixCondition) (d2p : ProPGrothendieck.HyperbolicCurves.D2') (g3 : ProPGrothendieck.HyperbolicCurves.G3) (g6 : ProPGrothendieck.HyperbolicCurves.G6) (ct : ProPGrothendieck.HyperbolicCurves.ExistsOtherParameter) : ProPGrothendieck.HyperbolicCurves.ScalarOnFormsGeneral := by
  clear kt
  rintro p _ Y st O h x sx ch X A tg nc rfl Y₀ st₀ A₀ u tg₀ nc₀ nh h6 uq bd
  obtain ⟨m, n, E, G, B⟩ := exists_isWeightedCocycleBasis A tg
  obtain ⟨m₀, n₀, E₀, G₀, B₀⟩ := exists_isWeightedCocycleBasis A₀ tg₀
  obtain ⟨S₁, f₁, sm, -⟩ := d2p p Y st ⊤ h x sx ch X A tg nc rfl Y₀ st₀ A₀ u tg₀ nc₀ nh h6 uq bd
  obtain ⟨S₀, f₀, h₀⟩ := nearOne_and (nearOne_and B₀.ga B.ga) ⟨S₁, f₁, sm⟩
  let 𝒦 : Set X.Ω → Set (MulAut Y₀.Q × MulAut Y.Q) := fun S => {e | ∃ s ∈ X.PointwiseFixingSubgroup S, A₀.IsCompatibleAutomorphismPair s e.1 ∧ A.IsCompatibleAutomorphismPair s e.2}
  let c := fun e : MulAut Y₀.Q × MulAut Y.Q => Sum.elim (Classical.epsilon (IsMatrixInWeightedBasis E₀ (lg e.1))) (Classical.epsilon (IsMatrixInWeightedBasis E (lg e.2)))
  obtain ⟨_, ⟨S, ⟨f, le⟩, rfl⟩, mn⟩ := IsArtinian.set_has_minimal ((fun S => Submodule.span ℂ_[p] (c '' 𝒦 S)) '' {S | S.Finite ∧ S₀ ⊆ S}) ⟨_, S₀, ⟨f₀, le_rfl⟩, rfl⟩
  replace h₀ := fun s (o : s ∈ X.PointwiseFixingSubgroup S) => h₀ s (Fx_antitone le o)
  have sK : ∀ e ∈ 𝒦 S, ActsTriviallyOnFrattiniQuotient p ⊤ e.1 ∧ ActsTriviallyOnFrattiniQuotient p ⊤ e.2 := fun e ⟨s, o, a, b⟩ => by
    obtain ⟨μ, κ, a', b', q⟩ := (h₀ s o).2
    rwa [(galoisActionAndLayers_holds p X Y.odd _ A₀ tg₀).2.1 _ _ _ a a', (galoisActionAndLayers_holds p X Y.odd _ A tg).2.1 _ _ _ b b']
  have r₀ := fun e o => isMatrixInWeightedBasis_epsilon B₀ (quotientsConvergeUniformly_of_small st₀ (sK e o).1)
  have r := fun e o => isMatrixInWeightedBasis_epsilon B (quotientsConvergeUniformly_of_small st (sK e o).2)
  have th : ∀ v ∈ Submodule.span ℂ_[p] (c '' 𝒦 S), ∀ S', S'.Finite → ∃ θ : _ →₀ ℂ_[p], (∀ e ∈ θ.support, e ∈ 𝒦 S') ∧ IsMatrixInWeightedBasis E₀ (lw (θ.mapDomain Prod.fst)) (v ∘ .inl) ∧
      IsMatrixInWeightedBasis E (lw (θ.mapDomain Prod.snd)) (v ∘ .inr) := fun v o S' f' => by
    have mo : ∀ {T T'}, T ⊆ T' → 𝒦 T' ⊆ 𝒦 T := fun l e ⟨s, o, a⟩ => ⟨s, Fx_antitone l o, a⟩
    obtain ⟨θ, a, rfl⟩ := (Finsupp.mem_span_image_iff_linearCombination _).1 ((eq_of_le_of_not_lt (Submodule.span_mono (Set.image_mono (mo Set.subset_union_left)))
      (mn _ ⟨S ∪ S', ⟨f.union f', le.trans Set.subset_union_left⟩, rfl⟩)).ge o)
    exact ⟨θ, fun e o => mo Set.subset_union_right (a o), isMatrixInWeightedBasis_linearCombination θ _ c (.funLeft _ _ .inl) fun e o => r₀ e (mo Set.subset_union_left (a o)),
      isMatrixInWeightedBasis_linearCombination θ _ c (.funLeft _ _ .inr) fun e o => r e (mo Set.subset_union_left (a o))⟩
  obtain ⟨U, hU⟩ := p3_op' Y.odd A.mp.rc.1 f
  have key := weightedGaloisAction_eigenvector_induction tt_holds Y.odd U (Sum.elim matrixEntryWeight matrixEntryWeight) (W := (· ∈ Submodule.span ℂ_[p] (c '' 𝒦 S))) (Φ := fun v => ∃ μ : ℂ_[p], ∀ a, A.bz 1 (vecMulBasisMap E a (v ∘ .inr)) = μ • A.bz 1 (E a))
    (fun a v v' o o' => add_mem (Submodule.smul_mem _ a o) o') ?_ ⟨0, fun a => ((homForm_basis_eq_zero_iff B _).2 fun i => congrFun (Matrix.vecMul_zero a) _).trans (zero_smul _ _).symm⟩
    (fun t v v' ⟨μ, o⟩ ⟨μ', o'⟩ => ⟨t * μ + μ', fun a => by
      rw [Pi.add_comp, Pi.smul_comp, map_add, map_smul, add_smul, mul_smul, ← o, ← o']
      exact homForm_smul_add A _ (B.zc _) (B.zc _)⟩) ?_
  · refine ⟨S, f, fun s o κ g => ?_⟩
    obtain ⟨μ, -, a, -⟩ := (h₀ s o).2
    have k : (μ, κ) ∈ 𝒦 S := ⟨s, o, a, g⟩
    obtain ⟨t, e⟩ := key _ (Submodule.subset_span ⟨_, k, rfl⟩)
    refine scalar_on_forms_of_logarithm_scalar B st (sK _ k).2 (μ := t) fun l z => ?_
    obtain ⟨a, rfl⟩ := B.su l z
    exact (congrArg _ (r _ k a)).trans (e a)
  · intro σ o' v q
    obtain ⟨s, o, rfl⟩ := (hU σ).1 o'
    obtain ⟨⟨g₀, g⟩, μ, κ, a, b, -⟩ := h₀ s o
    induction q using Submodule.span_induction with
    | mem _ q =>
      obtain ⟨e, k, rfl⟩ := q
      have k' : (μ * e.1 * μ⁻¹, κ * e.2 * κ⁻¹) ∈ 𝒦 S := let ⟨_, o', a', b'⟩ := k; ⟨_, mul_mem (mul_mem o o') (inv_mem o), galois_action_graph_mul (galois_action_graph_mul a a') (galois_action_graph_inv a), galois_action_graph_mul (galois_action_graph_mul b b') (galois_action_graph_inv b)⟩
      exact Submodule.subset_span ⟨_, k', funext (Sum.rec (congrFun (isMatrixInWeightedBasis_unique B₀ (r₀ _ k') (isMatrixInWeightedBasis_logarithm_conj (g₀ μ a) (quotientsConvergeUniformly_of_small st₀ (sK e k).1) B₀.zc (r₀ e k))))
        (congrFun (isMatrixInWeightedBasis_unique B (r _ k') (isMatrixInWeightedBasis_logarithm_conj (g κ b) (quotientsConvergeUniformly_of_small st (sK e k).2) B.zc (r e k)))))⟩
    | zero => exact Set.mem_of_eq_of_mem (funext fun i => by simp only [weightedGaloisAction, smul_eq_galoisRingHom, Pi.zero_apply, map_zero, mul_zero]) (Submodule.zero_mem _)
    | add _ _ _ _ a b => exact Set.mem_of_eq_of_mem (funext fun i => by simp only [weightedGaloisAction, smul_eq_galoisRingHom, Pi.add_apply, map_add, mul_add]) (add_mem a b)
    | smul t _ _ a => exact Set.mem_of_eq_of_mem (funext fun i => by simp only [weightedGaloisAction, smul_eq_galoisRingHom, Pi.smul_apply, smul_eq_mul, map_mul, mul_left_comm]) (Submodule.smul_mem _ (galoisRingHom₂ (X.res s) t) a)
  intro v j o _ ei wt
  have z : ∀ a : _ → ℂ_[p], (∀ i i', matrixEntryWeight (i, .inr i') = Sum.elim matrixEntryWeight matrixEntryWeight j → a i = 0) → A.bz 1 (vecMulBasisMap E a (v ∘ .inr)) = 0 := fun a q =>
    (homForm_basis_eq_zero_iff B _).2 fun i' => Finset.sum_eq_zero (s := .univ) fun i _ => mul_eq_zero.2 ((em _).imp (q i i') (wt (.inr (i, .inr i'))))
  obtain ⟨θ, -, -, R⟩ := th v o ∅ Set.finite_empty
  have lm := isLinearOnHoms_of_isMatrixInWeightedBasis B R
  generalize lw (θ.mapDomain Prod.snd) = ξ at R lm
  generalize Sum.elim matrixEntryWeight matrixEntryWeight j = d at ei z
  simp only [← R _] at z ⊢
  have hk : ∀ k : ℕ, d = -k → ∀ A' : Cu X Y.Q, A'.J = A.J → A'.π = A.π → A'.NonhyperellipticSeparation → A'.PreservesOrthogonalVanishing x ξ := by
    rintro k rfl ⟨t, B', J, π, mp⟩ (rfl : J = A.J) (rfl : π = A.π) nh'
    obtain ⟨S', f', H⟩ := g6 p Y st ⊤ h x sx ch X ⟨t, B', _, _, mp⟩ tg nc rfl Y₀ st₀ A₀ u tg₀ nc₀ nh' h6 uq bd
    obtain ⟨θ, a, R₀, R'⟩ := th v o S' f'
    have e : ∀ l, NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 l → lw (θ.mapDomain Prod.snd) l = ξ l := fun l z => let ⟨a, e⟩ := B.su l z; e ▸ (R' a).trans (R a).symm
    intro l m V lp q l' z
    rw [← e l' z]
    exact H θ k a ⟨S, f, fun s o μ g => galois_equivariant_of_eigen_weightedGaloisAction ((h₀ s o).1.1 μ g) B₀ R₀ (congrArg (· ∘ Sum.inl) (ei _ ((hU _).2 ⟨s, o, rfl⟩)))⟩ l m V lp (e l lp.1.1 ▸ q) l' z
  by_cases d0 : d = 0
  · subst d0
    refine (scalar_on_forms_degree_zero st sx tg nc g3 nh h6 lm ct (weight_map_of_galois_equivariant A lm ⟨S, f, fun s o κ g l z => ?_⟩) (fun l q => ?_) (hk 0 rfl)).imp fun μ k a => k _ (B.zc a)
    · simpa using galois_equivariant_of_eigen_weightedGaloisAction ((h₀ s o).1.2 κ g) B R (j := 0) (congrArg (· ∘ Sum.inr) (ei _ ((hU _).2 ⟨s, o, rfl⟩))) l z
    · obtain ⟨a, rfl⟩ := B.su l q
      exact fun e => z a (Sum.rec (by simp [matrixEntryWeight]) fun i _ _ => (homForm_basis_eq_zero_iff B a).1 e i)
  refine ⟨0, fun a => ?_⟩
  rw [zero_smul]
  by_cases d1 : d = -1
  swap
  · exact z a (Sum.rec (by simp [matrixEntryWeight, Ne.symm d1]) (by simp [matrixEntryWeight, Ne.symm d0]))
  subst d1
  replace z : ∀ a : _ → ℂ_[p], (∀ i, a (.inl i) = 0) → A.bz 1 (ξ (E a)) = 0 := fun a q => z a (Sum.rec (fun i _ _ => q i) (by simp [matrixEntryWeight]))
  rw [show a = (1 : ℂ_[p]) • Sum.elim (a ∘ .inl) (fun _ => 0) + Sum.elim (fun _ => 0) (a ∘ .inr) from funext (Sum.rec (by simp) (by simp)), map_add, map_smul, (lm _ (B.zc _)).2 _ _ (B.zc _),
    homForm_smul_add A _ (lm _ (B.zc _)).1 (lm _ (B.zc _)).1, z (Sum.elim (fun _ => 0) _) fun _ => rfl, formKernel_preserved_degree_one st sx tg nc g3 nh h6 lm (fun l w => ?_) (hk 1 rfl A rfl rfl nh) (B.zc _) ((homForm_basis_eq_zero_iff B _).2 fun _ => rfl), smul_zero, add_zero]
  obtain ⟨b, rfl⟩ := B.su l w.1
  exact z b (inl_eq_zero_of_weight_one tg B w)
end ProPGrothendieck.HyperbolicCurves
