import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Reductions.SubnormalChain
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Assembly.ThreePoints

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open scoped Matrix Kronecker Topology
section
variable {K : Type} [Field K] {r : ℕ} {S S' : Set (Matrix (Fin r) (Fin r) K)}
theorem hasMaximalConjugationSpan_of_smul (h : ∀ a ∈ S, ∃ c : K, ∃ b ∈ S', a = c • b) (b : HasMaximalConjugationSpan S) : HasMaximalConjugationSpan S' := b.trans (Submodule.finrank_mono (Submodule.span_le.2 (by
  rintro _ ⟨a, m, rfl⟩
  obtain ⟨c, b, n, rfl⟩ := h a m
  simp only [Matrix.adjugate_smul, Matrix.transpose_smul, Matrix.smul_kronecker, Matrix.kronecker_smul]
  exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨b, n, rfl⟩)))))
theorem not_hasMaximalConjugationSpan_of_scalar (r2 : 2 ≤ r) (h : ∀ a ∈ S, ∃ c : K, a = c • 1) : ¬ HasMaximalConjugationSpan S := fun b => by
  have := hasMaximalConjugationSpan_of_smul (S' := {1}) (fun a m => (h a m).imp fun c e => ⟨1, rfl, e⟩) b
  rw [HasMaximalConjugationSpan, Set.image_singleton] at this
  have := this.trans (finrank_span_le_card _)
  have a : 2 ^ 2 ≤ r ^ 2 := Nat.pow_le_pow_left r2 2
  have b : 1 ^ 2 ≤ (r ^ 2 - 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  simp only [Set.toFinset_singleton, Finset.card_singleton] at this
  omega
theorem exists_bijective_pi_dual {V T : Type} [AddCommGroup V] [Module K V] [FiniteDimensional K V] (φ : T → Module.Dual K V) (h : ∀ v, (∀ t, φ t v = 0) → v = 0) :
    ∃ (a : ℕ) (y : Fin a → T), Function.Bijective (LinearMap.pi (φ ∘ y) : V →ₗ[K] _) := by
  obtain ⟨ι, y, -, s, li⟩ := exists_linearIndependent' K φ
  have := li.finite
  obtain ⟨a, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  have inj : Function.Injective (LinearMap.pi (φ ∘ y ∘ e.symm) : V →ₗ[K] _) := (injective_iff_map_eq_zero _).2 fun v o => h v fun t =>
    (Submodule.span_le (p := LinearMap.ker (Module.Dual.eval K V v))).2 (by
      rintro _ ⟨i, rfl⟩
      simpa using congrFun o (e i)) (s.ge (Submodule.subset_span ⟨t, rfl⟩))
  refine ⟨a, y ∘ e.symm, inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (le_antisymm (LinearMap.finrank_le_finrank_of_injective inj) ?_)).1 inj⟩
  simpa [Subspace.dual_finrank_eq] using (li.comp _ e.symm.injective).fintype_card_le_finrank
end
variable {p : ℕ} [Fact p.Prime] {I J : Type} [Fintype I] [Fintype J]
omit [Fintype J] in
theorem weightedGaloisAction_vecMul₂ (k : I → ℤ) (k' : J → ℤ) (σ : padicAbsGaloisGroup p) (a : I → ℂ_[p]) (M : I × J → ℂ_[p]) :
    weightedGaloisAction k σ a ᵥ* .of (weightedGaloisAction (fun i : I × J => k' i.2 - k i.1) σ M).curry = weightedGaloisAction k' σ (a ᵥ* .of M.curry) := by
  funext j
  simp only [weightedGaloisAction, Matrix.vecMul, dotProduct, Matrix.of_apply, Function.curry, smul_eq_galoisRingHom, map_sum, map_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have n := right_ne_zero_of_mul_eq_one (padicCyclotomicChar_inv_mul_self σ)
  rw [zpow_sub₀ n]
  have := zpow_ne_zero (k i) n
  field_simp
theorem weight_zero_iff_vecMul_weight_zero (hp : p ≠ 2) (U : OpenSubgroup (padicAbsGaloisGroup p)) (k : I → ℤ) (k' : J → ℤ) (hk : ∀ i, k i = 0 ∨ k i = -1) (hk' : ∀ j, k' j = 0 ∨ k' j = -1) (H : Submodule ℂ_[p] (I → ℂ_[p]))
    (W : Submodule ℂ_[p] (I × J → ℂ_[p])) (hH : ∀ σ ∈ U, ∀ a ∈ H, weightedGaloisAction k σ a ∈ H) (hW : ∀ σ ∈ U, ∀ T ∈ W, weightedGaloisAction (fun i : I × J => k' i.2 - k i.1) σ T ∈ W)
    (di : ∀ T ∈ W, ∀ a ∈ H, a ≠ 0 → a ᵥ* .of T.curry = 0 → ∀ b ∈ H, b ᵥ* .of T.curry = 0) (M : Matrix I J ℂ_[p]) (mW : (fun i => M i.1 i.2) ∈ W) (nz : ∃ a ∈ H, a ᵥ* M ≠ 0)
    (z0 : ∃ a ∈ H, a ≠ 0 ∧ ∀ i, k i ≠ 0 → a i = 0) (z1 : ∃ a ∈ H, ¬ ∀ i, k i ≠ 0 → a i = 0) : ∀ a ∈ H, (∀ i, k i ≠ 0 → a i = 0) ↔ ∀ j, k' j ≠ 0 → (a ᵥ* M) j = 0 := by
  classical
  have gW := fun d => j_sl p _ U (fun i : I × J => k' i.2 - k i.1) W hp hW d _ mW
  have gH := j_sl p _ U k H hp hH (-1)
  have pz : ∀ a : I → ℂ_[p], (fun i => if k i = -1 then a i else 0) = 0 ↔ ∀ i, k i ≠ 0 → a i = 0 := fun a => funext_iff.trans (forall_congr' fun i => by
    rcases hk i with h | h <;> simp [h])
  obtain ⟨a₀, m₀, n₀, e₀⟩ := z0
  obtain ⟨a₁, m₁, n₁⟩ := z1
  obtain ⟨a₂, m₂, n₂⟩ := nz
  have u := di _ (gW 1) a₀ m₀ n₀ (funext fun j => Finset.sum_eq_zero fun i _ => by
    rcases hk i with h | h <;> rcases hk' j with h' | h' <;> simp [Function.curry, h, h', e₀ i])
  have v := di _ (gW (-1)) _ (gH a₁ m₁) (mt (pz a₁).1 n₁) (funext fun j => Finset.sum_eq_zero fun i _ => by
    rcases hk i with h | h <;> rcases hk' j with h' | h' <;> simp [Function.curry, h, h'])
  have w : ∀ a ∈ H, ∀ j, (a ᵥ* M) j = ∑ i, if k i = k' j then a i * M i j else 0 := fun a m j => by
    rw [← add_zero (∑ _, _), ← add_zero (∑ _, _)]
    refine Eq.trans ?_ (congrArg₂ _ (congrArg _ (congrFun (u a m) j)) (congrFun (v a m) j))
    simp only [Matrix.vecMul, dotProduct, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rcases hk i with h | h <;> rcases hk' j with h' | h' <;> simp [Function.curry, h, h']
  intro a m
  refine ⟨fun h j n => (w a m j).trans (Finset.sum_eq_zero fun i _ => ?_), fun h => (pz a).1 (by_contra fun n => n₂ (di _ mW _ (gH a m) n (funext fun j => ?_) a₂ m₂))⟩
  · split_ifs with e
    · rw [h i (e ▸ n), zero_mul]
    · rfl
  · refine (w _ (gH a m) j).trans ?_
    rcases hk' j with h' | h'
    · exact Finset.sum_eq_zero fun i _ => by rcases hk i with e | e <;> simp [e, h']
    · exact Eq.trans (Finset.sum_congr rfl fun i _ => by rcases hk i with e | e <;> simp [e, h']) ((w a m j).symm.trans (h j (by simp [h'])))
variable {Q E : Type} [Group Q] [TopologicalSpace Q] [Group E] [TopologicalSpace E] [IsTopologicalGroup E] {O : Subgroup Q} {κ : E →* MulAut Q} (cκ : Continuous fun z : E × Q => κ z.1 z.2)
include cκ
omit [IsTopologicalGroup E] in
theorem continuous_action_aut (g : E) : Continuous (κ g) := cκ.comp (Continuous.prodMk_right g)
theorem continuous_cocycle_action_inv_apply (ch : SubgroupLayerCondition O) {ψ c : Q → ℂ_[p]} (z : NodalCurveWithGroup.IsCharacterCocyclePair O ψ c) {u : Q} (m : u ∈ O) : Continuous fun g => c (κ g⁻¹ u) :=
  z.2.1.comp_continuous (cκ.comp (continuous_inv.prodMk continuous_const)) fun _ => (ch _ (continuous_action_aut cκ _) u).2 m
theorem exists_openSubgroup_inv_mul_action_mem [IsTopologicalGroup Q] [CompactSpace Q] [CompactSpace E] [TotallyDisconnectedSpace E] (K : OpenSubgroup Q) : ∃ D : OpenSubgroup E, ∀ g ∈ D, ∀ u, u⁻¹ * κ g u ∈ K := by
  have := isCompact_univ.eventually_forall_of_forall_eventually (x₀ := (1 : E)) (P := fun g u => u⁻¹ * κ g u ∈ K) fun u _ =>
    (K.isOpen.preimage (continuous_snd.inv.mul cκ)).mem_nhds (by simp)
  obtain ⟨D, h⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one isOpen_interior (mem_interior_iff_mem_nhds.2 this)
  exact ⟨D.toOpenSubgroup, fun g m u => interior_subset (h m) u trivial⟩
theorem exists_rep_on_homs_galois_fixed_coordinates (ch : SubgroupLayerCondition O) (F : (J → ℂ_[p]) →ₗ[ℂ_[p]] Q → ℂ_[p]) (F1 : ∀ a, NodalCurveWithGroup.IsCharacterCocyclePair O 1 (F a)) (F2 : ∀ c, NodalCurveWithGroup.IsCharacterCocyclePair O 1 c → ∃ a, ∀ u ∈ O, F a u = c u) (F3 : ∀ a, (∀ u ∈ O, F a u = 0) → a = 0) :
    ∃ (a : ℕ) (y : Fin a → Q) (ρ : E →* Matrix (Fin a) (Fin a) ℂ_[p]), (∀ j, y j ∈ O) ∧ Continuous ρ ∧ (∀ (σ : padicAbsGaloisGroup p) g, (ρ g).map (σ • ·) = ρ g) ∧
      (∀ l g, NodalCurveWithGroup.IsCharacterCocyclePair O 1 l → ρ g *ᵥ (l ∘ y) = l ∘ κ g⁻¹ ∘ y) ∧ ∀ w, F w ∘ y = 0 → w = 0 := by
  obtain ⟨a, y, i, s⟩ := exists_bijective_pi_dual (fun u : O => LinearMap.proj u.1 ∘ₗ F) fun v h => F3 v fun u m => h ⟨u, m⟩
  choose w hw using fun k => s (Pi.single k 1)
  replace hw : ∀ k j, F (w k) (y j) = (Pi.single k 1 : _ → ℂ_[p]) j := fun k => congrFun (hw k)
  have ex : ∀ l, NodalCurveWithGroup.IsCharacterCocyclePair O 1 l → ∀ u ∈ O, ∑ k, F (w k) u * l (y k) = l u := fun l z u m => by
    obtain ⟨v, h⟩ := F2 l z
    rw [← h u m, i (show _ = LinearMap.pi _ (∑ k, l (y k) • w k) from funext fun j => (h _ (y j).2).trans (by simp [hw, Pi.single_apply]))]
    simp [mul_comm]
  have mO : ∀ g j, κ g (y j) ∈ O := fun g j => (ch _ (continuous_action_aut cκ g) _).2 (y j).2
  refine ⟨a, fun j => y j, ⟨⟨fun g => .of fun j k => F (w k) (κ g⁻¹ (y j)), ?_⟩, fun g g' => ?_⟩, fun j => (y j).2, continuous_matrix fun j k => continuous_cocycle_action_inv_apply cκ ch (F1 _) (y j).2, fun σ g => ?_,
    fun l g z => funext fun j => ex l z _ (mO _ _), fun v h => i (h.trans (map_zero _).symm)⟩
  · ext j k
    simp [hw, Pi.single_apply, Matrix.one_apply]
  · ext j k
    exact ((ex _ (dp_comp ch (continuous_action_aut cκ g'⁻¹) (F1 (w k))) _ (mO g⁻¹ j)).trans (by simp)).symm
  · ext j k
    have := ex _ (d1_mono le_rfl (dp_gal (σ := galoisRingHom₂ σ) (galoisExtendCompletion_continuous _) (F1 (w k))) fun _ _ => (map_one _).symm) _ (mO g⁻¹ j)
    simp only [hw, Pi.single_apply, apply_ite, map_one, map_zero, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true] at this
    exact this.symm
variable {r : ℕ} {x : I → Q} {ζ : CharacterSpace₂ p O} {L : (I → ℂ_[p]) →ₗ[ℂ_[p]] Fin r → ℂ_[p]} {b : Fin r → Q → ℂ_[p]} {t : ℂ_[p]} (H : isCohomologyCoordinateSystem x ζ L b t)
include H
omit cκ [Fintype I] in
theorem matrix_eq_of_mulVec_ringHom_comp_coordinates {a : ℕ} (τ : ℂ_[p] →+* ℂ_[p]) {M M' : Matrix (Fin a) (Fin r) ℂ_[p]} (h : ∀ c, NodalCurveWithGroup.IsCharacterCocyclePair O ζ.1 c → M *ᵥ (τ ∘ cochainCoordinateMap x L c) = M' *ᵥ (τ ∘ cochainCoordinateMap x L c)) : M = M' := by
  ext j k
  have := congrFun (h _ (H.zb k)) j
  rw [H.pe, show τ ∘ Pi.single k t = Pi.single k (τ t) from funext fun i => by simp [Pi.single_apply, apply_ite τ]] at this
  simpa [H.ne] using this
theorem exists_continuous_rep_on_cohomology [CompactSpace Q] [T2Space Q] (D : Subgroup E) (h : ∀ g ∈ D, κ g ∈ characterStabilizer₇ ζ ∧ quotientsConvergeUniformly p O (κ g)) : ∃ ρ : D →* Matrix (Fin r) (Fin r) ℂ_[p], (∀ g, ρ g = normalisedAutomorphismMatrix x L b t (κ g)) ∧ Continuous ρ ∧
    ∀ g, Tendsto (fun k => ρ g ^ p ^ k) atTop (𝓝 1) := by
  let ρ : D →* Matrix (Fin r) (Fin r) ℂ_[p] := ⟨⟨fun g => normalisedAutomorphismMatrix x L b t (κ g), by simpa using cocycle_rep_one H⟩, fun g g' => by simpa using cocycle_rep_mul H (h _ g.2).1 (h _ g'.2).1⟩
  have e : ∀ g j k, ρ g j k = t⁻¹ * L (fun i => b k (κ g.1⁻¹ (x i))) j := fun g j k => by rw [map_inv]; rfl
  have c : ∀ j, Continuous fun v => t⁻¹ * L v j := fun j => continuous_const.mul ((continuous_apply j).comp L.continuous_of_finiteDimensional)
  refine ⟨ρ, fun _ => rfl, continuous_matrix fun j k => ((c j).comp (continuous_pi fun i => (continuous_cocycle_action_inv_apply cκ H.ch (H.zb k) (H.xo i)).comp continuous_subtype_val)).congr fun g => (e g j k).symm, fun g => ?_⟩
  rw [← map_one ρ]
  refine tendsto_pi_nhds.2 fun j => tendsto_pi_nhds.2 fun k => ?_
  simp only [← map_pow, e]
  refine ((c j).tendsto _).comp (tendsto_pi_nhds.2 fun i => ?_)
  simpa using p3_val (((h _ (inv_mem g.2)).2.2 _ _ (H.zb k)).tendsto_at (H.xo i))
end ProPGrothendieck.HyperbolicCurves
