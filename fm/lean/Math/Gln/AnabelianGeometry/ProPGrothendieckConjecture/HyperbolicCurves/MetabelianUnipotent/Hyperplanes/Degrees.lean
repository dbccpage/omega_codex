import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.Hyperplanes.ScalarOnForms
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.KernelTrace.ProductActions
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.BigImage.CohomologyAction

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open scoped Matrix
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {Y : ClosedProPSurfaceGroup p} {A : Cu X Y.Q} {m n : ℕ} {E : (Fin m ⊕ Fin n → ℂ_[p]) →ₗ[ℂ_[p]] Y.Q → ℂ_[p]} {G : Fin n → X.Ω} {ξ : (Y.Q → ℂ_[p]) → Y.Q → ℂ_[p]} {κ k : MulAut Y.Q}
theorem isLinearOnHoms_map_sum (h : IsLinearOnHoms ξ) {I : Type} (s : Finset I) (a : I → ℂ_[p]) {f : I → Y.Q → ℂ_[p]} (hf : ∀ i, NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 (f i)) : NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 (∑ i ∈ s, a i • f i) ∧ ξ (∑ i ∈ s, a i • f i) = ∑ i ∈ s, a i • ξ (f i) := by
  induction s using Finset.cons_induction with
  | empty => exact ⟨d1_zero _, isLinearOnHoms_map_zero h⟩
  | cons i s _ ih =>
    simp only [Finset.sum_cons]
    exact ⟨d1_lin _ (hf i) ih.1, by rw [(h _ (hf i)).2 _ _ ih.1, ih.2]⟩
theorem isLinearOnHoms_logarithm (c : quotientsConvergeUniformly p ⊤ κ) : IsLinearOnHoms (lg (p := p) κ) := fun l z =>
  have o := p3_op Y.odd characteristic_top_subgroup c
  ⟨cocycle_map_of_map_character_sub_one_eq_zero o z fun u n => by rw [sub_self, p3_z0 o n], fun a l' z' => funext fun u => o.lin _ _ _ a z z' u trivial⟩
theorem quotientsConvergeUniformly_of_small (st : NodalCurveWithGroup p Y.Q Y.g) (s : ActsTriviallyOnFrattiniQuotient p ⊤ κ) : quotientsConvergeUniformly p ⊤ κ := let ⟨_, _, sx⟩ := (systemsCocyclesSecondHomology_holds p Y ⊤).1 isOpen_univ; quotientsConvergeUniformly_of_trivialOnFrattini characterDiscOfFreeGroup_holds j_p1 st sx characteristic_top_subgroup s
theorem scalar_on_forms_of_logarithm_scalar (B : IsWeightedCocycleBasis A E G) (st : NodalCurveWithGroup p Y.Q Y.g) (s : ActsTriviallyOnFrattiniQuotient p ⊤ κ) {μ : ℂ_[p]} (k : ∀ l, NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 l → A.bz 1 (lg κ l) = μ • A.bz 1 l) : ∃ μ : ℂ_[p], ∀ l, NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 l → A.bz 1 (l ∘ κ) = μ • A.bz 1 l := by
  obtain ⟨h, x, sx⟩ := (systemsCocyclesSecondHomology_holds p Y ⊤).1 isOpen_univ
  obtain ⟨⟨d, y, b, H⟩, -⟩ := exists_dualBasis_and_character_sub_one_bound characterDiscOfFreeGroup_holds Y st sx characteristic_top_subgroup
  obtain ⟨Φ, -, -, e⟩ := p5_lin A.mp sx
  obtain ⟨_, -⟩ := neBot_and_eventually_eval_ne_zero (A := A) Y.odd
  have c := quotientsConvergeUniformly_of_small st s
  have lm : IsLinearOnHoms fun l : Y.Q → ℂ_[p] => l ∘ κ := fun l z => ⟨dp_comp characteristic_top_subgroup s.1 z, fun _ _ _ => rfl⟩
  have zb := fun i => (H.1 i).2.1
  let Λ := Fintype.linearCombination ℂ_[p] b
  have zΛ : ∀ v, NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 (Λ v) := fun v => (isLinearOnHoms_map_sum lm .univ v zb).1
  have r : ∀ l, NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 l → Λ (l ∘ y) = l := fun l z => funext fun u => by simpa [Λ, Fintype.linearCombination_apply, mul_comm] using (p2_rep H z u trivial).symm
  have t : ∀ ξ, IsLinearOnHoms ξ → P4R ⊤ b (fun j => ξ (b j)) (.of fun i j => ξ (b i) (y j)) ∧ ∀ v, Λ (v ᵥ* .of fun i j => ξ (b i) (y j)) = ξ (Λ v) := fun ξ o =>
    ⟨fun u _ => funext fun i => by simpa [Matrix.mulVec, dotProduct, mul_comm] using p2_rep H (o _ (zb i)).1 u trivial, fun v => by
      rw [← r _ (o _ (zΛ v)).1, show ξ (Λ v) = _ from (isLinearOnHoms_map_sum o .univ v zb).2]
      exact congrArg Λ (funext fun j => by simp [Matrix.vecMul, dotProduct])⟩
  refine scalar_on_forms_of_preserves_hyperplanes B lm (.of_forall fun V l z o => ?_)
  have q : ∀ v, v ∈ LinearMap.ker (LinearMap.proj V ∘ₗ Φ ∘ₗ LinearMap.funLeft _ _ x ∘ₗ Λ) ↔ A.bz 1 (Λ v) V = 0 := fun v => (congrArg (· = 0) (congrFun (e _ (zΛ v)) V)).symm.to_iff
  rw [← r l z] at o ⊢
  rw [← (t _ lm).2, ← q]
  refine p4_keep Y.odd (fun i j => ?_) (p4_L (N := ⊤) ⟨y, fun _ => trivial, by rw [show Matrix.of _ = 1 from Matrix.ext fun i => (H.1 i).2.2.2]; simp⟩ s.2.1
    (fun j u n => (c.2 _ _ (zb j)).tendsto_at n) (t _ lm).1 (t _ (isLinearOnHoms_logarithm c)).1) _ (fun v o => ?_) _ ((q _).2 o)
  · obtain ⟨v, -, f⟩ := s.2.2 (y j) trivial
    rw [Matrix.sub_apply, ← (H.1 i).2.2.2, Matrix.of_apply, Function.comp, f _ (zb i), add_sub_cancel_left, norm_mul, mp_norm_p]
    exact mul_le_of_le_one_right (by positivity) ((H.1 i).2.2.1 v trivial)
  · rw [q] at o ⊢
    rw [(t _ (isLinearOnHoms_logarithm c)).2, k _ (zΛ v), Pi.smul_apply, o, smul_zero]
variable (E ξ)
variable {v v' : (Fin m ⊕ Fin n) × (Fin m ⊕ Fin n) → ℂ_[p]} {σ : padicAbsGaloisGroup p}
def vecMulBasisMap (a : Fin m ⊕ Fin n → ℂ_[p]) : ((Fin m ⊕ Fin n) × (Fin m ⊕ Fin n) → ℂ_[p]) →ₗ[ℂ_[p]] Y.Q → ℂ_[p] :=
  E ∘ₗ ⟨⟨fun v => a ᵥ* .of v.curry, fun _ _ => Matrix.vecMul_add _ _ _⟩, fun c v => Matrix.vecMul_smul a c (.of v.curry)⟩
variable (v) in
def IsMatrixInWeightedBasis : Prop := ∀ a, ξ (E a) = vecMulBasisMap E a v
def matrixEntryWeight (i : (Fin m ⊕ Fin n) × (Fin m ⊕ Fin n)) : ℤ := Sum.elim (0 : Fin m → ℤ) (-1) i.2 - Sum.elim (0 : Fin m → ℤ) (-1) i.1
variable {E ξ}
theorem isMatrixInWeightedBasis_linearCombination {J V : Type} [AddCommGroup V] [Module ℂ_[p] V] (θ : J →₀ ℂ_[p]) (f : J → MulAut Y.Q) (c : J → V) (π : V →ₗ[ℂ_[p]] _) (h : ∀ j ∈ θ.support, IsMatrixInWeightedBasis E (lg (f j)) (π (c j))) :
    IsMatrixInWeightedBasis E (lw (θ.mapDomain f)) (π (Finsupp.linearCombination ℂ_[p] c θ)) := fun a => funext fun u => by
  rw [logCombination_mapDomain_apply, Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_sum, Finset.sum_apply, ← θ.support.sum_coe_sort]
  exact Finset.sum_congr rfl fun j _ => by rw [h _ j.2, map_smul, map_smul]; rfl
variable (g : ∀ a u, E (weightedGaloisAction (Sum.elim 0 (-1)) σ a) (κ u) = σ • E a u) (B : IsWeightedCocycleBasis A E G)
include g in
theorem vecMulBasisMap_weightedGaloisAction (a u) : vecMulBasisMap E (weightedGaloisAction (Sum.elim 0 (-1)) σ a) (weightedGaloisAction matrixEntryWeight σ v) (κ u) = σ • vecMulBasisMap E a v u := (congrArg (E · _) (weightedGaloisAction_vecMul₂ _ _ σ a v)).trans (g _ u)
include B
theorem isMatrixInWeightedBasis_unique (r : IsMatrixInWeightedBasis E ξ v) (r' : IsMatrixInWeightedBasis E ξ v') : v = v' := funext fun i => by
  simpa using congrFun (B.ij ((r (Pi.single i.1 1)).symm.trans (r' _))) i.2
theorem isLinearOnHoms_of_isMatrixInWeightedBasis (r : IsMatrixInWeightedBasis E ξ v) : IsLinearOnHoms ξ := fun l z => by
  obtain ⟨a, rfl⟩ := B.su l z
  refine ⟨r a ▸ B.zc _, fun c l z => ?_⟩
  obtain ⟨b, rfl⟩ := B.su l z
  rw [← map_smul, ← map_add, r, r, r]
  change E ((c • a + b) ᵥ* _) = c • E (a ᵥ* _) + E (b ᵥ* _)
  rw [Matrix.add_vecMul, Matrix.smul_vecMul, map_add, map_smul]
theorem isMatrixInWeightedBasis_epsilon (c : quotientsConvergeUniformly p ⊤ k) : IsMatrixInWeightedBasis E (lg k) (Classical.epsilon (IsMatrixInWeightedBasis E (lg k))) :=
  Classical.epsilon_spec (let ⟨M, h⟩ := exists_matrix_of_isLinearOnHoms B (isLinearOnHoms_logarithm c); ⟨fun i => M i.1 i.2, h⟩)
include g
omit B in
theorem isMatrixInWeightedBasis_logarithm_conj (c : quotientsConvergeUniformly p ⊤ k) (z : ∀ a, NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 (E a)) (r : IsMatrixInWeightedBasis E (lg k) v) : IsMatrixInWeightedBasis E (lg (κ * k * κ⁻¹)) (weightedGaloisAction matrixEntryWeight σ v) := fun a => funext fun u => by
  obtain ⟨u, rfl⟩ := κ.surjective u
  obtain ⟨a, rfl⟩ : ∃ b, weightedGaloisAction (Sum.elim 0 (-1)) σ b = a := ⟨_, weightTwistedAction_inv _ σ a⟩
  rw [vecMulBasisMap_weightedGaloisAction g, ← r]
  refine log_eq_of_tendsto_autDifferenceQuotient ((((galoisExtendCompletion_continuous σ).tendsto _).comp ((c.2 1 _ (z a)).tendsto_at trivial)).congr fun k => ?_)
  simp only [autDifferenceQuotient, Function.comp_apply, conj_pow, MulAut.mul_apply, MulAut.inv_apply_self, g, map_mul, map_inv₀, map_pow, map_natCast, map_sub]
  rfl
theorem galois_equivariant_of_eigen_weightedGaloisAction (r : IsMatrixInWeightedBasis E ξ v) {j : ℕ} (e : weightedGaloisAction matrixEntryWeight σ v = cyclotomicScalar σ ^ (-j : ℤ) • v) (l) (z : NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 l) : ξ (σ • l ∘ κ.symm) ∘ κ = cyclotomicScalar σ ^ j • σ • ξ l := funext fun u => by
  obtain ⟨a, rfl⟩ := B.su l z
  have := vecMulBasisMap_weightedGaloisAction (v := v) g a u
  rw [e, map_smul, ← r, ← r] at this
  rw [show σ • E a ∘ κ.symm = E (weightedGaloisAction (Sum.elim 0 (-1)) σ a) from funext fun u => by simpa using (g a (κ.symm u)).symm, Pi.smul_apply, Pi.smul_apply, ← this]
  simp [pow_ne_zero j (cyclotomicScalar_ne_zero σ)]
end ProPGrothendieck.HyperbolicCurves
