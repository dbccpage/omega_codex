import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.ProperCurves.EigenvectorSpan
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.ProperCurves.IndexSignDeterminant
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.ProperCurves.CohomologyCoordinates

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter PowerSeries ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open scoped Matrix Pointwise
theorem p3_mat {R I : Type} [CommRing R] [Fintype I] [DecidableEq I] (T Y : Matrix I I R) (w : I → R) (a : I) :
    ∑ b, (T * Y.adjugate) a b * (Y *ᵥ w) b = Y.det * (T *ᵥ w) a := by
  change ((T * Y.adjugate) *ᵥ (Y *ᵥ w)) a = _
  rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.adjugate_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mulVec]
  rfl
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {Y : ClosedProPSurfaceGroup p} {O : Subgroup Y.Q} {ψ c : Y.Q → ℂ_[p]} {h r : ℕ} {x : Ix h → Y.Q} {i : Ix h} {e : Fin r → Ix h}
variable (O ψ) in
def p3F (Λ : (Y.Q → ℂ_[p]) → ℂ_[p]) : Prop := (∀ c c', NodalCurveWithGroup.IsCharacterCocyclePair O ψ c → Set.EqOn c c' O → Λ c = Λ c') ∧
  (∀ (a : ℂ_[p]) c c', NodalCurveWithGroup.IsCharacterCocyclePair O ψ c → NodalCurveWithGroup.IsCharacterCocyclePair O ψ c' → Λ (a • c + c') = a * Λ c + Λ c') ∧ Λ (ψ - 1) = 0
theorem cocycle_sum_and_linearForm_map_sum {I : Type} (s : Finset I) (a : I → ℂ_[p]) {f : I → Y.Q → ℂ_[p]} (z : NodalCurveWithGroup.IsCharacterCocyclePair O ψ 0) (hf : ∀ i, NodalCurveWithGroup.IsCharacterCocyclePair O ψ (f i)) :
    NodalCurveWithGroup.IsCharacterCocyclePair O ψ (∑ i ∈ s, a i • f i) ∧ ∀ Λ, p3F O ψ Λ → Λ (∑ i ∈ s, a i • f i) = ∑ i ∈ s, Λ (f i) * a i := by
  induction s using Finset.cons_induction with
  | empty => exact ⟨z, fun Λ h => by simpa using h.2.1 1 0 0 z z⟩
  | cons i s _ ih =>
    simp only [Finset.sum_cons]
    exact ⟨d1_lin _ (hf i) ih.1, fun Λ h => by rw [h.2.1 _ _ _ (hf i) ih.1, ih.2 Λ h, mul_comm]⟩
theorem exists_linearForm_eq_sum_koszulCocycle (sx : Y.IsSurfaceSystemOf O x) (en : EnumeratesComplementOfPair₂ i e) (kk : ∀ j, NodalCurveWithGroup.IsCharacterCocyclePair O ψ (kc O x i ψ j) ∧ kc O x i ψ j ∘ x = kv i j (ψ ∘ x - 1)) (n : ψ (x i) - 1 ≠ 0) (z : NodalCurveWithGroup.IsCharacterCocyclePair O ψ c) :
    ∃ w : Fin r → ℂ_[p], ∀ Λ, p3F O ψ Λ → Λ c = ∑ j, Λ (kc O x i ψ (e j)) * w j := by
  obtain ⟨w, hw⟩ : ∃ w : Fin r → ℂ_[p], (ψ (x i) - 1) • ((ψ (x i) - 1) • c ∘ x - c (x i) • (ψ ∘ x - 1)) = ∑ k, w k • kv i (e k) (ψ ∘ x - 1) := ⟨_, smul_eq_sum_cohomologyCoordMap_smul_koszulVector (i := i) (e := e) (d := ψ ∘ x - 1) en (q1_rel sx z)⟩
  obtain ⟨a, b⟩ := cocycle_sum_and_linearForm_map_sum Finset.univ (fun j => w j / (ψ (x i) - 1) ^ 2) (dp_z0 z) fun j => (kk (e j)).1
  refine ⟨fun j => w j / (ψ (x i) - 1) ^ 2, fun Λ H => ?_⟩
  rw [← b Λ H, H.1 _ _ z ((((systemsCocyclesSecondHomology_holds p Y O).2 h x sx).2.2.1 _ _ _ _ z (d1_lin (c (x i) / (ψ (x i) - 1)) (cocycle_character_sub_one₂ z) a) rfl).2 (funext fun k => ?_)), H.2.1 _ _ _ (cocycle_character_sub_one₂ z) a, H.2.2, mul_zero, zero_add]
  have := congrFun hw k
  simp only [← fun j => (kk j).2, Pi.smul_apply, Pi.sub_apply, Pi.add_apply, Finset.sum_apply, smul_eq_mul, Function.comp_apply, Pi.one_apply, div_mul_eq_mul_div, ← Finset.sum_div] at this ⊢
  rw [← this]
  field_simp
  ring
theorem isLinearForm_eval_and_eval_comp (A : Cu X Y.Q) (o : IsOpen (O : Set Y.Q)) (ch : SubgroupLayerCondition O) {V : A.P} (b : A.bz ψ (ψ - 1) V = 0) (z : NodalCurveWithGroup.IsCharacterCocyclePair O ψ 0) {T} (hT : p3O O T) (t : ∀ u ∈ O, T (ψ - 1) u = 0) :
    p3F O ψ (A.bz ψ · V) ∧ p3F O ψ fun c => A.bz ψ (T c) V := by
  have co := (co_holds p X Y.odd A.t A.B A.J Y.Q A.π A.mp ⟨O, o⟩).2 ψ
  have f : p3F O ψ (A.bz ψ · V) := ⟨fun c c' z e => congrFun ((co c z).1 ψ c' (fun _ _ => rfl) e) V, fun a c c' z z' => congrFun ((co c z).2.1 a c' z') V, b⟩
  exact ⟨f, fun c c' z e => f.1 _ _ (cocycle_map_of_map_character_sub_one_eq_zero hT z t) (hT.cg O ch c c' e), fun a c c' z z' => (f.1 _ _ (cocycle_map_of_map_character_sub_one_eq_zero hT (d1_lin a z z') t) (hT.lin ψ c c' a z z')).trans
    (f.2.1 a _ _ (cocycle_map_of_map_character_sub_one_eq_zero hT z t) (cocycle_map_of_map_character_sub_one_eq_zero hT z' t)), (f.1 _ 0 (cocycle_map_of_map_character_sub_one_eq_zero hT (cocycle_character_sub_one₂ z) t) t).trans (by simpa using f.2.1 1 0 0 z z)⟩
theorem exists_isGermAt_of_mem_span {l : Y.Q → ℂ_[p]} (hl : IsBoundedHom O l) (ζ : CharacterSpace₂ p O) (k : CharacterSpace₂ p O → Y.Q → ℂ_[p]) (u : Y.Q) {S : Set ((Y.Q → ℂ_[p]) → Y.Q → ℂ_[p])}
    (H : ∀ T ∈ S, ∃ f ∈ ExponentialSumRing (l '' O), IsGermAt l ζ (fun ψ => T (k ψ) u) f) : ∀ T ∈ Submodule.span ℂ_[p] S, ∃ f ∈ ExponentialSumRing (l '' O), IsGermAt l ζ (fun ψ => T (k ψ) u) f := fun T m => by
  induction m using Submodule.span_induction with
  | mem T m => exact H T m
  | zero => exact ⟨0, zero_mem _, ⟨0, series_bounded_zero le_rfl⟩, fun z _ _ _ => (mp_zero z).symm⟩
  | add _ _ _ _ a b =>
    obtain ⟨f, m, a⟩ := a
    obtain ⟨g, n, b⟩ := b
    have := add_mem (show (f, sv f) ∈ k2T p from ⟨a.1, fun _ _ => rfl⟩) (show (g, sv g) ∈ k2T p from ⟨b.1, fun _ _ => rfl⟩)
    exact ⟨_, add_mem m n, this.1, fun z ψ o t => (congrArg₂ (· + ·) (a.2 z ψ o t) (b.2 z ψ o t)).trans (this.2 z o).symm⟩
  | smul s _ _ a =>
    obtain ⟨f, m, a⟩ := a
    have := mul_mem (C_mem_seriesOnDisc s) (show (f, sv f) ∈ k2T p from ⟨a.1, fun _ _ => rfl⟩)
    exact ⟨_, mul_mem (by simpa [expSeries_zero₃] using exp_mul_C_mem_exponentialRing (L := l '' O) ⟨1, one_mem _, dp_one hl.1⟩ s) m, this.1, fun z ψ o t => (congrArg (s * ·) (a.2 z ψ o t)).trans (this.2 z o).symm⟩
end ProPGrothendieck.HyperbolicCurves
