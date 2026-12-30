import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SmoothFibreTowers.NormalisedFormsDefs
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.ContinuousHomomorphisms
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Basic.LinearFactorSpecialisation
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NonarchimedeanAnalysis.Limits

noncomputable section
namespace ProPGrothendieck.SurfaceActionLimitTower.J
open Filter MvPolynomial Metric ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SurfaceActionLimitTower.C Classical
open scoped Pointwise Matrix IntermediateField
variable {p : ℕ} [Fact p.Prime]
theorem two_le_of_isDeepLayerWithGenerators {Q G : Type} [Group Q] [TopologicalSpace Q] [Group G] {g h : ℕ} {r : Q →* G} {x : Ix h → Q} (l : IsDeepLayerWithGenerators p g r x) : 2 ≤ h := by
  have := l.2.2.2.2.2.2.2.2.1
  omega
theorem exists_const_eval_pair_of_normalisedPullback {h : ℕ} {F : MvPolynomial (Fin h ⊕ Fin h) (Qb p)} {A : Matrix (Fin h) (Ix h) ℂ_[p]} {F'} (u : IsNormalisedPullback F A F') :
    ∃ c ≠ 0, ∀ a b, NodalCurveReduction.e2 F' a b = c * NodalCurveReduction.e2 (map (algebraMap _ ℂ_[p]) F) (A *ᵥ a) (A *ᵥ b) := by
  obtain ⟨-, ⟨e, he⟩, c, hc⟩ := u
  refine ⟨c, ?_, hc⟩
  rintro rfl
  have : F' = 0 := MvPolynomial.funext fun z => by
    have := hc (z ∘ .inl) (z ∘ .inr)
    simpa [NodalCurveReduction.e2] using this
  simp [this] at he
theorem jn_map_eq_of_intertwining (jb : GridRelationsBaseChange) {G : Type} [Group G] [Fintype G] {h : ℕ} (h2 : 2 ≤ h) (R n : ℕ) {ρ₀ : G → Matrix (Ix h) (Ix h) ℂ_[p]} {ρ : G → Matrix (Fin h) (Fin h) (Qb p)}
    {F : MvPolynomial (Fin h ⊕ Fin h) (Qb p)} {A : Matrix (Fin h) (Ix h) ℂ_[p]} {F'} (u : IsNormalisedPullback F A F') (s : Function.Surjective A.mulVec)
    (e : ∀ q, A * ρ₀ q = (ρ q).map (algebraMap _ _) * A) : GridRelations h R (fun q => (ρ q).map (io p)) (map (io p) F) n = GridRelations h R ρ₀ F' n := by
  obtain ⟨c, c0, hc⟩ := exists_const_eval_pair_of_normalisedPullback u
  exact ((jb ℂ_[p] G h R h2 (Ix h) ρ₀ F' n).2 (Fin h) _ _ A c c0 s e hc).symm
theorem vl_io_eq_ev {X : ClosedCurveField p} {V : X.ValuationRings} (v : IsPlaceTrivialOnConstants ℚ_[p] V) {f : X.Ω} (m : f ∈ V) : A.vl (io p) f V = X.ev V f := by
  have k : ∃ c : Qb p, V.valuation (f - algebraMap _ _ c) < 1 := ⟨_, valuation_sub_placeValue_lt_one v m⟩
  rw [A.vl, dif_pos k, ← ((mem_and_ev_eq_iff_valuation_sub_c_lt_one v).2 k.choose_spec).2]
  rfl
theorem projection_congr_of_eqOn {C X G n : Type} [NormedField C] [Group G] [MulAction G X] [Fintype n] {H : Subgroup G} {J J' : X → Submodule C (n → C)} {Y : Set X} {B : Set (X → C)}
    (e : ∀ x ∈ Y, J' x = J x) (h : A.IsStableMatrixKernel H J Y B) : A.IsStableMatrixKernel H J' Y B := by
  obtain ⟨m, N, δ, a, b, c, d⟩ := h
  exact ⟨m, N, δ, a, b, fun x o => ⟨(c x o).1, (c x o).2.1, e x o ▸ (c x o).2.2⟩, d⟩
variable {Y : ClosedProPSurfaceGroup p} {G : Type} [Group G] {h : ℕ} {r : Y.Q →* G} {x : Ix h → Y.Q}
theorem sy_ker_of_layer (l : IsDeepLayerWithGenerators p Y.g r x) : Y.IsSurfaceSystemOf r.ker x := ⟨l.2.1, l.2.2.1⟩
theorem zc_hm_ker_and_hm_comp (sy : SystemsCocyclesSecondHomology) (y : Y.IsSurfaceSystemOf r.ker x) (α : Ix h → ℂ_[p]) : NodalCurveWithGroup.IsCharacterCocyclePair r.ker 1 (NodalCurveWithGroup.hm r.ker x α) ∧ NodalCurveWithGroup.hm r.ker x α ∘ x = α := by
  refine Classical.epsilon_spec (p := fun l => NodalCurveWithGroup.IsCharacterCocyclePair r.ker 1 l ∧ l ∘ x = α) ?_
  obtain ⟨l, z, e⟩ := exists_zc_one_apply_eq sy y (α ∘ finSumFinEquiv.symm)
  exact ⟨l, z, funext fun i => by simpa using (e (finSumFinEquiv i)).symm⟩
theorem hm_ker_comp_apply_of_zc (sy : SystemsCocyclesSecondHomology) (y : Y.IsSurfaceSystemOf r.ker x) {l : Y.Q → ℂ_[p]} (z : NodalCurveWithGroup.IsCharacterCocyclePair r.ker 1 l) {u} (hu : u ∈ r.ker) : NodalCurveWithGroup.hm r.ker x (l ∘ x) u = l u :=
  (((sy p Y r.ker).2 h x y).2.2.1 _ _ _ _ (zc_hm_ker_and_hm_comp sy y _).1 z rfl).2 (zc_hm_ker_and_hm_comp sy y _).2 hu
theorem mx_of_mulVec_eq (sy : SystemsCocyclesSecondHomology) (y : Y.IsSurfaceSystemOf r.ker x) {κ : MulAut Y.Q} (c : Continuous κ.symm) (k : ∀ q, r (κ q) = 1 ↔ r q = 1) {M : Matrix (Ix h) (Ix h) ℂ_[p]}
    (e : ∀ l, NodalCurveWithGroup.IsCharacterCocyclePair r.ker 1 l → M *ᵥ (l ∘ x) = fun j => l (κ.symm (x j))) : Mx r x κ M := by
  intro α u hu
  obtain ⟨z, v⟩ := zc_hm_ker_and_hm_comp sy y α
  have m : ∀ a ∈ r.ker, κ.symm a ∈ r.ker := fun a o => (k _).1 (by simpa using o)
  have z' : NodalCurveWithGroup.IsCharacterCocyclePair r.ker 1 (NodalCurveWithGroup.hm r.ker x α ∘ κ.symm) :=
    ⟨z.1, z.2.1.comp c.continuousOn m, rfl, fun a o b o' => ⟨by simp, by simpa using (z.2.2.2 _ (m a o) _ (m b o')).2⟩⟩
  have := hm_ker_comp_apply_of_zc sy y z' ((k u).2 hu)
  rw [← v, e _ z, v]
  simpa [Function.comp_def] using this
theorem rep_mulVec_comm_of_trivial_on_layer (sy : SystemsCocyclesSecondHomology) (y : Y.IsSurfaceSystemOf r.ker x) {κ : MulAut Y.Q} (k : ∀ q, r (κ q) = r q) {M : Matrix (Ix h) (Ix h) ℂ_[p]} (m : Mx r x κ M) {ρ : G → Matrix (Ix h) (Ix h) ℂ_[p]}
    (a : ∀ q, Mx r x (MulAut.conj q) (ρ (r q))) (q : Y.Q) (α) : ρ (r q) *ᵥ (M *ᵥ α) = M *ᵥ (ρ (r q) *ᵥ α) := by
  funext i
  obtain ⟨z, hz, -⟩ := y.2
  have xi : r (x i) = 1 := hz i ▸ (z i).2
  have k' : r (κ.symm (x i)) = 1 := by rw [← k]; simpa using xi
  have hu : q⁻¹ * κ.symm (x i) * q ∈ r.ker := by simp [MonoidHom.mem_ker, k']
  have h1 := a (κ q) (M *ᵥ α) (κ (q⁻¹ * κ.symm (x i) * q)) (by rw [MonoidHom.mem_ker, k]; exact hu)
  have h2 := m (ρ (r q) *ᵥ α) _ k'
  have h3 := a q α _ hu
  rw [m α _ hu, k, ← h3] at h1
  rw [← congrFun (zc_hm_ker_and_hm_comp sy y (ρ (r q) *ᵥ (M *ᵥ α))).2 i, ← congrFun (zc_hm_ker_and_hm_comp sy y (M *ᵥ (ρ (r q) *ᵥ α))).2 i]
  simp only [MulAut.conj_apply, map_mul, map_inv, MulEquiv.apply_symm_apply, mul_assoc, inv_mul_cancel_left, inv_mul_cancel, mul_inv_cancel, mul_one] at h1 h2
  exact h1.trans h2.symm
end ProPGrothendieck.SurfaceActionLimitTower.J
