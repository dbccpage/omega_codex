import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SmoothFibreTowers.NormalisedFormsDefs
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NonarchimedeanAnalysis.Limits
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Basic.BoundedFunctions

noncomputable section
namespace ProPGrothendieck.SurfaceActionLimitTower.J
open Filter MvPolynomial Metric ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SurfaceActionLimitTower.C Classical
open scoped Pointwise Matrix IntermediateField
section
variable {K E : Type} [NormedField K] [NormedField E] [Algebra K E]
theorem exists_ultrafilter_character_of_point {X : Type} {D : Set X} {ξ : (X → K) → E} (h : A.IsUltrafilterLimitPoint D ξ) : ∃ (I : Type) (U : Ultrafilter I) (y : I → X) (χ : (I → K) → E), A.Chr U χ ∧ (∀ i, y i ∈ D) ∧
    ∀ f, A.IsNormBoundedOn f D → ξ f = χ fun i => f (y i) := by
  obtain ⟨z, hz⟩ := A.pt_nonempty h
  obtain ⟨I, U, x, χ, k, m, q⟩ := h
  refine ⟨I, U, fun i => if x i ∈ D then x i else z, χ, k, fun i => by beta_reduce; split_ifs <;> assumption, fun f b => ?_⟩
  rw [q]
  exact A.chr_congr k (A.ultrafilter_bounded_comp_of_isNormBoundedOn b m) (m.mono fun i o => by simp [o])
theorem bounded_sum_and_character_sum {I J : Type} {U : Ultrafilter I} {χ : (I → K) → E} (k : A.Chr U χ) (s : Finset J) {f : J → I → K} (b : ∀ j, A.Bd U (f j)) :
    A.Bd U (∑ j ∈ s, f j) ∧ χ (∑ j ∈ s, f j) = ∑ j ∈ s, χ (f j) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨A.bd_const U 0, (k.2.1 0).trans (map_zero _)⟩
  | insert a s n ih => simp only [Finset.sum_insert n]; exact ⟨A.bd_add (b a) ih.1, by rw [(k.2.2 _ _ (b a) ih.1).1, ih.2]⟩
theorem ls_eq_ker_mulVecLin {I J : Type} [Fintype J] {U : Ultrafilter I} {χ : (I → K) → E} (k : A.Chr U χ) (Φ : I → Submodule K (J → K)) (P : I → Matrix J J K) (b : ∀ a c, A.Bd U (P · a c))
    (h : ∀ i w, (w ∈ Φ i ↔ P i *ᵥ w = 0) ∧ w - P i *ᵥ w ∈ Φ i) : ls U χ Φ = LinearMap.ker (Matrix.mulVecLin (Matrix.of fun a c => χ (P · a c))) := by
  refine le_antisymm (Submodule.span_le.2 ?_) fun w hw => ?_
  · rintro w ⟨v, h1, h2⟩
    funext a
    have := (bounded_sum_and_character_sum k Finset.univ fun c => A.bd_mul (b a c) (h2 c).1).2
    rw [show (∑ c, ((fun i => P i a c) * fun i => v i c)) = fun _ => 0 from funext fun i => (Finset.sum_apply _ _ _).trans (congrFun ((h i _).1.1 (h1 i)) a), k.2.1, map_zero] at this
    refine .trans (Finset.sum_congr rfl fun c _ => ?_) this.symm
    rw [(k.2.2 _ _ (b a c) (h2 c).1).2.1, (h2 c).2]; rfl
  · have e : w = ∑ c, w c • fun a => (Pi.single c 1 : J → E) a - χ (P · a c) := by
      funext a
      have := congrFun (LinearMap.mem_ker.1 hw) a
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply] at this
      simp [sub_mul, Pi.single_apply, mul_comm (w _), this]
    rw [e]
    refine Submodule.sum_mem _ fun c _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨fun i => Pi.single c 1 - P i *ᵥ Pi.single c 1, fun i => (h i _).2, fun a => ?_⟩)
    have : (fun i => (Pi.single c 1 - P i *ᵥ Pi.single c 1 : J → K) a) = (fun _ => (Pi.single c 1 : J → K) a) - fun i => P i a c := funext fun i => by simp
    rw [this]
    refine ⟨A.bd_sub (A.bd_const _ _) (b a c), ?_⟩
    rw [A.chr_sub k (A.bd_const _ _) (b a c), k.2.1]
    simp only [Pi.single_apply]
    split_ifs <;> simp
end
theorem bounded_and_limit_of_approximable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {c : AnnulusChart X} {D : Set X.ValuationRings} (hD : D ⊆ c.Y0) {φ : X.ValuationRings → ℂ_[p]} (h : ∀ η > 0, ∃ f, c.IsApproximatedBy₂ φ η f) :
    A.IsNormBoundedOn φ D ∧ A.Lim D (A.Rb (io p) D) fun _ _ ξ ξ' => ξ φ = ξ' φ := by
  have k : ∀ η > 0, ∃ g ∈ A.Rb (io p) D, A.IsNormBoundedOn g D ∧ ∀ V ∈ D, ‖φ V - g V‖ ≤ η := fun η o => by
    obtain ⟨f, ⟨M, a⟩, b⟩ := h η o
    have e : ∀ V ∈ D, A.vl (io p) f V = X.ev V f := fun V m => by
      have : ∃ z : Qb p, V.valuation (f - algebraMap _ _ z) < 1 := ⟨_, valuation_sub_placeValue_lt_one (hD m).1 (a V (Y0_subset_Y (hD m))).1⟩
      rw [A.vl, dif_pos this, ev_eq_of_valuation_sub_c_lt_one (hD m).1 this.choose_spec]; rfl
    have n : A.IsNormBoundedOn (A.vl (io p) f) D := ⟨M, fun V m => by rw [e V m, PadicComplex.norm_extends]; exact (a V (Y0_subset_Y (hD m))).2⟩
    exact ⟨_, ⟨f, rfl, fun V m => (a V (Y0_subset_Y (hD m))).1, n⟩, n, fun V m => e V m ▸ b V (hD m)⟩
  have b : A.IsNormBoundedOn φ D := by
    obtain ⟨g, -, u, v⟩ := k 1 one_pos
    exact A.isNormBoundedOn_congr (A.isNormBoundedOn_add (f := fun V => φ V - g V) ⟨1, v⟩ u) fun V _ => sub_add_cancel _ _
  refine ⟨b, fun E _ _ _ _ _ ξ ξ' a a' e => eq_of_forall_dist_le fun η o => ?_⟩
  obtain ⟨g, m, u, v⟩ := k η o
  have q := A.pt_norm_le a v
  have q' := A.pt_norm_le a' v
  rw [A.pt_sub a b u, e g m, ← dist_eq_norm] at q
  rw [A.pt_sub a' b u, ← dist_eq_norm, dist_comm] at q'
  exact (dist_triangle_max _ _ _).trans (max_le q q')
theorem normalisedFormsLimit_of_inputs : SurfaceActionWeightCriterion.FibreAtEachPlace → ChowFormLimitsAgree → ChartMatrixFunction → NormalisedFormsLimit := by
  intro br lcs phi p _ Y Z W _ G _ _ h r x t c ly h1 h2 h3 h4 X t₀ S F D hD hS E _ _ _ _ _ ξ ξ' a a' ag e e'
  have fl : ∀ V ∈ D, (∀ m, ∀ ζ ∈ PrimePowerTorsionTuples p m, (S V).CocycleValueSpan r.ker x ζ = Z.W0 (W.De V) r.ker x ζ) ∧ HasSizeAtMost (S V) (20 * Y.g) ∧ Dim p ((S V).CocycleValueSpan r.ker x) ∧ IsPulledBackChowForm (S V) r x (F V) := fun V m => by
    have v := (h4 V (hD m)).1
    have f := (hS V m).1
    have tr : Transcendental (Qb p) t₀ := (congrArg (fun z : Σ X : ClosedCurveField p, X.Ω => Transcendental (Qb p) z.2) f.1).mp (S V).tr
    have := (br p Y Z W V v (h2 V v).1 (h2 V v).2 X t₀ tr).2 _ f r.ker h x ⟨ly.2.1, ly.2.2.1⟩
    exact ⟨this.1, ⟨f.2.2.1, f.2.2.2.2⟩, this.2.1, (hS V m).2⟩
  have bo : ∀ e, A.IsNormBoundedOn (fun V => (F V).coeff e) D := fun e => ⟨1, fun V m => by obtain ⟨_, _, _, _, -, -, u, -⟩ := (hS V m).2; exact u e⟩
  obtain ⟨I, U, y, χ, k, m, q⟩ := exists_ultrafilter_character_of_point a
  obtain ⟨I', U', y', χ', k', m', q'⟩ := exists_ultrafilter_character_of_point a'
  rw [q _ (bo e), q _ (bo e'), q' _ (bo e), q' _ (bo e')]
  refine lcs p Y.Q G Y.g h r x Y.pro ly E I I' U U' χ χ' (fun i => S (y i)) (fun i => S (y' i)) (fun i => F (y i)) (fun i => F (y' i)) _ k k'
    (fun i => (fl _ (m i)).2) (fun i => (fl _ (m' i)).2) (fun n ζ z => ?_) e e'
  obtain ⟨P, p1, p2⟩ := phi p Y Z W G h r x t c ly h1 h2 h3 h4 n ζ z
  have p3 := fun i j => bounded_and_limit_of_approximable hD (p1 i j)
  rw [ls_eq_ker_mulVecLin k _ (fun i => P (y i)) (fun i j => A.ultrafilter_bounded_comp_of_isNormBoundedOn (p3 i j).1 (.of_forall m)) fun i => (fl _ (m i)).1 n ζ z ▸ p2 _ (hD (m i)),
    ls_eq_ker_mulVecLin k' _ (fun i => P (y' i)) (fun i j => A.ultrafilter_bounded_comp_of_isNormBoundedOn (p3 i j).1 (.of_forall m')) fun i => (fl _ (m' i)).1 n ζ z ▸ p2 _ (hD (m' i))]
  congr 3
  funext i j
  exact (q _ (p3 i j).1).symm.trans (((p3 i j).2 E ξ ξ' a a' ag).trans (q' _ (p3 i j).1))
end ProPGrothendieck.SurfaceActionLimitTower.J
