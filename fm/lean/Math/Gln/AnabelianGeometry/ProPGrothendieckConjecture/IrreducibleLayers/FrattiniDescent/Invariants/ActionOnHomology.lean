import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.FrattiniDescent.Invariants.NormalSubgroup
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.SemilinearAction.RationalPart
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Cohomology.InducedAction

noncomputable section
namespace ProPGrothendieck.IR
open Matrix MvPowerSeries MvPowerSeries.WithPiTopology
open ProPGrothendieck.SurfaceGroupOuterActions (mu)
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
variable {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] {O : Subgroup Q} {h : ℕ} {x : Fin h ⊕ Fin h → O} {χ : O →* SurfacePowerSeriesRing p h}
theorem r1_rep (K : Type) [Field K] [Algebra (MvPowerSeries (Fin h ⊕ Fin h) ℚ_[p]) K] [IsFractionRing (MvPowerSeries (Fin h ⊕ Fin h) ℚ_[p]) K] (u : IsUniversalSurfaceCharacter x χ) (i₀ : Fin h ⊕ Fin h)
    {ev : SurfacePowerSeriesRing p h →+* MvPowerSeries (Fin h ⊕ Fin h) ℚ_[p]} (ce : Continuous ev) (he : ev = MvPowerSeries.map PadicInt.Coe.ringHom)
    (f2 : ∀ w, mu (ev ∘ X) w = 0 ↔ ∃ c ∈ ContinuousTwistedCocycles (ev.toMonoidHom.comp χ), c ∘ x = w) {N : Type} [Monoid N] [TopologicalSpace N] (g : N →* Monoid.End O)
    (cg : Continuous fun z : N × O => g z.1 z.2) (gχ : ∀ n y, χ (g n y) = χ y) (jm : ∀ n, ∃ J t δ, IsSurfaceCohomologyMatrix x χ (g n) J t δ) :
    ∃ (ρ : N →* Matrix (Fin (2 * h - 2)) (Fin (2 * h - 2)) K) (d : K) (a : N → ℕ → Matrix _ _ (MvPowerSeries (Fin h ⊕ Fin h) ℚ_[p])), d ≠ 0 ∧
      (∀ n k, d • (ρ n - 1) ^ k = (a n k).map (algebraMap _ K) ∧ ∀ i j, k ≤ (a n k i j).order) ∧ (∀ k, Continuous (a · k)) ∧
      ∀ n J t δ, IsSurfaceCohomologyMatrix x χ (g n) J t δ → (ρ n).trace = algebraMap _ K (ev t) ∧ (ρ n).det = algebraMap _ K (ev δ) := by
  classical
  set ψ := ev.toMonoidHom.comp χ
  set ι := algebraMap (MvPowerSeries (Fin h ⊕ Fin h) ℚ_[p]) K
  have inj : Function.Injective ι := IsFractionRing.injective _ K
  have ex : ∀ i, ψ (x i) - 1 = ev (X i) := fun i => by simp [ψ, u.2.2.2]
  have bz : (fun y => ψ y - 1) ∈ ContinuousTwistedCocycles ψ := mem_continuousTwistedCocycles_iff₂.2 ⟨(ce.comp u.2.2.1).sub continuous_const, fun a b => by rw [map_mul]; ring⟩
  obtain ⟨π, s, -, a, tt⟩ := middle_homology_trace_det (ι ∘ ev ∘ X) ⟨i₀, ((map_ne_zero_iff _ inj).2 fun o => by simpa [he] using congrArg (coeff (.single i₀ 1)) o).isUnit⟩
  have zm : ∀ c ∈ ContinuousTwistedCocycles ψ, mu (ι ∘ ev ∘ X) (ι ∘ c ∘ x) = 0 := fun c m => by rw [tt_mu, (f2 _).2 ⟨c, m, rfl⟩, map_zero]
  have s' : ∀ w, mu (ι ∘ ev ∘ X) w = 0 → ∃ s : K, ∃ c ∈ ContinuousTwistedCocycles ψ, w = s • ι ∘ c ∘ x := fun w m => by
    obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors (MvPowerSeries (Fin h ⊕ Fin h) ℚ_[p])) w
    choose y hy using hd
    have e : ι ∘ y = ι d • w := funext fun i => (hy i).trans (Algebra.smul_def _ _)
    obtain ⟨c, k, rfl⟩ := (f2 y).1 (inj (by rw [← tt_mu, e, ← koszulMap_eq_mu, map_smul, koszulMap_eq_mu, m, smul_zero, map_zero]))
    exact ⟨(ι d)⁻¹, c, k, by rw [e, inv_smul_smul₀ ((map_ne_zero_iff _ inj).2 (nonZeroDivisors.coe_ne_zero d))]⟩
  have fx n y : ψ (g n y) = ψ y := congrArg ev (gχ n y)
  have zk n : ∀ c ∈ ContinuousTwistedCocycles ψ, c ∘ g n ∈ ContinuousTwistedCocycles ψ := fun c => tt_ac (σ := .id _) (cg.comp (Continuous.prodMk_right n)) (map_mul (g n)) continuous_id (fx n)
  let E := ι.comp ev
  have fj n J t δ (j : IsSurfaceCohomologyMatrix x χ (g n) J t δ) : (∀ c ∈ ContinuousTwistedCocycles ψ, ι ∘ (c ∘ g n) ∘ x = J.map E *ᵥ (ι ∘ c ∘ x)) ∧ J.map E *ᵥ (ι ∘ ev ∘ X) = ι ∘ ev ∘ X := by
    have a : ∀ c ∈ ContinuousTwistedCocycles ψ, ι ∘ (c ∘ g n) ∘ x = J.map E *ᵥ (ι ∘ c ∘ x) := fun c m => funext fun i => by
      simp only [Function.comp_apply, j.1 i _ ev ce c m, map_sum, map_mul]
      rfl
    refine ⟨a, ?_⟩
    rw [← show (fun y => ψ y - 1) ∘ x = ev ∘ X from funext ex, ← a _ bz]
    ext i
    simp only [Function.comp_apply, fx]
  choose J t δ j using jm
  choose M hM using fun n => a (.id _) _ (fj n _ _ _ (j n)).2
  replace hM n : ∀ c ∈ ContinuousTwistedCocycles ψ, π (ι ∘ (c ∘ g n) ∘ x) = π (ι ∘ c ∘ x) ᵥ* M n := fun c m => (congrArg π ((fj n _ _ _ (j n)).1 c m)).trans (hM n _ (zm c m))
  have : ∀ i, ∃ s : K, ∃ c ∈ ContinuousTwistedCocycles ψ, s • π (ι ∘ c ∘ x) = Pi.single i 1 := fun i => by
    obtain ⟨w, m, e⟩ := s (Pi.single i 1)
    obtain ⟨s, c, k, rfl⟩ := s' w m
    exact ⟨s, c, k, (map_smul ..).symm.trans e⟩
  choose σ c cz cs using this
  have rw' (A : Matrix _ (Fin (2 * h - 2)) K) i : A i = σ i • π (ι ∘ c i ∘ x) ᵥ* A := by rw [← smul_vecMul, cs, single_one_vecMul]; rfl
  let ρ : N →* Matrix _ _ K := ⟨⟨M, funext fun i => by rw [rw' (M 1), rw' 1, ← hM _ _ (cz i), map_one, vecMul_one]; rfl⟩, fun n m => funext fun i => by
    dsimp only
    rw [rw' (M _), rw' (M n * _), ← vecMul_vecMul, ← hM _ _ (cz i), ← hM _ _ (cz i), ← hM _ _ (zk n _ (cz i)), map_mul]
    rfl⟩
  let T (n : N) (c : O → MvPowerSeries (Fin h ⊕ Fin h) ℚ_[p]) := c ∘ g n - c
  have hT n c (m : c ∈ ContinuousTwistedCocycles ψ) (k : ℕ) : (T n)^[k] c ∈ ContinuousTwistedCocycles ψ ∧ π (ι ∘ (T n)^[k] c ∘ x) = π (ι ∘ c ∘ x) ᵥ* (M n - 1) ^ k ∧ ∀ i, k ≤ ((T n)^[k] c (x i)).order := by
    induction k with
    | zero => exact ⟨m, by simp, by simp⟩
    | succ k ih =>
      rw [Function.iterate_succ_apply', pow_succ, ← vecMul_vecMul, ← ih.2.1, vecMul_sub, vecMul_one, ← hM _ _ ih.1, ← map_sub]
      generalize (T n)^[k] c = b at ih
      refine ⟨sub_mem (zk n _ ih.1) ih.1, congrArg π (funext fun i => map_sub ι _ _), fun i => ?_⟩
      have : T n b (x i) = ∑ l, ev ((J n - 1) i l) * b (x l) := by
        simp [T, (j n).1 i _ ev ce b ih.1, sub_mul, Matrix.one_apply, apply_ite ev]
      rw [this]
      refine r1_sum fun l => le_trans ?_ le_order_mul
      rw [Nat.cast_succ, add_comm]
      refine add_le_add (one_le_order_iff_constCoeff_eq_zero.2 ?_) (ih.2.2 l)
      rw [he, constantCoeff_map, Matrix.sub_apply, map_sub, show constantCoeff (J n i l) = _ from congrFun₂ (j n).2.1 i l]
      by_cases o : i = l <;> simp [Matrix.one_apply, o]
  obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors (MvPowerSeries (Fin h ⊕ Fin h) ℚ_[p])) fun z : _ × _ × _ => σ z.1 * π (Pi.single z.2.1 1) z.2.2
  choose P hP using hd
  refine ⟨ρ, ι d, fun n k => of fun i l => ∑ m, P (i, m, l) * (T n)^[k] (c i) (x m), (map_ne_zero_iff _ inj).2 (nonZeroDivisors.coe_ne_zero d), fun n k => ⟨?_, fun i l => r1_sum fun m =>
    (((hT n _ (cz i) k).2.2 m).trans le_add_self).trans le_order_mul⟩, fun k => continuous_matrix fun i l => ?_, fun n J t δ j => ?_⟩
  · ext i l
    rw [Matrix.smul_apply, show ρ n = M n from rfl, rw' ((M n - 1) ^ k), ← (hT n _ (cz i) k).2.1, LinearMap.pi_apply_eq_sum_univ]
    simp only [map_apply, of_apply, map_sum, map_mul, ι, hP, Algebra.smul_def, Pi.smul_apply, Finset.sum_apply, Finset.mul_sum, Function.comp_apply]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [show (fun j => if m = j then 1 else 0) = Pi.single m (1 : K) from funext fun j => by simp [Pi.single_apply, eq_comm]]
    simp
    ring
  · have : Continuous fun z : N × O => (T z.1)^[k] (c i) z.2 := by
      induction k with
      | zero => exact (mem_continuousTwistedCocycles_iff₂.1 (cz i)).1.comp continuous_snd
      | succ k ih =>
        simp only [Function.iterate_succ_apply']
        exact (ih.comp (continuous_fst.prodMk cg)).sub ih
    simp only [of_apply]
    exact continuous_finsetSum _ fun m _ => continuous_const.mul (this.comp (Continuous.prodMk_left (x m)))
  · obtain ⟨a1, a2⟩ := fj n _ _ _ j
    obtain ⟨-, -, m, m1, m2, m3, m4⟩ := j
    obtain ⟨t1, t2⟩ := tt (J.map E) (E m) (M n) a2 (mu_map_mulVec E X J m m2) fun w m => by
      obtain ⟨s, c, k, rfl⟩ := s' w m
      rw [mulVec_smul, map_smul, map_smul, smul_vecMul, ← hM n c k, a1 c k]
    refine ⟨t1.trans ?_, mul_left_cancel₀ ((isUnit_iff_constantCoeff.2 (m1 ▸ isUnit_one)).map E).ne_zero (t2.trans ?_)⟩
    · rw [← AddMonoidHom.map_trace, m3]; simp [E]
    · rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, ← m4, map_mul]; rfl
section
variable (f1 : ∀ y, ∃ α, IsSurfaceFoxVector x χ y α ∧ ∑ i, α i * X i = χ y - 1)
include f1
theorem r1_c1 (y : O) : constantCoeff (χ y) = 1 := by
  obtain ⟨α, -, k⟩ := f1 y
  simpa [sub_eq_zero] using congrArg constantCoeff k.symm
theorem r1_add {R : Type} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] [T2Space R] (φ : ℤ_[p] →+* R) (c : Continuous φ) {l : O → R} (cl : Continuous l)
    (a : ∀ y z, l (y * z) = l y + l z) (y : O) : l y = ∑ i, φ (constantCoeff (pderiv (R := ℤ_[p]) i (χ y))) * l (x i) := by
  classical
  obtain ⟨α, k, e⟩ := f1 y
  rw [k R (φ.comp constantCoeff) (c.comp (continuous_constantCoeff _)) l (mem_continuousTwistedCocycles_iff₂.2 ⟨cl, fun v w => by simp [a, r1_c1 f1]⟩), ← sub_add_cancel (χ y) 1, ← e]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [pderiv_X, Pi.single_apply, apply_ite constantCoeff, -Fintype.sum_sum_type]
theorem r1_tau (u : IsUniversalSurfaceCharacter x χ) {N : Type} [Monoid N] [TopologicalSpace N] (g : N →* Monoid.End O) (cg : Continuous fun z : N × O => g z.1 z.2) :
    ∃ τ : N →* Matrix (Fin (h + h)) (Fin (h + h)) ℤ_[p], Continuous τ ∧ ∀ n, τ n = 1 → ∀ l : O → ℂ_[p], Continuous l → (∀ y z, l (y * z) = l y + l z) → ∀ y, l (g n y) = l y := by
  classical
  let L i y := constantCoeff (pderiv (R := ℤ_[p]) i (χ y))
  have cL i : Continuous (L i) := (continuous_constantCoeff _).comp ((continuous_mvPowerSeries_pderiv₂ i).comp u.2.2.1)
  have cn n : Continuous (g n) := cg.comp (Continuous.prodMk_right n)
  let τ : N →* Matrix _ _ ℤ_[p] := ⟨⟨fun n => of fun i j => L i (g n (x j)), Matrix.ext fun i j => by
    simp [L, u.2.2.2, pderiv_X, Pi.single_apply, apply_ite constantCoeff, Matrix.one_apply, eq_comm]⟩, fun n m => Matrix.ext fun i j => by
    dsimp only
    rw [map_mul]
    exact (r1_add f1 (.id _) continuous_id (l := L i ∘ g n) ((cL i).comp (cn n)) (fun y z => by simp [L, r1_c1 f1, add_comm]) (g m (x j))).trans (Finset.sum_congr rfl fun k _ => mul_comm _ _)⟩
  refine ⟨(reindexAlgEquiv ℤ_[p] ℤ_[p] finSumFinEquiv).toMulEquiv.toMonoidHom.comp τ, continuous_matrix fun i j => (cL _).comp (cg.comp (Continuous.prodMk_left _)), fun n e l c a y => ?_⟩
  replace e : τ n = 1 := (reindexAlgEquiv ℤ_[p] ℤ_[p] finSumFinEquiv).injective (e.trans (map_one _).symm)
  rw [r1_add f1 _ SurfaceActionWeightCriterion.continuous_zC c a y]
  refine (r1_add f1 _ SurfaceActionWeightCriterion.continuous_zC (l := l ∘ g n) (c.comp (cn n)) (fun y z => by simp [a]) y).trans (Finset.sum_congr rfl fun i _ => congrArg _ ?_)
  rw [Function.comp_apply, r1_add f1 _ SurfaceActionWeightCriterion.continuous_zC c a]
  simp [show ∀ j, constantCoeff (pderiv (R := ℤ_[p]) j (χ (g n (x i)))) = _ from fun j => congrFun₂ e j i, Matrix.one_apply, apply_ite (zC p), -Fintype.sum_sum_type]
end
end ProPGrothendieck.IR
