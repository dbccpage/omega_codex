import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.InertiaAction.CharactersOfOrderP.Part01

noncomputable section
namespace ProPGrothendieck.IR.LogKillsPowerClasses
open Matrix MvPowerSeries MvPowerSeries.WithPiTopology
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
variable {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] {O : Subgroup Q} {h : ℕ} {x : FreeGeneratorIndex h → O} {χ : O →* FreePowerSeriesRing p h}
theorem r1_rep (K : Type) [Field K] [Algebra (MvPowerSeries (FreeGeneratorIndex h) ℚ_[p]) K] [IsFractionRing (MvPowerSeries (FreeGeneratorIndex h) ℚ_[p]) K] (u : IsUniversalFreeCharacter x χ) (i₀ : FreeGeneratorIndex h)
    {ev : FreePowerSeriesRing p h →+* MvPowerSeries (FreeGeneratorIndex h) ℚ_[p]} (ce : Continuous ev) (he : ev = MvPowerSeries.map PadicInt.Coe.ringHom)
    (f2 : ∀ w, ∃ c ∈ ContinuousTwistedCocycles (ev.toMonoidHom.comp χ), c ∘ x = w) {N : Type} [Monoid N] [TopologicalSpace N] (g : N →* Monoid.End O)
    (cg : Continuous fun z : N × O => g z.1 z.2) (gχ : ∀ n y, χ (g n y) = χ y) (jm : ∀ n, ∃ J t δ, IsFreeFoxMatrix x χ (g n) J t δ) :
    ∃ (ρ : N →* Matrix (Fin h) (Fin h) K) (d : K) (a : N → ℕ → Matrix _ _ (MvPowerSeries (FreeGeneratorIndex h) ℚ_[p])), d ≠ 0 ∧
      (∀ n k, d • (ρ n - 1) ^ k = (a n k).map (algebraMap _ K) ∧ ∀ i j, k ≤ (a n k i j).order) ∧ (∀ k, Continuous (a · k)) ∧
      ∀ n J t δ, IsFreeFoxMatrix x χ (g n) J t δ → (ρ n).trace = algebraMap _ K (ev t) ∧ (ρ n).det = algebraMap _ K (ev δ) := by
  classical
  set ψ := ev.toMonoidHom.comp χ
  set ι := algebraMap (MvPowerSeries (FreeGeneratorIndex h) ℚ_[p]) K
  have inj : Function.Injective ι := IsFractionRing.injective _ K
  have ex : ∀ i, ψ (x i) - 1 = ev (X i) := fun i => by simp [ψ, u.2.2.2]
  have bz : (fun y => ψ y - 1) ∈ ContinuousTwistedCocycles ψ := mem_continuousTwistedCocycles_iff₂.2 ⟨(ce.comp u.2.2.1).sub continuous_const, fun a b => by rw [map_mul]; ring⟩
  obtain ⟨π, s, -, a, tt⟩ := quotient_coordinates_trace_det (ι ∘ ev ∘ X) ⟨i₀, ((map_ne_zero_iff _ inj).2 fun o => by simpa [he] using congrArg (coeff (.single i₀ 1)) o).isUnit⟩
  have s' : ∀ w, ∃ s : K, ∃ c ∈ ContinuousTwistedCocycles ψ, w = s • ι ∘ c ∘ x := fun w => by
    obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors (MvPowerSeries (FreeGeneratorIndex h) ℚ_[p])) w
    choose y hy using hd
    have e : ι ∘ y = ι d • w := funext fun i => (hy i).trans (Algebra.smul_def _ _)
    obtain ⟨c, k, rfl⟩ := f2 y
    exact ⟨(ι d)⁻¹, c, k, by rw [e, inv_smul_smul₀ ((map_ne_zero_iff _ inj).2 (nonZeroDivisors.coe_ne_zero d))]⟩
  have fx n y : ψ (g n y) = ψ y := congrArg ev (gχ n y)
  have zk n : ∀ c ∈ ContinuousTwistedCocycles ψ, c ∘ g n ∈ ContinuousTwistedCocycles ψ := fun c => tt_ac (σ := .id _) (cg.comp (Continuous.prodMk_right n)) (map_mul (g n)) continuous_id (fx n)
  let E := ι.comp ev
  have fj n J t δ (j : IsFreeFoxMatrix x χ (g n) J t δ) : (∀ c ∈ ContinuousTwistedCocycles ψ, ι ∘ (c ∘ g n) ∘ x = J.map E *ᵥ (ι ∘ c ∘ x)) ∧ J.map E *ᵥ (ι ∘ ev ∘ X) = ι ∘ ev ∘ X := by
    have a : ∀ c ∈ ContinuousTwistedCocycles ψ, ι ∘ (c ∘ g n) ∘ x = J.map E *ᵥ (ι ∘ c ∘ x) := fun c m => funext fun i => by
      simp only [Function.comp_apply, j.1 i _ ev ce c m, map_sum, map_mul]
      rfl
    refine ⟨a, ?_⟩
    rw [← show (fun y => ψ y - 1) ∘ x = ev ∘ X from funext ex, ← a _ bz]
    ext i
    simp only [Function.comp_apply, fx]
  choose J t δ j using jm
  choose M hM using fun n => a (.id _) _ (fj n _ _ _ (j n)).2
  replace hM n : ∀ c ∈ ContinuousTwistedCocycles ψ, π (ι ∘ (c ∘ g n) ∘ x) = π (ι ∘ c ∘ x) ᵥ* M n := fun c m => (congrArg π ((fj n _ _ _ (j n)).1 c m)).trans (hM n _)
  have : ∀ i, ∃ s : K, ∃ c ∈ ContinuousTwistedCocycles ψ, s • π (ι ∘ c ∘ x) = Pi.single i 1 := fun i => by
    obtain ⟨w, e⟩ := s (Pi.single i 1)
    obtain ⟨s, c, k, rfl⟩ := s' w
    exact ⟨s, c, k, (map_smul ..).symm.trans e⟩
  choose σ c cz cs using this
  have rw' (A : Matrix _ (Fin h) K) i : A i = σ i • π (ι ∘ c i ∘ x) ᵥ* A := by rw [← smul_vecMul, cs, single_one_vecMul]; rfl
  let ρ : N →* Matrix _ _ K := ⟨⟨M, funext fun i => by rw [rw' (M 1), rw' 1, ← hM _ _ (cz i), map_one, vecMul_one]; rfl⟩, fun n m => funext fun i => by
    dsimp only
    rw [rw' (M _), rw' (M n * _), ← vecMul_vecMul, ← hM _ _ (cz i), ← hM _ _ (cz i), ← hM _ _ (zk n _ (cz i)), map_mul]
    rfl⟩
  let T (n : N) (c : O → MvPowerSeries (FreeGeneratorIndex h) ℚ_[p]) := c ∘ g n - c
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
  obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors (MvPowerSeries (FreeGeneratorIndex h) ℚ_[p])) fun z : _ × _ × _ => σ z.1 * π (Pi.single z.2.1 1) z.2.2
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
    obtain ⟨-, -, m3, m4⟩ := j
    obtain ⟨t1, t2⟩ := tt (J.map E) (M n) a2 fun w => by
      obtain ⟨s, c, k, rfl⟩ := s' w
      rw [mulVec_smul, map_smul, map_smul, smul_vecMul, ← hM n c k, a1 c k]
    refine ⟨t1.trans ?_, t2.trans ?_⟩
    · rw [← AddMonoidHom.map_trace, m3]; simp [E]
    · rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, ← m4]; rfl
section
variable (f1 : ∀ y, ∃ α, IsFreeFoxVector x χ y α ∧ ∑ i, α i * X i = χ y - 1)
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
  simp [pderiv_X, Pi.single_apply, apply_ite constantCoeff]
theorem r1_tau (u : IsUniversalFreeCharacter x χ) {N : Type} [Monoid N] [TopologicalSpace N] (g : N →* Monoid.End O) (cg : Continuous fun z : N × O => g z.1 z.2) :
    ∃ τ : N →* Matrix (Fin (h + 1)) (Fin (h + 1)) ℤ_[p], Continuous τ ∧ ∀ n, τ n = 1 → ∀ l : O → ℂ_[p], Continuous l → (∀ y z, l (y * z) = l y + l z) → ∀ y, l (g n y) = l y := by
  classical
  let L i y := constantCoeff (pderiv (R := ℤ_[p]) i (χ y))
  have cL i : Continuous (L i) := (continuous_constantCoeff _).comp ((continuous_mvPowerSeries_pderiv₂ i).comp u.2.2.1)
  have cn n : Continuous (g n) := cg.comp (Continuous.prodMk_right n)
  let τ : N →* Matrix _ _ ℤ_[p] := ⟨⟨fun n => of fun i j => L i (g n (x j)), Matrix.ext fun i j => by
    simp [L, u.2.2.2, pderiv_X, Pi.single_apply, apply_ite constantCoeff, Matrix.one_apply, eq_comm]⟩, fun n m => Matrix.ext fun i j => by
    dsimp only
    rw [map_mul]
    exact (r1_add f1 (.id _) continuous_id (l := L i ∘ g n) ((cL i).comp (cn n)) (fun y z => by simp [L, r1_c1 f1, add_comm]) (g m (x j))).trans (Finset.sum_congr rfl fun k _ => mul_comm _ _)⟩
  refine ⟨τ, continuous_matrix fun i j => (cL _).comp (cg.comp (Continuous.prodMk_left _)), fun n e l c a y => ?_⟩
  rw [r1_add f1 _ SurfaceActionWeightCriterion.continuous_zC c a y]
  refine (r1_add f1 _ SurfaceActionWeightCriterion.continuous_zC (l := l ∘ g n) (c.comp (cn n)) (fun y z => by simp [a]) y).trans (Finset.sum_congr rfl fun i _ => congrArg _ ?_)
  rw [Function.comp_apply, r1_add f1 _ SurfaceActionWeightCriterion.continuous_zC c a]
  simp [show ∀ j, constantCoeff (pderiv (R := ℤ_[p]) j (χ (g n (x i)))) = _ from fun j => congrFun₂ e j i, Matrix.one_apply, apply_ite (zC p)]
end
theorem exists_continuous_block_sum_rep {E : Type} [Monoid E] [TopologicalSpace E] {a b : ℕ} (σ : E →* Matrix (Fin a) (Fin a) ℤ_[p]) (τ : E →* Matrix (Fin b) (Fin b) ℤ_[p]) (c : Continuous σ) (d : Continuous τ) :
    ∃ ρ : E →* Matrix (Fin (a + b)) (Fin (a + b)) ℤ_[p], Continuous ρ ∧ ∀ e, ρ e = 1 → σ e = 1 ∧ τ e = 1 :=
  ⟨(reindexAlgEquiv ℤ_[p] ℤ_[p] finSumFinEquiv).toMulEquiv.toMonoidHom.comp ⟨⟨fun e => fromBlocks (σ e) 0 0 (τ e), by simp⟩, fun _ _ => by simp [fromBlocks_multiply]⟩,
    (c.matrix_fromBlocks continuous_const continuous_const d).matrix_submatrix _ _, fun e o =>
      have := fromBlocks_inj.1 (((reindexAlgEquiv ℤ_[p] ℤ_[p] finSumFinEquiv).injective (o.trans (map_one _).symm)).trans fromBlocks_one.symm); ⟨this.1, this.2.2.2⟩⟩
theorem r1_res {Q E : Type} [Group Q] [TopologicalSpace Q] [Group E] [TopologicalSpace E] (κ : E →* MulAut Q) (c : Continuous fun z : E × Q => κ z.1 z.2) {O : Subgroup Q} (cr : IsOpenAndStable (cs κ.range) O) :
    ∃ g : E →* Monoid.End O, (Continuous fun z : E × O => g z.1 z.2) ∧ ∀ e y, (g e y : Q) = κ e y :=
  ⟨⟨⟨fun e => ((κ e).toMonoidHom.comp O.subtype).codRestrict O fun y => cr.2 _ ⟨_, ⟨e, rfl⟩, rfl⟩ y y.2, MonoidHom.ext fun y => Subtype.ext (show κ 1 y = y by simp)⟩,
    fun e f => MonoidHom.ext fun y => Subtype.ext (show κ (e * f) y = κ e (κ f y) by simp)⟩, (c.comp (continuous_id.prodMap continuous_subtype_val)).subtype_mk _, fun _ _ => rfl⟩
theorem r1_of (rl : ProPGrothendieck.IR.NormalSubgroupsSpanEqually) : R1 := by
  intro p _ Q _ _ _ _ _ _ g₀ a₀ G hp pp sf inn hG E _ _ _ _ κ _ τ₀ M O O' h x χ c₀ cκ eG cr cr' _ u hM ir
  classical
  obtain ⟨f1, f2, -⟩ := foxVectorStatement_holds p Q g₀ a₀ G hp pp sf inn hG O h x χ cr u
  obtain ⟨-, k1, -⟩ := freeFoxMatrixProducts_of foxVectorStatement_holds p Q g₀ a₀ G hp pp sf inn hG O h x χ cr u
  have jm := foxMatrixStatement_of_foxVector foxVectorStatement_holds p Q g₀ a₀ G hp pp sf inn hG O h x χ cr u
  obtain ⟨kk, tt, g1, g2, g3⟩ := (gi_of foxVectorStatement_holds (foxMatrixStatement_of_foxVector foxVectorStatement_holds) seriesVanishingAtTorsionPoints_holds p Q g₀ a₀ G hp pp sf inn hG O h x χ cr u).1 ir
  obtain ⟨h', x', χ', u'⟩ := universalStatement_holds p Q g₀ a₀ G hp pp sf inn hG O' cr'.1
  obtain ⟨g, cg, eg⟩ := r1_res κ cκ (eG ▸ cr)
  obtain ⟨g', cg', eg'⟩ := r1_res κ cκ (eG ▸ cr')
  obtain ⟨τ₁, c₁, hτ⟩ := r1_tau (foxVectorStatement_holds p Q g₀ a₀ G hp pp sf inn hG O' h' x' χ' cr' u').1 u' g' cg'
  obtain ⟨τ, cτ, bs⟩ := exists_continuous_block_sum_rep τ₀ τ₁ c₀ c₁
  have kG e : κ e ∈ G := eG ▸ ⟨e, rfl⟩
  replace hτ e (o : τ e = 1) : κ e ∈ M := (hM _).2 ⟨⟨e, (bs e o).1, rfl⟩, fun l ho => funext fun y => by
    by_cases m : y ∈ O'
    · exact (congrArg l (eg' e ⟨y, m⟩).symm).trans (hτ e (bs e o).2 (fun v => l v) (ho.1.comp continuous_subtype_val) (fun v w => ho.2.2 _ v.2 _ w.2) ⟨y, m⟩)
    · rw [Function.comp_apply, ho.2.1 y m, ho.2.1 _ fun n => m (by simpa [eg'] using (eg' e⁻¹ ⟨_, n⟩ ▸ (g' e⁻¹ ⟨_, n⟩).2 : κ e⁻¹ (κ e y) ∈ O'))]⟩
  let N : Subgroup E :=
    { carrier := {e | ∀ y, χ (g e y) = χ y}
      one_mem' y := by rw [map_one]; rfl
      mul_mem' a b y := by rw [map_mul]; exact (a _).trans (b y)
      inv_mem' {e} a y := (a _).symm.trans (congrArg χ (Subtype.ext (by simp [eg]))) }
  have : CompactSpace N := isCompact_iff_compactSpace.1 (IsClosed.isCompact (by
    change IsClosed {e | ∀ y, χ (g e y) = χ y}
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun y => isClosed_eq (u.2.2.1.comp (cg.comp (Continuous.prodMk_left y))) continuous_const))
  have tI (n : N) (G' : Subgroup (MulAut Q)) (m : κ n ∈ G') : ⇑(g n) ∈ HomologyTrivialStabilizer₂ p (cs G') O := ⟨⟨_, ⟨_, m, rfl⟩, eg n⟩, fun l o y => by
    have := (k1 (g n y * y⁻¹)).2.1.1 (by rw [map_mul, n.2, ← map_mul, mul_inv_cancel, map_one]) l o
    rwa [map_mul, map_inv, mul_inv_eq_one] at this⟩
  have tO k (m : k ∈ HomologyTrivialStabilizer₂ p (cs G) O) : ∃ n : N, k = g n := by
    obtain ⟨⟨_, ⟨c, c1, rfl⟩, c2⟩, c3⟩ := m
    obtain ⟨e, rfl⟩ := eG.le c1
    obtain rfl : k = g e := funext fun y => Subtype.ext ((c2 y).trans (eg e y).symm)
    refine ⟨⟨e, fun v => ?_⟩, rfl⟩
    rw [← inv_mul_cancel_right (g e v) v, map_mul, (k1 _).2.1.2 fun l o => by simp [c3 l o], one_mul]
  let R := MvPowerSeries (FreeGeneratorIndex h) ℚ_[p]
  have : IsDomain R := NoZeroDivisors.to_isDomain R
  let K := FractionRing R
  let φ : FreePowerSeriesRing p h →+* R := MvPowerSeries.map PadicInt.Coe.ringHom
  have cφ : Continuous φ := continuous_pi fun d => continuous_subtype_val.comp (continuous_coeff ℤ_[p] d)
  let ev := (algebraMap R K).comp φ
  have inj : Function.Injective ev := (IsFractionRing.injective R K).comp fun f f' e => MvPowerSeries.ext fun d => Subtype.ext (congrArg (coeff d) e)
  choose J t δ j using fun n : N => (jm _ (tI n G (kG n))).1
  obtain ⟨ρ, d, a, d0, ha, ca, tr⟩ := r1_rep K u 0 cφ rfl (f2 R φ cφ) (g.comp N.subtype) (cg.comp (continuous_subtype_val.prodMap continuous_id)) (fun n => n.2)
    fun n => ⟨_, _, _, j n⟩
  replace tr : ∀ (n : N) J t δ, IsFreeFoxMatrix x χ (g n) J t δ → (ρ n).trace = ev t ∧ (ρ n).det = ev δ := tr
  have gm (n m : N) : ⇑(g n) ∘ g m = g (n * m : N) := by rw [Subgroup.coe_mul, map_mul]; rfl
  have gr {k : Fin (h ^ 2) → N} {t : Matrix _ _ (FreePowerSeriesRing p h)} (j : ∀ i l, ∃ J δ, IsFreeFoxMatrix x χ (g (k i) ∘ g (k l)) J (t i l) δ) : (of fun i l => (ρ (k i) * ρ (k l)).trace).det = ev t.det := by
    rw [RingHom.map_det]
    congr 1
    ext i l
    obtain ⟨_, _, c⟩ := j i l
    rw [of_apply, ← map_mul]
    exact (tr _ _ _ _ (gm _ _ ▸ c)).1
  choose k hk using fun i => tO _ (g1 i)
  obtain rfl : kk = fun i => ⇑(g (k i)) := funext hk
  have g4 := (gr g2).trans_ne ((map_ne_zero_iff _ inj).2 g3)
  have gs (S : Subgroup N) (G' : Subgroup (MulAut Q)) (m : ∀ n ∈ S, κ n ∈ G') (sp : Submodule.span K (ρ '' S) = ⊤) : FreeGramDetNeZero (cs G') x χ := by
    obtain ⟨B, c, e⟩ := exists_gram_det_ne_zero_of_mem_span ((LinearMap.mul K _).compr₂ (traceLinearMap _ K K)) (ρ '' S) ⟨_, 1, S.one_mem, rfl⟩ (by simp [Module.finrank_matrix, sq]) (fun i => ρ (k i)) (fun _ => sp.ge trivial) g4
    choose k' c c' using c
    obtain rfl : B = fun i => ρ (k' i) := (funext c').symm
    have j' i l : ∃ J δ, IsFreeFoxMatrix x χ (g (k' i) ∘ g (k' l)) J ((of fun i l => t (k' i * k' l)) i l) δ := ⟨_, _, gm _ _ ▸ j _⟩
    exact ⟨fun i => g (k' i), _, fun i => tI _ _ (m _ (c i)), j', fun z => e ((gr j').trans ((congrArg ev z).trans (map_zero _)))⟩
  let S := (τ.comp N.subtype).ker
  have sM n (m : n ∈ S) : κ n ∈ M := hτ _ m
  have s1 := rl p _ K N _ ρ d a S hp d0 ha (span_eq_top_of_trace_gram_det_ne_zero ρ k g4) (.inr ⟨_, inferInstance, inferInstance, _, _, cτ.comp continuous_subtype_val, rfl, ca⟩)
  have s2 := rl p _ K S _ (ρ.comp S.subtype) d (fun n => a n) _ hp d0 (fun n => ha n) (by rw [← s1, Set.image_eq_range]; rfl) (.inl rfl)
  refine ⟨gs S M sM s1, gs ((commutator S).map S.subtype) _ (fun n m => ?_) (by rw [← s2, Subgroup.coe_map, Set.image_image]; rfl)⟩
  · rw [Subgroup.map_subtype_commutator] at m
    have := Subgroup.mem_map_of_mem (κ.comp N.subtype) m
    rw [Subgroup.map_commutator] at this
    have le : S.map (κ.comp N.subtype) ≤ M := Subgroup.map_le_iff_le_comap.2 sM
    exact Subgroup.commutator_mono le le this
variable {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] {O : Subgroup Q} {h : ℕ} {x : FreeGeneratorIndex h → O} {χ : O →* FreePowerSeriesRing p h}
theorem tt_rep {R : Type} [CommRing R] [IsDomain R] [TopologicalSpace R] [IsTopologicalRing R] [T2Space R] {K : Type} [Field K] [Algebra R K] [IsFractionRing R K] (u : IsUniversalFreeCharacter x χ)
    (f1 : ∀ y, ∃ α, IsFreeFoxVector x χ y α) (N : Submonoid (Function.End O)) (hN : ∀ k ∈ N, Continuous k ∧ (∀ u v, k (u * v) = k u * k v) ∧ ∀ y, χ (k y) = χ y)
    {g : MulAut O} (cg : Continuous g) {σ : R →+* R} (cs : Continuous σ) {τ : K →+* K} (e : ∀ a, τ (algebraMap R K a) = algebraMap R K (σ a)) {n : ℕ} {y : O} (sn : ∀ a, σ^[n] a = a)
    (gn : ∀ v, g^[n] v = y * v * y⁻¹) {ev : FreePowerSeriesRing p h →+* R} (ce : Continuous ev) {ψ : O →* R} (eψ : ev.toMonoidHom.comp χ = ψ) (f2 : ∀ w, ∃ c ∈ ContinuousTwistedCocycles ψ, c ∘ x = w)
    (n0 : ∃ i, ev (X i) ≠ 0) (k : ∀ y, σ (ψ (g y)) = ψ y) : ∃ (ρ : N →* Matrix (Fin h) (Fin h) K) (A : Matrix _ _ K),
      (∀ (k : N) J t δ, IsFreeFoxMatrix x χ k.1 J t δ → (ρ k).trace = algebraMap R K (ev t) ∧ (ρ k).det = algebraMap R K (ev δ)) ∧
      (∀ k k' : N, (∀ v, k.1 (g v) = g (k'.1 v)) → (ρ k).map τ * A = A * ρ k') ∧ ∀ v, (ttT τ A)^[n] v = algebraMap R K (ψ y) • v := by
  obtain ⟨π, s, a, t, d⟩ := tt_pi K u f1 ce eψ f2 n0
  have uq : ∀ (τ : K →+* K) M M', (∀ c ∈ ContinuousTwistedCocycles ψ, ttT τ M (π c) = ttT τ M' (π c)) → M = M' := fun τ M M' H => funext fun j => by
    obtain ⟨s, c, m, e⟩ := s (Pi.single j 1)
    have := congrArg (τ s • ·) (H c m)
    simp only [← semilinearMap_smul, ← e] at this
    change M.row j = M'.row j
    simpa [ttT, show τ ∘ Pi.single j 1 = Pi.single j 1 from funext fun j => by simp [Pi.single_apply]] using this
  have fx : ∀ k : N, ∀ y, ψ (k.1 y) = ψ y := fun k y => eψ ▸ congrArg ev ((hN _ k.2).2.2 y)
  have zk : ∀ k : N, ∀ c ∈ ContinuousTwistedCocycles ψ, c ∘ k.1 ∈ ContinuousTwistedCocycles ψ := fun k c => tt_ac (σ := .id _) (hN _ k.2).1 (hN _ k.2).2.1 continuous_id (fx k)
  have zg := fun c => tt_ac (c := c) cg (map_mul g) cs k
  choose M hM using fun k : N => a k.1 (.id _) (.id _) (fun _ => rfl) (fx k)
  replace hM : ∀ k : N, ∀ c ∈ ContinuousTwistedCocycles ψ, π (c ∘ k.1) = π c ᵥ* M k := hM
  obtain ⟨A, hA⟩ := a g σ τ e k
  refine ⟨⟨⟨M, uq (.id _) _ _ fun c m => (hM 1 c m).symm.trans (vecMul_one _).symm⟩, fun k k' => uq (.id _) _ _ fun c m => (hM _ c m).symm.trans ?_⟩, A,
    fun k J _ _ j => t _ _ _ _ _ j (fx k) (hM k), fun k k' e => uq τ _ _ fun c m => ?_, fun v => ?_⟩
  · refine (hM k' _ (zk k c m)).trans ?_
    rw [hM k c m, vecMul_vecMul]
    rfl
  · have := hA _ (zk k c m)
    rw [show σ ∘ (c ∘ k.1) ∘ g = (σ ∘ c ∘ g) ∘ k'.1 from funext fun v => congrArg (σ ∘ c) (e v), hM _ _ (zg c m), hA c m, hM _ c m, ttT, ttT, comp_vecMul_eq_vecMul_map, vecMul_vecMul, vecMul_vecMul] at this
    exact this.symm
  · obtain ⟨s, c, m, rfl⟩ := s v
    have i : ∀ j, σ^[j] ∘ c ∘ g^[j] ∈ ContinuousTwistedCocycles ψ ∧ (ttT τ A)^[j] (π c) = π (σ^[j] ∘ c ∘ g^[j]) := fun j => by
      induction j with
      | zero => exact ⟨m, rfl⟩
      | succ j ih =>
        rw [Function.iterate_succ_apply', ih.2, ← hA _ ih.1, Function.iterate_succ' σ, Function.iterate_succ g]
        exact ⟨zg _ ih.1, rfl⟩
    have ts : τ^[n] s = s := by
      obtain ⟨P, S, -, rfl⟩ := IsFractionRing.div_surjective R s
      rw [← RingHom.coe_pow, map_div₀, RingHom.coe_pow, ← (Function.Semiconj.iterate_right (fun a => (e a).symm) n).eq, ← (Function.Semiconj.iterate_right (fun a => (e a).symm) n).eq, sn, sn]
    rw [semilinearMap_iterate_smul, ts, (i n).2, d c _ (ψ y) (-c y) fun v => by simp only [Function.comp_apply, sn, gn, twistedCocycle_conj₂ m], smul_comm]
end ProPGrothendieck.IR.LogKillsPowerClasses
end
noncomputable section
namespace ProPGrothendieck.IR.LogKillsPowerClasses
open Matrix MvPowerSeries MvPowerSeries.WithPiTopology
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
theorem freeTranslateGramDet_of_first (r1 : R1) : FreeTranslateGramDetStatement := by
  intro p _ Q _ _ _ _ _ _ g a G hp pp sf inn hG E _ _ _ _ κ _ τ M O O' h x χ cτ ck eG cr cr' le u hM ir nt I _ ψ ev n inj hψ
  classical
  obtain ⟨-, kk, tt, g1, g2, g3⟩ := r1 p Q g a G hp pp sf inn hG E κ _ τ M O O' h x χ cτ ck eG cr cr' le u hM ir
  have mG : M ≤ G := fun c m => let ⟨e, _, o⟩ := ((hM c).1 m).1; eG ▸ ⟨e, o⟩
  have mc : ∀ d ∈ G, M.map (MulAut.conj d).toMonoidHom ≤ M := by
    rintro d d1 _ ⟨c, c1, rfl⟩
    obtain ⟨⟨e, e1, rfl⟩, c4⟩ := (hM c).1 c1
    obtain ⟨f, rfl⟩ := eG.le d1
    refine (hM _).2 ⟨⟨_, τ.normal_ker.1 e e1 f, by simp⟩, fun l o => funext fun y => ?_⟩
    simpa using congrFun (c4 (l ∘ κ f) ⟨o.1.comp (hG _ d1), fun y s => o.2.1 _ fun s' => s (by simpa using cr'.2 _ ⟨_, inv_mem d1, rfl⟩ _ s'), fun y s z s' => by
      simpa using o.2.2 _ (cr'.2 _ ⟨_, d1, rfl⟩ _ s) _ (cr'.2 _ ⟨_, d1, rfl⟩ _ s')⟩) ((κ f)⁻¹ y)
  replace mc := fun d m => (Subgroup.map_commutator M M _).trans_le (Subgroup.commutator_mono (mc d m) (mc d m))
  replace mG := (Subgroup.commutator_le_self M).trans mG
  clear hM
  generalize ⁅M, M⁆ = M at *
  obtain ⟨f1, f2, f3, -⟩ := foxVectorStatement_holds p Q g a G hp pp sf inn hG O h x χ cr u
  obtain ⟨h2, k1, -⟩ := freeFoxMatrixProducts_of foxVectorStatement_holds p Q g a G hp pp sf inn hG O h x χ cr u
  have jm := foxMatrixStatement_of_foxVector foxVectorStatement_holds p Q g a G hp pp sf inn hG O h x χ cr u
  have : NeZero h := ⟨by omega⟩
  have pt : ∀ φ : O →* ℂ_[p], Continuous φ → ∃ e : FreePowerSeriesRing p h →+* ℂ_[p], Continuous e ∧ φ = e.toMonoidHom.comp χ := fun φ c => by
    obtain ⟨e, c', k⟩ := f3 ((TrivSqZeroExt.inlHom ℂ_[p] ℂ_[p]).toMonoidHom.comp φ) (TrivSqZeroExt.continuous_inl.comp c)
    exact ⟨(TrivSqZeroExt.fstHom ℂ_[p] ℂ_[p] ℂ_[p]).toRingHom.comp e, TrivSqZeroExt.continuous_fst.comp c', MonoidHom.ext fun y => congrArg TrivSqZeroExt.fst (DFunLike.congr_fun k y).symm⟩
  have nm : ∀ φ : O →* ℂ_[p], Continuous φ → ∀ j, ‖φ (x j) - 1‖ < 1 := fun φ c j => by
    obtain ⟨e, c', rfl⟩ := pt φ c
    simpa [u.2.2.2] using tendsto_pow_atTop_nhds_zero_iff_norm_lt_one.1 (IsTopologicallyNilpotent.map (φ := e) c' (isTopologicallyNilpotent_of_constantCoeff_zero (constantCoeff_X j)))
  have pw : ∀ (φ : O →* ℂ_[p]) m, Continuous φ → Continuous (φ ^ m : O →* ℂ_[p]) := fun φ m c => (c.pow m).congr fun y => (MonoidHom.pow_apply ..).symm
  have iv : ∀ i, ψ i * ψ i ^ (p ^ n - 1) = 1 := fun i => by rw [mul_pow_sub_one (pow_ne_zero _ (Fact.out : p.Prime).ne_zero), (hψ i).1]
  have key : ∀ φ : O →* ℂ_[p], Continuous φ → ∃ F : _ → ℂ_[p], ∀ i (e : FreePowerSeriesRing p h →+* ℂ_[p]), Continuous e → ψ i * φ = e.toMonoidHom.comp χ → ∀ f, e f = F (ev i f) := fun φ c =>
    (eval_factors_through_expansion_at_point _ (nm φ c)).imp fun F k i e c' o => k _ _ e (nm _ (hψ i).2.1) (hψ i).2.2.1 c' (hψ i).2.2.2 fun j => u.2.2.2 j ▸ (DFunLike.congr_fun o (x j)).symm
  have ei : ∀ i f, ev i f = 0 → f = 0 := fun i f o => MvPowerSeries.ext fun d => by
    have := seriesVanishingAtTorsionPoints_holds p _ Unit (fun _ => f) (fun _ => 1) (fun e c _ => by
      obtain ⟨F, k⟩ := key (ψ i ^ (p ^ n - 1) * e.toMonoidHom.comp χ) ((pw _ _ (hψ i).2.1).mul (c.comp u.2.2.1))
      replace k := k i e c (by rw [← mul_assoc, iv, one_mul])
      rw [Fintype.sum_unique, one_mul, k, o, ← map_zero (ev i), ← k, map_zero]) d
    rw [Fintype.sum_unique, one_mul] at this
    exact Subtype.ext ((algebraMap ℚ_[p] ℂ_[p]).injective (this.trans (map_zero _).symm))
  let R := SurfaceGroupOuterActions.PS p (FreeGeneratorIndex h)
  have : IsDomain R := NoZeroDivisors.to_isDomain _
  let K := FractionRing R
  have ik := IsFractionRing.injective R K
  let N (H : Subgroup (MulAut Q)) : Submonoid (Function.End O) := ⟨⟨HomologyTrivialStabilizer₂ p (cs H) O, gi_comp⟩, gi_id⟩
  have hN : ∀ k ∈ N G, Continuous k ∧ (∀ u v, k (u * v) = k u * k v) ∧ ∀ y, χ (k y) = χ y := by
    rintro k ⟨⟨_, ⟨c, c1, rfl⟩, c2⟩, c3⟩
    refine ⟨continuous_induced_rng.2 (((hG c c1).comp continuous_subtype_val).congr fun v => (c2 v).symm), fun v w => Subtype.ext (by simp [c2]), fun v => ?_⟩
    rw [← inv_mul_cancel_right (k v) v, map_mul, (k1 _).2.1.2 fun l o => by simp [c3 l o], one_mul]
  have lN : N M ≤ N G := by
    rintro k ⟨⟨_, ⟨c, c1, rfl⟩, c2⟩, c3⟩
    exact ⟨⟨_, ⟨c, mG c1, rfl⟩, c2⟩, c3⟩
  choose ρ _ hρ _ using fun i => tt_rep (R := R) (K := K) u (fun y => (f1 y).imp fun _ k => k.1) (N G) hN (g := 1) continuous_id (σ := .id _) continuous_id (τ := .id _) (fun _ => rfl) (n := 0) (y := 1) (fun _ => rfl)
    (by simp) (hψ i).2.2.1 rfl (f2 R _ (hψ i).2.2.1) ⟨0, mt (ei i _) (tt_x0 _)⟩ fun _ => rfl
  let ρ' i := (ρ i).comp (Submonoid.inclusion lN)
  have tr : ∀ i (k k' : N M) J t δ, IsFreeFoxMatrix x χ (k.1 ∘ k'.1) J t δ → (ρ' i k * ρ' i k').trace = algebraMap R K (ev i t) := fun i k k' J t δ e =>
    (congrArg trace (map_mul (ρ' i) _ _).symm).trans (hρ i _ _ _ _ e).1
  have sp : ∀ i, Submodule.span K (Set.range (ρ' i)) = ⊤ := fun i => span_eq_top_of_trace_gram_det_ne_zero _ (fun i => ⟨kk i, g1 i⟩) (by
    rw [show (of fun i j => _) = ((algebraMap R K).comp (ev i)).mapMatrix tt from Matrix.ext fun i i' => by
      obtain ⟨J, δ, e⟩ := g2 i i'
      exact tr _ _ _ _ _ _ e, ← RingHom.map_det]
    exact (map_ne_zero_iff _ ik).2 (mt (ei i _) g3))
  refine (gram_exists_trace_form_det_ne_zero_of_span_eq_top _ (span_eq_top_of_distinct_traces ρ' sp fun i j t => by_contra fun ne => ?_)).elim fun k hk => ?_
  swap
  · choose J t δ j using fun a b => (jm _ (lN (k a * k b).2)).1
    refine ⟨fun a => (k a).1, of t, fun a => (k a).2, fun a b => ⟨_, _, j a b⟩, fun o => hk ?_⟩
    rw [← map_zero (algebraMap R K), ← o, RingHom.map_det]
    congr 1
    ext a b
    simp only [of_apply, tr _ _ _ _ _ _ (j a b), RingHom.mapMatrix_apply, map_apply, Matrix.sum_apply, map_sum]
  obtain ⟨f, hf⟩ := equalTracesIntertwiner_holds K _ _ _ _ (sp i) t
  have f0 := (hf f).2 ⟨1, (one_smul _ _).symm⟩
  let ζ := ψ j * ψ i ^ (p ^ n - 1)
  have cζ : Continuous ζ := (hψ j).2.1.mul (pw _ _ (hψ i).2.1)
  have ex : ∃ m, ζ ^ p ^ m = 1 := ⟨n, by rw [mul_pow, ← pow_mul, mul_comm _ (p ^ n), pow_mul, (hψ i).1, (hψ j).1, one_pow, one_mul]⟩
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (n := Nat.find ex) fun o => ne (inj (by
    have := Nat.find_spec ex
    rw [o, pow_zero, pow_one] at this
    rw [← mul_one (ψ i), ← this, mul_left_comm, iv, mul_one]))
  obtain ⟨φ, P, A, B, cφ, n1, n2, hP, k, mk, oA, oB, nt⟩ := nt (ζ ^ p ^ m) (pw _ _ cζ) (Nat.find_min ex (by omega)) (by rw [← pow_mul, ← pow_succ, ← Nat.succ_eq_add_one, ← hm, Nat.find_spec ex])
  rw [← Subgroup.map_subtype_commutator] at mk
  obtain ⟨k, mk, rfl⟩ := mk
  let ι : P →* N G := ⟨⟨fun k => ⟨⇑k.1, hP _ k.2⟩, rfl⟩, fun _ _ => rfl⟩
  obtain ⟨⟨J, t, δ, jt⟩, jm⟩ := jm _ (hP _ k.2)
  have et : ev i t = ev j t := by
    refine ik ((hρ i (ι k) _ _ _ jt).1.symm.trans ((trace_eq_on_commutator_of_projectively_eq ((ρ i).comp ι) ((ρ j).comp ι) f (fun q => (hf _).1 fun v => ?_) mk).trans (hρ j (ι k) _ _ _ jt).1))
    have : (ι q * Submonoid.inclusion lN v * ι q⁻¹).1 ∈ N M := by
      obtain ⟨v, ⟨_, ⟨c, c1, rfl⟩, c2⟩, c3⟩ := v
      obtain ⟨⟨_, ⟨d, d1, rfl⟩, d2⟩, -⟩ := hP _ q.2
      refine ⟨⟨_, ⟨d * c * d⁻¹, mc d d1 ⟨c, c1, rfl⟩, rfl⟩, fun y => (d2 _).trans (congrArg d ((c2 _).trans (congrArg c ?_)))⟩, (Subtype.prop _ : _ ∈ N G).2⟩
      · exact d.injective ((d2 _).symm.trans ((congrArg _ (q.1.apply_symm_apply y)).trans (d.apply_symm_apply _).symm))
    have := congrArg (ρ j (ι q⁻¹) * · * ρ i (ι q)) (show f.1 * ρ i _ = ρ j _ * f.1 from f0 ⟨_, this⟩)
    have w : ∀ i, ρ i (ι q⁻¹) * ρ i (ι q) = 1 := fun i => by rw [← map_mul, ← map_mul, inv_mul_cancel, map_one, map_one]
    change _ * (_ * ρ i (_ * _ * _)) * _ = _ * (ρ j (_ * _ * _) * _) * _ at this
    simp only [map_mul, mul_assoc, w, mul_one] at this
    rw [← mul_assoc (ρ j _) (ρ j _), w, one_mul] at this
    simp only [mul_assoc]
    exact this
  have it : ∀ s (e e' : FreePowerSeriesRing p h →+* ℂ_[p]), Continuous e → Continuous e' → φ = e.toMonoidHom.comp χ → φ * ζ ^ s = e'.toMonoidHom.comp χ → e t = e' t := fun s e => by
    induction s with
    | zero => exact fun e' c c' o o' => by rw [continuous_eval_mvPowerSeries_ext c c' fun y => by simpa [u.2.2.2] using DFunLike.congr_fun (o.symm.trans ((mul_one _).symm.trans o')) (x y)]
    | succ s ih =>
      intro e' c c' o o'
      obtain ⟨e₁, c₁, o₁⟩ := pt (φ * ζ ^ s) (cφ.mul (pw _ _ cζ))
      obtain ⟨F, k⟩ := key (ψ i ^ (p ^ n - 1) * (φ * ζ ^ s)) ((pw _ _ (hψ i).2.1).mul (cφ.mul (pw _ _ cζ)))
      rw [ih e₁ c c₁ o o₁, k i e₁ c₁ (by rw [← mul_assoc, iv, one_mul, o₁]), k j e' c' (by rw [← o', ← mul_assoc, pow_succ', mul_left_comm]), et]
  have on : ∀ (φ : O →* ℂ_[p]) (e : FreePowerSeriesRing p h →+* ℂ_[p]) A, Continuous e → φ = e.toMonoidHom.comp χ → φ ≠ 1 → IsActionOnCohomology φ k.1 A → LinearMap.trace _ _ A = e t := fun φ e A c o n1 oA => by
    obtain ⟨B, oB, s, -⟩ := (jm J t δ jt _ e φ c o (by
      by_contra! z
      simp only [isUnit_iff_ne_zero, not_not] at z
      refine n1 (o.trans (MonoidHom.ext fun y => ?_))
      obtain ⟨α, -, w⟩ := f1 y
      simp [sub_eq_iff_eq_add.1 w.symm, z])).2
    rwa [gi_uniq oA oB]
  obtain ⟨e, c, o⟩ := pt φ cφ
  obtain ⟨e', c', o'⟩ := pt (φ * ζ ^ p ^ m) (cφ.mul (pw _ _ cζ))
  exact nt ((on _ e A c o n1 oA).trans ((it _ e e' c c' o o').trans (on _ e' B c' o' n2 oB).symm))
end ProPGrothendieck.IR.LogKillsPowerClasses
