import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.WeightsOfLogarithms.CommonKernel.Normalizer
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.WeightsOfLogarithms.Weights.LogarithmWeights
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.WeightsOfLogarithms.Planes.LongWords
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.WeightsOfLogarithms.CommonKernel.Commutators

noncomputable section
namespace ProPGrothendieck.SO.F
open Filter Topology Matrix Module ProPGrothendieck.VirtuallySolubleAction ProPGrothendieck.MarkedExtensions₂.B ProPGrothendieck.SO.C
open ProPGrothendieck.SurfaceActionWeightCriterion (ClosedProPSurfaceGroup Ac)
open ProPGrothendieck.SurfaceGroupOuterActions (bc)
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open ProPGrothendieck.HyperbolicCurves (lg)
variable {p : ℕ} [Fact p.Prime] {Y : ClosedProPSurfaceGroup p} {Z : Ac Y} {O : Subgroup Y.Q} {n : ℕ} {ρ : Z.E →* Matrix (Fin n) (Fin n) ℚ_[p]} {φ : Fin n → Y.Q → ℚ_[p]}
variable (O ρ φ) in
def layerInCoordinates : Prop := IsVirtuallyOuterModule ρ ∧ LinearIndependent ℚ_[p] φ ∧ (∀ l : Y.Q → ℂ_[p], IsZeroExtendedHom O l ↔ ∃ x, lgF φ x = l) ∧ ∀ e (x : _ → ℂ_[p]),
  lgF φ (bc (ρ e⁻¹) *ᵥ x) = lgF φ x ∘ Z.κ e ∧ (HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ (Z.κ e⁻¹) → lgF φ (lm p (bc (ρ e⁻¹)) *ᵥ x) = lg (Z.κ e) (lgF φ x))
variable (φ) in
def isMatrixOfOperator (T : End ℂ_[p] (Y.Q → ℂ_[p])) (B : Matrix (Fin n) (Fin n) ℂ_[p]) : Prop := ∀ x, T (lgF φ x) = lgF φ (B *ᵥ x)
section
variable {S T : End ℂ_[p] (Y.Q → ℂ_[p])} {A B : Matrix (Fin n) (Fin n) ℂ_[p]}
theorem isMatrixOfOperator.one : isMatrixOfOperator φ 1 1 := fun x => by simp
theorem isMatrixOfOperator.sub (a : isMatrixOfOperator φ S A) (b : isMatrixOfOperator φ T B) : isMatrixOfOperator φ (S - T) (A - B) := fun x => by simp [a x, b x, sub_mulVec]
theorem isMatrixOfOperator.smul (c : ℂ_[p]) (a : isMatrixOfOperator φ S A) : isMatrixOfOperator φ (c • S) (c • A) := fun x => by simp [a x, smul_mulVec]
theorem isMatrixOfOperator.mul (a : isMatrixOfOperator φ S A) (b : isMatrixOfOperator φ T B) : isMatrixOfOperator φ (S * T) (A * B) := fun x => by simp [a _, b x]
theorem isMatrixOfOperator.pow (a : isMatrixOfOperator φ S A) (m : ℕ) : isMatrixOfOperator φ (S ^ m) (A ^ m) := m.rec (by simpa using isMatrixOfOperator.one) fun m q => by rw [pow_succ, pow_succ]; exact q.mul a
theorem isMatrixOfOperator.sum {ι : Type} (s : Finset ι) {S : ι → End ℂ_[p] (Y.Q → ℂ_[p])} {A : ι → Matrix (Fin n) (Fin n) ℂ_[p]} (a : ∀ i ∈ s, isMatrixOfOperator φ (S i) (A i)) : isMatrixOfOperator φ (∑ i ∈ s, S i) (∑ i ∈ s, A i) := fun x => by
  rw [LinearMap.sum_apply, Matrix.sum_mulVec, map_sum]; exact Finset.sum_congr rfl fun i m => a i m x
end
theorem f1_b0 {A : Matrix (Fin n) (Fin n) ℚ_[p]} (h : bc A = 0) : A = 0 := map_injective (algebraMap ℚ_[p] ℂ_[p]).injective (h.trans (by simp))
theorem relIndex_zpowers_ne_zero_of_pow_mem {G : Type} [Group G] {k : G} {H : Subgroup G} {r : ℕ} (r0 : r ≠ 0) (m : k ^ r ∈ H) : H.relIndex (.zpowers k) ≠ 0 := by
  rw [← Subgroup.range_zpowersHom, ← Subgroup.index_comap]
  refine ne_zero_of_dvd_ne_zero ?_ (Subgroup.index_dvd_of_le (H := AddSubgroup.toSubgroup (AddSubgroup.zmultiples (r : ℤ))) fun x a => ?_)
  · rw [AddSubgroup.index_toSubgroup, Int.index_zmultiples]; simpa using r0
  · obtain ⟨z, a⟩ := a
    show k ^ x.toAdd ∈ H
    rw [← show z • (r : ℤ) = x.toAdd from a, smul_eq_mul, mul_comm, _root_.zpow_mul, _root_.zpow_natCast]
    exact zpow_mem m z
theorem f1_ap (μ : ℤ_[p]) : Tendsto (fun i => (μ.appr i : ℚ_[p])) atTop (𝓝 μ) := by
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) (fun i => ?_) (tendsto_pow_atTop_nhds_zero_of_lt_one (inv_prime_pos_and_le_half (p := p)).1.le ((inv_prime_pos_and_le_half (p := p)).2.1.trans_lt (by norm_num))))
  have := (PadicInt.norm_le_pow_iff_mem_span_pow _ i).2 (PadicInt.appr_spec i μ)
  rw [norm_sub_rev]
  simpa [PadicInt.norm_def] using this
section
variable {M E : Type} [NormedRing M] [NormedAlgebra ℚ_[p] M] [IsUltrametricDist M] [Group E] [TopologicalSpace E] {r : E →* M} (c : Continuous r)
include c
theorem f1_lim {ε ω : E} {A B : M} {μ : ℚ_[p]} {a : ℕ → ℕ} {u : Filter ℕ} [u.NeBot] (t : Tendsto (fun i => ε ^ a i) u (𝓝 ω)) (ta : Tendsto (fun i => (a i : ℚ_[p])) u (𝓝 μ)) (h : laL p (r ε) A) (k : laL p (r ω) B) : B = μ • A := by
  obtain ⟨j, s, s'⟩ := (((tendsto_pow_prime_pow_one_of_isLog h).eventually (eventually_norm_sub_one_le_inv_sq₂ (p := p))).and ((tendsto_pow_prime_pow_one_of_isLog k).eventually (eventually_norm_sub_one_le_inv_sq₂ (p := p)))).exists
  have one : (p : ℝ)⁻¹ ^ 2 ≤ 1 := pow_le_one₀ (inv_prime_pos_and_le_half (p := p)).1.le ((inv_prime_pos_and_le_half (p := p)).2.1.trans (by norm_num))
  have t1 : Tendsto (fun i => r ω ^ p ^ j - (r ε ^ p ^ j) ^ a i) u (𝓝 0) := by
    have := ((((c.tendsto ω).comp t).pow (p ^ j)).const_sub (r ω ^ p ^ j))
    rw [sub_self] at this
    exact this.congr fun i => by simp [← pow_mul, mul_comm]
  have t2 : Tendsto (fun i => p ^ j • B - a i • p ^ j • A - (r ω ^ p ^ j - (r ε ^ p ^ j) ^ a i)) u (𝓝 0) :=
    squeeze_zero_norm (fun i => norm_log_sub_log_sub_le_half s' (norm_pow_sub_one_le₆ s one _) (isLog_pow k _) (isLog_pow (isLog_pow h _) _)) (by simpa using t1.norm.const_mul 2⁻¹)
  have t3 := ((ta.smul_const (p ^ j • A)).const_sub (p ^ j • B)).sub t1
  have := tendsto_nhds_unique t3 (t2.congr fun i => by rw [Nat.cast_smul_eq_nsmul])
  rw [sub_zero, sub_eq_zero, ← Nat.cast_smul_eq_nsmul ℚ_[p], ← Nat.cast_smul_eq_nsmul ℚ_[p], smul_comm] at this
  exact smul_right_injective M (Nat.cast_ne_zero.2 (pow_ne_zero j (Fact.out : p.Prime).ne_zero)) this
theorem f1_tor [IsTopologicalGroup E] [CompactSpace E] [TotallyDisconnectedSpace E] {G : Subgroup E} {x y : E} {B : M} (mx : x ∈ G) (my : y ∈ G) (a : laL p (r x) B) (b : laL p (r y) B)
    (h : ∀ e ∈ G, ∃ A, laL p (r e) A ∧ ∀ g, Commute g B → Commute g A) : ∃ m ≠ 0, r (x⁻¹ * y) ^ m = 1 := by
  obtain ⟨W, w, o, w1⟩ := mem_nhds_iff.1 ((c.tendsto' 1 1 (map_one r)).eventually (eventually_norm_sub_one_le_inv_sq₂ (p := p)))
  obtain ⟨P, hP⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one o w1
  have cm : ∀ e A, Commute (r e) A ↔ r e * A * r e⁻¹ = A := fun e A => ⟨fun q => by rw [q.eq, mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one], fun q => by
    have := congrArg (· * r e) q
    show r e * A = A * r e
    simpa [mul_assoc, ← map_mul] using this⟩
  have sf : ∀ {e}, laL p (r e) B → Commute (r e) B := fun {e} q => (cm e B).2 (tendsto_nhds_unique (by simpa using c6_lc e q : laL p (r e) _) q)
  let T : Subgroup E := ⟨⟨⟨{e | e ∈ G ∧ Commute (r e) B}, fun u v => ⟨mul_mem u.1 v.1, map_mul r _ _ ▸ u.2.mul_left v.2⟩⟩, one_mem G, map_one r ▸ Commute.one_left B⟩,
    fun {e} u => ⟨inv_mem u.1, Commute.units_inv_left (u := r.toHomUnits e) u.2⟩⟩
  let f := r.toHomUnits.subgroupMap T
  have := P.toSubgroup.quotient_finite_of_isOpen P.isOpen'
  have : P.toSubgroup.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have : ((P.toSubgroup.subgroupOf T).map f).FiniteIndex := ⟨ne_zero_of_dvd_ne_zero Subgroup.FiniteIndex.index_ne_zero (Subgroup.index_map_dvd _ (r.toHomUnits.subgroupMap_surjective T))⟩
  have : (Subgroup.center (T.map r.toHomUnits)).FiniteIndex := Subgroup.finiteIndex_of_le (H := (P.toSubgroup.subgroupOf T).map f) (by
    rintro _ ⟨z, mz, rfl⟩
    refine Subgroup.mem_center_iff.2 ?_
    rintro ⟨_, g, mg, rfl⟩
    obtain ⟨A, l, k⟩ := h z z.2.1
    have q := c6_lc g l
    rw [(cm g A).1 (k _ mg.2)] at q
    have := eq_of_isLog_of_norm_sub_one_le (w (hP (P.isNormal'.conj_mem _ mz g))) (w (hP mz)) q l
    rw [map_mul, map_mul] at this
    exact Subtype.ext (Units.ext ((cm g _).2 this).eq))
  obtain ⟨i, hi⟩ := exists_pow_prime_pow_eq_of_isLog a b
  let X := f ⟨x, mx, sf a⟩
  let V := f ⟨y, my, sf b⟩
  have e1 : X ^ p ^ i = V ^ p ^ i := Subtype.ext (Units.ext (by simpa [X, V, f] using hi))
  let θ := MonoidHom.transferCenterPow (T.map r.toHomUnits)
  have e2 : θ ((X⁻¹ * V) ^ p ^ i) = 1 := by rw [map_pow, map_mul, mul_pow, ← map_pow, ← map_pow, inv_pow, e1, ← map_mul, inv_mul_cancel, map_one]
  have e3 : (X⁻¹ * V) ^ (p ^ i * (Subgroup.center (T.map r.toHomUnits)).index) = 1 := by rw [pow_mul]; exact congrArg Subtype.val e2
  refine ⟨p ^ i * (Subgroup.center (T.map r.toHomUnits)).index, mul_ne_zero (pow_ne_zero i (Fact.out : p.Prime).ne_zero) Subgroup.FiniteIndex.index_ne_zero, ?_⟩
  rw [← map_inv, ← map_mul, ← map_pow] at e3
  rw [← map_pow]
  exact congrArg (fun z => z.1.1) e3
end
variable (K : layerInCoordinates O ρ φ)
include K
theorem layerInCoordinates.z {B : Matrix (Fin n) (Fin n) ℂ_[p]} (h : ∀ x, lgF φ (B *ᵥ x) = 0) : B = 0 := toLin'.injective (LinearMap.ext fun x => by rw [toLin'_apply, eq_zero_of_scalarCombination_eq_zero φ K.2.1 (h x)]; simp)
theorem layerInCoordinates.e {T : End ℂ_[p] (Y.Q → ℂ_[p])} {B} (a : isMatrixOfOperator φ T B) (h : EqOnHomology O T 0) : B = 0 := K.z fun x => (a x).symm.trans (h _ ((K.2.2.1 _).2 ⟨x, rfl⟩))
theorem layerInCoordinates.isMatrixOfOperator_pullback (e : Z.E) : isMatrixOfOperator φ (pb (Z.κ e)) (bc (ρ e⁻¹)) := fun x => ((K.2.2.2 e x).1).symm
theorem layerInCoordinates.la {e} (s : HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ (Z.κ e)) : ∃ A : SenTheoryCharts.Mx (Fin n) ℚ_[p], laL p (M := SenTheoryCharts.Mx (Fin n) ℚ_[p]) (ρ e) A ∧ lm p (bc (ρ e)) = bc A ∧ Tendsto (fun i : ℕ => ((p : ℂ_[p]) ^ i)⁻¹ • (bc (ρ e) ^ p ^ i - 1)) atTop (𝓝 (bc A)) :=
  k_lm K.1.1 K.1.2.1 s
theorem layerInCoordinates.pw {e} (s : HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ (Z.κ e)) (m : ℕ) (s' : HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ (Z.κ (e ^ m))) : lm p (bc (ρ (e ^ m))) = (m : ℂ_[p]) • lm p (bc (ρ e)) := by
  obtain ⟨A, a, b, -⟩ := K.la s
  obtain ⟨A', a', b', -⟩ := K.la s'
  rw [map_pow] at a'
  rw [b, b', tendsto_nhds_unique a' (isLog_pow a m), ← Nat.cast_smul_eq_nsmul ℚ_[p]]
  ext i j
  show algebraMap ℚ_[p] ℂ_[p] ((m : ℚ_[p]) * A i j) = (m : ℂ_[p]) * algebraMap _ _ (A i j)
  simp
variable {J : Subgroup Z.E} (hJ : ∀ e ∈ J, HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ (Z.κ e)) {e : Z.E} (m : e ∈ J)
include hJ m
theorem layerInCoordinates.logarithm_eq_matrix_mulVec (x : Fin n → ℂ_[p]) : lg (Z.κ e) (lgF φ x) = lgF φ (lm p (bc (ρ e⁻¹)) *ᵥ x) := ((K.2.2.2 e x).2 (hJ _ (inv_mem m))).symm
theorem layerInCoordinates.ho {l : Y.Q → ℂ_[p]} (h : IsZeroExtendedHom O l) : IsZeroExtendedHom O (lg (Z.κ e) l) := by
  obtain ⟨x, rfl⟩ := (K.2.2.1 l).1 h
  exact (K.2.2.1 _).2 ⟨_, (K.logarithm_eq_matrix_mulVec hJ m x).symm⟩
theorem layerInCoordinates.sm {l : Y.Q → ℂ_[p]} (h : IsZeroExtendedHom O l) (a : ℂ_[p]) : lg (Z.κ e) (a • l) = a • lg (Z.κ e) l := by
  obtain ⟨x, rfl⟩ := (K.2.2.1 l).1 h
  rw [← map_smul, K.logarithm_eq_matrix_mulVec hJ m, K.logarithm_eq_matrix_mulVec hJ m, mulVec_smul, map_smul]
theorem layerInCoordinates.np {l : Y.Q → ℂ_[p]} (h : IsZeroExtendedHom O l) (r : ℕ) : lg (Z.κ e ^ r) l = (r : ℂ_[p]) • lg (Z.κ e) l := by
  obtain ⟨x, rfl⟩ := (K.2.2.1 l).1 h
  rw [← map_pow, K.logarithm_eq_matrix_mulVec hJ (pow_mem m r), K.logarithm_eq_matrix_mulVec hJ m, ← inv_pow, K.pw (hJ _ (inv_mem m)) r (hJ _ (pow_mem (inv_mem m) r)), smul_mulVec, map_smul]
theorem layerInCoordinates.fin (h : ∀ l : Y.Q → ℂ_[p], IsZeroExtendedHom O l → lg (Z.κ e) l = 0) : ∃ r ≠ 0, EqOnHomology O (pb (Z.κ e ^ r)) 1 := by
  obtain ⟨A, a, b, -⟩ := K.la (hJ _ (inv_mem m))
  have z : A = 0 := f1_b0 (b ▸ K.z fun x => (K.logarithm_eq_matrix_mulVec hJ m x).symm.trans (h _ ((K.2.2.1 _).2 ⟨x, rfl⟩)))
  obtain ⟨i, hi⟩ := exists_pow_prime_pow_eq_of_isLog (z ▸ a) log_one_eq_zero
  refine ⟨p ^ i, pow_ne_zero _ (Fact.out : p.Prime).ne_zero, fun l hl => ?_⟩
  obtain ⟨x, rfl⟩ := (K.2.2.1 l).1 hl
  rw [← map_pow, K.isMatrixOfOperator_pullback, ← inv_pow, map_pow, show ρ e⁻¹ ^ p ^ i = 1 from hi.trans (one_pow _)]
  simp
theorem layerInCoordinates.Lgm {r : ℕ} {N} (g : IsUnipotentLogarithm O (Z.κ e ^ r) N) : isMatrixOfOperator φ N ((r : ℂ_[p]) • lm p (bc (ρ e⁻¹))) := by
  obtain ⟨d, z, rfl⟩ := g
  have q := (map_pow Z.κ e r ▸ K.isMatrixOfOperator_pullback (e ^ r)).sub isMatrixOfOperator.one
  have s := hJ _ (inv_mem (pow_mem m r))
  obtain ⟨A, -, b, t⟩ := K.la s
  have := tendsto_nhds_unique t (t4_log (K := ℂ_[p]) (Fact.out : p.Prime).ne_zero (by rw [← map_natCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap']; exact Padic.norm_p_lt_one) (K.e (q.pow d) z))
  rw [← K.pw (hJ _ (inv_mem m)) r (hJ _ (pow_mem (inv_mem m) r)), inv_pow, b, this]
  exact isMatrixOfOperator.sum _ fun i _ => (q.pow (i + 1)).smul _
theorem layerInCoordinates.Lgv {r : ℕ} {N} (g : IsUnipotentLogarithm O (Z.κ e ^ r) N) {l : Y.Q → ℂ_[p]} (h : IsZeroExtendedHom O l) : N l = (r : ℂ_[p]) • lg (Z.κ e) l := by
  obtain ⟨x, rfl⟩ := (K.2.2.1 l).1 h
  rw [K.Lgm hJ m g x, K.logarithm_eq_matrix_mulVec hJ m, smul_mulVec, map_smul]
theorem layerInCoordinates.fx {t : Y.Q} (h : ∀ l : Y.Q → ℂ_[p], IsZeroExtendedHom O l → lg (Z.κ e) l t = 0) : ∃ r ≠ 0, ∀ l : Y.Q → ℂ_[p], IsZeroExtendedHom O l → l ((Z.κ e ^ (r : ℕ)) t) = l t := by
  obtain ⟨A, a, b, -⟩ := K.la (hJ _ (inv_mem m))
  let N : Matrix (Fin n) (Fin n) ℚ_[p] := .of fun _ j => φ j t
  have ev : ∀ (x : Fin n → ℂ_[p]) i, (bc N *ᵥ x) i = lgF φ x t := fun x i => by simp [N, scalarCombination_apply, mulVec, dotProduct, mul_comm]
  have z : N * (show Matrix (Fin n) (Fin n) ℚ_[p] from A) = 0 := f1_b0 (toLin'.injective (LinearMap.ext fun x => funext fun i => by
    have := h _ ((K.2.2.1 _).2 ⟨x, rfl⟩)
    rw [K.logarithm_eq_matrix_mulVec hJ m, b, ← ev _ i, mulVec_mulVec] at this
    rw [toLin'_apply, bc, Matrix.map_mul, map_zero]; exact this))
  obtain ⟨i, hi⟩ := exists_intertwine_pow_of_intertwine_log (M := SenTheoryCharts.Mx (Fin n) ℚ_[p]) (N := N) a log_one_eq_zero (z.trans (zero_mul N).symm)
  replace hi : N * ρ e⁻¹ ^ p ^ i = N := hi.trans (by rw [one_pow]; exact one_mul (show SenTheoryCharts.Mx (Fin n) ℚ_[p] from N))
  refine ⟨p ^ i, pow_ne_zero _ (Fact.out : p.Prime).ne_zero, fun l hl => ?_⟩
  obtain ⟨x, rfl⟩ := (K.2.2.1 l).1 hl
  rcases n with _ | n
  · simp [scalarCombination_apply]
  have := congrFun (K.2.2.2 (e ^ p ^ i) x).1 t
  rw [← ev _ 0, mulVec_mulVec, bc, bc, ← Matrix.map_mul, ← inv_pow, map_pow, hi, ev, map_pow] at this
  exact this.symm
omit K hJ m
theorem log_apply_eq_zero_of_forms_fixed {k : MulAut Y.Q} {t : Y.Q} (o : IsOpenCharacteristicSubgroup O) (c : Continuous k) (h : ∀ l : Y.Q → ℂ_[p], IsZeroExtendedHom O l → l (k t) = l t) {l : Y.Q → ℂ_[p]} (a : IsZeroExtendedHom O l) : lg k l t = 0 := by
  have := fun j => (Ke_and_form_fixed_pow_mul (n := 1) c (by simpa using Ke_of_Cr o c) (by simpa using h) j).2 l a
  simp only [one_mul] at this
  simp only [lg, this, sub_self, mul_zero]
  exact tendsto_const_nhds.limUnder_eq
theorem log_indicator_apply_of_mem {k : MulAut Y.Q} (o : IsOpenCharacteristicSubgroup O) (c : Continuous k) (l : Y.Q → ℂ_[p]) {y} (m : y ∈ O) : lg k ((O : Set Y.Q).indicator l) y = lg k l y := by
  simp only [lg, Set.indicator_of_mem (show y ∈ (O : Set Y.Q) from m), fun j => Set.indicator_of_mem (show (k ^ p ^ j) y ∈ (O : Set Y.Q) from o.2 _ (continuous_coe_pow c _) y m) l]
theorem f1_inj {O' : Subgroup Y.Q} (o : IsOpen (O' : Set Y.Q)) {l : Y.Q → ℂ_[p]} (h : IsZeroExtendedHom O l) (z : ∀ y ∈ O', l y = 0) : l = 0 := funext fun y => by
  by_cases m : y ∈ O
  · have := O'.quotient_finite_of_isOpen o
    obtain ⟨j, j0, -, a⟩ := Subgroup.exists_pow_mem_of_index_ne_zero (H := O') Subgroup.index_ne_zero_of_finite y
    have w : ∀ j : ℕ, l (y ^ j) = j * l y := fun j => j.rec (by simpa using z 1 (one_mem _)) fun j q => by rw [pow_succ, h.2.2 _ (pow_mem m j) _ m, q]; push_cast; ring
    exact (mul_eq_zero.1 ((w j).symm.trans (z _ a))).resolve_left (Nat.cast_ne_zero.2 j0.ne')
  · exact h.2.1 y m
theorem f1_hs {f g : Y.Q → ℂ_[p]} (a : IsZeroExtendedHom O f) (b : IsZeroExtendedHom O g) (c : ℂ_[p]) : IsZeroExtendedHom O (f - c • g) := Ho_of_mem_span (sub_mem (Submodule.subset_span a) (Submodule.smul_mem _ c (Submodule.subset_span b)))
theorem log_inv_mul_mul_eq_comp (s k : MulAut Y.Q) (l : Y.Q → ℂ_[p]) : lg (s⁻¹ * k * s) l = lg k (l ∘ ⇑s⁻¹) ∘ s := funext fun y => by
  have : ∀ j : ℕ, (s⁻¹ * k * s) ^ j = s⁻¹ * k ^ j * s := fun j => by simpa using conj_pow (a := s⁻¹) (b := k) (i := j)
  simp [lg, this]
theorem form_fixed_of_unipotent_of_keeps_line {g : MulAut Y.Q} {t : Y.Q} (o : IsOpenCharacteristicSubgroup O) (c : Continuous g) {N} (u : IsUnipotentLogarithm O g N) (h : ∀ l m : Y.Q → ℤ_[p], IsZeroExtendedHom O l → IsZeroExtendedHom O m → l t * m (g t) = l (g t) * m t) : ∀ f : Y.Q → ℂ_[p], IsZeroExtendedHom O f → f (g t) = f t := by
  obtain ⟨d, x, l, -, b⟩ := exists_surface_generators_dual_basis Y o.1
  by_cases z : ∀ j, l j t = 0
  · have : ∀ f : Y.Q → ℂ_[p], IsZeroExtendedHom O f → f t = 0 := fun f a => by simp [b.2 f a t, z]
    exact fun f a => (this _ (isForm_comp_of_isOpenInvariant a c (Ke_of_Cr o c))).trans (this f a).symm
  obtain ⟨j, z⟩ := not_forall.1 z
  replace z : zC p (l j t) ≠ 0 := fun a => z (zC_injective (a.trans (map_zero _).symm))
  have w : ∀ f : Y.Q → ℂ_[p], IsZeroExtendedHom O f → f (g t) = zC p (l j (g t)) / zC p (l j t) * f t := fun f a => by
    rw [div_mul_eq_mul_div, eq_div_iff z, b.2 f a t, b.2 f a (g t), Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [← mul_assoc, ← map_mul, ← h _ _ (b.1 j).1 (b.1 i).1, map_mul]; ring
  generalize zC p (l j (g t)) / zC p (l j t) = γ at w
  have v : ∀ (i : ℕ) (f : Y.Q → ℂ_[p]), IsZeroExtendedHom O f → ((pb g - 1) ^ i) f t = (γ - 1) ^ i * f t := fun i => i.rec (by simp) fun i q f a => by
    rw [pow_succ, Module.End.mul_apply, q ((pb g - 1) f) (show IsZeroExtendedHom O (f ∘ g - f) by simpa using f1_hs (isForm_comp_of_isOpenInvariant a c (Ke_of_Cr o c)) a 1), pow_succ, mul_assoc, sub_mul, one_mul, ← w f a]; rfl
  obtain ⟨i, u, -⟩ := u
  have := (v i _ (isForm_padicComplex_comp (b.1 j).1)).symm.trans (congrFun (u _ (isForm_padicComplex_comp (b.1 j).1)) t)
  have := sub_eq_zero.1 (eq_zero_of_pow_eq_zero ((mul_eq_zero.1 this).resolve_right z))
  exact fun f a => by rw [w f a, this, one_mul]
end ProPGrothendieck.SO.F
