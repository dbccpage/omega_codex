import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.FlippedTypes.ThetaClass.Defs
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.HeckeSeries.Gauss
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.Adele

noncomputable section
namespace ArtinSoluble.C.Zeta.Flip.ThetaClass
open NumberField IsDedekindDomain Filter Topology Matrix
open Z.K hiding Pl emb psi
variable {k F n : Type} [Field k] [NumberField k] [Field F] [NumberField F] [Algebra k F] [Fintype n] [DecidableEq n]
  (β : Module.Basis n k F) (b : (Af k)ˣ)
  (P S : Set (Pl k))
open Ad (ev val)

abbrev big : Filter ℕ := atTop.map Nat.factorial

theorem big_ne : ∀ᶠ m in big, m ≠ 0 := eventually_map.2 (.of_forall Nat.factorial_ne_zero)

theorem big_dvd {D : ℕ} (h : D ≠ 0) : ∀ᶠ m in big, D ∣ m := eventually_map.2 ((eventually_ge_atTop D).mono fun _ => Nat.dvd_factorial (by omega))

theorem val_alg (w : Pl k) (x : k) : val w (algebraMap k _ x) = w.valuation k x := Ad.v_alg x

theorem big_adele (a : Af k) : ∀ᶠ m : ℕ in big, ∀ w : Pl k, w.valuation k m * val w a ≤ 1 := by
  obtain ⟨D, D0, h⟩ := exists_subset_box (isCompact_singleton (x := fun _ : Unit => a))
  exact (big_dvd D0).mono fun m d w => (mul_le_mul' (HeckeSeries₂.val_dvd w d)
    ((congrArg _ (sub_zero a)).ge.trans (Ad.mem_box.1 (h rfl) () w trivial))).trans (by simp [D0])

theorem big_int (a : k) : ∀ᶠ m : ℕ in big, ∀ w : Pl k, w.valuation k m * w.valuation k a ≤ 1 := by
  filter_upwards [big_adele (algebraMap k (Af k) a)] with m h w
  rw [← val_alg w a]; exact h w

theorem val_mono {v : Pl F} {x y : k} (h : (v.under (𝓞 k)).valuation k x ≤ (v.under (𝓞 k)).valuation k y) :
    v.valuation F (algebraMap k F x) ≤ v.valuation F (algebraMap k F y) := by
  have : v.asIdeal.LiesOver (v.under (𝓞 k)).asIdeal := ⟨rfl⟩
  simp only [← HeightOneSpectrum.valuation_liesOver F (v.under (𝓞 k)) v]; gcongr

variable (F) in
theorem exists_over (w : Pl k) : ∃ v : Pl F, v.under (𝓞 k) = w := by
  obtain ⟨Q, m, h⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 F) w.asIdeal
  exact ⟨⟨Q, m.isPrime, Ideal.ne_bot_of_liesOver_of_ne_bot w.ne_bot Q⟩, HeightOneSpectrum.ext h.over.symm⟩

theorem val_coordinate_eq (w : Pl k) (x i) : val w (scaledAdelicCoordinates β b x i) = val w b.1 * w.valuation k (β.repr x i) := by
  rw [← val_alg, ← map_mul]; rfl

theorem valuation_le_of_coordinate_le {M : ℕ} (M0 : M ≠ 0) : ∀ᶠ m : ℕ in big, ∀ (v : Pl F) x,
    (∀ i, val (v.under (𝓞 k)) (scaledAdelicCoordinates β b x i) ≤ (v.under (𝓞 k)).valuation k m) → v.valuation F x ≤ v.valuation F M := by
  obtain ⟨D, D0, hb, hβ⟩ := (big_ne.and ((big_adele b⁻¹.1).and (eventually_all.2 fun i => big_int (β i)))).exists
  filter_upwards [big_dvd (mul_ne_zero (mul_ne_zero M0 D0) D0)] with m d v x h
  rw [← β.sum_repr x]
  refine Valuation.map_sum_le _ fun i _ => ?_
  have := mul_le_mul_left ((h i).trans (HeckeSeries₂.val_dvd _ d)) (val (v.under (𝓞 k)) b⁻¹.1)
  rw [val_coordinate_eq, mul_right_comm, ← map_mul, b.mul_inv, map_one, one_mul, Nat.cast_mul, map_mul, mul_assoc] at this
  rw [Algebra.smul_def, map_mul]
  refine (mul_le_mul_left (val_mono (this.trans (mul_le_of_le_one_right' (hb _)))) _).trans ?_
  rw [map_natCast, Nat.cast_mul, map_mul, mul_assoc]; exact mul_le_of_le_one_right' (hβ i v)

theorem val_trace {w : Pl k} {x : F} (h : ∀ v : Pl F, v.under (𝓞 k) = w → v.valuation F x ≤ 1) : w.valuation k (Algebra.trace k F x) ≤ 1 := by
  classical
  obtain ⟨l, l0, lt⟩ := HeckeSeries₂.exists_nat_lt w
  obtain ⟨N, N0, d, int⟩ := (big_ne.and ((big_dvd l0.ne').and (big_int x))).exists
  obtain ⟨s, hs⟩ := HeckeSeries₂.chinese_remainder_valuation (Nat.cast_ne_zero.2 N0 : (N : k) ≠ 0) (Pi.single w 1)
  have s1 : w.valuation k s = w.valuation k 1 := Valuation.map_eq_of_sub_lt _ (by simpa using ((hs w).trans (HeckeSeries₂.val_dvd w d)).trans_lt lt)
  obtain ⟨y, e⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one (R := 𝓞 F) F ((s : k) • x) fun v => by
    rw [Algebra.smul_def, map_mul]
    by_cases e : v.under (𝓞 k) = w
    · exact mul_le_one' (by subst e; simpa using val_mono (k := k) (v := v) s1.le) (h v e)
    · exact (mul_le_mul_left (val_mono (y := (N : k)) (by simpa [e] using hs (v.under (𝓞 k)))) _).trans (by simpa using int v)
  have : w.valuation k (Algebra.trace k F (algebraMap _ F y)) ≤ 1 := HeckeSeries₂.val_int w ⟨_, Algebra.isIntegral_trace y.2⟩
  rwa [e, map_smul, smul_eq_mul, map_mul, s1, map_one, one_mul] at this

theorem exists_coordinate_val_le {M : ℕ} (M0 : M ≠ 0) : ∃ r : k, r ≠ 0 ∧ ∀ (w : Pl k) x, (∀ v : Pl F, v.under (𝓞 k) = w → v.valuation F (M * x) ≤ 1) →
    ∀ i, val w (scaledAdelicCoordinates β b x i) ≤ w.valuation k r := by
  obtain ⟨D, D0, hb, hβ⟩ := (big_ne.and ((big_adele b.1).and (eventually_all.2 fun i => big_int (β.traceDual i / M)))).exists
  refine ⟨1 / (D * D), by simpa, fun w x h i => ?_⟩
  have := val_trace (w := w) (x := (D : k) • (x * β.traceDual i)) fun v e => le_of_eq_of_le (by
    rw [← map_mul, ← map_mul, Algebra.smul_def, map_natCast]; congr 1; field_simp) (mul_le_one' (h v e) (hβ i v))
  have e : β.repr x i = Algebra.trace k F (x * β.traceDual i) := by simpa using β.traceDual.traceDual_repr_apply x i
  rw [val_coordinate_eq, map_div₀, le_div_iff₀' (by simpa [zero_lt_iff]), map_mul, mul_mul_mul_comm, map_one]
  exact mul_le_one' (hb w) (by simpa [e] using this)

theorem denseRange_coordinates : DenseRange (scaledAdelicCoordinates β b) :=
  ((MulAction.surjective (α := (Af k)ˣ) (β := n → Af k) b).denseRange.comp Ad.dense_diag (continuous_const_smul b)).mono
    (Set.range_subset_iff.2 (β.equivFun.surjective.forall.2 fun x => ⟨x, rfl⟩))

theorem exists_open (w : Pl k) : ∃ Z : TopologicalSpace.CompactOpens (n → w.adicCompletion k), 0 ∉ Z ∧
    (∀ γ : (𝓞 F)ˣ, ∀ x ∈ Z, (Algebra.leftMulMatrix β γ).map (algebraMap k _) *ᵥ x ∈ Z) ∧
    ∀ᶠ M : ℕ in big, ∀ x, (∀ v ∈ ov F {w}, v.valuation F x = 1) → ∀ y : n → w.adicCompletion k,
      (∀ i, Valued.v (y i - ev w (scaledAdelicCoordinates β b x i)) ≤ w.valuation k M) → y ∈ Z := by
  let c (x : F) (i : n) : w.adicCompletion k := ev w b.1 * algebraMap k _ (β.repr x i)
  have dense : DenseRange c := (DenseRange.piMap fun _ : n => (mul_left_surjective₀ (b.isUnit.map (ev w)).ne_zero).denseRange.comp
    (w.denseRange_algebraMap k) (continuous_const_mul _)).mono (Set.range_subset_iff.2 (β.equivFun.surjective.forall.2 fun x => ⟨x, rfl⟩))
  obtain ⟨l, l0, lt⟩ := HeckeSeries₂.exists_nat_lt w
  obtain ⟨M, M0, small⟩ := (big_ne.and (valuation_le_of_coordinate_le β b l0.ne')).exists
  obtain ⟨r, -, bd⟩ := exists_coordinate_val_le β b one_ne_zero
  let U := {x | ∀ v ∈ ov F {w}, v.valuation F x = 1}
  let N (z : n → w.adicCompletion k) := {y : n → _ | ∀ i, Valued.v (y i - z i) ≤ w.valuation k M}
  have op (z) : IsOpen (N z) := by
    simp only [N, Set.setOf_forall]
    exact isOpen_iInter_of_finite fun i => (Ad.isClopen_v w (Nat.cast_ne_zero.2 M0)).2.preimage (f := fun y : n → w.adicCompletion k => y i - z i) (by fun_prop)
  have stay {x y} (h : x ∈ U) (m : c y ∈ N (c x)) : y ∈ U := fun v (e : _ = w) => by
    have : v.asIdeal.LiesOver w.asIdeal := ⟨congrArg (·.asIdeal) e.symm⟩
    refine (Valuation.map_eq_of_sub_lt _ (((small v _ (by rw [e, map_sub]; exact m)).trans_lt ?_).trans_eq (h v e).symm)).trans (h v e)
    have := (v.valuation_lt_one_iff_mem (K := F) _).2 (this.over.le ((w.valuation_lt_one_iff_mem (K := k) l).1 lt))
    simpa using this
  have sub {x} (h : x ∈ U) : N (c x) ⊆ closure (c '' U) := Ad.of_dense dense (op _) isClosed_closure fun y m => subset_closure ⟨y, stay h m, rfl⟩
  have near {z} (h : z ∈ closure (c '' U)) : ∃ x ∈ U, z ∈ N (c x) := by
    obtain ⟨_, m, x, u, rfl⟩ := mem_closure_iff.1 h _ (op z) (by simp [N])
    exact ⟨x, u, fun i => (Valuation.map_sub_swap ..).trans_le (m i)⟩
  refine ⟨⟨⟨closure (c '' U), ?_⟩, isOpen_iff_forall_mem_open.2 fun z h => (near h).elim fun x m => ⟨_, sub m.1, op _, m.2⟩⟩, fun h => ?_,
    fun γ z h => map_mem_closure (continuous_const.matrix_mulVec continuous_id) h ?_,
    (big_dvd M0).mono fun m d x u y h => sub u fun i => (h i).trans (HeckeSeries₂.val_dvd w d)⟩
  · refine ((isCompact_box (0 : n → Af k) r).image (f := fun y i => ev w (y i))
      (continuous_pi fun i => (RestrictedProduct.continuous_eval w).comp (continuous_apply i))).closure_of_subset ?_
    rintro _ ⟨x, u, rfl⟩
    refine ⟨idem {w} • scaledAdelicCoordinates β b x + idem {w}ᶜ • 0, Ad.glue_mem.2 ⟨Ad.mem_box.2 ?_, Ad.mem_box_self _ _⟩, funext fun i => ?_⟩
    · rintro i _ rfl; rw [Pi.zero_apply, sub_zero]; exact bd _ x (fun v e => by simp [u v e]) i
    · simp [Ad.ev_idem]; rfl
  · obtain ⟨x, u, m⟩ := near h
    obtain ⟨v, e⟩ := exists_over F w
    simpa using stay (y := 0) u (by rwa [show c 0 = 0 from funext (by simp [c])]) v e
  · rintro _ ⟨x, u, rfl⟩
    refine ⟨γ * x, fun v m => ?_, funext fun i => ?_⟩
    · rw [map_mul, u v m, mul_one]; exact (v.valuation_eq_one_iff_notMem (K := F)).2 (v.asIdeal.notMem_of_isUnit γ.isUnit)
    · simp only [c, ← Algebra.leftMulMatrix_mulVec_repr, mulVec, dotProduct, map_sum, map_mul (algebraMap k _), Finset.mul_sum, map_apply, id]
      exact Finset.sum_congr rfl fun _ _ => mul_left_comm ..

open Classical

theorem ev_mixedCoordinates (w : Pl k) (z i) : ev w (cd β b P z i) = ev w (if w ∈ P then scaledAdelicCoordinates β.traceDual b z.2 i else scaledAdelicCoordinates β b⁻¹ z.1 i) := by
  by_cases h : w ∈ P <;> simp [cd, Ad.ev_idem, h]

theorem mem_box {x y : n → Af k} {m : k} : y ∈ box S x m ↔ ∀ w ∈ S, ∀ i, Valued.v (ev w (y i) - ev w (x i)) ≤ w.valuation k m :=
  ⟨fun h w m i => h i w m, fun h i w m => h w m i⟩

theorem denseRange_coordinates_places : DenseRange (cd β b P) := fun x => (mem_closure_iff_nhds_basis (hasBasis_box x)).2 fun m m0 => by
  obtain ⟨y, h⟩ := (denseRange_coordinates β b⁻¹).mem_nhds ((hasBasis_box x).mem_of_mem m0)
  obtain ⟨y', h'⟩ := (denseRange_coordinates β.traceDual b).mem_nhds ((hasBasis_box x).mem_of_mem m0)
  refine ⟨_, ⟨(y, y'), rfl⟩, ?_⟩
  rw [mem_box] at h h' ⊢
  intro w s i; rw [ev_mixedCoordinates]; split_ifs; exacts [h' w s i, h w s i]

def sl (z : F × F) (v : Pl F) : F := if v.under (𝓞 k) ∈ P then z.2 else z.1

def Cong (M : ℕ) (z z' : F × F) : Prop := ∀ v ∈ ov F S, v.valuation F (sl P z v - sl P z' v) ≤ v.valuation F M

def Bdd {R : Type} [Zero R] (g : F × F → R) : Prop := ∃ M : ℕ, M ≠ 0 ∧ ∀ z, g z ≠ 0 → ∀ v ∈ ov F S, v.valuation F (M * sl P z v) ≤ 1

theorem cong_of_box {M : ℕ} (M0 : M ≠ 0) : ∀ᶠ m : ℕ in big, ∀ z z', cd β b P z ∈ box S (cd β b P z') (m : k) → Cong P S M z z' := by
  filter_upwards [valuation_le_of_coordinate_le β b⁻¹ M0, valuation_le_of_coordinate_le β.traceDual b M0] with m h h' z z' mem v s
  have := (mem_box S).1 mem _ s
  simp only [ev_mixedCoordinates, sl] at this ⊢
  split_ifs at this ⊢
  exacts [h' v _ (by rw [map_sub]; exact this), h v _ (by rw [map_sub]; exact this)]

variable {P S}

theorem Bdd.box {R : Type} [Zero R] {g : F × F → R} (h : Bdd P S g) : ∃ r : k, r ≠ 0 ∧ ∀ z, g z ≠ 0 → cd β b P z ∈ box S 0 r := by
  obtain ⟨M, M0, h⟩ := h
  obtain ⟨r, -, a⟩ := exists_coordinate_val_le β b⁻¹ M0
  obtain ⟨r', -, a'⟩ := exists_coordinate_val_le β.traceDual b M0
  obtain ⟨D, D0, l, l'⟩ := (big_ne.and ((big_int r).and (big_int r'))).exists
  refine ⟨1 / D, by simpa, fun z n => (mem_box S).2 fun w s i => ?_⟩
  rw [Pi.zero_apply, map_zero, sub_zero, ev_mixedCoordinates, map_div₀, le_div_iff₀' (by simpa [zero_lt_iff]), map_one]
  have (v : Pl F) (e : v.under (𝓞 k) = w) := h z n v (show _ ∈ S from e ▸ s)
  split_ifs with m
  · exact (mul_le_mul_right (a' w _ (fun v e => by simpa [sl, e, m] using this v e) i) _).trans (l' w)
  · exact (mul_le_mul_right (a w _ (fun v e => by simpa [sl, e, m] using this v e) i) _).trans (l w)

theorem mk_eq {x y : n → Af k} {m : k} : y ∈ box S x m ↔ (y : _ ⧸ Ad.boxGrp n S m) = x :=
  Ad.sub_mem_box.symm.trans (QuotientAddGroup.eq_iff_sub_mem (N := Ad.boxGrp n S m)).symm

theorem Bdd.decomp {g : F × F → ℂ} (h : Bdd P S g) {M : ℕ} (M0 : M ≠ 0) (per : ∀ z z', Cong P S M z z' → g z = g z') :
    ∀ᶠ m : ℕ in big, ∃ s : Finset (F × F), (∀ q ∈ s, g q ≠ 0) ∧
      ∀ z, ∑ q : s, (if cd β b P z ∈ Z.K.box S (cd β b P q) (m : k) then g q else 0) = g z := by
  obtain ⟨r, -, bd⟩ := h.box β b
  filter_upwards [big_ne, cong_of_box β b P S M0] with m m0 cg
  have := QuotientAddGroup.discreteTopology (N := Ad.boxGrp n S (m : k)) (isClopen_box S 0 (Nat.cast_ne_zero.2 m0)).2
  obtain ⟨s, sub, bij⟩ := Set.exists_subset_bijOn {z | g z ≠ 0} fun z => (cd β b P z : _ ⧸ Ad.boxGrp n S (m : k))
  have fin : s.Finite := by
    refine bij.finite_iff_finite.2 (((isCompact_box (0 : n → Af k) r).image
      (QuotientAddGroup.continuous_mk (N := Ad.boxGrp n S (m : k)))).finite_of_discrete.subset ?_)
    rintro _ ⟨z, h, rfl⟩
    replace h := bd z h
    dsimp only; generalize cd β b P z = y at h
    refine ⟨idem S • y + idem Sᶜ • 0, Ad.glue_mem.2 ⟨h, Ad.mem_box_self _ _⟩, ?_⟩
    rw [← mk_eq, mem_box]; intro w s i; simp [Ad.ev_idem, s]
  obtain ⟨s, rfl⟩ := fin.exists_finset_coe
  simp only [mk_eq] at cg ⊢
  obtain ⟨π, hπ⟩ : ∃ π : F × F → _, ∀ z, (cd β b P z : _ ⧸ Ad.boxGrp n S (m : k)) = π z := ⟨_, fun _ => rfl⟩
  simp only [hπ] at cg bij ⊢
  refine ⟨s, sub, fun z => ?_⟩
  by_cases n : g z = 0
  · rw [n]; exact Finset.sum_eq_zero fun q _ => ite_eq_right_iff.2 fun k => (per _ _ (cg _ _ k)).symm.trans n
  obtain ⟨q, mem, e⟩ := bij.surjOn ⟨z, n, rfl⟩
  rw [Fintype.sum_eq_single ⟨q, mem⟩ fun (t : s) n => if_neg fun k => n (Subtype.ext (bij.injOn t.2 mem (e.trans k).symm)),
    if_pos e.symm]
  exact (per _ _ (cg _ _ e.symm)).symm

variable {R : Type} [NormedField R] [CompleteSpace R]

theorem exists_continuous {f : F × F → R} (h : ∀ ε > 0, ∃ M ≠ 0, ∀ z z', Cong P S M z z' → ‖f z - f z'‖ ≤ ε) :
    ∃ g : C(n → Af k, R), g ∘ cd β b P = f := by
  have ne (x) : ((𝓝 x).comap (cd β b P)).NeBot := comap_neBot fun _ => (denseRange_coordinates_places β b P).mem_nhds
  have osc (x) (ε) (pos : 0 < ε) : ∃ U, IsOpen U ∧ x ∈ U ∧ ∀ z z', cd β b P z ∈ U → cd β b P z' ∈ U → dist (f z) (f z') ≤ ε := by
    obtain ⟨M, M0, h⟩ := h ε pos
    obtain ⟨m, m0, cg⟩ := (big_ne.and (cong_of_box β b P S M0)).exists
    exact ⟨_, (isClopen_box S x (Nat.cast_ne_zero.2 m0)).2, Ad.mem_box_self _ _, fun z z' a c =>
      (dist_eq_norm ..).trans_le (h _ _ (cg _ _ (mk_eq.2 ((mk_eq.1 a).trans (mk_eq.1 c).symm))))⟩
  choose g lim using fun x => cauchy_map_iff_exists_tendsto (l := (𝓝 x).comap (cd β b P)) (f := f).1 <|
    Metric.uniformity_basis_dist_le.cauchy_iff.2 ⟨inferInstance, fun ε pos => (osc x ε pos).elim fun U ⟨o, m, k⟩ =>
      ⟨_, image_mem_map (preimage_mem_comap (o.mem_nhds m)), by rintro _ ⟨z, a, rfl⟩ _ ⟨z', c, rfl⟩; exact k z z' a c⟩⟩
  refine ⟨⟨g, continuous_iff_continuousAt.2 fun x => Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun ε pos => ?_⟩,
    funext fun z => tendsto_nhds_unique ((lim _).mono_left (tendsto_pure_nhds _ z).le_comap) (tendsto_pure_nhds f z)⟩
  obtain ⟨U, o, m, k⟩ := osc x ε pos
  filter_upwards [o.mem_nhds m] with y m'
  exact le_of_tendsto ((lim y).dist tendsto_const_nhds) (((o.eventually_mem m').comap _).mono fun z a =>
    le_of_tendsto (tendsto_const_nhds.dist (lim x)) (((o.eventually_mem m).comap _).mono fun z' => k z z' a))

variable (P S R) in
theorem exists_ext : ∃ E : (F × F → R) →ₗ[R] (n → Af k) → R, ∀ f, Bdd P S f → (∀ ε > 0, ∃ M ≠ 0, ∀ z z', Cong P S M z z' → ‖f z - f z'‖ ≤ ε) →
    Continuous (E f) ∧ HasCompactSupport (E f) ∧ (∀ z, E f (cd β b P z) = if cd β b P z ∈ box Sᶜ 0 1 then f z else 0) ∧
      ∀ C : Set R, IsClosed C → 0 ∈ C → (∀ z, f z ∈ C) → ∀ x, E f x ∈ C := by
  obtain ⟨E, inv⟩ := (LinearMap.funLeft R R (cd β b P) ∘ₗ ContinuousMap.coeFnLinearMap R).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 fun f g e => DFunLike.ext' ((denseRange_coordinates_places β b P).equalizer f.2 g.2 e))
  refine ⟨⟨⟨fun f => (box Sᶜ 0 1).indicator (E f), by simp [Set.indicator_add']⟩, fun _ _ => funext (by simp [Set.indicator_apply])⟩, fun f bd h => ?_⟩
  obtain ⟨g, rfl⟩ := exists_continuous β b h
  obtain ⟨r, r0, bd⟩ := bd.box β b
  simp only [LinearMap.coe_mk, AddHom.coe_mk, show E (g ∘ cd β b P) = g from LinearMap.congr_fun inv g]
  refine ⟨(isClopen_box _ _ one_ne_zero).continuous_indicator g.2, ?_, fun _ => rfl, fun C c z m x =>
    ite_mem.2 ⟨fun _ => (denseRange_coordinates_places β b P).induction_on x (c.preimage g.2) m, fun _ => z⟩⟩
  refine .of_support_subset_isCompact ((isCompact_box 0 r).add (isCompact_box 0 1)) fun x m => ?_
  rw [Set.support_indicator] at m
  exact ⟨idem S • x + idem Sᶜ • 0, Ad.glue_mem.2 ⟨Ad.of_dense (denseRange_coordinates_places β b P) g.2.isOpen_support (isClopen_box S 0 r0).1 bd m.2, Ad.mem_box_self _ _⟩,
    idem S • 0 + idem Sᶜ • x, Ad.glue_mem.2 ⟨Ad.mem_box_self _ _, m.1⟩, funext fun i => Ad.ev_ext fun w => by by_cases h : w ∈ S <;> simp [Ad.ev_idem, h]⟩

end ArtinSoluble.C.Zeta.Flip.ThetaClass
