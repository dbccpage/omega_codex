import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.CocycleClause.SimilitudeLifting
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.IntegralFamilies.IntegralSeries
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.SeriesCocycles.ContinuousExtension

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.A
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions Filter Matrix MvPowerSeries
variable {p : ℕ} [Fact p.Prime] {g : ℕ}
structure PadicRingFiltration (p : ℕ) {A : Type} [Ring A] (F : ℕ → AddSubgroup A) : Prop where
  one : 1 ∈ F 0
  anti : Antitone F
  mul : ∀ {m k x y}, x ∈ F m → y ∈ F k → x * y ∈ F (m + k)
  pp : (p : A) ∈ F 1
section
variable {A : Type} [Ring A] {F : ℕ → AddSubgroup A} (h : PadicRingFiltration p F)
def r1N (m : ℕ) : Subgroup Aˣ where
  carrier := {u | u.1 - 1 ∈ F (m + 1) ∧ u⁻¹.1 ∈ F 0}
  one_mem' := ⟨by simp, by simpa using h.one⟩
  mul_mem' {a b} s t := ⟨by
    convert add_mem (add_mem s.1 t.1) (h.anti (Nat.le_add_right _ _) (h.mul s.1 t.1)) using 1
    push_cast; noncomm_ring, by simpa using h.mul t.2 s.2⟩
  inv_mem' {a} s := ⟨by simpa [sub_mul] using neg_mem (h.mul s.1 s.2), by simpa using add_mem (h.anti (Nat.zero_le _) s.1) h.one⟩
include h
omit [Fact p.Prime] in
theorem r1_geo {x : A} (s : x - 1 ∈ F 1) (n : ℕ) : x ^ n - 1 ∈ F 1 ∧ ∑ i ∈ Finset.range n, x ^ i - n ∈ F 1 := by
  induction n with
  | zero => simp
  | succ n i =>
    refine ⟨?_, ?_⟩
    · convert add_mem (add_mem i.1 s) (h.anti one_le_two (h.mul i.1 s)) using 1
      rw [pow_succ]; noncomm_ring
    · convert add_mem i.2 i.1 using 1
      rw [Finset.sum_range_succ]; push_cast; abel
theorem r1_core {V : Type} [Group V] [TopologicalSpace V] {a b : Fin g → V} (sf : IsProPSurfaceGroup p a b) (α β : Fin g → Aˣ) (r : rel α β = 1)
    (u : ∀ i, (Sum.elim α β i).1 - 1 ∈ F 1 ∧ (Sum.elim α β i)⁻¹.1 ∈ F 0) : (∀ f, (FreeGroup.lift (Sum.elim α β) f).1 - 1 ∈ F 1) ∧
    ∀ (l : A →+ ℂ_[p]) (δ : ℕ → ℝ), Tendsto δ atTop (nhds 0) → (∀ m, ∀ x ∈ F m, ‖l x‖ ≤ δ m) →
      ∃ L : V → ℂ_[p], Continuous L ∧ ∀ f, L (FreeGroup.lift (Sum.elim a b) f) = l (FreeGroup.lift (Sum.elim α β) f).1 := by
  set φ := FreeGroup.lift (Sum.elim α β)
  let N := fun m => (r1N h m).comap φ
  have h0 : N 0 = ⊤ := by
    rw [eq_top_iff, ← FreeGroup.closure_range_of, Subgroup.closure_le]
    rintro _ ⟨i, rfl⟩
    show φ _ ∈ r1N h 0
    rw [FreeGroup.lift_apply_of]; exact u i
  have b1 : ∀ f, (φ f).1 - 1 ∈ F 1 := fun f => (show f ∈ N 0 from h0 ▸ trivial).1
  have b0 : ∀ f, (φ f).1 ∈ F 0 := fun f => by simpa using add_mem (h.anti zero_le_one (b1 f)) h.one
  have m : ∀ n f, f ∈ N n ↔ (φ f).1 - 1 ∈ F (n + 1) := fun n f => ⟨And.left, fun e => ⟨e, map_inv φ f ▸ b0 _⟩⟩
  have : ∀ n, (N n).Normal := fun n => ⟨fun y s x => (m _ _).2 (by
    convert h.mul (h.mul (b0 x) s.1) (b0 x⁻¹) using 1
    · simp
    simp [mul_sub, sub_mul])⟩
  refine ⟨b1, fun l δ d e => PadicSimpsonCocycles.exists_continuous_extension_of_freeGroup (Sum.elim a b) sf N (fun i j o f s => (m _ _).2 (h.anti (Nat.succ_le_succ o) s.1)) (PadicSimpsonCocycles.finite_isPGroup_quotient_of_filtration N h0 (fun n x s y t => (m _ _).2 ?_)
    fun n x s => (m _ _).2 ?_) (fun n => (m _ _).2 ?_) _ δ d fun n x y s => ?_⟩
  · convert h.mul (h.mul (sub_mem (h.mul s.1 (b1 y)) (add_comm 1 (n + 1) ▸ h.mul (b1 y) s.1)) (b0 x⁻¹)) (b0 y⁻¹) using 1
    rw [show ((φ x).1 - 1) * ((φ y).1 - 1) - ((φ y).1 - 1) * ((φ x).1 - 1) = φ x * φ y - φ y * φ x by noncomm_ring]
    simp [sub_mul]
  · rw [map_pow, Units.val_pow_eq_pow_val, ← mul_geom_sum]
    exact h.mul s.1 (by simpa using add_mem (r1_geo h (b1 x) p).2 h.pp)
  · rw [ProSigmaSurfaceGroups.map_surfaceRel, show φ ∘ .of ∘ .inl = α from funext fun i => FreeGroup.lift_apply_of, show φ ∘ .of ∘ .inr = β from funext fun i => FreeGroup.lift_apply_of, r]; simp
  · rw [dist_comm, dist_eq_norm, ← map_sub]
    refine e _ _ (h.anti n.le_succ ?_)
    convert h.mul (b0 x) s.1 using 1
    · simp
    simp [mul_sub]
end
variable {σ n : Type} [Fintype n] [DecidableEq n]
omit [DecidableEq n] in
theorem r1_mul (x y : Matrix n n (PS p σ)) (k l I) {C : ℝ} (c : 0 ≤ C) (h : ∀ m J K, J + K = I → ‖x k m J‖ * ‖y m l K‖ ≤ C) : ‖(x * y) k l I‖ ≤ C := by
  classical
  show ‖coeff I ((x * y) k l)‖ ≤ C
  rw [mul_apply, map_sum]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg c fun m _ => ?_
  rw [coeff_mul]
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg c fun z s => (norm_mul_le _ _).trans (h m _ _ (Finset.HasAntidiagonal.mem_antidiagonal.1 s))
variable (p σ n) in
def coeffBoundedMatrices {δ : ℝ} (d : 0 ≤ δ) (m : ℕ) : AddSubgroup (Matrix n n (PS p σ)) where
  carrier := {x | ∀ k l (I : σ →₀ ℕ), ‖x k l I‖ ≤ δ ^ (m - I.degree)}
  zero_mem' _ _ _ := norm_zero.trans_le (by positivity)
  add_mem' a b k l I := (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (a k l I) (b k l I))
  neg_mem' a k l I := (norm_neg _).trans_le (a k l I)
omit [Fintype n] in
theorem r1_one (k l : n) (I) : ‖(1 : Matrix n n (PS p σ)) k l I‖ ≤ 1 := by
  rw [one_apply]; split_ifs
  exacts [(M.s3O p σ).one_mem I, (M.s3O p σ).zero_mem I]
theorem r1_w {δ : ℝ} (d : 0 ≤ δ) (d1 : δ ≤ 1) (dp : ‖(p : ℂ_[p])‖ ≤ δ) : PadicRingFiltration p (coeffBoundedMatrices p σ n d) where
  one k l I := by simpa using r1_one k l I
  anti _ _ o _ s k l I := (s k l I).trans (pow_le_pow_of_le_one d d1 (Nat.sub_le_sub_right o _))
  mul a b k l I := r1_mul _ _ k l I (by positivity) fun m J K e => (mul_le_mul (a k m J) (b m l K) (norm_nonneg _) (by positivity)).trans (by
    rw [← pow_add, ← e, map_add]; exact pow_le_pow_of_le_one d d1 (by omega))
  pp k l I := by
    rw [← nsmul_one, ← Nat.cast_smul_eq_nsmul ℂ_[p]]
    refine (norm_mul_le (p : ℂ_[p]) _).trans ((mul_le_mul dp (r1_one k l I) (norm_nonneg _) d).trans ?_)
    simpa using pow_le_pow_of_le_one d d1 (Nat.sub_le 1 I.degree)
theorem r1_lim {δ : ℝ} (d : 0 ≤ δ) (d1 : δ < 1) (j : ℕ) : Tendsto (fun m => δ ^ (m - j)) atTop (nhds 0) :=
  (tendsto_pow_atTop_nhds_zero_of_lt_one d d1).comp (tendsto_sub_atTop_nat j)
theorem r1_inv [Finite σ] {δ : ℝ} (d : 0 ≤ δ) (d1 : δ < 1) (dp : ‖(p : ℂ_[p])‖ ≤ δ) (u : GL n (PS p σ)) (h : u.1 - 1 ∈ coeffBoundedMatrices p σ n d 1) : u⁻¹.1 ∈ coeffBoundedMatrices p σ n d 0 := fun k l I => by
  have w := r1_w (σ := σ) (n := n) d d1.le dp
  have q : ∀ N, (1 - u.1) ^ N ∈ coeffBoundedMatrices p σ n d N := fun N => by
    induction N with
    | zero => simpa using w.one
    | succ N i => rw [pow_succ]; exact w.mul i (by simpa using neg_mem h)
  obtain ⟨C, c⟩ := ((Set.finite_univ (α := n)).image2 (fun m K => ‖u⁻¹.1 m l K‖) (Finsupp.finite_of_degree_le I.degree)).bddAbove
  obtain ⟨N, e⟩ := (((r1_lim d d1 I.degree).mul_const C).eventually (gt_mem_nhds (show 0 * C < 1 by simp))).exists
  rw [show u⁻¹.1 = ∑ i ∈ Finset.range N, (1 - u.1) ^ i + (1 - u.1) ^ N * u⁻¹.1 by
    rw [← sub_eq_iff_eq_add, ← one_sub_mul, ← geom_sum_mul_neg]; simp]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (sum_mem (fun i _ => w.anti i.zero_le (q i)) k l I) (r1_mul _ _ k l I (by positivity) fun m J K s => ?_))
  rw [Nat.zero_sub, pow_zero]
  refine (mul_le_mul ((q N k m J).trans (pow_le_pow_of_le_one d d1.le ?_)) (c ⟨m, trivial, K, ?_, rfl⟩) (norm_nonneg _) (by positivity)).trans e.le
  · rw [← s, map_add]; omega
  · simp [← s]
omit [DecidableEq n] in
theorem r1_cm {V : Type} [TopologicalSpace V] {a b : V → Matrix n n (PS p σ)} (h : ∀ k l I, Continuous fun v => a v k l I) (h' : ∀ k l I, Continuous fun v => b v k l I) (k l I) :
    Continuous fun v => (a v * b v) k l I := by
  show Continuous fun v => coeff I ((a v * b v) k l)
  simp only [mul_apply, map_sum]
  exact continuous_finsetSum _ fun m _ => M.mk_cm (h k m) (h' m l) I
omit [Fintype n] [DecidableEq n] in
theorem r1_cl {V : Type} [TopologicalSpace V] {a b : V → Matrix n n (PS p σ)} (h : ∀ k l I, Continuous fun v => a v k l I) (h' : ∀ k l I, Continuous fun v => b v k l I) :
    IsClosed {v | a v = b v} := by
  convert isClosed_iInter fun k => isClosed_iInter fun l => M.mk_cl (h k l) (h' k l)
  simp [Set.ext_iff, ← Matrix.ext_iff]
theorem denseRange_freeGroup_lift_of_isProPSurfaceGroup {V : Type} [Group V] [TopologicalSpace V] [IsTopologicalGroup V] [CompactSpace V] [TotallyDisconnectedSpace V] {a b : Fin g → V} (hP : ProP p V) (sf : IsProPSurfaceGroup p a b) :
    DenseRange (FreeGroup.lift (Sum.elim a b)) := M.mk_dense hP sf (FreeGroup.lift (Sum.elim a b)).range.topologicalClosure (Subgroup.isClosed_topologicalClosure _)
  fun i => subset_closure ⟨.of i, FreeGroup.lift_apply_of⟩
theorem r1_p : ‖(p : ℂ_[p])‖ < 1 := by rw [← map_natCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap']; exact Padic.norm_p_lt_one
theorem r1_main : R1 := by
  intro p _ V _ _ _ _ _ _ g a b hP sf σ n _ _ _ α β r u
  obtain ⟨δ, d1, dp, dd⟩ : ∃ δ < (1 : ℝ), ‖(p : ℂ_[p])‖ ≤ δ ∧ ∀ i k l, ‖((Sum.elim α β i).1 - 1) k l 0‖ ≤ δ :=
    ⟨max ‖(p : ℂ_[p])‖ ‖fun i k l => ((Sum.elim α β i).1 - 1) k l 0‖, max_lt r1_p (by simp only [pi_norm_lt_iff zero_lt_one]; exact fun i k l => (u i k l 0).2), le_max_left _ _,
      fun i k l => le_max_of_le_right ((norm_le_pi_norm (fun l => ((Sum.elim α β i).1 - 1) k l 0) l).trans ((norm_le_pi_norm (fun k l => ((Sum.elim α β i).1 - 1) k l 0) k).trans
        (norm_le_pi_norm (fun i k l => ((Sum.elim α β i).1 - 1) k l 0) i)))⟩
  have d := (norm_nonneg _).trans dp
  have w := r1_w (σ := σ) (n := n) d d1.le dp
  have u1 : ∀ i, (Sum.elim α β i).1 - 1 ∈ coeffBoundedMatrices p σ n d 1 := fun i k l I => by
    obtain rfl | e := eq_or_ne I 0
    · simpa using dd i k l
    rw [Nat.sub_eq_zero_of_le (Nat.pos_of_ne_zero (mt (Finsupp.degree_eq_zero_iff I).1 e))]
    simpa using sub_mem (S := AddSubgroup _) (H := coeffBoundedMatrices p σ n d 0) (fun k l I => by simpa using (u i k l I).1) w.one k l I
  obtain ⟨c1, c2⟩ := r1_core w sf α β r fun i => ⟨u1 i, r1_inv d d1 dp _ (u1 i)⟩
  choose L L1 L2 using fun k l I => c2 ⟨⟨fun x => x k l I, rfl⟩, fun _ _ => rfl⟩ _ (r1_lim d d1 I.degree) fun m x s => s k l I
  let R : V → Matrix n n (PS p σ) := fun q => of fun k l I => L k l I q
  have R2 : ∀ f, R (FreeGroup.lift (Sum.elim a b) f) = (FreeGroup.lift (Sum.elim α β) f).1 := fun f => Matrix.ext fun k l => funext fun I => L2 k l I f
  have dr := denseRange_freeGroup_lift_of_isProPSurfaceGroup hP sf
  refine existsUnique_of_exists_of_unique ⟨⟨⟨R, by simpa using R2 1⟩, dr.induction_on₂ (p := fun x y => R (x * y) = R x * R y)
    (r1_cl (fun k l I => (L1 k l I).comp continuous_mul) (r1_cm (fun k l I => (L1 k l I).comp continuous_fst) fun k l I => (L1 k l I).comp continuous_snd))
    fun f f' => by rw [← map_mul, R2, R2, R2, map_mul, Units.val_mul]⟩, fun k l I => ⟨L1 k l I, fun q => ⟨?_, lt_of_le_of_lt ?_ d1⟩⟩, fun i => by simpa using R2 (.of i)⟩ fun x y s t => ?_
  · refine dr.induction_on (p := fun q => ‖R q k l I‖ ≤ 1) q (isClosed_le (L1 k l I).norm continuous_const) fun f => ?_
    rw [R2]; simpa using add_mem (w.anti zero_le_one (c1 f)) w.one k l I
  · refine dr.induction_on (p := fun q => ‖(R q - 1) k l 0‖ ≤ δ) q (isClosed_le ((L1 k l 0).sub continuous_const).norm continuous_const) fun f => ?_
    rw [R2]; simpa using c1 f k l 0
  exact MonoidHom.ext (M.mk_ind hP sf (x.eqLocusM y) (r1_cl (fun k l I => (s.1 k l I).1) fun k l I => (t.1 k l I).1) fun i => (s.2 i).trans (t.2 i).symm)
theorem ring_filtration_property : M.FamiliesFromGenerators := by
  intro p _ V _ _ _ _ _ _ g a b hP sf σ n _ _ _ α β r u
  obtain ⟨ρ, ⟨h, e⟩, -⟩ := r1_main p V g a b hP sf σ n α β r fun i k l I => ⟨(u i k l I).1, by rw [(u i k l I).2]; simp⟩
  have t : ∀ x : Matrix n n (PS p σ), constantCoeff.mapMatrix x = 1 ↔ ∀ k l, (x - 1) k l 0 = 0 := fun x => by
    rw [← map_one (constantCoeff (σ := σ) (R := ℂ_[p])).mapMatrix, ← sub_eq_zero, ← map_sub, ← Matrix.ext_iff]; rfl
  refine ⟨ρ, fun k l I => ⟨(h k l I).1, fun q => ⟨((h k l I).2 q).1, (t _).1 (M.mk_ind hP sf (MonoidHom.mker (constantCoeff.mapMatrix.toMonoidHom.comp ρ)) ?_
    (fun i => (t _).2 (e i ▸ fun k l => (u i k l 0).2)) q) k l⟩⟩, e⟩
  exact isClosed_eq (continuous_matrix fun k l => (h k l 0).1) continuous_const
end ProPGrothendieck.SurfaceGroupOuterActions.A
