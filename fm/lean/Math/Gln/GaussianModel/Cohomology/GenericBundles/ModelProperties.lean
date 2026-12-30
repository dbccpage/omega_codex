import Gln.GaussianModel.Cohomology.GenericBundles.Regular
import Gln.GaussianModel.Cohomology.GenericBundles.HilbertPolynomial
import Gln.GaussianModel.Cohomology.GenericBundles.OperatorIdentities
import Gln.GaussianModel.Cohomology.Field.Ultraproduct
import Gln.GaussianModel.Cohomology.GenericBundles.Sheaf.Main

noncomputable section

namespace GaussianCohomology.Angles

open RamanujanBound RamanujanBound.Axes Real Formula Matrix GaussianFoundations.Laurent

variable {k R : Type} [Field k] [OpField R] [Algebra k R] {r L : ℕ} {s : Scale r}

theorem exists_row {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ] {A : Matrix ι κ R} {B : Matrix κ μ R} {e u : κ → R} (h : mrank A + mrank B = ∑ j, ‖e j‖)
    (z : A * B = 0) (a : ∀ i j, A i j * e j = A i j) (b : ∀ j l, e j * B j l = B j l) (c : ∀ j, u j * e j = u j) (d : u ᵥ* B = 0) : ∃ w, w ᵥ* A = u := by
  classical
  replace a : A * diagonal e = A := by ext; simp [a]
  replace b : diagonal e * B = B := by ext; simp [b]
  have n := dim_map B.vecMulLinear (diagonal e).vecMulLinear.range
  rw [show (diagonal e).vecMulLinear.range.map B.vecMulLinear = B.vecMulLinear.range by ext; simp [b]] at n
  rw [← mrank_diagonal] at h
  refine (eq_of_le_of_realDim_le (A := A.vecMulLinear.range) (B := (diagonal e).vecMulLinear.range ⊓ B.vecMulLinear.ker) ?_ ?_).ge ⟨⟨u, by ext; simp [vecMul_diagonal, c]⟩, d⟩
  · rintro _ ⟨w, rfl⟩
    exact ⟨⟨w ᵥ* A, by simp [a]⟩, by simp [z]⟩
  · simp only [mrank, linearMapRealRank] at h; linarith

theorem Resolution.exact_on (F : Resolution k r L) {v : ℕ → R} {f : MvPolynomial (Fin (r + 1)) k →ₐ[k] R} (win : IsWindow L v (f <| .X ·)) {x : R} (i : x * x = x)
    (c : ∀ t, Commute (v t) x) (c' : ∀ i, Commute (f (.X i)) x) {n}
    (rank : mrank ((F.value v f (n + 1)).map (· * x)) + mrank ((F.value v f n).map (· * x)) = ∑ a : F.ι (n + 1), ‖v (F.twist a) * x‖) {u : F.ι (n + 1) → R}
    (a : ∀ a, u a * v (F.twist a) = u a) (z : u ᵥ* F.value v f n = 0) : (u · * x) ∈ (F.value v f (n + 1)).vecMulLinear.range := by
  have lands (n a b) : F.value v f n a b * v (F.twist b) = F.value v f n a b := win.lands (F.homogeneous n a b)
  have sq (a c) : ∑ b, F.value v f (n + 1) a b * F.value v f n b c = 0 := by
    simp only [Resolution.value, of_apply, ← mul_assoc, win.lands (F.homogeneous ..)]
    simp only [mul_assoc, ← Finset.mul_sum, ← map_mul f, ← map_sum f, ← mul_apply, F.sq]; simp
  have d (y) : Commute (f y) x := by
    induction y using MvPolynomial.induction_on with
    | C a => simpa using Algebra.commute_algebraMap_left a x
    | add _ _ a b => simpa using a.add_left b
    | mul_X _ _ a => simpa using a.mul_left (c' _)
  have both {z} (h : Commute z x) (y) : y * x * (z * x) = y * z * x := by rw [h.symm.mul_mul_mul_comm, i]
  have val (n a b) := both (z := F.value v f n a b) ((c _).mul_left (d _))
  obtain ⟨w, e⟩ := exists_row (u := (u · * x)) rank (by ext; simp [mul_apply, val, ← Finset.sum_mul, sq]) (by simp [both (c _), lands])
    (fun _ _ => (val ..).trans (by rw [Resolution.value, of_apply, ← mul_assoc, win.idem.idem]; rfl)) (by simp [both (c _), a])
    (funext fun j => by simpa [vecMul, dotProduct, val, Finset.sum_mul] using congr($z j * x))
  exact ⟨(w · * x), .trans (funext fun j => Finset.sum_congr rfl fun l _ => (mul_assoc ..).trans (congrArg _ ((c _).mul_left (d _)).eq.symm)) e⟩

namespace Model

variable (K : Model L R s)

theorem commute_arrows (t o a) : Commute (K.arrows a) (K.homs t o) := by simpa using K.commute_homs t o (.of (.inr a))

theorem arrows_mul (t a b) : K.arrows a * K.on t b = K.on t (Ord.inr a * b) := (mul_assoc ..).symm.trans congr($(map_mul K.κ _ b) * K.x t).symm

theorem mul_arrows (t a b) : K.on t b * K.arrows a = K.on t (b * Ord.inr a) := ((K.commute_x _ t).right_comm _).symm.trans congr($(map_mul K.κ b _) * K.x t).symm

theorem homs_eq (t o) : K.homs t o = K.on t (Ord.inl o) := rfl

theorem lies_on (t o) : Lies K.S (K.on t o) := (lying R K.S).mul_mem (K.lies_κ o) (K.lies_x t)

theorem sum_homs (o) : ∑ t, ∑ b : Fin (L + 1), K.arrows o * K.homs t (vertex r L _ b) = K.arrows o := by
  simp only [← Finset.mul_sum, ← map_sum (K.homs _), sum_vertex]
  simp only [homs_apply, ← Finset.mul_sum, ← K.sum, RingHom.map_one, ← map_mul K.κ, mul_one]
  exact (map_mul K.κ (Ord.inr o) 1).symm.trans (congrArg _ (mul_one _))

variable [NeZero r] [NeZero L] (start : s.b₀ = 0) (wide : L ≤ s.v)
include start wide

theorem rank_add {f : MvPolynomial (Fin (r + 1)) k →ₐ[k] R} (coord : ∀ i, f (.X i) = K.arrows (arrow r L r i)) (F : Resolution k r L) (n t) (b : Fin (L + 1)) :
    mrank ((F.value (K.arrows <| vertex r L r ·) f (n + 1)).map (· * K.homs t (vertex r L _ b))) +
      mrank ((F.value (K.arrows <| vertex r L r ·) f n).map (· * K.homs t (vertex r L _ b))) =
        ∑ a : F.ι (n + 1), ‖K.arrows (vertex r L r (F.twist a)) * K.homs t (vertex r L _ b)‖ := by
  have h := K.twist t b (F := ((s.lines R).rankFn (angle t)).comap ((twists (lines r) R).obj (level r L (-1) b))) (FormsAsCovers.Hall.Angles.RankFn.comap_r _ _)
  have turn : (s.lines R).Turns (s.lines R) ((twists (lines r) R).obj (level r L (-1) b)).obj (π / 12) :=
    turns_little (n := (b : ℕ) + -1) (by have := NeZero.pos L; rw [abs_le]; omega)
  refine F.rank_add start ⟨K.j, fun a => K.center _ (Set.algebraMap_mem_center a)⟩ K.arrows coord K.pos h (fun E m => ?_) n
  clear h
  have := angle_mem t
  simp only [FormsAsCovers.Hall.Angles.RankFn.comap_dim, FormsAsCovers.Hall.Angles.dim_rankFn]
  exact ⟨(s.lines R).rk_of_below (turn.below (m.below.shift (θ := π / 12 - π) 1)), (s.lines R).rk_of_above (turn.above (m.above.shift (θ := π - π / 12) (-1)))⟩

theorem exact {f : MvPolynomial (Fin (r + 1)) k →ₐ[k] R} (coord : ∀ i, f (.X i) = K.arrows (arrow r L r i)) (F : Resolution k r L) (n) (u : F.ι (n + 1) → R)
    (a : ∀ a, u a * K.arrows (vertex r L r (F.twist a)) = u a) (z : u ᵥ* F.value (K.arrows <| vertex r L r ·) f n = 0) :
    ∃ w, w ᵥ* F.value (K.arrows <| vertex r L r ·) f (n + 1) = u := by
  have win : IsWindow L (K.arrows <| vertex r L r ·) (f <| .X ·) := by simpa only [coord] using (isWindow _).image K.arrows
  obtain ⟨w, e⟩ := Submodule.sum_mem _ fun t (_ : t ∈ Finset.univ) => Submodule.sum_mem _ fun (b : Fin (L + 1)) (_ : b ∈ Finset.univ) =>
    F.exact_on win (((isWindow _).image (K.homs t)).idem.idem b) (fun _ => K.commute_arrows ..) (fun i => coord i ▸ K.commute_arrows ..)
      (K.rank_add start wide coord F n t b) a z
  refine ⟨w, e.trans (funext fun i => ?_)⟩
  simpa only [Finset.sum_apply, Finset.mul_sum, ← mul_assoc, a] using congr(u i * $(K.sum_homs (vertex r L r (F.twist i))))

variable (k) in
theorem exists_tester : ∃ T : GenericBundleRepresentationTester k R r L, T.hilbert = K.c⁻¹ • hilbert s := by
  obtain ⟨n, b, span⟩ := exists_spanning (fun s : Fin r × Fin 2 => (Pi.single s.1 1 : Fin r → ℤ)) (level r L r)
  obtain ⟨f, coord⟩ := ((isWindow _).image K.arrows).exists_poly k
  have mem (o) : K.arrows o ∈ Subring.closure (.range (K.arrows <| b ·)) := by
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).1 (span.ge (Submodule.mem_top (x := o)))
    simp only [map_sum, map_zsmul]
    exact sum_mem fun i _ => zsmul_mem (Subring.subset_closure (Set.mem_range_self i)) _
  have all : words (K.arrows <| b ·) (lying R K.Sᶜ) = K.φ.range := by
    rw [← K.range]
    refine le_antisymm (Subring.closure_le.2 ?_) ?_
    · rintro _ (⟨i, rfl⟩ | ⟨x, rfl⟩)
      exacts [⟨.of (.inr (b i)), by simp⟩, ⟨.of (.inl x), by simp⟩]
    rintro _ ⟨w, rfl⟩
    induction w using FreeRing.induction_on with
    | neg_one => simp
    | add _ _ a b => rw [map_add]; exact add_mem a b
    | mul _ _ a b => rw [map_mul]; exact mul_mem a b
    | of x =>
      rw [FreeRing.lift_of]
      obtain x | o := x
      exacts [Subring.subset_closure (.inr ⟨x, rfl⟩), Subring.closure_mono Set.subset_union_left (mem o)]
  refine ⟨{
    z := (K.arrows <| b ·), S := K.S, pos := K.homs 1 (vertex r L _ 1), neg := K.homs 2 (vertex r L _ 1), v := (K.arrows <| vertex r L r ·), poly := f
    rep := ⟨K.countable, ?lies, (K.centre 1).idem, (K.centre 2).idem, fun _ => K.commute_arrows .., fun _ => K.commute_arrows ..⟩
    arrows := by simpa only [coord] using (isWindow _).image K.arrows
    v_mem _ := mem _, poly_mem i := coord i ▸ mem _, e := _, x := _, homs := (isWindow _).image (K.homs 0)
    commute_e _ _ := K.commute_arrows .., commute_x _ _ := K.commute_arrows .., down := (K.on 0 <| down r L ·), up := (K.on 0 <| rise r L ·)
    v_down _ _ := ?_, e_down _ := ?_, down_e _ := ?_, poly_down _ _ := ?_, x_down _ _ := ?_, down_up _ := ?_, up_down _ := ?_
    lies_e _ := K.lies_on .., lies_x _ := K.lies_on .., lies_down _ := K.lies_on .., lies_up _ := K.lies_on ..
    hilbert := K.c⁻¹ • hilbert s, natDegree_le := (Polynomial.natDegree_smul_le ..).trans natDegree_hilbert
    coeff_pos := by simpa [coeff_hilbert] using K.pos
    rank_e l m := by simpa [eq_inv_mul_iff_mul_eq₀ K.pos.ne', angle] using K.norm_vertex start 0 l m
    rank_add t := ?add, exact := K.exact start wide coord
    moderate F a one := all ▸ F.moderate start ⟨K.j, fun a => K.center _ (Set.algebraMap_mem_center a)⟩ K.arrows coord K.pos (K.centre 1) (K.centre 2) a one
    regular := ?regular }, rfl⟩
  case lies => 
    have : Lies K.S (K.arrows <| b ·) := lies_pi.2 fun _ => K.lies_κ _
    simpa [K.homs_eq, K.lies_on]
  case add =>
    obtain l | l := lt_or_ge L t
    · simp [(isWindow _).zero l]
    rw [← mul_right_inj' K.pos.ne', mul_add]
    simp only [K.norm_vertex start _ l (NeZero.one_le (n := L))]
    simp [angle]; ring
  case regular =>
    obtain ⟨C, C1, reg⟩ := K.exists_regular start wide
    rw [all]
    refine ⟨3 * C, by linarith, fun {U V p q M ε} ε0 form pres m rel α β γ _ _ _ _ _ ρ τ piece L' le h ι κ μ _ _ _ _ φ ψ piece' a l => ?_⟩
    obtain ⟨j, one, ex⟩ := reg ε0 form pres m rel
    obtain ⟨N, hN⟩ : ∃ N : ℝ, Fintype.card α + 2 * Fintype.card β + 1 = N := ⟨_, rfl⟩
    have N1 : 1 ≤ N := hN ▸ le_add_of_nonneg_left (by positivity)
    have E0 : 0 ≤ C * ε := by positivity
    have grow (a : ℕ) : C * ε ≤ N ^ a * (C * ε) := le_mul_of_one_le_left E0 (one_le_pow₀ N1)
    have near (a) (l : a + 1 ≤ L') : ‖p * K.homs 0 (vertex r L _ (a + 1)) * q‖ ≤ j (a + 1) + N ^ a * (C * ε) := by
      induction a with
      | zero => simpa
      | succ a ih =>
        obtain ⟨_, x, y, -⟩ := ex piece a (by omega)
        have z := h a l
        grw [ih (by omega)] at z
        grw [grow a] at x
        rw [pow_succ]; nth_rw 2 [← hN]
        simp only [Fintype.card_unique, Nat.cast_one] at y
        linarith [grow a, le_mul_of_one_le_left ε0 C1]
    obtain ⟨_, x, -, y⟩ := ex piece' a (by omega)
    grw [grow L] at x y
    grw [hN, near a (by omega), pow_le_pow_right₀ N1 (show a ≤ L by omega)]
    have : 0 ≤ (Fintype.card ι + Fintype.card μ) * (N ^ L * (C * ε)) := by positivity
    linarith
  all_goals
    simp only [coord, homs_eq, arrows_mul, mul_arrows, ← map_mul (K.on 0)]
    refine congrArg _ ?_
    clear mem all span
    moves

end Model

end GaussianCohomology.Angles
