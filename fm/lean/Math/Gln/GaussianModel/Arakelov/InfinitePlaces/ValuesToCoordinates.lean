import Gln.GaussianModel.Arakelov.InfinitePlaces.CoordinateDigits
import Gln.GaussianModel.Arakelov.InfinitePlaces.StabiliserSymmetry

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Arakelov.Arch
open Matrix Filter Topology GaussianVarieties Finset MulOpposite GaussianFoundations.Laurent
open QuaternionForms (VField v 𝒪)
open Arakelov.Current (Moderate toComplex marked Grid)
open Arakelov.Transfer (Link Ruler)
open RankTwoForms.Planes (Adm)
open Fintype (card)
open Setting Ground
variable [Ground] [Plain] {E T I : Type} [VField E] [Algebra Qbar ℂ] [Current.Divisible τ] {S : Blocks} [Nonempty S.ι]
  (𝔓 : Current.Infinite τ germs E) (Q : Grid T S.locus τ) [fits : Q.Fits] {X : RamanujanBound.Variety Qbar} [e : Embedded X S] {a : ℚ} {c : ℝ} {U : Ruler} {b : ℕ}

theorem map_ideal {K : Type} [Field K] (S : Blocks) (σ : K →+* K) : (S.ideal K).map (MvPolynomial.map σ) = S.ideal K := by
  simp only [Blocks.ideal, Ideal.map_span, Set.image_iUnion, Set.image_image]
  congr! 4 with i f; clear * -; induction f using MvPolynomial.induction_on <;> simp_all

variable (X) in
def conjugate (σ : Qbar →+* Qbar) : X.A →+* (S.var ℂ).A := e.reduce.toRingHom.liftOfSurjective e.surjective ⟨(Current.complexify S).comp (MvPolynomial.map σ), fun _ z =>
  Current.complexify_eq_zero ((map_ideal S σ).le (Ideal.mem_map_of_mem _ (e.reduce_eq_zero.1 z)))⟩

theorem ev_complexify (v p) : S.locus.ev v (Current.complexify S p) = p.aeval v.1 := (S.locus.ev_reduce ..).trans (MvPolynomial.eval_map ..)
theorem conjugate_reduce (σ p) : conjugate X σ (e.reduce p) = Current.complexify S (p.map σ) := RingHom.liftOfRightInverse_comp_apply ..
theorem conjugate_smul (σ) (c : Qbar) (f) : conjugate X σ (c • f) = algebraMap Qbar ℂ (σ c) • conjugate X σ f := by
  obtain ⟨p, rfl⟩ := e.surjective f; rw [← map_smul, conjugate_reduce, conjugate_reduce]; simp [Current.complexify, Algebra.smul_def]

def sections (a : ℚ) (c : ℝ) : Current.Lat T E := 𝔓.mark Q ⊤ (fun _ => a) ⊓ (ball .univ c).comap ((opLinearEquiv _).toLinearMap.compLeft T)

theorem sections_le (p : 0 ≤ a) {M} (h : ∀ g x, (∀ ε > 0, ∀ᶠ i in τ.𝒰, ∀ k, S.locus.Sec (τ.N i • (a • .unit + .const ε)) (g i k)) → Current.Fine ⊤ (fun _ => a) g → c ≤ v x → (𝔓.vector Q g · * x) ∈ M) :
    sections 𝔓 Q a c ≤ M := fun w m => by
  obtain ⟨κ, _, x, nodes⟩ := fits.sees fun _ => a
  obtain ⟨g, k⟩ := nodes.exists_forms ⊤
  have fine (t) : Current.Fine ⊤ (fun _ => a) (g t) := ⟨1, (k 1 one_pos).mono fun _ h => by simpa using h.1 t⟩
  suffices e : 𝔓.mark Q ⊤ (fun _ => a) ≤ LinearMap.eqLocus .id (∑ t, LinearMap.pi fun y => LinearMap.mulLeft _ (𝔓.vector Q (g t) y) ∘ₗ .proj (x t)) from
    Set.mem_of_eq_of_mem ((e m.1).trans (LinearMap.sum_apply ..)) (M.sum_mem fun t _ => h _ _ (fun ε p => (k ε p).mono fun _ h j =>
      ⟨by simpa [Pi.smul_def, mul_comm] using (h.1 t j).2.1, by simpa [mul_comm] using (h.1 t j).2.2⟩) (fine t) (m.2 _ trivial))
  refine 𝔓.mark_le.2 fun f (h : Current.Fine ..) c => funext fun y => ?_
  have mem {f} (h : Current.Fine ⊤ (fun _ => a) f) (y) := Arakelov.Legs.sized_mono (T := .univ) (Grid.Holds.mem (Q := Q) h y)
  simp only [LinearMap.sum_apply, Finset.sum_apply]; change _ * c = ∑ t, _ * (_ * c)
  simp only [← mul_assoc, ← sum_mul, Current.Infinite.vector, ← 𝔓.legs.op_mul (mem (fine _) _) (mem h _)]
  rw [← 𝔓.legs.op_sum fun t _ => (Arakelov.Legs.ring _).mul_mem (mem (fine t) y) (mem h _)]; simp only [← map_mul, ← map_sum]
  exact congrArg (𝔓.legs.op · * c) ((Arakelov.Legs.ofMatrix_eq _).2 (((k 1 one_pos).and h.choose_spec).mono fun i h => Matrix.ext fun r s => by
    simpa [Matrix.sum_apply, mul_apply, Grid.table, mul_comm] using congrArg (S.locus.ev (Q.pt y i r)) (h.1.2 _ trivial (h.2 s).2.1).symm))

theorem norm_le_exp {u : I → ℕ} {f : I → ℂ} (h : Digits u f) : ∀ᶠ K : ℕ in atTop, ∀ i, ‖f i‖ ≤ Real.exp (K * (u i + 1)) := have ⟨_, ⟨C, k⟩, h⟩ := h.norm_le
  (eventually_ge_atTop C).mono fun K l i => by grw [h, k, l, Nat.cast_pow, mul_comm, ← Nat.cast_succ, Real.exp_nat_mul]; gcongr; linarith [Real.add_one_le_exp K]

theorem tame_conjugate {f : τ → X.A} (h : Admissible f) (σ) : ↑(conjugate X σ <| f ·) ∈ S.locus.tame τ := by
  obtain ⟨g, ⟨s, K, cost⟩, e⟩ := h
  have : CompactSpace S.locus.sphere := isCompact_iff_compactSpace.1 S.locus.isCompact_sphere
  let φ : X.A →+* C(S.locus.sphere, ℂ) := .mk' ⟨⟨fun f => ⟨(S.locus.ev · (conjugate X σ f)), by fun_prop⟩, by ext; simp⟩, by intros; ext; simp⟩ (by intros; ext; simp)
  obtain ⟨D, le⟩ := exists_norm_le (s.finite_toSet.image φ)
  refine ⟨_, 2 * D * K, e.mono fun i e v => e ▸ ((φ _).norm_coe_le_norm v).trans ((le _ _ ((cost i _ rfl).image φ (Set.mapsTo_image _ _))).trans ?_), rfl⟩
  grw [Nat.cast_pow, ← pow_mul, (by linarith [Real.add_one_le_exp K] : K ≤ Real.exp K), ← Real.exp_nat_mul, show 1 ≤ τ.N i from τ.N_pos i]; push_cast; exact le_of_eq (by ring_nf)

theorem eventually_coords {d} (B : Digit.Frame X d) : ∀ᶠ K : ℕ in atTop, ∀ n t f, S.locus.Sec (fun _ => (n : ℕ), fun _ => t) f → ∀ p,
    ‖(Current.exists_coords (τ := τ) B fun _ => n).choose f p‖ ≤ Real.exp (t + K * (n + 1)) := by
  obtain ⟨A, lift⟩ := S.locus.exists_lift
  let I := Σ n : ℕ, B.V (deg X n) × (S.Var → Fin (n + 1))
  obtain ⟨K, le⟩ := (norm_le_exp ((B.cov_digits (u := fun i : I => i.1) (·.2.1) (short_deg .refl) (Digits.finset_prod (s := univ) fun s _ =>
    .power (e.reduce (.X s)) (n := fun i : I => i.2.2 s) ⟨1, fun i => by simp⟩)).map (algebraMap Qbar ℂ))).exists
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (card S.Var + |A| * card S.ι + K)] with L big n t f s p
  obtain ⟨q, m, rfl, small⟩ := lift (fun _ => n) t f s
  have low {x} (i : x ∈ q.support) (s) : x s < n + 1 := by
    have := congrFun (Current.monomial_mem (g := fun _ => n) m i) s.1
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), Finset.sum_apply] at this
    simpa using (single_le_sum (fun t _ => by simp [Pi.single_apply, ite_nonneg]) (mem_univ s)).trans this.le
  rw [Current.reduce_eq X, map_sum, Finset.sum_apply]; simp only [LinearMap.map_smul, Pi.smul_apply, smul_eq_mul]
  grw [norm_sum_le_of_le _ fun x i => (norm_mul_le_of_le (r₂ := Real.exp (K * (n + 1))) (small x) (le_trans ?_ (le ⟨n, p, (⟨_, low i ·⟩)⟩))), sum_const, nsmul_eq_mul,
    card_le_card_of_injOn (t := Fintype.piFinset fun _ => range (n + 1)) _ (fun x i => by simpa using low i) DFunLike.coe_injective.injOn]
  · simp only [Fintype.card_piFinset, card_range, prod_const, card_univ, Nat.cast_pow, Nat.cast_succ, sum_const, smul_eq_mul, Nat.cast_mul]
    nth_grw 1 [Real.add_one_le_exp, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp, ← big, le_abs_self A]
    nlinarith [abs_nonneg A, Nat.one_le_cast (α := ℝ).2 (Fintype.card_pos (α := S.ι)), (card S.Var).cast_nonneg (α := ℝ)]
  rw [(Current.exists_coords (τ := τ) B fun _ => n).choose_spec.1 (e.reduce (.monomial x 1)) ((e.deg_eq _).ge ⟨_, MvPolynomial.isWeightedHomogeneous_monomial _ _ _ (Current.monomial_mem m i), rfl⟩)]
  simp [MvPolynomial.monomial_eq]; rfl

variable (C : Chart Q.Λ X) (σ : Qbar ≃+* Qbar) (ι : Link τ U b)

def Carries (q : ℕ) (m k : S.Mark) : Prop := ∀ n p, e.reduce (p.map (σ : Qbar →+* Qbar)) ∈ Transfer.mark X k n ↔ e.reduce p ∈ Transfer.mark X m (q * n)

structure IsCoordinateMap (K : ℕ) (P : ℚ → (T → E) →ₗ[Eᵐᵒᵖ] C.ν × (Q.Λ → Fin b) → Eᵐᵒᵖ) (a : ℚ) : Prop where
  coef (t) : ∀ w ∈ 𝔓.mark Q ⊤ fun _ => a, P a (𝔓.coef (op t) • w) = (P a w · * 𝔓.real.coef t)
  mul {d : ℚ} {f} : 0 ≤ d → Admissible f → (∀ᶠ i in τ.𝒰, f i ∈ X.deg (deg X ⌈τ.N i * d⌉₊)) → Entries Adm (fun i => C.times (U.w (ι i)) (f i)) → ∀ w ∈ 𝔓.mark Q ⊤ fun _ => a,
    P (a + d) (𝔓.act Q.sample ↑(conjugate X σ <| f ·) * w) = P a w ᵥ* (twist 𝔓.real.legs σ).mat Q.legs (ι.place _ _) (ι.place _ _) (C.times _ <| f ·)
  mark {q m k} : Carries (X := X) σ q m k → (𝔓.space' Q (marked k) fun _ => a).map (P a) =
    value 𝔓 ((algebraMap Qbar ℂ).comp σ) Q.legs (ι.place _ _) fun i => (X.deg (deg X ⌈τ.N i * a⌉₊) ⊓ Transfer.mark X m (q * τ.N i)).map (C.co _)
  le {c : ℝ} : ∀ w ∈ sections 𝔓 Q a c, P a w ∈ ball .univ (c - K * a)
  ge {c : ℝ} : ∀ w ∈ 𝔓.mark Q ⊤ fun _ => a, P a w ∈ ball .univ c → w ∈ sections 𝔓 Q a (c - K * a)

theorem mat_ball {Λ : Type} [Fintype Λ] [DecidableEq Λ] {V W : τ → Type} [∀ i, Fintype (V i)] [∀ i, Fintype (W i)] {l} {P : Place Λ V} {Q : Place Λ W} {f x} {s t : ℝ}
    (h : Entries (Current.AtMost s) f) (m : x ∈ ball .univ c) (le : t ≤ c - s) : x ᵥ* 𝔓.mat l P Q f ∈ ball .univ t := fun k _ => by
  have one {V : τ → Type} [∀ i, Fintype (V i)] (P : Place Λ V) (k) : Entries (Current.AtMost 0) (Current.select (A := ℂ) P k) :=
    fun _ m => atMost_of_le (m.mono fun _ ⟨_, _, e⟩ => by rw [← e, Current.select, of_apply]; split_ifs <;> simp)
  rw [vecMul, dotProduct, unop_sum]
  refine QuaternionForms.le_v_sum fun j _ => le_v_times (s := -s) ?_ (m j trivial)
  rw [Current.Infinite.mat, map_apply, transpose_apply, Action.mat, map_apply, Current.mat_eq]
  exact 𝔓.le_v _ (((one Q k).transpose.mul h.transpose Q.poly (atMost_mul (e := s) · ·)).mul (one P j) P.poly (atMost_mul · ·))

set_option maxHeartbeats 800000 in
theorem eventually_exists_isCoordinateMap : ∀ᶠ K : ℕ in atTop, ∀ {U b} (ι : Link τ U b), ∃ P, ∀ a > (0 : ℚ), K * a ≤ b → IsCoordinateMap 𝔓 Q C σ ι K P a := by
  classical
  let := e.standard; have := Current.base X fits.moving
  obtain ⟨B, basis, mono⟩ := Digit.exists_monomial_basis (d := S.dim) X
  replace mono (g p) : ∃ m, B.vec g p = e.reduce (.monomial m 1) := (mono g p).elim fun m e => ⟨m.1, e⟩
  obtain ⟨W, A, digits, left⟩ := C.exists_back B basis
  set φ := (algebraMap Qbar ℂ).comp (σ : Qbar →+* Qbar)
  obtain ⟨L, lift, up, down⟩ := ((eventually_coords B).and ((norm_le_exp ((digits₂_iff.1 (C.digits_embed B)).map φ)).and (norm_le_exp ((digits₂_iff.1 digits).map φ)))).exists
  filter_upwards [eventually_ge_atTop (2 * W), eventually_ge_atTop (2 * L)] with K wide big U b ι
  have pl (a : ℚ) : Place Q.Λ fun i : τ => B.V (Current.degree X (fun _ => a) i) := (Fits.nonempty (by rw [fits.card]; exact Current.fits_frame (τ := τ) B fun _ => a)).some
  let n (a : ℚ) (i) := ⌈τ.N i * a⌉₊
  have short (a) : Short τ.N (n a) := (Short.times _).mono (Current.ceil_le · a)
  let J (a i) := C.embed B (U.w (ι i)) (n a i)
  have mod (a) : Entries Moderate (J a · |>.map φ) := moderate_map (Digit.entries_of (((C.digits_embed B).comp fun i => (U.w (ι i), n a i)).unit (short a)) (.of_forall fun _ => rfl) fun _ _ => admissible_iff_adm.1) _
  have one (a v) : v ᵥ* 𝔓.mat Q.legs (pl a) (pl a) (fun _ => 1) ᵥ* 𝔓.mat Q.legs (pl a) (ι.place _ _) (J a · |>.map φ) = v ᵥ* 𝔓.mat Q.legs (pl a) (ι.place _ _) (J a · |>.map φ) := by
    simp [𝔓.mat_mul (.one RingClosed.one) (mod a)]
  have ex (a : ℚ) (p : 0 < a) : ∃ P : _ →ₗ[Eᵐᵒᵖ] _, ∀ v, P (𝔓.expand B Q (pl a) v) = v ᵥ* 𝔓.mat Q.legs (pl a) (ι.place _ _) (J a · |>.map φ) := by
    obtain ⟨κ, _, x, nodes⟩ := fits.sees fun _ => a
    obtain ⟨u, -, eq, -⟩ := 𝔓.interpolate nodes ⊤
    have fine := Current.fine_basis (τ := τ) mono (a := fun _ => a) fun _ => p.le
    have same (v) := 𝔓.blend_mat (Q := Q) (O := pl a) (P := pl a) (f := fun i p => toComplex X (B.vec _ p)) fine (.one RingClosed.one) (by simp [one_apply]) v
    obtain ⟨G, quasi⟩ := GaussianCohomology.exists_quasi_matrix (LinearMap.toMatrixRight' (LinearMap.pi fun k => (opLinearEquiv Eᵐᵒᵖ).toLinearMap ∘ₗ .proj (x k) ∘ₗ 𝔓.expand B Q (pl a)))
    refine ⟨(G * 𝔓.mat Q.legs (pl a) (ι.place _ _) (J a · |>.map φ)).vecMulLinear ∘ₗ .pi fun k => (opLinearEquiv Eᵐᵒᵖ).toLinearMap ∘ₗ .proj (x k), fun v =>
      (vecMul_vecMul ..).symm.trans ((one ..).symm.trans (.trans (congrArg (· ᵥ* _) ?_) (one a v)))⟩
    refine 𝔓.expand_injective Q mono basis (fun _ => p.le) _ ((𝔓.top_eq ..).ge ⟨_, rfl⟩) ((𝔓.top_eq ..).ge ⟨_, rfl⟩) ((same _).trans (.trans (funext fun y => ?_) (same v).symm))
    rw [eq _ (𝔓.blend_mem fine _), eq _ (𝔓.blend_mem fine v)]
    exact sum_congr rfl fun k _ => congrArg _ (by simpa using! congr((toLinearMapRight' $quasi v k).unop))
  choose! P spec using ex
  refine ⟨P, fun a p le => ?_⟩
  have pos : (0 : S.ι → ℚ) ≤ fun _ => a := fun _ => p.le
  have onto := 𝔓.expand_onto Q mono basis pos (pl a)
  have fine := Current.fine_basis (τ := τ) mono pos
  have exact {a} (p : 0 ≤ a) : ∀ᶠ i in τ.𝒰, (n a i : ℝ) = τ.N i * a := (Current.ceil_eq (S := S) (a := fun _ => a) fun _ => p).mono fun _ h => mod_cast h (Classical.arbitrary _)
  have large {ε : ℝ} (p : 0 < ε) (c : ℝ) := ((tendsto_natCast_atTop_atTop.comp τ.tendsto_N).atTop_mul_const p).eventually_ge_atTop c
  have atMost {x : τ → ℂ} (h : ∀ ε > 0, ∀ᶠ i in τ.𝒰, ‖x i‖ ≤ Real.exp (τ.N i * ε + L * (n a i + 1))) : Current.AtMost (L * a) x := fun ε q => by
    filter_upwards [h _ (half_pos q), exact p.le, large (half_pos q) L] with i h e l; grw [h, e, Real.exp_le_exp]; dsimp at l; linarith
  have sum (g) (y : B.V g → Qbar) : ∑ p, φ (y p) • toComplex X (B.vec g p) = conjugate X σ (∑ p, y p • B.vec g p) := by
    rw [map_sum]; congr! 1 with p; obtain ⟨m, e⟩ := mono g p; simp [conjugate_smul, e, conjugate_reduce, Current.toComplex_reduce, φ]
  have row (a i y) : y ᵥ* J a i = C.co _ (∑ p, y p • B.vec _ p) := by simp [vecMul_eq_sum, J, Chart.embed]; rfl
  let co (i) := (Current.exists_coords (τ := τ) B fun _ => n a i).choose
  have all (i) := (Current.exists_coords (τ := τ) B fun _ => n a i).choose_spec
  have entries {I f} := Current.entries_coords B pos (c := co) (V := Q.Idx) (J := I) (b := f) (all · |>.1)
  have vec {I f} (h : Current.Fine I (fun _ => a) f) (x) : P a (𝔓.vector Q f · * x) = (fun _ => op x) ᵥ* 𝔓.mat Q.legs (.full τ Q.Λ) (pl a) (fun i => of (co i <| f i ·)) ᵥ* _ :=
    .trans (congrArg _ (.trans (funext fun y => (𝔓.blend_full (Q := Q) f (fun _ => op x) y).symm) (𝔓.blend_mat fine (entries h) ((h.choose_spec.and (Current.ceil_eq pos)).mono fun i h k =>
      (all i).2.1 _ (by convert (h.1 k).2.1; simpa [n] using h.2 ‹_›)) _).symm)) (spec a p _)
  have mod' : Entries Moderate fun i => (A (U.w (ι i)) (n a i)).map φ :=
    moderate_map (Digit.entries_of ((digits.comp fun i => (U.w (ι i), n a i)).unit (short a)) (.of_forall fun _ => rfl) fun _ _ => admissible_iff_adm.1) _
  rify at p le wide big
  have back : ∀ᶠ i in τ.𝒰, J a i * A _ (n a i) = 1 := ((exact (mod_cast p.le)).and (large p 1)).mono fun i h => left _ _ (by rify; grw [ι.eq, Nat.cast_mul, ← le, ← wide, h.1, h.2]; dsimp; linarith)
  have spec' := spec a (mod_cast p)
  refine ⟨fun t w m => ?_, fun {d f} q adm mem times w m => ?_, fun {q m k} h => ?_, fun {c} => sections_le 𝔓 Q (M := (ball .univ (c - K * a)).comap ((P a).restrictScalars _)) (mod_cast p.le) fun g x s h l => ?_, fun w m l => ⟨m, ?_⟩⟩
  · obtain ⟨v, -, rfl⟩ := onto m
    rw [← 𝔓.blend_coef, spec', spec']; ext1; simp only [vecMul, dotProduct, sum_mul, mul_assoc]; congr! 2; exact unop_injective (𝔓.commute ..)
  · obtain ⟨v, -, rfl⟩ := onto m
    have k : Entries Moderate fun i => (B.mat (deg X (n a i)) (deg X (n (a + d) i)) (f i)).map φ := moderate_map (adm.elim fun y ⟨d, k⟩ => Digit.entries_of (f := fun i => B.mat _ _ (y i))
      (digits₂_iff.2 (B.mat_digits _ _ ((short_deg (short _)).comp _) ((short_deg (short _)).comp _) (d.comp _))) (k.mono fun _ => congrArg _) fun _ _ => admissible_iff_adm.1) _
    have r : 0 < a + d := add_pos_of_pos_of_nonneg (mod_cast p) q
    have e : ∀ᶠ i in τ.𝒰, ∀ u, ∑ v, B.mat (deg X (n a i)) (deg X (n (a + d) i)) (f i) u v • B.vec _ v = B.vec _ u * f i := by
      filter_upwards [mem, exact (mod_cast p.le), exact q, exact r.le] with i m x y z u
      exact B.sum (X.mul_mem (B.vec_mem ..) m ((Transfer.unit_add ..).symm.trans (congrArg (deg X) (show n a i + n d i = _ by rify; simp [x, y, z, mul_add]))))
    rw [𝔓.act_blend fine (tame_conjugate adm σ), ← 𝔓.blend_mat (P := pl (a + d)) (Current.fine_basis mono fun _ => r.le) k (e.mono fun i e u => (sum ..).trans (by
      erw [e, map_mul]; obtain ⟨m, e⟩ := mono _ u; erw [e]; simp [conjugate_reduce, Current.toComplex_reduce])), spec _ r, spec', twist_mat _ _ _ _ _ times, 𝔓.real_mat (Eigen.entries_map times _), vecMul_vecMul, vecMul_vecMul]
    refine congrArg _ ((𝔓.mat_mul k (mod _)).trans (.trans (𝔓.mat_congr (e.mono fun i e => ?_)) (𝔓.mat_mul (mod a) (moderate_map times σ)).symm))
    rw [← Matrix.map_mul, ← Matrix.map_mul]; exact congrArg (Matrix.map · φ) (funext fun u => (row ..).trans ((congrArg _ (e u)).trans (C.co_times ..).symm))
  · have iff (g N y) : σ ∘ y ∈ Transfer.ordinary B k N g ↔ y ∈ Transfer.ordinary B m (q * N) g := by
      choose x eq using mono g
      simpa [Transfer.ordinary, Transfer.mark, Fintype.linearCombination_apply, eq, Algebra.smul_def] using h N (∑ p, .C (y p) * .monomial (x p) 1)
    refine le_antisymm ?_ ?_
    · rw [Submodule.map_le_iff_le_comap, ← Submodule.restrictScalars_le (𝒪 E)ᵐᵒᵖ]
      refine 𝔓.mark_le.2 fun f (h : Current.Fine ..) x => ?_
      rw [Submodule.restrictScalars_mem, Submodule.mem_comap, vec h, vecMul_vecMul, 𝔓.mat_mul (entries h) (mod a)]
      refine mem_value (P := ι.place _ _) ((entries h).mul (mod a) (pl a).poly RingClosed.mul) (h.choose_spec.mono fun i h u => ?_) _
      refine Submodule.span_mono ?_ (Submodule.apply_mem_span_image_of_mem_span ((J a i).map φ).vecMulLinear ((all i).2.2 _ _ _ (h u).1))
      rintro _ ⟨_, ⟨y, m, rfl⟩, rfl⟩
      obtain ⟨y, rfl⟩ := σ.surjective.comp_left y
      exact ⟨y ᵥ* J a i, ⟨_, ⟨Submodule.sum_smul_mem _ _ fun _ _ => B.vec_mem .., (iff ..).1 m⟩, (row ..).symm⟩, funext (φ.map_vecMul _ _)⟩
    rintro _ ⟨x, rfl⟩
    generalize hY : (fun i => Submodule.map (C.co (U.w (ι i))) _) = Y
    have k' := (moderate_proj φ Y).mul mod' (ι.place Q.Λ C.ν).poly (RingClosed.mul (P := Moderate))
    have rows : ∀ᶠ i in τ.𝒰, ∀ y ∈ Y i, y ᵥ* A _ (n a i) ∈ Transfer.ordinary B m (q * τ.N i) _ ∧ y ᵥ* A _ (n a i) ᵥ* J a i = y := back.mono fun i e y m => by
      subst hY; obtain ⟨f, m, rfl⟩ := m
      rw [← B.sum m.1, ← row, vecMul_vecMul, e, vecMul_one]; exact ⟨by simpa [Transfer.ordinary, Fintype.linearCombination_apply, n, B.sum m.1] using! m.2, rfl⟩
    refine ⟨𝔓.expand B Q (pl a) (x ᵥ* 𝔓.mat Q.legs (ι.place _ _) _ _), Set.mem_of_eq_of_mem (𝔓.blend_mat fine k' (.of_forall fun _ _ => rfl) x) (𝔓.blend_mem ?_ x), ?_⟩
    · obtain ⟨c, l⟩ := Moderate.uniform (x := fun i => Function.uncurry ((proj φ (Y i)).map φ * (A (U.w (ι i)) (n a i)).map φ :)) fun _ m => k' _ (by simpa using m)
      refine ⟨1 + c, ?_⟩
      filter_upwards [rows, fine.choose_spec, l, (pl a).poly.le_exp one_pos] with i h f l few u
      refine ⟨?_, Submodule.sum_smul_mem _ _ fun p _ => (f p).2.1, fun v => ?_⟩
      · simpa [Fintype.linearCombination_apply, Current.toComplex_smul, ← Matrix.map_mul] using!
          Current.toComplex_marked (Z := X) (Submodule.sum_smul_mem _ _ fun _ _ => B.vec_mem ..) ((iff ..).2 (h _ (proj_mem φ _ u)).1)
      simp only [map_sum, map_smul, smul_eq_mul]
      refine (norm_sum_le_of_le _ fun p _ => norm_mul_le_of_le (l (u, p)) (Current.norm_vec mono _ p v)).trans ?_
      grw [sum_const, nsmul_eq_mul, card_univ, show (card (B.V (deg X (n a i))) : ℝ) ≤ _ from few]; simp [add_mul, Real.exp_add]
    rw [spec', vecMul_vecMul, 𝔓.mat_mul k' (mod a)]; simp only [← Matrix.map_mul]
    exact congrArg (x ᵥ* ·) (𝔓.mat_congr (rows.mono fun _ h => congrArg (Matrix.map · φ) (funext fun u => (h _ (proj_mem φ _ u)).2)))
  · rw [Submodule.mem_comap, LinearMap.restrictScalars_apply, vec h]
    refine (mat_ball 𝔓 (P := pl a) (Q := ι.place _ _) (f := (J a · |>.map φ)) (fun _ m => atMost fun ε q => m.mono fun i ⟨u, w, e⟩ => e ▸ (up ⟨(_, _), u, w⟩).trans (Real.exp_monotone (le_add_of_nonneg_left (by positivity))))
      (mat_ball 𝔓 (fun _ m => atMost fun ε q => ?_) (fun _ _ => l) le_rfl) (by nlinarith))
    filter_upwards [m, s ε q, Current.ceil_eq pos] with i ⟨u, w, e⟩ s k
    exact e ▸ lift _ _ _ (by convert s u <;> simp [k (Classical.arbitrary _), mul_comm a]) w
  obtain ⟨v, -, rfl⟩ := onto m
  have := mat_ball 𝔓 (l := Q.legs) (P := ι.place _ _) (Q := pl a) (f := fun i => (A (U.w (ι i)) (n a i)).map φ)
    (fun _ m => atMost fun ε q => m.mono fun i ⟨u, w, e⟩ => e ▸ (down ⟨(_, _), u, w⟩).trans (Real.exp_monotone (le_add_of_nonneg_left (by positivity)))) l le_rfl
  rw [spec', vecMul_vecMul, 𝔓.mat_mul (mod a) mod', 𝔓.mat_congr (g := fun _ => 1) (back.mono fun _ e => by simp [← Matrix.map_mul, e])] at this
  rw [← 𝔓.blend_mat (P := pl a) fine (.one RingClosed.one) (by simp [one_apply])]
  exact fun y _ => mat_ball 𝔓 (s := 0) (Q := .full τ Q.Λ) (fun _ m => atMost_of_le (m.mono fun _ ⟨_, _, e⟩ => by simpa [← e] using Current.norm_vec mono ..)) this (by nlinarith [L.cast_nonneg (α := ℝ)]) () trivial

end Arakelov.Arch
