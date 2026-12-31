import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.PowerSeries.FunctionCoefficients
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.Assembly.GoodThickening
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.IntegralFamilies.IntegralSeries

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.B
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions Matrix Filter
section
variable {R : Type} [CommRing R]
theorem exists_minor_det_ne_zero_of_injective [Nontrivial R] {S : Type} (N : ℕ) : ∀ M : S → Fin N → R, (∀ x : Fin N → R, (∀ s, ∑ j, M s j * x j = 0) → x = 0) → ∃ s : Fin N → S, (of fun k j => M (s k) j).det ≠ 0 := by
  induction N with
  | zero => exact fun M _ => ⟨Fin.elim0, by simp⟩
  | succ N ih =>
    intro M h
    obtain ⟨s, hs⟩ := ih (fun s j => M s j.succ) fun x hx => funext fun j => congrFun (h (Fin.cons 0 x) fun s => by simpa [Fin.sum_univ_succ] using hx s) j.succ
    by_contra! c
    refine hs ?_
    have := congrFun (h (fun j => (-1) ^ (j : ℕ) * (of fun k l => M (s k) (j.succAbove l)).det) fun u => by
      refine .trans ?_ (c (Fin.cons u s))
      rw [det_succ_row_zero]
      exact Finset.sum_congr rfl fun j _ => by rw [mul_left_comm, mul_assoc]; rfl) 0
    simpa using this
theorem id_min [IsDomain R] {S ι : Type} [Fintype ι] [DecidableEq ι] (M : S → ι → R) : (∀ x : ι → R, (∀ s, ∑ j, M s j * x j = 0) → x = 0) ↔ ∃ s : ι → S, (of fun k j => M (s k) j).det ≠ 0 := by
  refine ⟨fun h => ?_, fun ⟨s, hs⟩ x hx => eq_zero_of_mulVec_eq_zero hs (funext fun k => hx (s k))⟩
  let e := Fintype.equivFin ι
  obtain ⟨s, hs⟩ := exists_minor_det_ne_zero_of_injective _ (fun s j => M s (e.symm j)) fun x hx => funext fun j => by
    simpa using congrFun (h (x ∘ e) fun s => by rw [← hx s, ← e.sum_comp]; simp) (e.symm j)
  refine ⟨s ∘ e, ?_⟩
  rw [← det_submatrix_equiv_self e.symm]
  convert hs
  ext k j; simp
variable {n : Type} [Fintype n] [DecidableEq n]
def idM {G : Type} (o : n) (r : G → Matrix n n R) : Option (G × n × n) → n × n → R
  | none, j => single j.1 j.2 (1 : R) o o
  | some s, j => (single j.1 j.2 1 * r s.1 - r s.1 * single j.1 j.2 1 : Matrix n n R) s.2.1 s.2.2
theorem commutant_scalar_iff_exists_minor_det_ne_zero [IsDomain R] {G : Type} (o : n) (r : G → Matrix n n R) :
    (∀ Z, (∀ q, Z * r q = r q * Z) → ∃ s, Z = scalar n s) ↔ ∃ s : n × n → _, (of fun k j => idM o r (s k) j).det ≠ 0 := by
  rw [← id_min]
  have e : ∀ Z : Matrix n n R, (∀ s, ∑ j, idM o r s j * Z j.1 j.2 = 0) ↔ Z o o = 0 ∧ ∀ q, Z * r q = r q * Z := fun Z => by
    have z : Z = ∑ j : n × n, Z j.1 j.2 • single j.1 j.2 1 := by
      rw [Fintype.sum_prod_type]; simpa using matrix_eq_sum_single Z
    rw [Option.forall, Prod.forall]
    refine and_congr (Eq.congr_left ?_) (forall_congr' fun q => ?_)
    · conv_rhs => rw [z]
      simp only [idM, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, mul_comm]
    rw [← sub_eq_zero (a := Z * _), ← Matrix.ext_iff, Prod.forall]
    refine forall₂_congr fun k l => Eq.congr_left ?_
    conv_rhs => rw [z]
    simp only [idM, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib, smul_mul_assoc, mul_smul_comm, ← smul_sub, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  refine ⟨fun h x hx => ?_, fun h Z hZ => ⟨Z o o, sub_eq_zero.1 (Matrix.ext fun k l => congrFun (h (fun j => (Z - scalar n (Z o o)) j.1 j.2) ((e _).2 ⟨by simp, fun q => ?_⟩)) (k, l))⟩⟩
  · obtain ⟨a, b⟩ := (e (of fun k l => x (k, l))).1 hx
    obtain ⟨s, hs⟩ := h _ b
    rw [hs] at a
    obtain rfl : s = 0 := by simpa using a
    exact funext fun j => by simpa using congrFun (congrFun hs j.1) j.2
  · rw [sub_mul, mul_sub, hZ, (scalar_commute _ (fun _ => .all _ _) _).eq]
theorem id_lift {K I : Type} [CommRing K] [IsDomain K] (o : n) (φ : R →+* K) (L : (I → Matrix n n R) → Matrix n n R) (L0 : (I → Matrix n n K) → Matrix n n K) (l : IsLinearMap R L) (l0 : IsLinearMap K L0)
    (t : ∀ ξ, (L ξ).trace = 0) (c : ∀ ξ, L0 (fun i => (ξ i).map φ) = (L ξ).map φ) (s : ∀ W : Matrix n n K, W.trace = 0 → ∃ ξ, L0 ξ = W)
    (d : ∀ ξ : I → Matrix n n K, ∃ u : K, u ≠ 0 ∧ ∃ η : I → Matrix n n R, (fun i => (η i).map φ) = u • ξ) (ξ : I → Matrix n n K) (h : L0 ξ = 0) :
    ∃ u : K, u ≠ 0 ∧ ∃ η : I → Matrix n n R, L η = 0 ∧ (fun i => (η i).map φ) = u • ξ := by
  choose N hN using fun x : {x : n × n // x ≠ (o, o)} => s (single x.1.1 x.1.2 1 - (single x.1.1 x.1.2 (1 : K)).trace • single o o 1) (by simp)
  choose u u0 η hη using d
  let S : Matrix {x : n × n // x ≠ (o, o)} {x : n × n // x ≠ (o, o)} R := of fun y x => L (η (N x)) y.1.1 y.1.2
  let b := cramer S fun y => L (η ξ) y.1.1 y.1.2
  have e1 : S.map φ = diagonal fun x => u (N x) := Matrix.ext fun y x => by
    have := congrFun (congrFun (c (η (N x))) y.1.1) y.1.2
    rw [hη, l0.2, hN] at this
    refine this.symm.trans ?_
    have y0 : ¬ (o = y.1.1 ∧ o = y.1.2) := fun a => y.2 (Prod.ext a.1.symm a.2.symm)
    by_cases a : y = x
    · subst a; simp [y0]
    · have : ¬ (x.1.1 = y.1.1 ∧ x.1.2 = y.1.2) := fun a' => a (Subtype.ext (Prod.ext a'.1.symm a'.2.symm))
      simp [y0, this, a]
  have e2 : ∀ x, φ (b x) = 0 := fun x => by
    simp only [b, cramer_eq_adjugate_mulVec, mulVec, dotProduct, map_sum, map_mul]
    refine Finset.sum_eq_zero fun y _ => mul_eq_zero_of_right _ ?_
    have := congrFun (congrFun (c (η ξ)) y.1.1) y.1.2
    rw [hη, l0.2, h, smul_zero] at this
    exact this.symm
  refine ⟨φ S.det * u ξ, mul_ne_zero ?_ (u0 _), S.det • η ξ - ∑ x, b x • η (N x), ?_, ?_⟩
  · rw [RingHom.map_det, RingHom.mapMatrix_apply, e1, det_diagonal]; exact Finset.prod_ne_zero_iff.2 fun _ _ => u0 _
  · have k : ∀ y : n × n, y ≠ (o, o) → L (S.det • η ξ - ∑ x, b x • η (N x)) y.1 y.2 = 0 := fun y hy => by
      have := congrFun (mulVec_cramer S fun y => L (η ξ) y.1.1 y.1.2) ⟨y, hy⟩
      change (l.mk' L _) _ _ = 0
      simp only [map_sub, map_sum, map_smul, Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, sub_eq_zero]
      exact this.symm.trans (Finset.sum_congr rfl fun _ _ => mul_comm _ _)
    ext a b
    by_cases e : (a, b) = (o, o)
    · obtain ⟨rfl, rfl⟩ := e
      exact (Finset.sum_eq_single o (fun m _ hm => k (m, m) fun e => hm (congrArg Prod.fst e)) (by simp)).symm.trans (t _)
    · exact k _ e
  · rw [mul_smul, ← hη]
    ext i a b
    simp [Matrix.sum_apply, e2]
def idD {S : Type} [CommRing S] (f : R →+* S) : DualNumber R →+* DualNumber S where
  toFun x := ⟨f x.fst, f x.snd⟩
  map_one' := by ext <;> simp
  map_zero' := by ext <;> simp
  map_add' x y := TrivSqZeroExt.ext (map_add f _ _) (map_add f _ _)
  map_mul' x y := TrivSqZeroExt.ext (map_mul f _ _) ((congrArg f (DualNumber.snd_mul x y)).trans (.trans (by rw [map_add, map_mul, map_mul]; rfl) (DualNumber.snd_mul _ _).symm))
theorem id_cup (ck : CupProductAlgebra) {S : Type} [CommRing S] (f : R →+* S) {g : ℕ} (r x y r' x' y' : Fin g ⊕ Fin g → Matrix n n R) (u : ∀ i, IsUnit (r i)) :
    (cup (du (fun i => (r i).map f) fun i => (r' i).map f) (du (fun i => (x i).map f) fun i => (x' i).map f) (du (fun i => (y i).map f) fun i => (y' i).map f)).snd =
      f (cup (du r r') (du x x') (du y y')).snd :=
  congrArg TrivSqZeroExt.snd (((ck _ n g).2.1 (du r r') (du x x') (du y y') fun i => ((ck R n g).2.1 r x y u).2.2.2.2.1 i r').2.2.1 _ (idD f))
end
section
variable {p : ℕ} [Fact p.Prime] {X : Fr p} {σ : Type}
def idG (f : X.Q → PS p σ) : Prop := ∀ r < (1 : ℝ), 0 < r → ∃ M, ∃ δ < 1, ∀ I : σ →₀ ℕ, HasGeometricDifferenceBound (M * r⁻¹ ^ I.degree) δ fun q => f q I
theorem idG.gw {f : X.Q → PS p σ} (h : idG f) (q) : ConvergesOnOpenPolydisc₄ (f q) := fun r a b => let ⟨M, _, _, c⟩ := h r a b; ⟨M, fun I => by simpa [IteratedDifference₂] using (c I).2 [] q⟩
theorem idG.op {f : X.Q → PS p σ} (h : idG f) {T} (o : EvOp T) : idG fun q I => T (fun y => f y I) q := fun r a b =>
  let ⟨M, δ, c, d⟩ := h r a b; let ⟨ε, e, C, k⟩ := o.bd δ c; ⟨C * M, ε, e, fun I => mul_assoc C M _ ▸ k _ _ (d I)⟩
theorem id_hs {ι : Type} {f : ι → X.F} {c : ι → ℂ_[p]} {g : X.F} (h : ∀ q, HasSum (fun i => f i q * c i) (g q)) (l) : ∀ q, HasSum (fun i => IteratedDifference₂ l (f i) q * c i) (IteratedDifference₂ l g q) := by
  induction l with
  | nil => exact h
  | cons x l i => exact fun q => by simpa only [IteratedDifference₂, sub_mul] using (i (x * q)).sub (i q)
theorem id_tail [Finite σ] {f : X.Q → PS p σ} (h : idG f) {t : σ → ℂ_[p]} (ht : ∀ i, ‖t i‖ < 1) {g : X.F} (hg : ∀ q, HasSum (fun I : σ →₀ ℕ => f q I * I.prod fun i m => t i ^ m) (g q)) :
    ∃ δ < 1, ∀ ε > 0, ∀ᶠ S : Finset (σ →₀ ℕ) in atTop, ∀ l y, ‖IteratedDifference₂ l (g - ∑ I ∈ S, (I.prod fun i m => t i ^ m) • fun q => f q I) y‖ ≤ ε * δ ^ l.length := by
  classical
  have := Fintype.ofFinite σ
  obtain ⟨r, r1, r2⟩ := exists_between ((pi_norm_lt_iff zero_lt_one).2 ht)
  have r0 := (norm_nonneg t).trans_lt r1
  obtain ⟨M, δ, a, b⟩ := h r r2 r0
  refine ⟨max 0 δ, by simp [a], fun ε e => ?_⟩
  have := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := r⁻¹ * ‖t‖) (by positivity) (by rw [inv_mul_lt_iff₀ r0]; simpa)).const_mul M
  obtain ⟨N, hN⟩ := eventually_atTop.1 (this.eventually (ge_mem_nhds (by simpa using e : M * 0 < ε)))
  refine (eventually_ge_atTop (Finsupp.finite_of_degree_le N).toFinset).mono fun S hS l y => ?_
  have k := id_hs (f := fun I q => f q I) (c := fun I => if I ∈ S then 0 else I.prod fun i m => t i ^ m) (g := g - ∑ I ∈ S, (I.prod fun i m => t i ^ m) • fun q => f q I) (fun q => by
    convert (hg q).sub (hasSum_sum_of_ne_finset_zero (f := fun I => if I ∈ S then f q I * I.prod fun i m => t i ^ m else 0) (s := S) fun I hI => if_neg hI) using 1
    · funext I; split_ifs <;> simp
    · rw [Pi.sub_apply, Finset.sum_apply]
      exact congrArg _ (Finset.sum_congr rfl fun I hI => by rw [if_pos hI, mul_comm]; rfl)) l y
  refine le_of_tendsto' k.norm fun U => IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun I _ => ?_
  split_ifs with hI
  · simp only [mul_zero, norm_zero]; positivity
  have d : N ≤ I.degree := le_of_not_ge fun d => hI (hS (by simpa using d))
  have e1 : ‖I.prod fun i m => t i ^ m‖ ≤ ‖t‖ ^ I.degree := by
    rw [Finsupp.prod, norm_prod, Finsupp.degree_apply, ← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => by rw [norm_pow]; gcongr; exact norm_le_pi_norm t i
  have e2 := (ev_mono (b I) le_rfl (le_max_right 0 δ) (le_max_left _ _)).2 l y
  rw [norm_mul]
  refine (mul_le_mul e2 e1 (norm_nonneg _) ((norm_nonneg _).trans e2)).trans ?_
  rw [mul_right_comm, mul_assoc M, ← mul_pow]
  exact mul_le_mul_of_nonneg_right (hN _ d) (by positivity)
theorem id_key [Finite σ] {f : X.Q → PS p σ} (h : idG f) {t : σ → ℂ_[p]} (ht : ∀ i, ‖t i‖ < 1) {g : X.F} (hg : ∀ q, HasSum (fun I : σ →₀ ℕ => f q I * I.prod fun i m => t i ^ m) (g q)) :
    Continuous g ∧ ∀ T, EvOp T → ∀ q, HasSum (fun I : σ →₀ ℕ => T (fun y => f y I) q * I.prod fun i m => t i ^ m) (T g q) := by
  obtain ⟨δ, a, b⟩ := id_tail h ht hg
  have m : ∀ I, (fun q => f q I) ∈ evS X := fun I => let ⟨_, ε, c, d⟩ := h 2⁻¹ (by norm_num) (by norm_num); ⟨_, ε, c, d I⟩
  have ms : ∀ S : Finset (σ →₀ ℕ), (∑ I ∈ S, (I.prod fun i m => t i ^ m) • fun q => f q I) ∈ evS X := fun S => Submodule.sum_mem _ fun I _ => Submodule.smul_mem _ _ (m I)
  have c : Continuous g := TendstoUniformly.continuous (p := atTop) (F := fun S : Finset (σ →₀ ℕ) => ∑ I ∈ S, (I.prod fun i m => t i ^ m) • fun q => f q I)
    (Metric.tendstoUniformly_iff.2 fun ε e => (b (ε / 2) (by positivity)).mono fun S hS y => by
      rw [dist_eq_norm]; exact (hS [] y).trans_lt (by simpa using e)) (.of_forall fun S => let ⟨_, _, _, d⟩ := ms S; d.1)
  refine ⟨c, fun T o q => ?_⟩
  obtain ⟨δ', -, C, d⟩ := o.bd δ a
  obtain ⟨L, hL⟩ := o.lin
  refine Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun ε e => (b (ε / (|C| + 1)) (by positivity)).mono fun S hS => ?_
  have an : HasGeometricDifferenceBound _ δ _ := ⟨c.sub (let ⟨_, _, _, d⟩ := ms S; d.1), hS⟩
  have mg : g ∈ evS X := by simpa using (evS X).add_mem ⟨_, δ, a, an⟩ (ms S)
  have := (d _ _ an).2 [] q
  rw [hL _ ⟨_, δ, a, an⟩, map_sub, map_sum, ← hL _ mg] at this
  simp only [map_smul, ← hL _ (m _), IteratedDifference₂, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, List.length_nil, pow_zero, mul_one] at this
  rw [mem_closedBall_iff_norm']
  simp only [mul_comm (T _ q)]
  refine this.trans ?_
  rw [mul_div_assoc', div_le_iff₀ (by positivity), mul_comm]
  exact mul_le_mul_of_nonneg_left ((le_abs_self C).trans (by simp)) e.le
theorem id_mul {f h : PS p σ} {M N : ℝ} (a : ∀ I, ‖f I‖ ≤ M) (b : ∀ I, ‖h I‖ ≤ N) (I) : ‖(f * h) I‖ ≤ M * N := by
  classical
  have := (norm_nonneg _).trans (a 0)
  have := (norm_nonneg _).trans (b 0)
  change ‖MvPowerSeries.coeff I (f * h)‖ ≤ _
  rw [MvPowerSeries.coeff_mul]
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun x _ => (norm_mul_le _ _).trans (mul_le_mul (a _) (b _) (norm_nonneg _) ‹_›)
variable {n : Type} [Fintype n] [DecidableEq n]
omit [DecidableEq n] in
theorem norm_coeff_matrix_mul_le {f h : Matrix n n (PS p σ)} {M N : ℝ} (a : ∀ k l I, ‖f k l I‖ ≤ M) (b : ∀ k l I, ‖h k l I‖ ≤ N) (k l I) : ‖(f * h) k l I‖ ≤ M * N := by
  change ‖MvPowerSeries.coeff I ((f * h) k l)‖ ≤ _
  rw [mul_apply, map_sum]
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg ((norm_nonneg _).trans (id_mul (a k k) (b k k) 0)) fun m _ => id_mul (a k m) (b m l) I
variable {ρ : X.Q →* Matrix n n (PS p σ)} {D D' : X.Q → Matrix n n (PS p σ)}
theorem id_one (d : De ρ D) : D 1 = 0 := by simpa using d.2 1 1
omit [Fintype n] [DecidableEq n] in
theorem id_cl (a : ∀ k l I, Continuous fun q => D q k l I) (b : ∀ k l I, Continuous fun q => D' q k l I) : IsClosed {q | D q = D' q} := by
  simp only [← Matrix.ext_iff, Set.ofPred_forall]
  exact isClosed_iInter fun k => isClosed_iInter fun l => M.mk_cl (a k l) (b k l)
theorem isContinuousDerivation_ext_generators (d : De ρ D) (d' : De ρ D') (h : D ∘ X.z = D' ∘ X.z) : D = D' := funext fun q =>
  M.mk_ind X.pro X.sf ⟨⟨{q | D q = D' q}, fun {x y} a b => by rw [Set.mem_ofPred_eq, d.2, d'.2, a, b]⟩, (id_one d).trans (id_one d').symm⟩ (id_cl d.1 d'.1) (congrFun h) q
variable (X) in
def idC : Submodule ℂ_[p] X.F where
  carrier := {f | Continuous f}
  zero_mem' := continuous_const
  add_mem' := Continuous.add
  smul_mem' c _ h := h.const_smul c
theorem id_cm (a : ∀ k l I, Continuous fun q => D q k l I) (P P' : Matrix n n (PS p σ)) : ∀ k l I, Continuous fun q => (P * D q * P') k l I := ev_m_mul (S := idC X) a P P'
theorem id_gen (f : IsIntegralResiduallyTrivial ρ) (s : HasScalarCommutant₂ ρ) (Z) (h : ∀ i, Z * ρ (X.z i) = ρ (X.z i) * Z) : ∃ s, Z = scalar n s := s Z fun q =>
  M.mk_ind X.pro X.sf ⟨⟨{q | Z * ρ q = ρ q * Z}, fun {x y} a b => by rw [Set.mem_ofPred_eq, map_mul, ← mul_assoc, a, mul_assoc, b, mul_assoc]⟩, by simp⟩
    (id_cl (by simpa using id_cm (fun k l I => (f k l I).1) Z 1) (by simpa using id_cm (fun k l I => (f k l I).1) 1 Z)) h q
variable [Finite σ] [Nonempty n]
theorem id_g0 (rp : FamiliesDerivationsFromGenerators) (f : IsIntegralResiduallyTrivial ρ) (k l) : idG fun q => ρ q k l := fun r a b => let ⟨δ, c, d⟩ := (rp.2 p X σ n ρ f).1 r a b; ⟨1, δ, c, fun I => by rw [one_mul]; exact d k l I⟩
theorem id_g1 (rp : FamiliesDerivationsFromGenerators) (f : IsIntegralResiduallyTrivial ρ) (d : De ρ D) {M : ℝ} (h : ∀ i k l I, ‖D (X.z i) k l I‖ ≤ M) (k l) : idG fun q => D q k l := by
  have b : ∀ q k l I, ‖D q k l I‖ ≤ |M| := fun q => SurfaceGroupOuterActions.M.mk_ind X.pro X.sf ⟨⟨{q | ∀ k l I, ‖D q k l I‖ ≤ |M|}, fun {x y} a b k l I => by
      rw [d.2]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (by simpa using norm_coeff_matrix_mul_le a (fun k l I => ((f k l I).2 y).1) k l I) (by simpa using norm_coeff_matrix_mul_le (fun k l I => ((f k l I).2 x).1) b k l I))⟩,
      fun k l I => by rw [id_one d]; exact norm_zero.trans_le (abs_nonneg M)⟩ (by
      change IsClosed {q | ∀ k l I, ‖D q k l I‖ ≤ |M|}
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun k => isClosed_iInter fun l => isClosed_iInter fun I => isClosed_le (d.1 k l I).norm continuous_const) (fun i k l I => (h i k l I).trans (le_abs_self M)) q
  obtain ⟨u, u0, u1⟩ := NormedField.exists_norm_lt ℂ_[p] (r := (|M| + 1)⁻¹) (by positivity)
  have u2 : ∀ q k l I, ‖u * D q k l I‖ < 1 := fun q k l I => by
    rw [norm_mul, ← inv_mul_cancel₀ (a := |M| + 1) (by positivity)]
    exact mul_lt_mul'' u1 ((b q k l I).trans_lt (by simp)) (norm_nonneg _) (norm_nonneg _)
  let B : X.Q →* Matrix (n ⊕ n) (n ⊕ n) (PS p σ) := ⟨⟨fun q => fromBlocks (ρ q) (u • D q) 0 (ρ q), by simp [id_one d]⟩, fun x y => by simp [fromBlocks_multiply, d.2, add_comm]⟩
  have fB : IsIntegralResiduallyTrivial B := by
    rintro (k | k) (l | l) I
    · refine ⟨(f k l I).1, fun q => ⟨((f k l I).2 q).1, ?_⟩⟩
      rw [← fromBlocks_one]; exact ((f k l I).2 q).2
    · refine ⟨(d.1 k l I).const_mul u, fun q => ⟨(u2 q k l I).le, ?_⟩⟩
      rw [← fromBlocks_one]; exact (congrArg norm (sub_zero _)).trans_lt (u2 q k l 0)
    · refine ⟨continuous_const (y := 0), fun q => ⟨norm_zero.trans_le zero_le_one, ?_⟩⟩
      rw [← fromBlocks_one]; exact (congrArg norm (sub_zero _)).trans_lt (norm_zero.trans_lt zero_lt_one)
    · refine ⟨(f k l I).1, fun q => ⟨((f k l I).2 q).1, ?_⟩⟩
      rw [← fromBlocks_one]; exact ((f k l I).2 q).2
  intro r a c
  obtain ⟨N, δ, e, g⟩ := id_g0 rp fB (.inl k) (.inr l) r a c
  refine ⟨‖u⁻¹‖ * N, δ, e, fun I => ?_⟩
  convert hasGeometricDifferenceBound_smul u⁻¹ (g I) using 1
  · ring
  · exact funext fun q => (inv_mul_cancel_left₀ (norm_pos_iff.1 u0) _).symm
end
end ProPGrothendieck.SurfaceGroupOuterActions.B
