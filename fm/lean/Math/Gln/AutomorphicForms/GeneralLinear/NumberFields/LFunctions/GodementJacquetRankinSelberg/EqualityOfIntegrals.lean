import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.GodementJacquetRankinSelberg.ExtensionByZero

open Matrix MeasureTheory Filter
open scoped Classical Topology

noncomputable section
namespace WeightedShifting
namespace IntegralFamiliesAgree
variable {F : Type} [NormedField F] {n : ℕ}

theorem neg_neg' (i : Fin n) : - -i = i := by
  cases n with
  | zero => exact i.elim0
  | succ n => exact neg_neg i
def ng : Equiv.Perm (Fin n) := ⟨fun i => -i, fun i => -i, neg_neg', neg_neg'⟩
def fl (k : Mx n F) : Mx n F := fun a b => k (-b) (-a)
def st (u : Mx n F) : Mx n F := fun a b => u b.rev a.rev
theorem turn_left (u x : Mx n F) : turn (mul u x) = mul (turn x) (st u) := by
  ext k i
  simp only [turn, st, mul_apply]
  exact (Fintype.sum_equiv Fin.revPerm _ _ fun l => by simp [mul_comm]).symm
theorem turn_right (x k : Mx n F) : turn (mul x k) = mul (fl k) (turn x) := by
  ext a i
  simp only [turn, fl, mul_apply]
  exact (Fintype.sum_equiv ng _ _ fun l => by simp [mul_comm, ng]).symm
theorem fl_sharp_eq_inv (h : Mx n F) : fl (sharp h) = inv h := by ext a b; simp [fl, sharp]
theorem norm_fl_sub_one_le {k : Mx n F} : ‖fl k - one‖ ≤ ‖k - one‖ := (norm_le_iff (norm_nonneg _)).2 fun a b => by
  convert entry_le (k - one) (-b) (-a) using 2
  simp [fl, one_apply, neg_bij.1.eq_iff, eq_comm]
theorem st_unipotent {u : Mx n F} (h : Unipotent u) : Unipotent (st u) := fun i k hk => by
  rw [st, h _ _ (Fin.rev_le_rev.2 hk)]; simp [eq_comm]
theorem above_st (u : Mx n F) : above (st u) = above u := by
  rw [above, above, Finset.sum_comm]
  refine Fintype.sum_equiv Fin.revPerm _ _ fun i => Fintype.sum_equiv Fin.revPerm _ _ fun k => if_congr ?_ rfl rfl
  simp only [Fin.revPerm_apply, Fin.val_rev]; omega
theorem det_turn (x : Mx n F) : ‖(of (turn x)).det‖ = ‖(of x).det‖ := by
  have s (σ : Equiv.Perm (Fin n)) : ‖((Equiv.Perm.sign σ : ℤ) : F)‖ = 1 := by rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  rw [show of (turn x) = (((of x)ᵀ).submatrix id Fin.revPerm).submatrix ng id from rfl, det_permute, det_permute', det_transpose, norm_mul, norm_mul, s, s]
  simp
def turnHomeomorph : Mx n F ≃ₜ Mx n F where
  toFun := turn
  invFun y i k := y (-k) i.rev
  left_inv x := by ext; simp [turn]
  right_inv x := by ext; simp [turn]
  continuous_toFun := by unfold turn; fun_prop
  continuous_invFun := by fun_prop
theorem weighted_dual (c : GL (Fin n) F → ℂ) (s : ℂ) : weighted (dualWhittaker c) s = weighted (inverted c) s ∘ turn := by
  ext x
  rcases det_eq_zero_or_exists_mx x with h0 | ⟨g, rfl⟩
  · rw [weighted_zero _ _ h0, Function.comp, weighted_zero _ _ (norm_eq_zero.1 (by rw [det_turn, h0, norm_zero]))]
  · rw [weighted_toMatrix, Function.comp, weighted, det_turn]; rfl
theorem weighted_left (c : GL (Fin n) F → ℂ) (s : ℂ) {g : Mx n F} (hd : ‖(of g).det‖ = 1) (x : Mx n F) : weighted c s (mul g x) = weighted (fun y => c (gl g * y)) s x := by
  have e := mx_gl_of_det_ne_zero (x := g) fun e => by simp [e] at hd
  simpa [e, toMatrix_one_eq_one] using weighted_twoSided c s (gl g) 1 (by simp [e, hd, toMatrix_one_eq_one]) x
theorem weighted_right (c : GL (Fin n) F → ℂ) (s : ℂ) {g : Mx n F} (hd : ‖(of g).det‖ = 1) (x : Mx n F) : weighted c s (mul x g) = weighted (fun y => c (y * gl g)) s x := by
  have e := mx_gl_of_det_ne_zero (x := g) fun e => by simp [e] at hd
  simpa [e, toMatrix_one_eq_one] using weighted_twoSided c s 1 (gl g) (by simp [e, hd, toMatrix_one_eq_one]) x
theorem weighted_mul (a : ℂ) (c : GL (Fin n) F → ℂ) (s : ℂ) (x : Mx n F) : weighted (fun g => a * c g) s x = a * weighted c s x := by
  simpa using weighted_sum {()} (fun _ => a) (fun _ => c) s x
theorem weighted_add (c c' : GL (Fin n) F → ℂ) (s : ℂ) (x : Mx n F) : weighted (fun g => c g + c' g) s x = weighted c s x + weighted c' s x := by
  simpa using weighted_sum Finset.univ (fun _ => 1) ![c, c'] s x

variable {V : Type} [AddCommGroup V] [Module ℂ V] {π : Representation ℂ (GL (Fin n) F) V}
theorem smooth_of (U : OpenSubgroup (GL (Fin n) F)) {x : V} (h : ∀ k ∈ U, π k x = x) : Smooth π x := isOpen_iff_mem_nhds.2 fun g hg => by
  have : Continuous fun y : GL (Fin n) F => g⁻¹ * y := by fun_prop
  filter_upwards [(U.isOpen.preimage this).mem_nhds (by simp : g ∈ _)] with y hy
  rw [← mul_inv_cancel_left g y, map_mul, Module.End.mul_apply, h _ hy]; exact hg

variable [IsUltrametricDist F] [ProperSpace F] [MeasurableSpace F] [BorelSpace F] {μ : Measure F} {ψ : AddChar F ℂ} {δ : Fˣ} {Λ : Module.Dual ℂ V} {j j' : ℕ}
  (H : Basic n μ ψ δ) (A : Means n μ ψ) (M : IsModel π ψ Λ)
include H in
theorem turn_mp : MeasurePreserving turn (mat μ n) (mat μ n) := H.perm ((Equiv.prodComm _ _).trans (Fin.revPerm.prodCongr ng))
include H in
theorem one_le (n0 : 0 < n) (g : GL (Fin n) F) : 1 ≤ max ‖mx g‖ ‖mx g⁻¹‖ := by
  have := (entry_le (mx (g * g⁻¹)) ⟨0, n0⟩ ⟨0, n0⟩).trans (H.norm _ _)
  rw [mul_inv_cancel, toMatrix_one_eq_one, one_apply, if_pos rfl, norm_one] at this
  by_contra! h
  exact (mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) (max_lt_iff.1 h).1 (max_lt_iff.1 h).2.le).not_ge this
include H A M in
theorem eventually_whittaker_weighted_and_dual {x : V} {t : ℝ} (ht : t < 1) (hx : ∀ k, ‖mx k - one‖ ≤ t → π k x = x) : ∀ᶠ s in comap Complex.re atTop,
    Whittaker μ ψ t (weighted (coef π Λ x) s) ∧ Whittaker μ ψ⁻¹ t (weighted (dualWhittaker (coef π Λ x)) s) := by
  have c1 := (M.smooth x).continuous Λ
  have hu {u : Mx n F} (h : Unipotent u) y : Λ (π (gl u) y) = ψ (above u) * Λ y := by
    have e : of.symm (gl u).val = u := mx_gl_of_det_ne_zero (by simp [h.det])
    rw [M.whittaker _ _ (by rwa [e]), e]
  have hk {k : Mx n F} (h : ‖k - one‖ ≤ t) : ‖(of k).det‖ = 1 ∧ π (gl k) x = x := by
    have := (H.unit k (h.trans_lt ht)).1
    exact ⟨this, hx _ (by rwa [mx_gl_of_det_ne_zero fun e => by simp [e] at this])⟩
  filter_upwards [A.int _ c1 (M.moderate x), A.int _ (c1.comp continuous_inv) (M.moderate x).inverted] with s i1 i2
  rw [weighted_dual]
  refine ⟨fun _ => ⟨i1, fun u y h _ => ?_, fun k h y => ?_⟩, fun _ => ⟨?_, fun u y h _ => ?_, fun k h y => ?_⟩⟩
  · rw [weighted_left _ _ (by simp [h.det]), ← weighted_mul]; simp [coef, hu h]
  · rw [weighted_right _ _ (hk h).1]; simp only [coef, map_mul, Module.End.mul_apply, (hk h).2]; rfl
  · exact (locallyIntegrable_map_homeomorph turnHomeomorph).1 (by rwa [show (mat μ n).map turnHomeomorph = mat μ n from (turn_mp H).map_eq])
  · have h' := st_unipotent h
    rw [Function.comp, Function.comp, turn_left, weighted_right _ _ (by simp [h'.det]), ← weighted_mul]
    congr 1 with g
    have := hu h' (π (g * gl (st u))⁻¹ x)
    rw [← Module.End.mul_apply, ← map_mul, _root_.mul_inv_rev, mul_inv_cancel_left, above_st] at this
    simp only [inverted, coef, this, AddChar.inv_apply, ← _root_.mul_assoc, ← AddChar.map_add_eq_mul, _root_.mul_inv_rev]; simp
  · have h' := hk (norm_fl_sub_one_le.trans h)
    rw [Function.comp, Function.comp, turn_right, weighted_left _ _ h'.1]
    congr 1 with g
    simp only [inverted, coef]
    nth_rewrite 1 [← h'.2]
    rw [← Module.End.mul_apply, ← map_mul, _root_.mul_inv_rev, inv_mul_cancel_right]

variable (μ ψ π Λ j j') in
def Same (Φ : Mx n F → ℂ) (c : GL (Fin n) F → ℂ) (x : V) : Prop := ∀ᶠ s in comap Complex.re atTop, zeta μ Φ (weighted c s) = rankin μ j (weighted (coef π Λ x) s) ∧
  zeta μ (transform μ ψ Φ) (weighted (inverted c) s) = rankin μ j' (weighted (dualWhittaker (coef π Λ x)) s)
include H A M in
theorem same {x : V} {t : ℝ} (ht : t < 1) (hx : ∀ k, ‖mx k - one‖ ≤ t → π k x = x) {Φ : Mx n F → ℂ} {ν : Mx n F →₀ ℂ} (h : Matches μ ψ t j j' Φ ν) :
    Same π μ ψ Λ j j' Φ (coef π Λ x) (ν.sum fun h a => a • π (gl h) x) := by
  filter_upwards [eventually_whittaker_weighted_and_dual H A M ht hx] with s hs
  have e : coef π Λ (ν.sum fun h a => a • π (gl h) x) = fun g => ∑ h ∈ ν.support, ν h * coef π Λ x (g * gl h) := by ext; simp [coef, Finsupp.sum]
  constructor
  · rw [h.2.1 _ hs.1, e]
    congr 1 with y
    rw [act_apply, weighted_sum, Finsupp.sum]
    exact Finset.sum_congr rfl fun k hk => by rw [weighted_right _ _ (by simp [h.1 k hk])]
  · rw [zeta, ← (turn_mp H).integral_comp turnHomeomorph.measurableEmbedding]
    have := h.2.2 _ hs.2
    rw [weighted_dual] at this
    refine this.trans ?_
    rw [weighted_dual, e]
    congr 1 with y
    rw [act_mapDomain, Finsupp.sum, Finset.sum_apply]
    refine .trans (Finset.sum_congr rfl fun k hk => ?_) (weighted_sum _ _ (fun h g => coef π Λ x (g⁻¹ * gl h)) s _).symm
    have d := h.1 k hk
    rw [Pi.smul_apply, right, Function.comp, turn_right, fl_sharp_eq_inv, weighted_left _ _ (by rw [det_inv, d]; simp), ← mx_gl_of_det_ne_zero (x := k) (by simp [d]), ← toMatrix_inv_eq_inv]
    simp [inverted]
include H in
theorem conj (Φ : Mx n F → ℂ) (c : GL (Fin n) F → ℂ) (h : GL (Fin n) F) (s : ℂ) :
    zeta μ Φ (weighted (fun g => c (h * g * h⁻¹)) s) = zeta μ (fun y => Φ (mul (mul (mx h⁻¹) y) (mx h))) (weighted c s) ∧
    transform μ ψ (fun y => Φ (mul (mul (mx h⁻¹) y) (mx h))) = fun y => transform μ ψ Φ (mul (mul (mx h⁻¹) y) (mx h)) := by
  have d : ‖(of (mx h)).det‖ * ‖(of (mx h⁻¹)).det‖ = 1 := by rw [← norm_mul, ← det_mul, ← of_mul, ← toMatrix_mul_eq_mul]; simp [toMatrix_one_eq_one]
  have e y : mul (mul (mx h⁻¹) (mul (mul (mx h) y) (mx h⁻¹))) (mx h) = y := by
    simp only [← mul_assoc]; rw [mul_assoc _ (mx h⁻¹), ← toMatrix_mul_eq_mul, inv_mul_cancel, toMatrix_one_eq_one, mul_one, one_mul]
  refine ⟨?_, funext fun y => ?_⟩
  · rw [zeta, zeta, eq_comm, ← H.integral_twoSided d]
    simp only [e, weighted_twoSided _ _ _ _ d]
  · rw [transform, transform, ← H.integral_twoSided d]
    simp only [e, of_mul, Matrix.mul_assoc]
    congr 1 with x
    rw [trace_mul_comm]; simp only [Matrix.mul_assoc]
end IntegralFamiliesAgree
open IntegralFamiliesAgree

theorem s_result (h1 : St_basic) (h2 : TestFunctionProperties) (h6 : St_box) (h10 : St_functions) (h11 : St_means) : St_result := fun F _ _ _ _ _ μ ψ δ S n j j' V _ _ π Λ hn M => by
  have n0 : 0 < n := by omega
  have H : Basic n μ ψ δ := h1 F μ ψ δ n S n0
  have T : Tests n μ ψ δ := h2 F μ ψ δ n S n0
  have A : Means n μ ψ := h11 F μ ψ δ n S n0
  have Fn := h10 F μ ψ δ n S n0 j j' hn
  have box {ψ : AddChar F ℂ} (S : IsSelfDual μ ψ δ) {j : ℕ} (hj : j + 2 ≤ n) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) {W : Mx n F → ℂ} (hW : Whittaker μ ψ t W) :
      Integrable (W ∘ firstCol n) (vec μ (j + 1)) := by
    obtain ⟨ε, h0, h⟩ := h6 F μ ψ δ n S n0 j hj t ht
    obtain ⟨e, he⟩ := S.exists_small h0
    obtain ⟨L, h⟩ := h e he.le
    exact (h W (.inl hW)).1
  have lev (x : V) := (eventually_Ioo.and (M.smooth x).level).exists
  have agree {Φ : Mx n F → ℂ} (hΦ : IsTest Φ) {l : Module.Dual ℂ V} {y x : V} (hm : Moderate (coef π l y)) (h : Same π μ ψ Λ j j' Φ (coef π l y) x) :
      Agree μ ψ Φ (coef π l y) j j' (coef π Λ x) := by
    obtain ⟨t, ht, hx⟩ := lev x
    have c1 := (M.smooth y).continuous l
    constructor
    · filter_upwards [h, eventually_whittaker_weighted_and_dual H A M ht.2 hx, A.int _ c1 hm] with s a b c using ⟨hΦ.integrable_mul c, box S (by omega) ht b.1, a.1⟩
    · filter_upwards [h, eventually_whittaker_weighted_and_dual H A M ht.2 hx, A.int _ (c1.comp continuous_inv) hm.inverted] with s a b c
        using ⟨(T.inversion Φ hΦ).1.integrable_mul c, box H.inv (by omega) ht b.2, a.2⟩
  refine ⟨fun x => ?_, ?_⟩
  · obtain ⟨t, ht, hx⟩ := lev x
    obtain ⟨Φ, hΦ, hm⟩ := (Fn t ht).1
    obtain ⟨t', ht', -, -, hl⟩ := (eventually_Ioo.and (T.uniform Φ hΦ)).exists
    obtain ⟨U, p, -, hp, -, h⟩ := A.mean V π M.smooth t' ht'
    obtain ⟨m, h⟩ := h Λ x (M.moderate x)
    refine ⟨Φ, hΦ, _, ⟨x, Λ ∘ₗ p, smooth_of U fun k hk => ?_, rfl⟩, agree hΦ m ?_⟩
    · exact congrArg (Λ ∘ₗ ·) (hp _ (U.inv_mem hk)).2
    · have := same H A M ht.2 hx hm
      rw [Finsupp.sum_single_index (by simp), ← toMatrix_one_eq_one, gl_toMatrix, map_one, one_smul, Module.End.one_apply] at this
      filter_upwards [this, h Φ hΦ hl] with s a b using ⟨b.1.trans a.1, b.2.trans a.2⟩
  rintro Φ hΦ _ ⟨x, l, hl, rfl⟩
  let E : Submodule ℂ (Module.Dual ℂ V) :=
    { carrier := {l | Moderate (coef π l x) ∧ ∃ y, Same π μ ψ Λ j j' Φ (coef π l x) y}
      zero_mem' := ⟨⟨0, 0, by simp [coef]⟩, 0, .of_forall fun s => by simp [zeta, rankin, weighted, extend, coef, inverted, dualWhittaker]⟩
      smul_mem' := fun a l ⟨⟨C, N, h⟩, y, h'⟩ => ⟨⟨‖a‖ * C, N, fun g => by
        rw [_root_.mul_assoc]; exact (norm_mul a _).trans_le (mul_le_mul_of_nonneg_left (h g) (norm_nonneg _))⟩, a • y, h'.mono fun s hs => by
          have e1 : coef π (a • l) x = fun g => a * coef π l x g := rfl
          have e2 : coef π Λ (a • y) = fun g => a * coef π Λ y g := by ext; simp [coef]
          have e3 (c : GL (Fin n) F → ℂ) : inverted (fun g => a * c g) = fun g => a * inverted c g := rfl
          simp only [zeta, rankin, weighted_dual, Function.comp] at hs ⊢
          simp only [e1, e2, e3, weighted_mul, mul_left_comm _ a, integral_const_mul, hs.1, hs.2, and_self]⟩
      add_mem' := fun {l l'} ⟨m, y, h⟩ ⟨m', y', h'⟩ => ⟨by
          obtain ⟨C, N, C0, m⟩ := m.nonneg
          obtain ⟨C', N', C0', m'⟩ := m'.nonneg
          refine ⟨C + C', N + N', fun g => (norm_add_le _ _).trans ?_⟩
          have := one_le H n0 g
          rw [_root_.add_mul]
          exact add_le_add ((m g).trans (by gcongr; omega)) ((m' g).trans (by gcongr; omega)), y + y', by
          filter_upwards [(agree hΦ m h).1, (agree hΦ m h).2, (agree hΦ m' h').1, (agree hΦ m' h').2] with s a b c d
          have e1 : coef π (l + l') x = fun g => coef π l x g + coef π l' x g := rfl
          have e2 : coef π Λ (y + y') = fun g => coef π Λ y g + coef π Λ y' g := by ext; simp [coef]
          have e3 (c c' : GL (Fin n) F → ℂ) : inverted (fun g => c g + c' g) = fun g => inverted c g + inverted c' g := rfl
          simp only [zeta, rankin, weighted_dual, Function.comp_def, Pi.mul_def] at a b c d ⊢
          simp only [e1, e2, e3, weighted_add, _root_.mul_add, integral_add a.1 c.1, integral_add b.1 d.1, integral_add a.2.1 c.2.1, integral_add b.2.1 d.2.1,
            a.2.2, b.2.2, c.2.2, d.2.2, and_self]⟩ }
  have hE (h : GL (Fin n) F) : Λ ∘ₗ π h ∈ E := by
    constructor
    · obtain ⟨C, N, C0, m⟩ := (M.moderate x).nonneg
      refine ⟨C * max ‖mx h‖ ‖mx h⁻¹‖ ^ N, N, fun g => (show _ = ‖coef π Λ x (h * g)‖ by simp [coef]).trans_le ((m _).trans ?_)⟩
      rw [_root_.mul_assoc, ← mul_pow, _root_.mul_inv_rev, toMatrix_mul_eq_mul, toMatrix_mul_eq_mul]
      gcongr
      refine max_le ((H.norm _ _).trans ?_) ((H.norm _ _).trans ((mul_comm _ _).trans_le ?_))
      · gcongr <;> exact le_max_left _ _
      · gcongr <;> exact le_max_right _ _
    obtain ⟨t, ht, hx⟩ := lev (π h x)
    obtain ⟨ν, hν⟩ := (Fn t ht).2 _ (hΦ.twoSided (det_mx_ne_zero h⁻¹) (det_mx_ne_zero h))
    refine ⟨ν.sum fun k a => a • π (gl k) (π h x), (same H A M ht.2 hx hν).mono fun s hs => ?_⟩
    have e : coef π (Λ ∘ₗ π h) x = fun g => coef π Λ (π h x) (h * g * h⁻¹) := by ext; simp [coef]
    have e' : inverted (coef π (Λ ∘ₗ π h) x) = fun g => inverted (coef π Λ (π h x)) (h * g * h⁻¹) := by ext; simp [e, inverted, _root_.mul_assoc]
    rw [e', e, (conj H _ _ h s).1, (conj H _ _ h s).1, ← (conj H _ 0 h s).2]
    exact hs
  obtain ⟨t, ht, ⟨-, -, hΦl⟩, hlt⟩ := (eventually_Ioo.and ((T.uniform Φ hΦ).and hl.level)).exists
  obtain ⟨U, p, hU, hp, hq, h⟩ := A.mean V π M.smooth t ht
  have := M.finite U
  set N := Submodule.span ℂ {x | ∀ h ∈ U, π h x = x}
  have top : E.map N.subtype.dualMap = ⊤ := by
    rw [← Submodule.span_eq (E.map _)]
    refine Submodule.span_eq_top_of_ne_zero fun z hz => ?_
    obtain ⟨g, hg⟩ := Function.ne_iff.1 fun e => hz (Subtype.ext (M.inj z e))
    exact ⟨_, ⟨_, hE g, rfl⟩, hg⟩
  obtain ⟨l', ⟨m, y, hy⟩, e⟩ : N.subtype.dualMap l ∈ E.map N.subtype.dualMap := top ▸ trivial
  obtain rfl : l = l' ∘ₗ p := LinearMap.ext fun z =>
    (hq l z fun k hk => by simpa [Module.Dual.transpose_apply] using LinearMap.congr_fun (hlt _ ((hU _).1 (U.inv_mem hk))) z).symm.trans
      (LinearMap.congr_fun e ⟨p z, Submodule.subset_span fun k hk => LinearMap.congr_fun (hp k hk).1 z⟩).symm
  obtain ⟨m', h⟩ := h l' x m
  refine ⟨y, agree hΦ m' ?_⟩
  filter_upwards [hy, h Φ hΦ hΦl] with s a b using ⟨b.1.trans a.1, b.2.trans a.2⟩

end WeightedShifting
