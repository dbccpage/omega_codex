import Gln.ArtinConjecture.AllFields.EveryField.Operators.Boundary.LeviZetaOperator.TotalSystem
import Gln.ArtinConjecture.AllFields.EveryField.Operators.Boundary.LeviZetaOperator.OneFactor
import Gln.ArtinConjecture.AllFields.Complexes.Boundary.LatticeCount.SmoothFamilies
noncomputable section
open scoped Classical Pointwise
namespace ArtinAllFields.EF.Op.Bd.Lev
open Ch ArtinAllFields.Cx Lc Filter Function Topology
open Box (firstComponents secondComponents)
open Kron (IsTest IsDist)
attribute [-simp] Matrix.coe_units_inv
variable {p N n n' : ℕ} [Fact p.Prime] {K R W V ι ι' : Type} [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R] [AddCommGroup W] [Module R W]
  [AddCommGroup V] [Module R V] [Fintype ι] [Fintype ι']
  [NeZero n] [NeZero n'] [NeZero N] {X : Side p K} {S S' : Set (Pl K)} {χ : Kˣ →* R} {σ : Submodule R (LA n n' K → W)} {A : Set (Pos K)} {h : LA n n' K → W}
  {la : (Af K)ˣ → (Af K)ˣ → R}
open OneFactor (src zetaKernelWeight cl)
open scoped ArtinAllFields.Cx.Tr
set_option maxHeartbeats 500000

theorem functions_le_span_products : (scal n n' X S').fns R ≤ .span R {h | ∃ f ∈ (Cx.ZetaPairing.scal n X S').fns R, ∃ g ∈ (Cx.ZetaPairing.scal n' X S').fns R, h = fun a : LA n n' K => g a.2 • f a.1} := fun ψ m => by
  have s : IsSch .univ ψ := ⟨m.1, m.2.1, Set.subset_univ _⟩
  have c := ArtinAllFields.Bd.LatticeCount₂.isSchwartz_curry₂ s
  have e : ψ = ∑ g ∈ c.finite.toFinset, fun a => g a.2 • if (fun b => ψ (a.1, b)) = g then (1 : R) else 0 := by ext a; simp
  rw [e]; refine sum_mem fun g k => ?_
  by_cases z : 0 = g; simp [← z, ← Pi.zero_def]
  have c := c.comp (fun x => if x = g then (1 : R) else 0) (if_neg z)
  refine Submodule.subset_span ⟨_, ⟨c.smooth, c.compact, fun v k x => ?_⟩, g, ?_, rfl⟩
  · have e (b) : ψ (x * v, b) = ψ (x, b) := by simpa using m.2.2 (v, 1) ⟨k, one_mem _⟩ (x, b)
    simp only [e]
  obtain ⟨a, rfl⟩ := (Set.Finite.mem_toFinset _).1 k
  exact ⟨(ArtinAllFields.Bd.LatticeCount₂.isSchwartz_slice₂ s a).smooth, (ArtinAllFields.Bd.LatticeCount₂.isSchwartz_slice₂ s a).compact, fun v k x => by simpa using m.2.2 (1, v) ⟨one_mem _, k⟩ (a, x)⟩

theorem rel_of_ne {z} (ne : leviKer X S' la h z ≠ 0) : (∃ g, Tr.Rel S' z.2.1 g) ∧ ∃ g, Tr.Rel S' z.2.2 g :=
  ⟨Tr.rel_of_ne X ne, by_contra fun e => ne (by simp only [leviKer, Tr.zker_eq_zero_of_not_rel X e]; simp [Side.zetaKernel])⟩

theorem isSchwartz_prod {Y Y' M : Type} [TopologicalSpace Y] [TopologicalSpace Y'] [T2Space Y] [T2Space Y'] [AddCommGroup M] {O O'} {f : Y → V} {g : Y' → W} (i : IsSch O f)
    (j : IsSch O' g) (m : V → W → M) (l : ∀ y, m 0 y = 0) (r : ∀ x, m x 0 = 0) : IsSch (O ×ˢ O') fun y => m (f y.1) (g y.2) :=
  have k {x y} (n : m x y ≠ 0) : x ≠ 0 ∧ y ≠ 0 := ⟨fun e => n (e ▸ l y), fun e => n (e ▸ r x)⟩
  ⟨(i.1.comp_continuous continuous_fst).comp₂ (j.1.comp_continuous continuous_snd) m, .of_support_subset_isCompact (IsCompact.prod i.2 j.2)
    fun _ n => ⟨subset_closure (k n).1, subset_closure (k n).2⟩, fun _ n => ⟨i.3 (k n).1, j.3 (k n).2⟩⟩

variable (X S' la h) in
def term (o : GA K n) (o' : GA K n') (z : LA n n' K × LeviMatrix₃ n n' K) : W := (la (cl X S' o (pt S' z).1) (cl X S' o' (pt S' z).2) *
  (zetaKernelWeight R X S' o (firstComponents z) * zetaKernelWeight R X S' o' (secondComponents z))) • h (src S' o (firstComponents z), src S' o' (secondComponents z))

variable (ok : Ok R X S S' A) (tw : IsTw S' χ la)
include ok

theorem isSupp : X.IsSupp S' A := fun I m I' s => ok.supp I m I' fun v k => s v (ok.le k)

theorem curry_mem (m : h ∈ lcoef p S σ) : (fun x y => h (x, y)) ∈ coef (R := R) S' (cong p K n) ⊤ ∧ (fun y x => h (x, y)) ∈ coef (R := R) S' (cong p K n') ⊤ := by
  have up {N} {V : Type} [AddCommGroup V] [Module R V] {f : _ → V} (m : f ∈ coef (R := R) S (cong p K N) ⊤) : f ∈ coef (R := R) S' (cong p K N) ⊤ :=
    (exists_coef (R := R) (W := V) (N := N) (π := ⊤) ok.le ok.lev.finite (isLv_congruence_group (p := p))).elim fun _ e => ⟨fun _ => trivial, (e.le m).2⟩
  obtain ⟨-, b, c, C, k, e⟩ := m
  refine ⟨up ⟨fun _ => trivial, fun u m a => funext fun y => ?_, (((Continuous.prodMk_left (1 : GA K n')).tendsto (1 : GA K n)).eventually c).mono fun x e a => funext fun y => ?_, _,
    k.image continuous_fst, fun a n => funext fun _ => e _ fun m => n ⟨_, m, rfl⟩⟩,
    up ⟨fun _ => trivial, fun u m a => funext fun y => ?_, (((Continuous.prodMk_right (1 : GA K n)).tendsto (1 : GA K n')).eventually c).mono fun x e a => funext fun y => ?_, _,
    k.image continuous_snd, fun a n => funext fun _ => e _ fun m => n ⟨_, m, rfl⟩⟩⟩
  · simpa [pm] using b (u, 1) ⟨m, one_mem _⟩ (a, y)
  · simpa using e (a, y)
  · simpa [pm] using b (1, u) ⟨one_mem _, m⟩ (y, a)
  · simpa using e (y, a)

theorem carry_mem (m : h ∈ lcoef p S σ) {u v} (i : u ∈ coef S' (cong p K n) (OneFactor.consts n K R)) (j : v ∈ coef S' (cong p K n') (OneFactor.consts n' K R)) :
    (fun a => (u a.1 * v a.2) • h (pm S' a)) ∈ lcoef p S σ := by
  have sw (T T' : Set (Pl K)) (a : LA n n' K) : pm T (pm T' a) = pm T' (pm T a) := by simp [pm, Prod.map, part_part, Set.inter_comm]
  have inv {N} [NeZero N] {u} (i : u ∈ coef S' (cong p K N) (OneFactor.consts N K R)) {k} (m : k ∈ cong p K N) (x) : u (x * k) = u x := by
    rw [← part_mul_compl S' k, ← mul_assoc, i.2.1 k m, OneFactor.const_eq i subset_rfl]
  have pe (T) (a : LA n n' K) : (pm T a).1 = part T a.1 ∧ (pm T a).2 = part T a.2 := ⟨rfl, rfl⟩
  refine ⟨fun x => ?_, fun k c a => ?_, ?_, ?_⟩
  · simp only [Prod.fst_mul, Prod.snd_mul, pe, OneFactor.const_eq i ok.le, OneFactor.const_eq j ok.le, map_mul,
      show ∀ a : LA n n' K, pm S' (pm S a) = pm S a by simp [pm, part_part, Set.inter_eq_right.2 ok.le]]
    exact σ.smul_mem _ (m.1 _)
  · simp only [Prod.fst_mul, Prod.snd_mul, pe, inv i (part_mem_cong _ c.1), inv j (part_mem_cong _ c.2), map_mul, sw S' Sᶜ,
      m.2.1 (pm S' k) ⟨part_mem_cong _ c.1, part_mem_cong _ c.2⟩]
  · filter_upwards [((continuous_leviPart₅ S').tendsto' 1 1 (map_one _)).eventually m.2.2.1, i.2.2.1.prod_nhds j.2.2.1] with x a b y
    simp only [Prod.fst_mul, Prod.snd_mul, map_mul, a, b.1, b.2]
  obtain ⟨C, c, z⟩ := m.2.2.2
  obtain ⟨C₁, c₁, z₁⟩ := i.2.2.2
  obtain ⟨C₂, c₂, z₂⟩ := j.2.2.2
  refine ⟨_, c.mul ((c₁.prod c₂).image (continuous_leviPart₅ Sᶜ)), fun a => not_imp_comm.1 fun ne => ?_⟩
  have l := left_ne_zero_of_smul ne
  rw [← show pm S' a * pm S'ᶜ a = a from Prod.ext (part_mul_compl S' _) (part_mul_compl S' _), map_mul]
  exact Set.mul_mem_mul (not_imp_comm.1 (z _) (right_ne_zero_of_smul ne))
    (Set.mem_image_of_mem _ ⟨not_imp_comm.1 (z₁ a.1) (left_ne_zero_of_mul l), not_imp_comm.1 (z₂ a.2) (right_ne_zero_of_mul l)⟩)

theorem src_mem (m : h ∈ lcoef p S σ) (o o') {u v} (i : u ∈ schwartzTensorOn (invOn n S') (coef S' (cong p K n) (OneFactor.consts n K R)))
    (j : v ∈ schwartzTensorOn (invOn n' S') (coef S' (cong p K n') (OneFactor.consts n' K R))) :
    (fun z => (u (firstComponents z) * v (secondComponents z)) • h (src S' o (firstComponents z), src S' o' (secondComponents z))) ∈ schwartzTensorOn (invOn n S' ×ˢ invOn n' S') (lcoef p S σ) := by
  have ex {N} [NeZero N] (o : GA K N) : ∃ c : Mat K N N → GA K N, (∀ a y, src S' o (a, y) = c y * part S' a) ∧ ∀ y ∈ invOn N S', ContinuousAt c y := by
    refine ⟨fun y => src S' o (1, y), fun a y => (Tr.eq_iff S').2 (by simp [src, Cx.ZetaPairing.pt, part_part]), (Tr.isOpen_invOn ok.lev.finite).continuousOn_iff.1 ?_⟩
    obtain ⟨L, c, r⟩ := Tr.exists_lift (N := N) ok.lev.finite
    exact continuousOn_iff_continuous_restrict.2 (((continuous_mix S').comp' ((c.mul_const 1).prodMk (continuous_const (y := o)))).congr
      fun y => (OneFactor.src_eq (z := (1, y.1)) o (r y)).symm)
  obtain ⟨c, e, k⟩ := ex o
  obtain ⟨c', e', k'⟩ := ex o'
  rw [Tr.mem_testsOn_iff_isSch] at i j ⊢
  simp only [firstComponents, secondComponents, e, e']
  refine ⟨?_, fun y => (carry_mem ok (left_mem m (c y.1, c' y.2)) (i.2 y.1) (j.2 y.2) :)⟩
  have s := isSchwartz_prod i.1 j.1 (fun f g (a : LA n n' K) => f a.1 * g a.2) (fun _ => funext fun _ => zero_mul _) fun _ => funext fun _ => mul_zero _
  refine s.of_le ((IsLocallyConstant.iff_eventually_eq _).2 fun y => ?_) fun y z => funext fun a => smul_eq_zero_of_left (congrFun z a) _
  by_cases d : y ∈ invOn n S' ×ˢ invOn n' S'
  · have t := ((k _ d.1).prodMap (k' _ d.2)).tendsto.mul_const (Prod.map c c' y)⁻¹
    rw [mul_inv_cancel] at t
    filter_upwards [s.1.eventually_eq y, t.eventually m.2.2.1] with x e f
    exact funext fun a => congrArg₂ _ (congrFun e a) (by simpa only [mul_assoc, inv_mul_cancel_left] using! f (Prod.map c c' y * pm S' a))
  · have z := not_not.1 (mt (@s.3 y) d)
    exact (s.1.eventually_eq y).mono fun x e => funext fun a =>
      (smul_eq_zero_of_left (congrFun (e.trans z) a) _).trans (smul_eq_zero_of_left (congrFun z a) _).symm

include tw

theorem ker_sum (m : h ∈ lcoef p S σ) {o : ι → _} {o' : ι' → _} (r : Tr.Reps S' (cong p K n) o fun x y => h (x, y))
    (r' : Tr.Reps S' (cong p K n') o' fun y x => h (x, y)) (z) : leviKer X S' la h z = ∑ i, ∑ j, term X S' h la (o i) (o' j) z := by
  obtain ⟨a, b⟩ := curry_mem ok m
  have e (t x) := OneFactor.zker_eq_sum_wgt_smul X (OneFactor.data n' ok.lev ok.nil (tw.right t) X) (f := fun y => h (x, y)) (fun u k y => congrFun (b.2.1 u k y) x) (r'.mono fun _ e => congrFun e x)
  simp only [leviKer, e]
  rw [OneFactor.zker_eq_sum_wgt_smul X (OneFactor.data n ok.lev ok.nil OneFactor.twFn_one X) (o := o) (fun u k x => ?_) (r.mono fun x e => ?_)]
  · simp only [Finset.smul_sum, OneFactor.cls_src X S' _ (z.1.1, z.2.1), term, firstComponents, secondComponents, pt, Pi.one_apply]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by module
  · refine Finset.sum_congr rfl fun j _ => congrArg _ (congrArg₂ _ ((OneFactor.twFn_cls X (tw.left _) k _).symm.trans ?_) (congrFun (a.2.1 u k x) _))
    simp only [map_mul, ← div_div, div_mul_cancel]
  · simp [show ∀ y, h (x, y) = 0 from congrFun e]

theorem ker_lin : LinOn (lcoef p S σ) (leviKer X S' la) := by
  have key (c : R) {f g} (i : f ∈ lcoef p S σ) (j : g ∈ lcoef p S σ) : leviKer X S' la (c • f + g) = c • leviKer X S' la f + leviKer X S' la g := funext fun z => by
    obtain ⟨_, _, o, r⟩ := Tr.exists_reps₂ isLv_congruence_group (curry_mem ok i).1 (curry_mem ok j).1
    obtain ⟨_, _, o', r'⟩ := Tr.exists_reps₂ isLv_congruence_group (curry_mem ok i).2 (curry_mem ok j).2
    rw [Pi.add_apply, Pi.smul_apply, ker_sum ok tw i (r.mono ?_) (r'.mono ?_), ker_sum ok tw j (r.mono ?_) (r'.mono ?_),
      ker_sum ok tw (add_mem (Submodule.smul_mem _ c i) j) (r.mono ?_) (r'.mono ?_)]
    · simp only [term, Pi.add_apply, Pi.smul_apply, smul_add, Finset.sum_add_distrib, Finset.smul_sum, smul_comm c]
    all_goals simp +contextual [funext_iff]
  exact ⟨fun _ i _ j => by simpa using key 1 i j, fun c _ i => by
    simpa [show leviKer X S' la (0 : LA n n' K → W) = 0 by ext; simp [leviKer, Side.zetaKernel]] using key c i (zero_mem _)⟩

theorem ker_mv (m : h ∈ lcoef p S σ) (γ z) : leviKer X S' la (fun a => h ((X.emb γ.2.1, X.emb γ.2.2)⁻¹ * a)) (mv X γ z) = fac X S' χ γ • leviKer X S' la h z := by
  obtain ⟨_, _, o, r⟩ := Tr.exists_reps isLv_congruence_group (curry_mem ok m).1
  obtain ⟨_, _, o', r'⟩ := Tr.exists_reps isLv_congruence_group (curry_mem ok m).2
  rw [ker_sum ok tw m r r', ker_sum ok tw (left_mem m _) (o := (X.emb (firstComponents γ).2 * o ·)) (o' := (X.emb (secondComponents γ).2 * o' ·))
    ⟨by simpa [mul_assoc] using r.1, fun x n => by simpa [mul_assoc] using r.2 ((X.emb (firstComponents γ).2)⁻¹ * x) fun e => n (funext fun _ => congrFun e _)⟩
    ⟨by simpa [mul_assoc] using r'.1, fun x n => by simpa [mul_assoc] using r'.2 ((X.emb (secondComponents γ).2)⁻¹ * x) fun e => n (funext fun _ => congrFun e _)⟩]
  simp only [Finset.smul_sum, term, pt, mv, Box.firstComponents_swap, Box.secondComponents_swap, (OneFactor.mv_terms X _ _ _).1]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  obtain e | e := (OneFactor.mv_terms (R := R) (S := S') X (o i) (firstComponents γ) (firstComponents z)).2
  · simp [e]
  obtain f | f := (OneFactor.mv_terms (R := R) (S := S') X (o' j) (secondComponents γ) (secondComponents z)).2
  · simp [f]
  rw [e.1, e.2, f.1, f.2, (tw.right _).princ, (tw.left _).princ]
  simp only [fac, Side.zetaShape, firstComponents, secondComponents, Prod.inv_mk, Prod.mk_mul_mk, inv_mul_cancel_left]; module

theorem pair_mem (m : h ∈ lcoef p S σ) {ψ} (k : ψ ∈ (scal n n' X S').fns R) : pair X S' la h ψ ∈ schwartzTensorOn (invOn n S' ×ˢ invOn n' S') (lcoef p S σ) := by
  obtain ⟨_, _, o, r⟩ := Tr.exists_reps isLv_congruence_group (curry_mem ok m).1
  obtain ⟨_, _, o', r'⟩ := Tr.exists_reps isLv_congruence_group (curry_mem ok m).2
  rw [show pair X S' la h ψ = ∑ i, ∑ j, Cx.ZetaPairing.mulAt R (pt S') (term (R := R) X S' h 1 (o i) (o' j)) fun x => ψ x * la (cl X S' (o i) x.1) (cl X S' (o' j) x.2) by
    ext z; simp only [Cx.ZetaPairing.mulAt_apply, Finset.sum_apply, ker_sum ok tw m r r', Finset.smul_sum, term, Pi.one_apply, one_mul, mul_smul]]
  refine sum_mem fun i _ => sum_mem fun j _ => Submodule.mem_comap.1 (Submodule.span_le.2 ?_ (functions_le_span_products (X := X) (S' := S') ⟨k.1.mul ?_, k.2.1.mul_right, fun v mv x => ?_⟩))
  · rintro _ ⟨f, a, g, b, rfl⟩
    refine Submodule.mem_comap.2 ?_
    convert src_mem ok m (o i) (o' j) (OneFactor.mul_wgt_mem_testsOn X (o i) ok.lev ok.nil a) (OneFactor.mul_wgt_mem_testsOn X (o' j) ok.lev ok.nil b) using 1
    ext z; simp only [Cx.ZetaPairing.mulAt_apply, term, pt, Pi.one_apply, smul_eq_mul]; module
  · exact (tw.smooth.comp_continuous (f := fun x : LA n n' K => (cl X S' (o i) x.1, cl X S' (o' j) x.2)) (by unfold cl; fun_prop) :)
  · refine congrArg₂ _ (k.2.2 v mv x) ?_
    obtain ⟨⟨u, a, e⟩, u', b, e'⟩ := mv
    simp only [cl, Prod.fst_mul, Prod.snd_mul, map_mul, mul_div_right_comm, ← e, ← e']
    exact (OneFactor.twFn_cls X (tw.right _) b _).trans (OneFactor.twFn_cls X (tw.left _) a _)

theorem isPairing : Sys.IsPairing ((scal n n' X S').sys (leviFib n n' K) (lev X (lcoef p S σ) A)) (lev X (lcoef p S σ) A) (corr X S' χ (lcoef p S σ) A) (pair X S' la) := by
  refine ⟨Scal.valid _ (Cut.Twist.prod Cut.valid_fib Cut.valid_fib (.refl _)).valid valid, valid, leviTotalSystem_valid, rfl, fun _ _ => rfl,
    fun _ _ => ⟨fun a i b j => by rw [pair, (ker_lin ok tw).add a i b j, map_add], fun r a i => by rw [pair, (ker_lin ok tw).smul r a i, map_smul]⟩,
    fun γ s _ h m r ψ _ => funext fun z => ?_, fun s h r ψ m _ _ k => pair_mem ok tw m ((Scal.mem_sub _).1 k).1,
    fun s h t ψ m ne le k nu y su => mem_null.2 fun a ha b hb => ?_⟩
  · have e := ker_mv ok tw m γ (mv X γ⁻¹ z)
    rw [← mv_mul, mul_inv_cancel, mv_one] at e
    refine (congrArg (ψ _ • ·) e).trans ((smul_comm ..).trans (congrArg (fac X S' χ γ • ·) ?_))
    rw [Cx.ZetaPairing.mulAt_apply]
    by_cases n : leviKer X S' la h (mv X γ⁻¹ z) = 0
    · simp only [n, smul_zero]
    obtain ⟨⟨_, i⟩, _, j⟩ := rel_of_ne n
    exact congrArg (ψ · • _) (.symm (Prod.ext (Cx.ZetaPairing.pt_mv (γ := firstComponents γ) (z := firstComponents z) X i) (Cx.ZetaPairing.pt_mv (γ := secondComponents γ) (z := secondComponents z) X j)))
  by_cases e : ψ = 0; simp [e]
  refine smul_eq_zero_of_right (ψ _) ?_
  obtain ⟨m₁, m₂⟩ := curry_mem ok m
  obtain ⟨_, _, o, r⟩ := Tr.exists_reps isLv_congruence_group m₁
  obtain ⟨_, _, o', r'⟩ := Tr.exists_reps isLv_congruence_group m₂
  obtain ⟨k₁, k₂⟩ := ((Scal.mem_sub _).1 k).2 e
  obtain ⟨s₁, s₂⟩ := su
  have two : ((fib K n n).bd ((t.map Prod.fst).map Prod.fst) ∨ ∀ b, (fun a => h (a, b)) ∈ vanish R W (X.alive A (s.map Prod.fst))) ∨
      (fib K n' n').bd ((t.map Prod.fst).map Prod.snd) ∨ ¬ Inner (s.map Prod.snd) :=
    nu.elim (fun z => Or.imp .inl .inl ((Scal.mem_null _).1 z e)) fun z => (em (Inner (s.map Prod.snd))).imp (fun i => .inr fun b a l => z (a, b) ⟨l, i⟩) .inr
  simp only [List.map_map] at two k₁ k₂ s₁ s₂ ha hb
  rw [ker_sum ok tw m r r']
  rcases two with z | z
  · refine Finset.sum_comm.trans (Finset.sum_eq_zero fun j _ => ?_)
    have d := OneFactor.data n ok.lev ok.nil (tw.left (cl X S' (o' j) (Cx.ZetaPairing.pt S' (b, y.2)))) X
    have m := OneFactor.coef_comp m₁ (fun f => zetaKernelWeight R X S' (o' j) (b, y.2) • f (src S' (o' j) (b, y.2))) (smul_zero _)
    rw [← OneFactor.zker_eq_zero_of_bd_or_vanish X d (isSupp ok) m (z := (a, y.1)) (r := t.map firstComponents) (s := s.map Prod.fst), OneFactor.zker_eq_sum_wgt_smul X d m.2.1 (r.mono fun _ e => smul_eq_zero_of_right _ (congrFun e _))]
    · exact Finset.sum_congr rfl fun _ _ => by simp only [term, pt, firstComponents, secondComponents]; module
    simp only [List.map_map]
    exact ⟨by simpa using ne, k₁, List.forall_mem_map.2 fun i m => List.mem_map_of_mem (le i m), ha, s₁, z.imp_right fun z a l => smul_eq_zero_of_right _ (z _ a l)⟩
  · refine Finset.sum_eq_zero fun i _ => ?_
    have d := OneFactor.data n' ok.lev ok.nil (tw.right (cl X S' (o i) (Cx.ZetaPairing.pt S' (a, y.1)))) X
    have m := OneFactor.coef_comp m₂ (fun f => zetaKernelWeight R X S' (o i) (a, y.1) • f (src S' (o i) (a, y.1))) (smul_zero _)
    rw [← OneFactor.zker_eq_zero_of_bd_or_vanish X d (A := ∅) (fun _ => False.elim) m (z := (b, y.2)) (r := t.map secondComponents) (s := s.map Prod.snd), OneFactor.zker_eq_sum_wgt_smul X d m.2.1 (r'.mono fun _ e => smul_eq_zero_of_right _ (congrFun e _))]
    · exact Finset.sum_congr rfl fun _ _ => by simp only [term, pt, firstComponents, secondComponents]; module
    simp only [List.map_map]
    exact ⟨by simpa using ne, k₂, List.forall_mem_map.2 fun i m => List.mem_map_of_mem (le i m), hb, s₂, z.imp_right fun n _ l => (n (inner_iff.1 l)).elim⟩

theorem zeta_of {f cL} (hf : IsLFund X f) (hc : IsLKer X S' χ cL) (s) (m : h ∈ lcoef p S σ) :
    (corr X S' χ (lcoef p S σ) A).cap (lev X (lcoef p S σ) A) leviForget (dimX K n + dimX K n') (push cL) (pull X S' χ _ A f la (Sys.of _ s h)) =
      leviZetaCo X S' f cL la (Sys.of _) s h :=
  (scal n n' X S').desc_pairing hf framed (isPairing ok tw) (e := pt S') (k := leviKer X S' la) (ℓ' := leviLat X S') (fun _ _ _ => rfl) (ker_lin (σ := σ) ok tw).zero
    (fun b z j n => Prod.ext (Cx.ZetaPairing.zetaLattice_cong_eq (z := firstComponents z) X (rel_of_ne n).1.choose_spec j.1) (Cx.ZetaPairing.zetaLattice_cong_eq (z := secondComponents z) X (rel_of_ne n).2.choose_spec j.2))
    ((isCocycle hc).isCo leviTotalSystem_valid valid (Sys.isCo_of _)) m

theorem zeta_eq {f cL} (hf : IsLFund X f) (hc : IsLKer X S' χ cL) : leviZeta X S' (lcoef p S σ) A f cL la =
    (corr X S' χ (lcoef p S σ) A).cap (lev X (lcoef p S σ) A) leviForget (dimX K n + dimX K n') (push cL) ∘ₗ pull X S' χ _ A f la :=
  Box.desc_eq fun s _ m => zeta_of ok tw hf hc s m

end ArtinAllFields.EF.Op.Bd.Lev
