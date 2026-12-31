import Gln.ArtinConjecture.AllFields.EveryField.Analysis.Analyticity.Interpolation
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.Analyticity.Cofactor
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.Measure.BoundedSets
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.An.CofactorAnalyticity
open ArtinSoluble ArtinSoluble.L ArtinSoluble.L.Loc Filter Topology
open CritCl (add_le p1 p0 np norm_embedding₂)
set_option linter.unusedSectionVars false
variable {p N : ℕ} [P : Fact p.Prime] {K : PField p} [FiniteDimensional ℚ_[p] K] {ι T : Type} {s : Bool} {a : SquareMatrix₁₂ N K} {U : Set (Mats K N)}

scoped instance instIsUltrametricDistSubtypePadicAlgClMemPField : IsUltrametricDist K := .of_normedAlgebra ℚ_[p]
theorem ppos : 0 < (p : ℝ)⁻¹ := inv_pos.2 (Nat.cast_pos.2 P.out.pos)
theorem mem_cmType_not_iff {σ : Emb p K} : σ ∈ cmType K (!s) ↔ σ ∉ cmType K s := by cases s <;> simp [cmType]
theorem prod_split (s) (f : Emb p K → ℂ_[p]) : ∏ σ, f σ = (∏ σ ∈ cmType K !s, f σ) * ∏ σ ∈ cmType K s, f σ := by
  rw [show cmType K (!s) = (cmType K s)ᶜ by ext; simp [mem_cmType_not_iff], Finset.prod_compl_mul_prod]
theorem det_mats (x : SquareMatrix₁₂ N K) (σ) : (mats x σ).det = embIn ℂ_[p] σ x.det := det_map _
theorem det_ne (x : GL (Fin N) K) (σ : Emb p K) : embIn ℂ_[p] σ x.val.det ≠ 0 := (map_ne_zero _).2 x.det.ne_zero

section
variable {𝔅 : Set (T → ℂ_[p])} {c : ℝ} {f g : T → ℂ_[p]}
theorem u_congr (h : Under 𝔅 c f) (e : ∀ x, f x = g x) : Under 𝔅 c g := funext e ▸ h
theorem u_zero (h : 0 ≤ c) : Under 𝔅 c (0 : T → ℂ_[p]) := fun d r k _ => by simp; positivity
theorem u_smul (h : Under 𝔅 c f) (b : ℂ_[p]) : Under 𝔅 (‖b‖ * c) (b • f) := (h.map (.mul ℂ_[p] ℂ_[p] b)).mono (by simp)

theorem u_poly [Fintype ι] (Q : MvPolynomial ι ℂ_[p]) (l : ∀ m, ‖Q.coeff m‖ ≤ c) (t : T → ι → ℂ_[p]) (e : T → ℂ_[p])
    (h : ∀ m ∈ Q.support, (fun x => (∏ i, t x i ^ m i) * e x) ∈ 𝔅) : Under 𝔅 c fun x => Q.eval (t x) * e x :=
  u_congr (Finset.sum_induction (s := Q.support) (fun m => Q.coeff m • fun x => (∏ i, t x i ^ m i) * e x) (Under 𝔅 c) (fun _ _ => Under.add) (u_zero ((norm_nonneg _).trans (l 0)))
    fun m k => (u_smul (.of_mem (h m k)) _).mono (by simpa using l m)) fun x => by simp [MvPolynomial.eval_eq', Finset.sum_mul, mul_assoc]
end

theorem prod_if (S : Finset (Emb p K)) (v : Emb p K × Fin N × Fin N → ℂ_[p]) (m : _ → ℕ) :
    ∏ k : Emb p K × Fin N × Fin N, (if k.1 ∈ S then v k else 1) ^ m k = ∏ σ ∈ S, ∏ i, ∏ j, v (σ, i, j) ^ m (σ, i, j) := by
  simp only [Fintype.prod_prod_type]
  rw [← Fintype.prod_ite_mem S]
  exact Finset.prod_congr rfl fun σ _ => by by_cases h : σ ∈ S <;> simp [h]

variable (K N) in
def Pol : Subalgebra ℂ_[p] (Mats K N → ℂ_[p]) := Algebra.adjoin _ (.range fun (k : Emb p K × Fin N × Fin N) X => X k.1 k.2.1 k.2.2)
theorem coord_mem (σ i j) : (fun X : Mats K N => X σ i j) ∈ Pol N K := Algebra.subset_adjoin ⟨(σ, i, j), rfl⟩

variable (K N s) in
def MatrixEntrySubalgebra : Subalgebra ℂ_[p] (GL (Fin N) K → ℂ_[p]) :=
  Algebra.adjoin _ (.range fun (k : Emb p K × Fin N × Fin N) (x : GL (Fin N) K) => if k.1 ∈ cmType K s then embIn ℂ_[p] k.1 (x⁻¹ k.2.1 k.2.2) else 1)

theorem under_rig {f} (h : f ∈ MatrixEntrySubalgebra N K s) : ∃ c, ∀ᶠ h in atTop, Under (rigidMonomials N K s h) c fun x => f x * (∏ σ ∈ cmType K s, embIn ℂ_[p] σ x.val.det ^ N)⁻¹ := by
  rw [MatrixEntrySubalgebra, Algebra.adjoin_range_eq_range_aeval, AlgHom.mem_range] at h
  obtain ⟨Q, rfl⟩ := h
  have e (v : _ → GL (Fin N) K → ℂ_[p]) (x) : MvPolynomial.aeval v Q x = Q.eval (v · x) := MvPolynomial.comp_aeval_apply v (Pi.evalAlgHom ℂ_[p] _ x) Q
  have : ∀ᶠ h in atTop, ∀ m ∈ Q.support, ∀ k, m k ≤ h := (eventually_all_finset _).2 fun _ _ => eventually_all.2 fun _ => eventually_ge_atTop _
  simp only [e]
  refine ⟨∑ m ∈ Q.support, ‖Q.coeff m‖, this.mono fun h l => u_poly Q (fun m => ?_) _ _ fun m k =>
    ⟨fun σ i j => m (σ, i, j), fun _ _ _ => l m k _, fun x => by beta_reduce; rw [prod_if, Finset.prod_div_distrib, div_eq_mul_inv]; rfl⟩⟩
  by_cases z : Q.coeff m = 0
  · rw [z, norm_zero]; positivity
  · exact Finset.single_le_sum (f := fun m => ‖Q.coeff m‖) (by simp) (by simpa)

variable (s) in
def mix (x : GL (Fin N) K) (X : Mats K N) : Mats K N := fun σ => if σ ∈ cmType K !s then X σ else mats x.val σ
variable (s) in
def dets (n : Emb p K → ℕ) (X : Mats K N) : ℂ_[p] := ∏ σ ∈ cmType K !s, (X σ).det ^ n σ
def polynomialMultiples (D : Mats K N → ℂ_[p]) : Submodule ℂ_[p] (Mats K N → ℂ_[p]) := (Pol N K).toSubmodule.map (LinearMap.mulLeft ℂ_[p] D)
def ball {F : Type} [NormedField F] (a : SquareMatrix₁₂ N F) (r : ℝ) : Set (SquareMatrix₁₂ N F) := {x | ∀ i j, ‖x i j - a i j‖ ≤ r}

theorem dets_mix (n x) (X : Mats K N) : dets s n (mix s x X) = dets s n X := Finset.prod_congr rfl fun σ h => by rw [mix, if_pos h]
theorem dets_ne (n) (x : GL (Fin N) K) : dets s n (mats x.val) ≠ 0 := Finset.prod_ne_zero_iff.2 fun σ _ => pow_ne_zero _ (by rw [det_mats]; exact det_ne x σ)
theorem dets_mem (s n) : dets s n ∈ Pol N K := by
  let A (σ) : SquareMatrix₁₂ N (Pol N K) := .of fun i j => ⟨_, coord_mem σ i j⟩
  refine (funext fun X => ?_ : (∏ σ ∈ cmType K !s, (A σ).det ^ n σ).1 = dets s n) ▸ Subtype.prop _
  change ((Pi.evalRingHom _ X).comp (Pol N K).val.toRingHom) _ = _
  simp only [map_prod, map_pow, RingHom.map_det]; rfl

theorem mats_ball {r} {x : SquareMatrix₁₂ N K} (h : x ∈ ball a r) (σ) : mats x σ ∈ ball (mats a σ) r := fun i j => by
  simpa only [mats, Matrix.map_apply, ← map_sub, norm_embedding₂] using h i j

theorem under_mix_div_dets_mul_indicator_ball {k : ℕ} (ha : ∀ i j, ‖a i j‖ ≤ 1) (hU : ∀ X : Mats K N, (∀ σ, X σ ∈ ball (mats a σ) ((p : ℝ)⁻¹ ^ k)) → X ∈ U)
    {b : GL (Fin N) K} (hb : b.val ∈ ball a ((p : ℝ)⁻¹ ^ (k + 1))) {n Φ C} (d : Φ ∈ cl U (polynomialMultiples (dets s n))) (l : ∀ X ∈ U, ‖Φ X‖ ≤ C) :
    Under (movingMonomials N K s (k + 1)) ((C + 1) / ‖dets s n (mats b.val)‖) fun x =>
      Φ (mix s b (mats x.val)) / dets s n (mats x.val) * if x.val ∈ ball a ((p : ℝ)⁻¹ ^ (k + 1)) then 1 else 0 := by
  have le : (p : ℝ)⁻¹ ^ (k + 1) ≤ (p : ℝ)⁻¹ ^ k := pow_le_pow_of_le_one ppos.le p1.le (by omega)
  let Y (t : Emb p K × Fin N × Fin N → ℂ_[p]) := mix s b fun σ => .of fun i j => mats a σ i j + t (σ, i, j) * p ^ k
  let t (x : GL (Fin N) K) (i : Emb p K × Fin N × Fin N) := if i.1 ∈ cmType K !s then embIn ℂ_[p] i.1 (x i.2.1 i.2.2 - a i.2.1 i.2.2) / p ^ k else 1
  have Yt (x) : Y (t x) = mix s b (mats x.val) := by ext σ i j; by_cases h : σ ∈ cmType K !s <;> simp [Y, t, mix, h, mats, P.out.ne_zero]
  have tl {x : GL (Fin N) K} (h : x.val ∈ ball a ((p : ℝ)⁻¹ ^ (k + 1))) (i) : ‖t x i‖ ≤ 1 := by
    unfold t; split_ifs
    · rw [norm_div, norm_pow, np, norm_embedding₂]; exact div_le_one_of_le₀ ((h _ _).trans le) (by positivity)
    · simp
  have YU (t) (h : ∀ i, ‖t i‖ ≤ 1) : Y t ∈ U := hU _ fun σ i j => by
    unfold Y mix; split_ifs
    · simp only [Matrix.of_apply, add_sub_cancel_left]; exact WeightCharacter.mul_le (h _) (by rw [norm_pow, np])
    · exact (mats_ball hb σ i j).trans le
  have Po {g} (h : g ∈ Pol N K) : ∃ Q : MvPolynomial _ ℂ_[p], ∀ t, Q.eval t = g (Y t) := by
    induction h using Algebra.adjoin_induction with
    | mem _ h =>
      obtain ⟨⟨σ, i, j⟩, rfl⟩ := h
      by_cases h : σ ∈ cmType K !s
      · exact ⟨.C (mats a σ i j) + .X (σ, i, j) * p ^ k, by simp [Y, mix, h]⟩
      · exact ⟨.C (mats b.val σ i j), by simp [Y, mix, h]⟩
    | algebraMap c => exact ⟨.C c, by simp⟩
    | add _ _ _ _ a b => exact let ⟨A, a⟩ := a; let ⟨B, b⟩ := b; ⟨A + B, by simp [a, b]⟩
    | mul _ _ _ _ a b => exact let ⟨A, a⟩ := a; let ⟨B, b⟩ := b; ⟨A * B, by simp [a, b]⟩
  obtain ⟨g, m, o, te⟩ := cl_seq d
  choose q m e using m
  obtain rfl := funext e
  choose Q hQ using fun j => Po (m j)
  obtain ⟨D, hD⟩ := Po (dets_mem s n)
  refine .of_tendsto (l := atTop) (.of_forall fun j => u_poly (Q j) (SupLe.coeff ?_) t (fun x => if x.val ∈ ball a ((p : ℝ)⁻¹ ^ (k + 1)) then 1 else 0)
    fun m _ => ⟨a, fun σ i j => m (σ, i, j), fun i j => (ha i j).trans (one_le_pow₀ (mod_cast P.out.one_le)), fun x => ?_⟩) fun x => ?_
  · have e : D.eval (t b) = dets s n (mats b.val) := by rw [hD, Yt, dets_mix]
    rw [← e]
    exact SupLe.div (fun t h => by rw [map_mul, hD, hQ]; exact le_of_near (l _ (YU t h)) (o j _ (YU t h))) (tl hb) (e ▸ dets_ne n b)
  · beta_reduce; unfold t; rw [prod_if]; simp only [mul_ite, mul_one, mul_zero, pow_succ, mul_div_mul_right _ _ (p0 (p := p)), ball, Set.mem_setOf]
  · split_ifs with h
    · refine (((te _ (Yt x ▸ YU _ (tl h))).div_const _).mul_const 1).congr fun j => ?_
      simp [hQ, Yt, dets_mix, dets_ne]
    · simp

variable (s ι K N) in
def bdd : AddSubmonoid (ι → GL (Fin N) K → ℂ_[p]) where
  carrier := {φ | ∃ h c, ∀ i, Under (doms N K s h) c (φ i)}
  zero_mem' := ⟨0, 0, fun _ => u_zero le_rfl⟩
  add_mem' := fun ⟨h, c, a⟩ ⟨k, d, b⟩ => ⟨max h k, max c d, fun i =>
    (((a i).under_doms_mono (le_max_left _ _)).mono (le_max_left _ _)).add (((b i).under_doms_mono (le_max_right _ _)).mono (le_max_right _ _))⟩

variable (s) in
def rigid (W : Submodule ℂ_[p] (GL (Fin N) K → ℂ_[p])) : Submodule ℂ_[p] (Mats K N → ℂ_[p]) where
  carrier := {Φ | ∀ X, (fun x => Φ (mix s x X)) ∈ W}
  zero_mem' _ := W.zero_mem
  add_mem' a b X := W.add_mem (a X) (b X)
  smul_mem' c _ a X := W.smul_mem c (a X)

theorem clopen_all {ι : Sort*} [TopologicalSpace T] [Finite ι] {Q : ι → T → Prop} (h : ∀ i, IsClopen {x | Q i x}) : IsClopen {x | ∀ i, Q i x} := by
  rw [Set.setOf_forall]; exact ⟨isClosed_iInter fun i => (h i).1, isOpen_iInter_of_finite fun i => (h i).2⟩

section
variable {F : Type} [NormedField F] [IsUltrametricDist F] (a : SquareMatrix₁₂ N F) {r : ℝ} (h : 0 < r)
include h
theorem ball_eq : ball a r = Metric.closedBall (α := Fin N → Fin N → F) (fun i j => a i j) r :=
  Set.ext fun x : Fin N → Fin N → F => .symm <| (dist_pi_le_iff h.le).trans (forall_congr' fun _ => (dist_pi_le_iff h.le).trans (by simp [dist_eq_norm]))
theorem clopen_ball : IsClopen (ball a r) := by rw [ball_eq a h]; exact IsUltrametricDist.isClopen_closedBall (X := Fin N → Fin N → F) _ h.ne'
theorem ball_mem : ball a r ∈ 𝓝 a := (clopen_ball a h).2.mem_nhds (by simp [ball, h.le])
end

theorem core (ha : ∀ i j, ‖a i j‖ ≤ 1) (hU : U ∈ 𝓝 (mats a)) {W : Submodule ℂ_[p] (GL (Fin N) K → ℂ_[p])} [FiniteDimensional ℂ_[p] W] {m : Emb p K → ℤ}
    (hW : ∀ f ∈ W, (fun x => f x * ∏ σ ∈ cmType K s, embIn ℂ_[p] σ x.val.det ^ (N - m σ)) ∈ MatrixEntrySubalgebra N K s) (n : Emb p K → ℕ) (le : ∀ σ ∈ cmType K !s, m σ ≤ n σ)
    (Φ : ι → Mats K N → ℂ_[p]) (l : ∀ i, ∀ X ∈ U, ‖Φ i X‖ ≤ 1) (R : ∀ i, Φ i ∈ cl U (rigid s W)) (D : ∀ i, Φ i ∈ cl U (polynomialMultiples (dets s n))) :
    ∃ ψ ∈ bdd N K ι s, ∀ᶠ x : GL (Fin N) K in comap Units.val (𝓝 a), ∀ i, ψ i x = Φ i (mats x.val) / algHom m x.det := by
  let E : Mats K N → ℂ_[p] := dets s fun σ => (n σ - m σ).toNat
  have c : Continuous E := by unfold E dets; fun_prop
  obtain ⟨k, hk⟩ : ∃ k : ℕ, ∀ X : Mats K N, (∀ σ, X σ ∈ ball (mats a σ) ((p : ℝ)⁻¹ ^ k)) → X ∈ U ∩ {X | ‖E X‖ ≤ ‖E (mats a)‖ + 1} := by
    obtain ⟨k, -, hk⟩ := (Metric.nhds_basis_closedBall_pow (α := Emb p K → Fin N → Fin N → ℂ_[p]) (x := mats a) ppos (p1 (p := p))).mem_iff.1
      (inter_mem hU ((c.norm.tendsto (mats a)).eventually_le_const (lt_add_one _)))
    exact ⟨k, fun (X : Emb p K → Fin N → Fin N → ℂ_[p]) h => hk ((dist_pi_le_iff (by positivity)).2 fun σ => (ball_eq _ (pow_pos ppos k)).subset (h σ))⟩
  obtain ⟨J, _, b, r, e⟩ := interpolate W {x | x.val ∈ ball a ((p : ℝ)⁻¹ ^ (k + 1))}
  have H (j) : ∃ ψ ∈ bdd N K ι s, ∀ x : GL (Fin N) K, x.val ∈ ball a ((p : ℝ)⁻¹ ^ (k + 1)) → ∀ i,
      ψ i x = Φ i (mix s (b j) (mats x.val)) * (r j).1 x / algHom m x.det := by
    have h1 (i) := under_mix_div_dets_mul_indicator_ball ha (fun X h => (hk X h).1) (b j).2 (D i) (l i)
    have h2 := under_mix_div_dets_mul_indicator_ball (s := s) (n := 0) (Φ := E) ha hk (b j).2 (le_cl ⟨E, dets_mem _ _, by ext; simp [dets]⟩) fun X h => h.2
    obtain ⟨c, h3⟩ := under_rig (hW _ (r j).2)
    obtain ⟨h, h3, hh⟩ := (h3.and (eventually_ge_atTop (k + 1))).exists
    refine ⟨_, ⟨h, _, fun i => (((h1 i).movingMonomials_mul h2).movingMonomials_mono hh).mul h3⟩, fun x hx i => ?_⟩
    have d0 : dets s 0 (mats x.val) = 1 := by simp [dets]
    have e : E (mix s (b j) (mats x.val)) = dets s n (mats x.val) / ∏ σ ∈ cmType K !s, embIn ℂ_[p] σ x.val.det ^ m σ := by
      rw [dets, ← Finset.prod_div_distrib]
      exact (dets_mix _ _ _).trans <| Finset.prod_congr rfl fun σ h => by rw [det_mats, ← zpow_natCast, Int.toNat_sub_of_le (le σ h), zpow_sub₀ (det_ne x σ), zpow_natCast]
    have := dets_ne (s := s) n x
    have : ∏ σ ∈ cmType K s, embIn ℂ_[p] σ x.val.det ^ N ≠ 0 := Finset.prod_ne_zero_iff.2 fun σ _ => pow_ne_zero _ (det_ne x σ)
    simp only [Pi.mul_apply, if_pos hx, e, d0, algHom_apply, prod_split s, zpow_sub₀ (det_ne x _), zpow_natCast, Finset.prod_div_distrib, Matrix.GeneralLinearGroup.val_det_apply]
    field_simp
  choose ψ hψ H using H
  refine ⟨∑ j, ψ j, sum_mem fun j _ => hψ j, ?_⟩
  filter_upwards [preimage_mem_comap (ball_mem a (pow_pos (ppos (p := p)) (k + 1)))] with x hx i
  simp only [Finset.sum_apply, H _ x hx, ← Finset.sum_div]
  congr 1
  obtain ⟨g, m, -, t⟩ := cl_seq (R i)
  have t (b : GL (Fin N) K) (hb : b.val ∈ ball a ((p : ℝ)⁻¹ ^ (k + 1))) := t (mix s b (mats x.val)) <| And.left <| hk _ fun σ i j =>
    le_trans (by unfold mix; split_ifs; exacts [mats_ball hx σ i j, mats_ball hb σ i j]) (pow_le_pow_of_le_one ppos.le p1.le k.le_succ)
  exact (tendsto_nhds_unique (tendsto_finsetSum _ fun j _ => (t _ (b j).2).mul_const _) ((t x hx).congr fun n => e _ (m n (mats x.val)) x hx)).trans
    (congrArg _ (funext fun _ => ite_self _))

theorem glue {T : Set (SquareMatrix₁₂ N K)} (hT : IsClopen T) (int : ∀ a ∈ T, ∀ i j, ‖a i j‖ ≤ 1) (Rel : GL (Fin N) K → (ι → ℂ_[p]) → Prop)
    (z : ∀ x, x.val ∉ T → Rel x fun _ => 0) (h : ∀ a ∈ T, ∃ ψ ∈ bdd N K ι s, ∀ᶠ x : GL (Fin N) K in comap Units.val (𝓝 a), x.val ∈ T → Rel x (ψ · x)) :
    ∃ ψ ∈ bdd N K ι s, ∀ x, Rel x (ψ · x) := by
  have := FiniteDimensional.proper ℚ_[p] K
  have c : IsCompact T := (isCompact_closedBall (0 : K) 1).matrix.of_isClosed_subset hT.1 fun a h i j => mem_closedBall_zero_iff.2 (int a h i j)
  have cut {V} (o : IsClopen V) {ψ} (m : ψ ∈ bdd N K ι s) : (fun i x => (T ∩ V).indicator 1 x.val * ψ i x) ∈ bdd N K ι s := by
    obtain ⟨k, d, m⟩ := m
    obtain ⟨h, u, l⟩ := ((under_cc (s := s) (c := 1) (Ψ := (T ∩ V).indicator 1) ⟨(LocallyConstant.charFn ℂ_[p] (hT.inter o)).2, .intro c fun x h => by simp [h]⟩
      fun x => (norm_indicator_le_norm_self _ _).trans (by simp)).and (eventually_ge_atTop k)).exists
    exact ⟨h, _, fun i => u.under_doms_mul ((m i).under_doms_mono l)⟩
  obtain ⟨V, -, l, ψ, m, r⟩ : ∃ V, IsClopen V ∧ T ⊆ V ∧ ∃ ψ ∈ bdd N K ι s, ∀ x, x.val ∈ V → x.val ∈ T → Rel x (ψ · x) := by
    refine c.induction_on (p := fun S => ∃ V, IsClopen V ∧ S ⊆ V ∧ ∃ ψ ∈ bdd N K ι s, ∀ x, x.val ∈ V → x.val ∈ T → Rel x (ψ · x))
      ⟨∅, isClopen_empty, le_rfl, 0, zero_mem _, by simp⟩ (fun _ _ l ⟨V, o, k, r⟩ => ⟨V, o, l.trans k, r⟩) ?_ fun a ha => ?_
    · rintro _ _ ⟨V, o, l, ψ, m, r⟩ ⟨V', o', l', ψ', m', r'⟩
      refine ⟨_, o.union o', Set.union_subset_union l l', _, add_mem (cut o m) (cut o.compl m'), fun x v t => ?_⟩
      by_cases k : x.val ∈ V
      · simpa [t, k] using r x k t
      · simpa [t, k] using r' x (v.resolve_left k) t
    · obtain ⟨ψ, m, V, n, r⟩ := h a ha
      obtain ⟨ε, e, l⟩ := (Metric.nhds_basis_closedBall (α := Fin N → Fin N → K) (x := a)).mem_iff.1 n
      exact ⟨_, nhdsWithin_le_nhds (ball_mem a e), _, clopen_ball a e, le_rfl, ψ, m, fun x h => r (l ((ball_eq a e).subset h))⟩
  refine ⟨_, cut hT m, fun x => ?_⟩
  by_cases t : x.val ∈ T
  · simpa [t] using r x (l t) t
  · simpa [t] using z x t

end ArtinAllFields.EF.An.CofactorAnalyticity
