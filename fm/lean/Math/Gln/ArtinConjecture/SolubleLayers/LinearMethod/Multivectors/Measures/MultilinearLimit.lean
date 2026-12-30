import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.Scalars.Defs
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.Measures.FrobeniusSequences
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.LimitKatzMeasure
noncomputable section
namespace ArtinSoluble.L.Multivectors
open Filter Topology Z
variable {p : ℕ} [Fact p.Prime] {X A I : Type} [NormedCommRing A] [NormedAlgebra ℂ_[p] A]

namespace Limit
variable (P : Limit p X A) {s t : X → ℕ → ℂ_[p]} {a b : A}

theorem smul (c : ℂ_[p]) (h : P.Has s a) : P.Has (fun x m => c * s x m) (c • a) := Algebra.smul_def c a ▸ P.mul (P.const c) h

theorem zero : P.Has (fun _ _ => 0) 0 := by simpa using P.const 0

theorem sum {s : I → X → ℕ → ℂ_[p]} {a : I → A} (h : ∀ i, P.Has (s i) (a i)) (T : Finset I) :
    P.Has (fun x m => ∑ i ∈ T, s i x m) (∑ i ∈ T, a i) := by
  induction T using Finset.cons_induction with
  | empty => exact P.zero
  | cons i T _ ih => simpa using P.add (h i) ih

theorem aeval {s : I → X → ℕ → ℂ_[p]} {a : I → A} (h : ∀ i, P.Has (s i) (a i)) (Q : MvPolynomial I ℂ_[p]) :
    P.Has (fun x m => MvPolynomial.aeval (s · x m) Q) (MvPolynomial.aeval a Q) := by
  induction Q using MvPolynomial.induction_on with
  | C c => simpa using P.const c
  | add _ _ a b => simpa only [map_add] using P.add a b
  | mul_X _ i a => simpa only [map_mul, MvPolynomial.aeval_X] using P.mul a (h i)

theorem eq_of_near (h : P.Has s a) (k : P.Has t b) (e : ∀ ε : ℝ, 0 < ε → ∀ x, ∀ᶠ m in NatHyperfilter, ‖s x m - t x m‖ ≤ ε) : a = b := by
  obtain ⟨C, hC⟩ := P.bound
  refine eq_of_forall_dist_le fun ε ε0 => ?_
  obtain ⟨r, r0, hr⟩ := exists_pos_mul_lt ε0 C
  rw [dist_eq_norm]
  exact (hC (by simpa [sub_eq_add_neg] using P.add h (P.smul (-1) k)) (e r r0)).trans hr.le

theorem unique (h : P.Has s a) (k : P.Has t b) (e : ∀ x, ∀ᶠ m in NatHyperfilter, s x m = t x m) : a = b :=
  P.eq_of_near h k fun _ h x => (e x).mono fun _ e => by simp [e, h.le]

theorem of_near (k : P.Has t b) (e : ∀ ε : ℝ, 0 < ε → ∀ x, ∀ᶠ m in NatHyperfilter, ‖s x m - t x m‖ ≤ ε) : P.Has s b :=
  (P.closed fun ε h => ⟨t, b, k, e ε h⟩).elim fun _ h => P.eq_of_near h k e ▸ h

end Limit

variable {L : LimitField p} {S : Set (Place p)} {G : ℕ → Subgroup GQ} {S' T : ℕ → Set QPlace} {f g : L.toSubgroup → ℂ_[p]}
  {f' g' : ℕ → GQ → ℂ_[p]}

variable (G T) in
structure Lifts (f' : ℕ → GQ → ℂ_[p]) (f : L.toSubgroup → ℂ_[p]) : Prop where
  tends : Tends f' f
  isFn : ∀ᶠ m in NatHyperfilter, f' m ∈ CharacterLocallyConstantSpan p (G m) (T m)

variable (p) in
theorem exists_round {r : ℝ} (r0 : 0 < r) : ∃ c : ℂ_[p] → ℂ_[p], IsLocallyConstant c ∧ ∀ z, c z ∈ Metric.ball z r :=
  ⟨fun z => Classical.epsilon (· ∈ Metric.ball z r), (IsLocallyConstant.iff_eventually_eq _).2 fun z =>
    eventually_of_mem (Metric.ball_mem_nhds z r0) fun y hy => by rw [IsUltrametricDist.ball_eq_of_mem hy],
    fun z => Classical.epsilon_spec (p := (· ∈ Metric.ball z r)) ⟨z, Metric.mem_ball_self r0⟩⟩

theorem characterLocallyConstantSpan_mono {G : Subgroup GQ} {S T : Set QPlace} (le : S ⊆ T) : CharacterLocallyConstantSpan p G S ≤ CharacterLocallyConstantSpan p G T := Submodule.span_mono fun _ =>
  Or.imp (fun h => { h with unr := fun v k => h.unr v (mt (le ·) k) }) (And.imp_left fun h => { h with unr := fun v k => h.unr v (mt (le ·) k) })

theorem comp_mem_fns_of_isLocallyConstant {G : Subgroup GQ} {S : Set QPlace} {f : GQ → ℂ_[p]} (h : IsFn G S f) {c : ℂ_[p] → ℂ_[p]} (lc : IsLocallyConstant c) :
    c ∘ f ∈ CharacterLocallyConstantSpan p G S := Submodule.subset_span <| .inr ⟨⟨lc.continuous.comp_continuousOn h.cont,
  fun x hx a ha b hb => congr_arg c (h.comm x hx a ha b hb), fun v hv x hx i hi e => congr_arg c (h.unr v hv x hx i hi e)⟩,
  lc.comp_continuous h.cont.restrict⟩

theorem mem_fns_of_eq_zero_or_one {G : Subgroup GQ} {S : Set QPlace} {f : GQ → ℂ_[p]} (h : IsFn G S f) (k : ∀ g, f g = 0 ∨ f g = 1) : f ∈ CharacterLocallyConstantSpan p G S :=
  Submodule.subset_span <| .inr ⟨h, ((IsLocallyConstant.iff_continuous _).2 (h.cont.restrict.codRestrict (s := {0, 1}) fun g => k g)).comp Subtype.val⟩

theorem Tends.exists_lifts (h : Tends f' f) (k : ∀ᶠ m in NatHyperfilter, IsFn (G m) (T m) (f' m)) {r : ℕ → ℝ} (r0 : ∀ m, 0 < r m) :
    ∃ g', Lifts G T g' f ∧ ∀ m x, dist (g' m x) (f' m x) < r m := by
  choose c lc hc using fun m : ℕ => exists_round p (lt_min (r0 m) m.one_div_pos_of_nat)
  exact ⟨fun m => c m ∘ f' m, ⟨fun s g e => (h s g e).congr_dist (squeeze_zero (fun _ => dist_nonneg)
    (fun m => (Metric.mem_ball'.1 (hc m _)).le.trans (min_le_right _ _)) (tendsto_one_div_add_atTop_nhds_zero_nat.mono_left Nat.hyperfilter_le_atTop)),
    k.mono fun m k => comp_mem_fns_of_isLocallyConstant k (lc m)⟩, fun m x => lt_of_lt_of_le (hc m _) (min_le_left _ _)⟩

theorem Almost.of_dist {B : ArtinSoluble.L.Base p} {V : Type} {K : V → PField p} {G S e δ ρ f f'} (h : Almost (K := K) B G S e δ ρ f) (k : f' ∈ CharacterLocallyConstantSpan p G S)
    (d : ∀ x, dist (f' x) (f x) < min 1 ρ) (n : ∀ v s, ‖(δ v s : ℂ_[p])‖ = 1) : Almost B G S e δ ρ f' := by
  simp only [lt_min_iff] at d
  refine ⟨?_, fun g => ?_, fun v s g hg => ?_⟩
  · clear d
    induction k using Submodule.span_induction with
    | mem _ h => exact h.elim (·.isFn) And.left
    | zero => exact ⟨continuousOn_const, by simp, by simp⟩
    | add _ _ _ _ h k => exact ⟨h.cont.add k.cont, fun x hx a ha b hb => congr_arg₂ (· + ·) (h.comm x hx a ha b hb) (k.comm x hx a ha b hb),
        fun v hv x hx i hi e => congr_arg₂ (· + ·) (h.unr v hv x hx i hi e) (k.unr v hv x hx i hi e)⟩
    | smul c _ _ h => exact ⟨h.cont.const_smul c, fun x hx a ha b hb => congr_arg (c * ·) (h.comm x hx a ha b hb),
        fun v hv x hx i hi e => congr_arg (c * ·) (h.unr v hv x hx i hi e)⟩
  · simpa [h.norm] using IsUltrametricDist.norm_eq_of_add_norm_lt_max (x := f' g) (y := -f g)
      (lt_max_of_lt_right (by simpa [h.norm, dist_eq_norm, sub_eq_add_neg] using (d g).1))
  · rw [← dist_eq_norm]
    refine (dist_triangle_max _ _ _).trans (max_le (d _).2.le ((dist_triangle_max _ _ _).trans (max_le ((dist_eq_norm _ _).trans_le (h.equi v s g hg)) ?_)))
    rw [dist_eq_norm', ← mul_sub, norm_mul, n, one_mul, ← dist_eq_norm]; exact (d _).2.le

namespace Lifts
theorem zero : Lifts (L := L) G T 0 0 := ⟨fun _ _ _ => tendsto_const_nhds, .of_forall fun _ => zero_mem _⟩
theorem add (h : Lifts G T f' f) (k : Lifts G T g' g) : Lifts G T (f' + g') (f + g) :=
  ⟨fun s x e => (h.1 s x e).add (k.1 s x e), (h.2.and k.2).mono fun _ h => add_mem h.1 h.2⟩
theorem sub (h : Lifts G T f' f) (k : Lifts G T g' g) : Lifts G T (f' - g') (f - g) :=
  ⟨fun s x e => (h.1 s x e).sub (k.1 s x e), (h.2.and k.2).mono fun _ h => sub_mem h.1 h.2⟩
theorem smul (h : Lifts G T f' f) (c : ℂ_[p]) : Lifts G T (c • f') (c • f) :=
  ⟨fun s x e => (h.1 s x e).const_mul c, h.2.mono fun _ => Submodule.smul_mem _ c⟩

theorem mono (h : Lifts G S' f' f) (le : ∀ m, S' m ⊆ T m) : Lifts G T f' f := ⟨h.1, h.2.mono fun m h => characterLocallyConstantSpan_mono (le m) h⟩

theorem bound (h : Lifts G T f' f) (hG : IsFieldSeq L.toSubgroup G) {r : ℝ} (hr : ∀ g, ‖f g‖ < r) :
    ∀ᶠ m in NatHyperfilter, ∀ g ∈ G m, ‖f' m g‖ ≤ r := los_eventually_forall fun s hs => (h.1 s ⟨_, (hG s).2 hs⟩ rfl).norm.eventually_le_const (hr _)
end Lifts

variable (P : Limit p X A) (hG : IsFieldSeq L.toSubgroup G) (hS : IsSetSeq S S') (le : ∀ m, S' m ⊆ T m)
include hG hS le

theorem exists_lifts (hf : IsLimFn S f) : ∃ f', Lifts G T f' f := 
  (exists_tends hf hG hS).elim fun _ h => (h.1.exists_lifts h.2.1 fun _ => one_pos).imp fun _ h => h.1.mono le

theorem Limit.exists_value {μ : X → ℕ → FinMeas p} {M : ℝ}
    (bd : ∀ {f' f r}, Lifts (L := L) G T f' f → (∀ g, ‖f g‖ < r) → ∀ x, ∀ᶠ m in NatHyperfilter, ‖μ x m (f' m)‖ ≤ M * r)
    (an : ∀ f : ℕ → GQ → ℂ_[p], (∀ᶠ m in NatHyperfilter, IsFn (G m) (S' m) (f m)) → (∀ m g, f m g = 0 ∨ f m g = 1) →
      ∃ a, P.Has (fun x m => μ x m (f m)) a) (hf : IsLimFn S f) : ∃ a, ∀ f', Lifts G T f' f → P.Has (fun x m => μ x m (f' m)) a := by
  classical
  obtain ⟨f', h⟩ := exists_lifts hG hS le hf
  refine (P.closed (s := fun x m => μ x m (f' m)) fun ε ε0 => ?_).imp fun a ha g' k => P.of_near ha fun ε ε0 x => ?_
  all_goals obtain ⟨r, r0, hr⟩ := exists_pos_mul_lt ε0 M
  swap
  · exact (bd (k.sub h) (r := r) (by simpa) x).mono fun m e => by simpa using e.trans hr.le
  obtain ⟨c, lc, hc⟩ := exists_round p r0
  obtain ⟨g', b, k, hb⟩ : ∃ g' b, Lifts G T g' (∑ z ∈ (lc.comp_continuous hf.cont).range_finite.toFinset,
      z • fun g => if c (f g) = z then (1 : ℂ_[p]) else 0) ∧ P.Has (fun x m => μ x m (g' m)) b := by
    refine Finset.sum_induction _ (fun g => ∃ g' b, Lifts G T g' g ∧ P.Has (fun x m => μ x m (g' m)) b)
      (fun _ _ ⟨_, a, h, ha⟩ ⟨_, b, k, hb⟩ => ⟨_, a + b, h.add k, by simpa using P.add ha hb⟩) ⟨0, 0, .zero, by simpa using P.zero⟩ fun z _ => ?_
    obtain ⟨g', t, i, v⟩ := exists_tends ⟨hf.toIsAb.comp fun y => if c y = z then (1 : ℂ_[p]) else 0,
      (lc.comp fun y => if y = z then (1 : ℂ_[p]) else 0).continuous.comp hf.cont⟩ hG hS
    have v' (m g) : g' m g = 0 ∨ g' m g = 1 := (v m g).elim fun _ e => e ▸ (ite_eq_or_eq _ _ _).symm
    obtain ⟨a, ha⟩ := an g' i v'
    exact ⟨_, z • a, (Lifts.mono ⟨t, i.mono fun m h => mem_fns_of_eq_zero_or_one h (v' m)⟩ le).smul z, by simpa using P.smul z ha⟩
  refine ⟨_, b, hb, fun x => (bd (h.sub k) (r := r) (fun g => ?_) x).mono fun m e => by simpa using e.trans hr.le⟩
  simpa using mem_ball_iff_norm'.1 (hc (f g))

variable {𝔈 : Loc.Curve p} {N : ℕ} {V : Type} [Fintype V] {K : V → PField p} [∀ v, FiniteDimensional ℚ_[p] (K v)]
  {F : ∀ v, Loc.Model 𝔈 (K v)} {𝒱 : Loc.Weight N}

theorem Limit.exists_scalar {μ : X → ℕ → FinScalar F 𝒱} {C : ℝ} (bdd : ∀ x, ∀ᶠ m in NatHyperfilter, Bounded C (G m) (T m) (μ x m))
    (an : ∀ t (f : ℕ → GQ → ℂ_[p]), (∀ᶠ m in NatHyperfilter, IsFn (G m) (S' m) (f m)) → (∀ m g, f m g = 0 ∨ f m g = 1) →
      ∃ a, P.Has (fun x m => μ x m t (f m)) a) {ν : LimitFieldTwist L} (hν : UnrOut S ν) :
    ∃ σ : Scalar F 𝒱 (Cl L.toSubgroup S) A, ∀ t (f : C(Cl L.toSubgroup S, ℂ_[p])) f',
      Lifts G T f' (fun g => ν g * f (toCl _ S g)) → P.Has (fun x m => μ x m t (f' m)) (σ t f) := by
  have bd (t) {f' f r} (h : Lifts (L := L) G T f' f) (hr : ∀ g, ‖f g‖ < r) (x) : ∀ᶠ m in NatHyperfilter, ‖μ x m t (f' m)‖ ≤ C * (∏ v, ‖t v‖) * r := by
    filter_upwards [bdd x, h.2, h.bound hG hr] with m a b c using a t _ b r c
  have lim (f : C(Cl L.toSubgroup S, ℂ_[p])) : IsLimFn S fun g => ν g * f (toCl _ S g) :=
    ⟨⟨fun g a b => by simp [mul_comm], fun w hw g i hi => by simp [hν w hw i hi, ← cl_coe i, cl_eq_one_of_mem_I hw hi, -cl_coe]⟩,
      (fn ν).continuous.mul (by fun_prop)⟩
  choose a ha using fun t f => P.exists_value hG hS le (μ := fun x m => μ x m t) (bd t) (an t) (lim f)
  choose l hl using fun f => exists_lifts hG hS le (lim f)
  have h (t f) := ha t f _ (hl f)
  obtain ⟨C', hC⟩ := P.bound
  have nn (t : ∀ v, EndValuedBanachSpace (F v) 𝒱) : 0 ≤ ∏ v, ‖t v‖ := Finset.prod_nonneg fun v _ => by
    first | exact NNReal.coe_nonneg _ | exact norm_nonneg (t v)
  have nm (t f) : ‖a t f‖ ≤ |C' * C| * (∏ v, ‖t v‖) * ‖f‖ := by
    refine ge_of_tendsto (x := 𝓝[>] ‖f‖) ((continuous_const_mul _).continuousWithinAt) (eventually_nhdsWithin_of_forall fun r hr => ?_)
    have r0 : 0 < r := (norm_nonneg f).trans_lt hr
    refine (hC (h t f) (bd t (r := r) (hl f) fun g => by simpa using (f.norm_coe_le_norm _).trans_lt hr)).trans ?_
    simp only [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) (nn t)) r0.le
  let m (t) : Meas p (Cl L.toSubgroup S) A := LinearMap.mkContinuous
    { toFun := a t
      map_add' f g := P.unique (ha t _ (l f + l g) (by convert (hl f).add (hl g); simp [mul_add])) (P.add (h t f) (h t g)) (by simp)
      map_smul' c f := P.unique (ha t _ (c • l f) (by convert (hl f).smul c; simp [mul_left_comm])) (P.smul c (h t f)) (by simp) } _ (nm t)
  exact ⟨MultilinearMap.mkContinuous
    { toFun := m
      map_update_add' t v α β := ContinuousLinearMap.ext fun f => P.unique (h _ f) (P.add (h _ f) (h _ f)) (by simp)
      map_update_smul' t v c α := ContinuousLinearMap.ext fun f => P.unique (h _ f) (P.smul c (h _ f)) (by simp) } |C' * C|
    fun t => LinearMap.mkContinuous_norm_le _ (mul_nonneg (abs_nonneg _) (nn t)) (nm t), ha⟩

end ArtinSoluble.L.Multivectors
