import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.ThomForm.LeftInvariance
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.ThomForm.GreenForm
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.NewtonPotential.ClosedExtension

noncomputable section

namespace FormsAsCovers.Infinity.Thom

open Newton Finset Filter Topology
open Capelli (leftFormDerivation leftFunDerivation toForm Weights leafForms)
open scoped MatrixGroups

variable {n d : ℕ} (e : Bool) (i j : Fin n) {A : Weights n →ₗ[ℂ] Forms n} {B : FormOperator n}

theorem right_toForm (γ : SL(n, ℂ)) {f f' : Weights n} (h : ∀ x ∈ dom n, f' x.1 = f (rightAt γ x).1) : right γ (toForm f) = toForm f' :=
  Forms.ext fun x hx => by simp [right_apply, hx, h x hx, rightF]

theorem bdd_toForm {ι w} {f : ι → Weights n} (h : Bdd (invertibles n) w fun i => f i) : Bdd (dom n) w fun i => toForm (f i) :=
  ((h.pull isOpen_dom (fun _ _ => contDiffAt_fst) fun _ m => m.2).smul' (.const (f := fun _ => exteriorUnit) isOpen_dom
    fun _ _ => contDiffAt_const)).congr fun _ _ => Capelli.toForm_apply _

theorem toForm_basic (f : Weights n) : toForm f ∈ basic n 0 := ⟨fun σ x hx => by
  rw [Capelli.toForm_apply _ (σ.mem hx)]
  ext s; by_cases h : s = ∅ <;> simp [scaleF_apply, hx, exteriorUnit, h, rescale], fun e => Forms.ext fun x hx => by simp [eulerOp, contractOp_apply, hx]⟩

theorem good_leaf {k : ℕ} (b : B ∈ good n (k, k)) (f) : B (toForm f) ∈ leafForms n (2 * k) :=
  have := add_zero ((k, k) : ℤ × ℤ) ▸ good_basic b (toForm_basic f)
  ⟨basic_leaf this, basic_degree this⟩

structure IsNice (d : ℕ) (A : Weights n →ₗ[ℂ] Forms n) : Prop where
  leaf (f) : A f ∈ leafForms n d
  equivariant (γ) {f f'} : right γ (toForm f) = toForm f' → right γ (A f) = A f'
  strong {ι : Type} {w} {f : ι → Weights n} : Bdd (dom n) w (fun i => toForm (f i)) → (fun i => A (f i)) ∈ strong n (fun _ => 1) w

def nice (n d : ℕ) : Submodule ℂ (Weights n →ₗ[ℂ] Forms n) where
  carrier := {A | IsNice d A}
  zero_mem' := ⟨fun _ => zero_mem _, by simp, fun _ => (strong n _ _).zero_mem⟩
  add_mem' := fun ⟨a, b, c⟩ ⟨p, q, r⟩ => ⟨fun f => add_mem (a f) (p f), fun γ _ _ h => by simp [b γ h, q γ h],
    fun h => (strong n _ _).add_mem (c h) (r h)⟩
  smul_mem' := fun z _ ⟨a, b, c⟩ => ⟨fun f => Submodule.smul_mem _ z (a f), fun γ _ _ h => by simp [b γ h],
    fun h => (strong n _ _).smul_mem z (c h)⟩

namespace IsNice

variable (a : IsNice d A)
include a

theorem bdd {ι : Type} {w} {f : ι → Weights n} (h : Bdd (invertibles n) w fun i => f i) :
    (Bdd (dom n) w fun i => A (f i)) ∧ ∃ C, ∀ i, Supp C (A (f i)) := by
  have ⟨b, s⟩ := a.strong (bdd_toForm h)
  simp only [dil_one] at b s; exact ⟨b, s⟩

theorem within (f) : ∃ C, A f ∈ within n C := by
  obtain ⟨-, C, s⟩ := a.bdd (f := fun _ : Unit => f) (.const Capelli.isOpen_det fun _ => f.smooth)
  refine ⟨C, fun x hx l => s () x hx (l.trans_le ((pi_norm_le_iff_of_nonneg (rho_nonneg x)).2 fun a => ?_))⟩
  exact (norm_mul_le_of_le (le_len _ a.1) (le_len (βC · x) a.2)).trans_eq (mul_comm _ _)

theorem leftD : IsNice d (leftFormDerivation e i j ∘ₗ A) :=
  ⟨fun f => ⟨Capelli.isLeafForm_leftFormDerivation e (a.leaf f).1 i j, Capelli.hasDegree_leftFormDerivation e (a.leaf f).2 i j⟩,
    fun γ _ _ h => (LinearMap.congr_fun (right_ops γ (Capelli.leftFormDerivation_mem_ops e i j)) _).trans (congrArg (Capelli.leftFormDerivation e i j) (a.equivariant γ h)),
    fun h => (level_keeps (by simp) (ops_le (Capelli.leftFormDerivation_mem_ops e i j)) (leftD_mem_level e i j)).1 _ (a.strong h)⟩

theorem leftF : IsNice d (A ∘ₗ leftFunDerivation e i j) :=
  ⟨fun _ => a.leaf _, fun γ _ _ h => a.equivariant γ (by
    rw [← leftD_toForm, ← leftD_toForm, ← h]; exact LinearMap.congr_fun (right_ops γ (Capelli.leftFormDerivation_mem_ops e i j)) _),
    fun h => a.strong (by simpa only [leftD_toForm] using h.op (ops_le (Capelli.leftFormDerivation_mem_ops e i j)))⟩

end IsNice

theorem isNice_of (l : ∀ f, B (toForm f) ∈ leafForms n d) (r : ∀ γ, Commute (right γ) B) (m : (fun _ : Unit => B) ∈ maps n 1 1) :
    IsNice d (B ∘ₗ toForm) := ⟨l, fun γ _ _ h => (LinearMap.congr_fun (r γ) _).trans (congrArg B h),
  fun h => by simpa using Maps.out m (fun _ => ()) h⟩

def W : Weights n →ₗ[ℂ] Forms n := source ∘ₗ toForm

variable [NeZero n]

theorem W_nice : IsNice (2 * (n - 1)) (W (n := n)) := isNice_of (good_leaf source_good) (sym_right source_good.1) source_spec.2

theorem W_eigen {μ} {f : Weights n} (h : Capelli.HasCharacter μ f) : W f ∈ Capelli.eigen μ := Capelli.eigen_special source_good.1.1 h.eigen

theorem W_closed (f : Weights n) {b : ℂ} (z : b ≠ 0) : d₁ (W f) ∈ ideal n b 0 ∧ d₂ (W f) ∈ ideal n b 0 := (isFlat_toForm f).closed z

def twist : FormOperator n := K 1 * (leftFormDerivation e i j * P 1 - P 1 * leftFormDerivation e i j) - (P 1 * leftFormDerivation e i j * K 1 - P 1 * K 1 * leftFormDerivation e i j)

def scalar : FormOperator n := cliff (.smulRight (.proj (R := ℂ) ∅) exteriorUnit)

def leftTerm (k : ℕ) : FormOperator n := twist e i j * (flatten * small k) -
  (P 1 * leftFormDerivation e i j * (flatten * (kappa k * (scalar * 1))) - P 1 * (flatten * (kappa k * (scalar * leftFormDerivation e i j))))

section
omit [NeZero n]

theorem keeps_left : Keeps (fun _ : ℕ => 1) fun _ => leftFormDerivation e i j := keeps_level (by simp) (Capelli.leftFormDerivation_mem_ops e i j) (leftD_mem_level e i j)

theorem hat_twist : hat (twist e i j) = leftFormDerivation e i j * P 1 - P 1 * leftFormDerivation e i j := by
  have p (A : FormOperator n) := hat_mul (A := A) (d₁_P 1) (d₂_P 1)
  have l (A : FormOperator n) := hat_mul (A := A) (Capelli.commute_d1_leftFormDerivation e i j) (Capelli.commute_d2_leftFormDerivation e i j)
  simp only [twist, mul_sub, hat_sub, ← mul_assoc (K 1), mul_assoc (P 1), p, l, hat_K]; noncomm_ring

theorem twist_mapsWeakToStrong : (fun _ : ℕ => twist e i j) ∈ smooths n fun _ => 1 := by
  have k : Keeps (fun _ : ℕ => 1) fun _ => (K 1 : FormOperator n) := keeps_K (by simp) (by simp)
  have p := mapsWeakToStrong_one (n := n) (κ := ℕ)
  have l := keeps_left e i j
  unfold twist
  exact fun_sub_mem (k.after (fun_sub_mem (l.after p) (l.before p))) (fun_sub_mem (k.before (l.before p)) (l.before (k.before p)))

theorem twist_ideal {b V} (v : V ∈ ideal n b 0) : twist e i j V ∈ ideal n b 0 := by
  have l := Capelli.leftFormDerivation_mem_keeper e b 0 i j
  have k : K 1 ∈ Capelli.keeper (FormOperator n) (ideal n b 0) := fun _ => made_ideal (K_made 1)
  have p : P 1 ∈ Capelli.keeper (FormOperator n) (ideal n b 0) := fun _ => made_ideal (P_made 1)
  have : twist e i j ∈ Capelli.keeper (FormOperator n) (ideal n b 0) := by
    unfold twist
    exact sub_mem (mul_mem k (sub_mem (mul_mem l p) (mul_mem p l))) (sub_mem (mul_mem (mul_mem p l) k) (mul_mem (mul_mem p k) l))
  exact this V v

theorem leftTerm_apply (k f) : leftTerm e i j k (toForm f) = twist e i j (flatten (small k (toForm f))) -
    (P 1 (leftFormDerivation e i j (flatten (kappa k (toForm f)))) - P 1 (flatten (kappa k (toForm (leftFunDerivation e i j f))))) := by
  have o (f : Weights n) : scalar (toForm f) = toForm f := Forms.ext fun x hx => by simp [scalar, hx, exteriorUnit]
  simp only [leftTerm, LinearMap.sub_apply, Module.End.mul_apply, Module.End.one_apply, leftD_toForm, o]

theorem leftTerm_right (k γ) : Commute (right γ) (leftTerm e i j k) := by
  have o : Commute (right γ) scalar := FormOperator.ext fun _ x _ => by simp [scalar, right_apply, rightF]
  have c {B : FormOperator n} (h : Commute (right γ) B) (V) : right γ (B V) = B (right γ V) := LinearMap.congr_fun h V
  refine LinearMap.ext fun V => ?_
  simp only [leftTerm, twist, Module.End.mul_apply, LinearMap.sub_apply, Module.End.one_apply, map_sub (right γ), c o,
    c (right_ops γ (Capelli.leftFormDerivation_mem_ops e i j)), c (right_made γ (P_made 1)), c (right_made γ (K_made 1)),
    show ∀ V, right γ (flatten (small k V)) = flatten (small k (right γ V)) from c (sym_right (small_good k).1 γ),
    show ∀ V, right γ (flatten (kappa k V)) = flatten (kappa k (right γ V)) from c (sym_right (mul_mem flatten_good.1 (kappa_good k).1) γ)]

theorem kappa_good' (two : 2 ≤ n) (k) : kappa k ∈ good n ((n - 2 : ℕ), (n - 2 : ℕ)) := by
  rw [show ((n - 2 : ℕ) : ℤ) = (n - 1 : ℕ) - 1 by omega]; exact kappa_good k

theorem leftTerm_leaf (two : 2 ≤ n) (k f) : leftTerm e i j k (toForm f) ∈ leafForms n (2 * (n - 2)) := by
  have l {d V} (v : V ∈ leafForms n d) : leftFormDerivation e i j V ∈ leafForms n d := ⟨Capelli.isLeafForm_leftFormDerivation e v.1 i j, Capelli.hasDegree_leftFormDerivation e v.2 i j⟩
  have p {d V} (v : V ∈ leafForms n d) : P 1 V ∈ leafForms n d := ⟨made_isLeafForm (P_made 1) v.1, IsDegree.P v.2 1⟩
  have q {d V} (v : V ∈ leafForms n (d + 2)) : K 1 V ∈ leafForms n d := ⟨made_isLeafForm (K_made 1) v.1, IsDegree.K v.2 1⟩
  have u := good_leaf (good_mul flatten_good (kappa_good' two k) (zero_add _))
  have v := good_leaf (small_good k) f
  rw [show 2 * (n - 1) = 2 * (n - 2) + 2 by omega] at v
  simp only [leftTerm_apply, twist, LinearMap.sub_apply, Module.End.mul_apply] at u v ⊢
  exact sub_mem (sub_mem (q (sub_mem (l (p v)) (p (l v)))) (sub_mem (p (l (q v))) (p (q (l v))))) (sub_mem (p (l (u _))) (p (u _)))

end

theorem leftTerm_maps (two : 2 ≤ n) : leftTerm e i j ∈ maps n (fun _ => 1) rate := by
  have km {B C : FormOperator n} (b : (fun _ : ℕ => B) ∈ smooths n fun _ => 1) (c : C ∈ diffOps n) :
      (fun k => B * (flatten * (kappa k * (scalar * C)))) ∈ maps n (fun _ => 1) rate := by
    have a : (fun k => kappa k * (scalar * C)) ∈ maps n scale fun k => k + 1 := Maps.mk fun j _ _ f => by
      simpa only [Module.End.mul_apply] using Maps.out kappa_maps j ((f.op c).op (B := scalar) (cliff_mem_diffOps _))
    refine maps_mono (maps_smooth' (by simp) b a scale_mem 1 (.inr fun k F x s z => ?_)) 2
      fun k => by simpa only [div_one, pow_one] using scale_le_rate k
    have v : IsDegree 0 (scalar (C F)) := fun x s h => by simp [scalar, exteriorUnit, card_eq_zero.not.1 h]
    have : IsDegree (2 * (n - 2)) (discardDyTerms (kappa k (scalar (C F)))) := isDegree_iff.2 (by
      simpa [char, double, two_mul, pow_add] using discardDyTerms_good.2.1 _ _ _ ((kappa_good' two k).2.1 _ _ _ (isDegree_iff.1 v)))
    have := not_imp_comm.1 (this x s) z
    omega
  unfold leftTerm
  exact fun_sub_mem (maps_smooth (by simp) (twist_mapsWeakToStrong e i j) small_maps scale_mem)
    (fun_sub_mem (km ((keeps_left e i j).before mapsWeakToStrong_one) (one_mem _)) (km mapsWeakToStrong_one (ops_le (Capelli.leftFormDerivation_mem_ops e i j))))

theorem W_left (two : 2 ≤ n) : ∃ η ∈ nice n (2 * (n - 2)), ∀ f, ∀ b ≠ 0,
    leftFormDerivation e i j (W f) - W (leftFunDerivation e i j f) - d₁ (d₂ (η f)) ∈ ideal n b 0 := by
  obtain ⟨s, m⟩ := smooth_total summable_rate (leftTerm_maps e i j two)
  refine ⟨total (leftTerm e i j) ∘ₗ toForm, isNice_of (fun f => ?_) (fun γ => LinearMap.ext fun F => ((s F).right γ).unique ?_) m,
    fun f b z => mem_ideal z ?_⟩
  · refine limit_leaf (U := fun M => ∑ k ∈ range M, leftTerm e i j k (toForm f)) (fun x => ?_)
      fun M => sum_mem fun k _ => leftTerm_leaf e i j two k f
    by_cases hx : x ∈ dom n
    · simpa using ((s _).sum x hx).tendsto_sum_nat
    · simp [Forms.apply_of_notMem _ hx]
  · simpa only [← Module.End.mul_apply, (leftTerm_right e i j _ γ).eq] using s (right γ F)
  rintro x hx rfl h
  have l := (left_limit e i j f hx h).add
    (tendsto_value (maps_apply (error_maps (by simp) (twist_mapsWeakToStrong e i j) (fun k => k) scale_mem) (toForm f)) hx)
  rw [add_zero] at l
  simp only [map_sub, W, LinearMap.comp_apply]
  refine tendsto_nhds_unique (((((source_spec.1 _).op (ops_le (Capelli.leftFormDerivation_mem_ops e i j))).tendsto hx).sub ((source_spec.1 _).tendsto hx)).sub
    ((((s _).op (ops_le d₂_mem)).op (ops_le d₁_mem)).tendsto hx)) (l.congr fun M => ?_)
  have a := onGraph_value h ((isFlat_toForm f).hat_pieces z (twist_ideal e i j) M)
  have b {B : FormOperator n} (i : ∀ {V}, V ∈ ideal n (detAt x) 0 → B V ∈ ideal n (detAt x) 0) (p : Commute d₁ B) (q : Commute d₂ B) (f) :
      value x (B (pieces M (toForm f))) = value x (B (thomAt (M + 1) (toForm f))) -
        ∑ k ∈ range (M + 1), value x (d₁ (d₂ (B (flatten (kappa k (toForm f)))))) := by
    rw [onGraph_value h (onGraph_op i ((isFlat_toForm f).pieces_eq z M))]
    simp only [map_sub, map_sum, onGraph_value h (onGraph_op d₁_ideal (onGraph_op d₂_ideal (onGraph_op i (onGraph_flatten z _))))]
    exact congrArg _ (sum_congr rfl fun k _ => congrArg _ (LinearMap.congr_fun (p.mul_left q) _).symm)
  have c := b (B := P 1 * leftFormDerivation e i j) (fun v => by rw [Module.End.mul_apply]; exact made_ideal (P_made 1) (Capelli.leftFormDerivation_mem_keeper e _ 0 i j _ v))
    ((d₁_P 1).mul_right (Capelli.commute_d1_leftFormDerivation e i j)) ((d₂_P 1).mul_right (Capelli.commute_d2_leftFormDerivation e i j)) f
  have d := b (made_ideal (P_made 1)) (d₁_P 1) (d₂_P 1) (leftFunDerivation e i j f)
  simp only [hat_twist, leftTerm_apply, pieces, map_sub, map_add, map_sum, LinearMap.sub_apply, Module.End.mul_apply,
    sum_sub_distrib] at a c d ⊢
  linear_combination (norm := abel) d - a - c

end FormsAsCovers.Infinity.Thom
