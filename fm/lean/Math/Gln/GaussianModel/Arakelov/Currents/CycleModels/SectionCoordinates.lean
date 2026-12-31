import Gln.GaussianModel.Arakelov.Currents.CycleModels.AssociatedSheaf
import Gln.GaussianModel.Arakelov.Transfer.Main

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000
noncomputable section
namespace Arakelov.Current
open Filter Topology Function Finset MulOpposite GaussianFoundations.Laurent Locus Matrix
open QuaternionForms (VField 𝒪)
open GaussianFoundations (Site)
open GaussianVarieties (Qbar Germs Blocks Embedded)
open RankTwoForms.Planes (Adm)
open Fintype (card)
open GaussianCohomology (mrank mrank_mul_le_left mrank_mul_le_right)
variable {F R E X Λ A : Type} [OpField F] [OpField R] [Algebra Qbar F] [Algebra Qbar R] [VField E] [Algebra Qbar ℂ] {γ : Germs F R} {τ : Maass.Scale} [Divisible τ] {S : Blocks} [Nonempty S.ι]
  [Fintype Λ] [DecidableEq Λ] [CommRing A] {U V W : τ → Type} [∀ i, Fintype (U i)] [∀ i, Fintype (V i)] [∀ i, Fintype (W i)]

theorem moderate {x : τ → Qbar} (h : Adm x) : Moderate (algebraMap Qbar ℂ <| x ·) := by
  obtain ⟨y, h, e⟩ := (admissible_iff_adm.2 h).map (algebraMap Qbar ℂ)
  obtain ⟨n, ⟨C, k⟩, l⟩ := h.norm_le
  refine ⟨2 * C, e.mono fun i e => ?_⟩
  dsimp only at e ⊢
  grw [← e, l, k, Nat.cast_pow, (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp C), ← Real.exp_nat_mul, Real.exp_le_exp]
  norm_cast; nlinarith [τ.N_pos i]

def select (P : Place Λ V) (k : P.κ) (i) : Matrix (V i) (Λ → Fin (τ.N i)) A := .of fun v j => if P.block i v = k ∧ P.conf i v = j then 1 else 0

theorem entries_select {C : (τ → A) → Prop} [RingClosed C] (P : Place Λ V) (k) : Entries C (select P k) := .const RingClosed.one fun _ _ _ => (ite_eq_or_eq ..).symm

@[simp] theorem select_full (k) (i : τ) : select (A := A) (.full τ Λ) k i = 1 := by ext; simp [select, one_apply]

theorem mat_eq (l : Λ ↪ Site) (P : Place Λ V) (Q : Place Λ W) (f : ∀ i, Matrix _ _ A) (k k') : Place.mat l P Q f k k' = .ofMatrix l fun i => (select (A := A) P k i)ᵀ * f i * select (A := A) Q k' i :=
  Legs.mk_congr fun i => by
    classical
    change _ = Rows.shift l (Rows.ofMatrix ((select (A := A) P k i)ᵀ * f i * select (A := A) Q k' i))
    rw [Place.stage_apply]; conv_rhs => rw [(f i).matrix_eq_sum_single]
    simp only [Matrix.mul_sum, Matrix.sum_mul, map_sum]; congr! 2 with v _ w _
    beta_reduce; rw [Place.unit, Matrix.map_apply, ← Rows.shift_scalar l, ← map_mul, ← map_zero (Rows.shift l), ← apply_ite]; congr 1; ext p q
    change _ = ((select (A := A) P k i)ᵀ * Matrix.single v w (f i v w) * select (A := A) Q k' i) p q
    split_ifs <;> simp [← (Rows.commute_scalar ..).eq, Rows.mul_row, Rows.single_apply, mul_apply, single_apply, ite_and] <;> simp [select] <;> grind

namespace Infinite
variable (𝔓 : Infinite τ γ E)

section
variable (l : Λ ↪ Site) (O : Place Λ U) (P : Place Λ V) (Q : Place Λ W)

def mat (f : ∀ i, Matrix (V i) (W i) ℂ) : Matrix P.κ Q.κ Eᵐᵒᵖ := (𝔓.legs.mat l Q P (f · |>.transpose))ᵀ.map op

variable {l O P Q}

theorem mat_mul {f g} (h : Entries Moderate f) (k : Entries Moderate g) : 𝔓.mat l O P f * 𝔓.mat l P Q g = 𝔓.mat l O Q fun i => f i * g i := by
  ext; simp [mat, transpose_mul, ← 𝔓.legs.mat_mul Q P O k.transpose h.transpose, mul_apply]

theorem mat_congr {f g} (h : ∀ᶠ i in τ.𝒰, f i = g i) : 𝔓.mat l P Q f = 𝔓.mat l P Q g := by simp only [mat, Action.mat, Place.mat_congr (l := l) Q P (h.mono fun _ => congrArg transpose)]

theorem mat_add {f g} (h : Entries Moderate f) (k : Entries Moderate g) : 𝔓.mat l P Q (fun i => f i + g i) = 𝔓.mat l P Q f + 𝔓.mat l P Q g := by
  simp only [mat, transpose_add, 𝔓.legs.mat_add Q P h.transpose k.transpose]; rfl

theorem real_mat {f} (h : Entries Adm f) : 𝔓.real.legs.mat l P Q f = 𝔓.mat l P Q (f · |>.map (algebraMap Qbar ℂ)) := Matrix.ext fun k k' => unop_injective <| by
  change (𝔓.real.legs.op (Place.mat ..)).unop = 𝔓.legs.op (Place.mat ..)
  rw [mat_eq, mat_eq, 𝔓.legs_eq l (((entries_select (C := Adm) P k).transpose.mul (R := Adm) h P.poly RingClosed.mul).mul (entries_select Q k') Q.poly RingClosed.mul)]
  have e {V} (P : Place Λ V) k (i : τ) : (select P k i).map (algebraMap Qbar ℂ) = select P k i := by ext; simp [select]
  simp only [transpose_mul, transpose_transpose, Matrix.map_mul, transpose_map, e, Matrix.mul_assoc]

theorem mrank_le {f} {r : ℝ} (h : Entries Moderate f) (k : ∀ᶠ i in τ.𝒰, (f i).rank ≤ r * τ.N i ^ card Λ) : mrank (𝔓.mat l P Q f) ≤ r := by
  classical
  choose x g le eq using fun i => @exists_nodes (V i) (f i).mulVecLin.range ⊥ _ _ _ _ (.proj · ∘ₗ Submodule.subtype _) (fun _ => continuous_bot) fun _ z => Subtype.ext (funext z)
  obtain ⟨O⟩ := Fits.nonempty (Λ := Λ) (V := fun i => Fin (f i).rank) (P.fits.imp fun _ h => h.mono fun i h => by simpa using (f i).rank_le_card_height.trans h)
  have a : Entries Moderate fun i => of fun v k => (g i k).1 v := fun _ e => ⟨0, e.mono fun i ⟨v, k, e⟩ => by simpa [← e] using le i k v⟩
  have b := h.submatrix x fun _ => id
  grw [𝔓.mat_congr (g := fun i => (of fun v k => (g i k).1 v) * ((1 : Matrix _ _ ℂ) * (f i).submatrix (x i) id)) (.of_forall fun i => Matrix.ext fun v w => by
      simpa [mul_apply, mul_comm (f ..)] using congr(($(eq i ⟨_, Pi.single w 1, rfl⟩)).1 v).symm), ← 𝔓.mat_mul (P := O) a (by simpa using b), mrank_mul_le_right,
    ← 𝔓.mat_mul (P := O) (.one RingClosed.one) b, mrank_mul_le_left]
  simpa [𝔓.real_mat (.one RingClosed.one)] using! 𝔓.real.rank_le l O O (r := r) (.one RingClosed.one) (by simpa)

end

variable (Q : Grid X S.locus τ) {O : Place Q.Λ U} (P : Place Q.Λ V) {J I : τ → Ideal (S.var ℂ).A} {a : S.ι → ℚ} {b : ∀ i, V i → (S.var ℂ).A}

variable (J a b) in
def _root_.Arakelov.Current.Fine : Prop := ∃ c : ℕ, ∀ᶠ i in τ.𝒰, ∀ k, b i k ∈ J i ∧ b i k ∈ S.locus.deg (τ.N i • a) ∧ ∀ v, ‖S.locus.ev v (b i k)‖ ≤ Real.exp (c * τ.N i)

theorem _root_.Arakelov.Current.Fine.entries (h : Fine J a b) (x) : Entries Moderate fun i => of fun k j => S.locus.ev (Q.pt x i j) (b i k) :=
  fun _ e => h.imp fun _ h => (h.and e).mono fun _ ⟨h, k, _, e⟩ => e ▸ (h k).2.2 _

variable (b) in
def blend : (P.κ → Eᵐᵒᵖ) →ₗ[Eᵐᵒᵖ] X → E :=
  .pi fun x => (opLinearEquiv Eᵐᵒᵖ).symm.toLinearMap ∘ₗ .proj () ∘ₗ (𝔓.mat Q.legs P (.full τ Q.Λ) fun i => of fun k j => S.locus.ev (Q.pt x i j) (b i k)).vecMulLinear

variable {Q P}

theorem blend_eq (c x) : 𝔓.blend Q P b c x = ∑ k, 𝔓.vector Q (fun i j => ∑ v, select (A := ℂ) P k i v j • b i v) x * (c k).unop := by
  simp [blend, vecMul, dotProduct, mat, Action.mat, mat_eq, vector]; congr! 5; ext; simp [Grid.table, mul_apply, mul_comm (select ..)]

theorem blend_full (f c x) : 𝔓.blend Q (.full τ Q.Λ) f c x = 𝔓.vector Q f x * (c ()).unop := by
  rw [blend_eq, Fintype.sum_eq_single () fun _ n => (n rfl).elim]; simp [one_apply]

theorem blend_mem (h : Fine J a b) (c) : 𝔓.blend Q P b c ∈ 𝔓.mark Q J a := by
  rw [funext (𝔓.blend_eq c), ← sum_fn]
  refine sum_mem fun k _ => vector_mem (h.imp fun _ h => (h.and P.inj).mono fun i ⟨h, inj⟩ j => ?_) _
  by_cases e : ∃ v, P.block i v = k ∧ P.conf i v = j
  · obtain ⟨v, e⟩ := e
    rw [Fintype.sum_eq_single v (by simp [select]; grind)]; simpa only [select, of_apply, e, and_self, ite_true, one_smul] using h v
  · simp [select, not_exists.1 e, Real.exp_nonneg]

theorem blend_mat {f C} (h : Fine J a b) (m : Entries Moderate C) (e : ∀ᶠ i in τ.𝒰, ∀ u, ∑ v, C i u v • b i v = f i u) (c) : 𝔓.blend Q P b (c ᵥ* 𝔓.mat Q.legs O P C) = 𝔓.blend Q O f c :=
  funext fun x => congrArg (fun v : Unit → Eᵐᵒᵖ => (v ()).unop) <| (vecMul_vecMul ..).trans <| congrArg (c ᵥ* ·) <|
    (𝔓.mat_mul m (h.entries Q x)).trans (𝔓.mat_congr (e.mono fun i e => by ext; simp [← e, mul_apply]))

theorem blend_coef (c : P.κ → _) (t) : 𝔓.blend Q P b (c · * 𝔓.real.coef t) = 𝔓.coef (op t) • 𝔓.blend Q P b c := by
  ext; simp only [Pi.smul_apply, blend_eq, smul_sum]; exact sum_congr rfl fun _ _ => (𝔓.commute ..).left_comm _

theorem act_blend (h : Fine J a b) {f : τ → _} (t : ↑f ∈ S.locus.tame τ) (c) : 𝔓.act Q.sample f * 𝔓.blend Q P b c = 𝔓.blend Q P (fun i k => b i k * f i) c := funext fun x => by
  have m : Entries Moderate fun i => diagonal fun j => S.locus.ev (Q.pt x i j) (f i) := fun _ e => let ⟨_, c, l, k⟩ := t
    ⟨c, (l.and (e.and (Germ.coe_eq.1 k))).mono fun _ ⟨l, e, k⟩ => norm_diagonal_le (fun _ => k ▸ l _) e⟩
  have := congr(((c ᵥ* $(𝔓.mat_mul (l := Q.legs) (O := P) (P := .full τ Q.Λ) (Q := .full τ Q.Λ) (h.entries Q x) m)) ()).unop)
  rw [← vecMul_vecMul] at this
  refine .trans ?_ (this.trans (congrArg (fun m => ((c ᵥ* 𝔓.mat Q.legs P (.full τ Q.Λ) m) ()).unop) (by ext; simp)))
  rw [Pi.mul_apply, act, show Q.sample.hom x f = _ from diag_eq Q.legs _, vecMul, dotProduct, Fintype.sum_unique]
  simp [extend_comp Q.legs.injective, vary_const, blend, mat, Action.mat, mat_eq]

end Infinite

variable {Z : RamanujanBound.Variety Qbar} [e : Embedded Z S] {d : ℕ}

variable (Z) in
def toComplex : Z.A →+* (S.var ℂ).A := e.reduce.toRingHom.liftOfSurjective e.surjective ⟨complexify S, fun _ z => complexify_eq_zero (e.reduce_eq_zero.1 z)⟩

theorem toComplex_reduce (p) : toComplex Z (e.reduce p) = complexify S p := e.reduce.toRingHom.liftOfRightInverse_comp_apply ..

theorem toComplex_smul (c : Qbar) (f) : toComplex Z (c • f) = algebraMap Qbar ℂ c • toComplex Z f := by
  rw [Algebra.smul_def, map_mul, ← e.reduce.commutes, toComplex_reduce, Algebra.smul_def]; simp [complexify, -Blocks.locus_reduce]

theorem complexify_mem {g f} (h : f ∈ S.forms Qbar g) : f.map (algebraMap Qbar ℂ) ∈ S.locus.forms (g ·) := fun m n => by
  rw [← @h m (by simpa [MvPolynomial.coeff_map] using n)]; ext; simp [Finsupp.weight_apply, Finsupp.sum, Pi.single_apply]

theorem toComplex_mem {g f} (h : f ∈ Z.deg (e.degree g)) : toComplex Z f ∈ S.locus.deg (g ·) :=
  let ⟨p, m, k⟩ := (e.deg_eq _).le h; ⟨_, complexify_mem m, k ▸ (toComplex_reduce p).symm⟩

theorem toComplex_marked {g f} {m : S.Mark} {i : τ} (h : f ∈ Z.deg (e.degree g)) (k : f ∈ (m.ideal (S.units (τ.N i))).map e.reduce) : toComplex Z f ∈ marked m i := by
  obtain ⟨p, hom, rfl : e.reduce p = f⟩ := (e.deg_eq _).le h
  obtain ⟨q, a, b⟩ := (Ideal.mem_map_iff_of_surjective _ e.surjective).1 k
  exact Ideal.subset_span ⟨p, ⟨⟨g, hom⟩, Ideal.mem_quotient_iff_mem_sup.2 (Submodule.mem_sup.2
    ⟨q, a, p - q, e.reduce_eq_zero.1 (by rw [map_sub, b, sub_self]), add_sub_cancel ..⟩)⟩, (toComplex_reduce p).symm⟩

theorem monomial_mem {g : S.ι → ℤ} {p m} (h : p ∈ S.locus.forms (g ·)) (i : m ∈ p.support) : Finsupp.weight (fun s : S.Var => Pi.single s.1 1) m = g :=
  funext fun j => Int.cast_injective (α := ℚ) (by simpa [Finsupp.weight_apply, Finsupp.sum, Pi.single_apply] using congrFun (h (MvPolynomial.mem_support_iff.1 i)) j)

variable (Z) in
theorem reduce_eq (p) : S.locus.reduce p = ∑ m ∈ p.support, p.coeff m • toComplex Z (e.reduce (.monomial m 1)) := by
  nth_rw 1 [p.as_sum]; simp only [map_sum, toComplex_reduce, complexify]; congr! 1; simp [-Blocks.locus_reduce, ← map_smul]

open scoped TensorProduct in
theorem exists_coords (B : Digit.Frame Z d) (g : S.ι → ℤ) : ∃ c : (S.var ℂ).A →ₗ[ℂ] B.V (e.degree g) → ℂ, (∀ f ∈ Z.deg (e.degree g), ∀ p, c (toComplex Z f) p = algebraMap Qbar ℂ (B.cov _ p f)) ∧
    (∀ f ∈ S.locus.deg (g ·), ∑ p, c f p • toComplex Z (B.vec _ p) = f) ∧
      ∀ m (i : τ), ∀ f ∈ marked m i, c f ∈ Submodule.span ℂ ((algebraMap Qbar ℂ ∘ ·) '' Transfer.ordinary B m (τ.N i) (e.degree g)) := by
  classical
  let φ : S.Poly ℂ →ₐ[ℂ] ℂ ⊗[Qbar] Z.A := MvPolynomial.aeval fun s => 1 ⊗ₜ e.reduce (.X s)
  have eq p : φ (.map (algebraMap Qbar ℂ) p) = 1 ⊗ₜ e.reduce p := (MvPolynomial.aeval_map_algebraMap ..).trans
    (AlgHom.congr_fun (MvPolynomial.aeval_unique ((Algebra.TensorProduct.includeRight (A := ℂ)).comp e.reduce)) p).symm
  let θ := S.locus.reduce.liftOfSurjective S.locus.surjective φ fun f z => (Ideal.map_le_iff_le_comap (f := MvPolynomial.map (algebraMap Qbar ℂ)) (K := RingHom.ker φ.toRingHom)).2
    (fun p m => show φ _ = 0 by rw [eq, e.reduce_eq_zero.2 m, TensorProduct.tmul_zero]) ((Hodge.ideal_eq_map S).le ((S.embedded ℂ).reduce_eq_zero.1 z))
  have eq : ∀ f, θ (toComplex Z f) = 1 ⊗ₜ f := e.surjective.forall.2 fun p => by rw [toComplex_reduce]; exact (AlgHom.liftOfSurjective_apply ..).trans (eq p)
  let ψ := (LinearMap.pi fun p => Algebra.linearMap Qbar ℂ ∘ₗ B.cov (e.degree g) p ∘ₗ GradedAlgebra.proj Z.deg (e.degree g)).liftBaseChange ℂ
  have cov f (m : f ∈ Z.deg (e.degree g)) p : ψ (θ (toComplex Z f)) p = algebraMap Qbar ℂ (B.cov _ p f) := by simp [eq, ψ, DirectSum.decompose_of_mem_same _ m]
  refine ⟨ψ ∘ₗ θ.toLinearMap, cov, ?_, fun m i f k => ?_⟩
  · rintro _ ⟨p, h, rfl⟩
    rw [AlgHom.toLinearMap_apply, reduce_eq Z]
    refine (LinearMap.eqLocus (Fintype.linearCombination ℂ (toComplex Z <| B.vec _ ·) ∘ₗ ψ ∘ₗ θ.toLinearMap) .id).sum_smul_mem _ fun m i => ?_
    have k : e.reduce (.monomial m 1) ∈ _ := (e.deg_eq g).ge ⟨_, MvPolynomial.isWeightedHomogeneous_monomial _ _ _ (monomial_mem h i), rfl⟩
    exact .trans (sum_congr rfl fun p _ => by simp [cov _ k, toComplex_smul]) ((map_sum ..).symm.trans (congrArg (toComplex Z) (B.sum k)))
  suffices ∀ z, ψ (z * θ f) ∈ Submodule.span ℂ ((algebraMap Qbar ℂ ∘ ·) '' Transfer.ordinary B m (τ.N i) (e.degree g)) by simpa using this 1
  induction k using Submodule.span_induction with intro z
  | zero => simp
  | add _ _ _ _ p q => simpa only [map_add, mul_add] using add_mem (p z) (q z)
  | smul _ _ _ p => simpa only [smul_eq_mul, map_mul, ← mul_assoc] using p _
  | mem _ k =>
    obtain ⟨p, ⟨⟨a, h⟩, k⟩, rfl⟩ := k
    rw [← toComplex_reduce (Z := Z), eq]
    refine z.inductionOn (fun c y => ?_) fun _ _ p q => by simpa only [add_mul, map_add] using add_mem p q
    rw [Algebra.TensorProduct.tmul_mul_tmul]
    refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨(B.cov _ · (DirectSum.decompose Z.deg (y * e.reduce p) (e.degree g))), Submodule.mem_comap.2 ?_, rfl⟩)
    obtain ⟨u, k, v, z, s⟩ := Submodule.mem_sup.1 (Ideal.mem_quotient_iff_mem_sup.1 k)
    rw [Fintype.linearCombination_apply, B.sum (Subtype.prop _), ← sub_add_cancel (e.degree g) (e.degree a),
      DirectSum.coe_decompose_mul_add_of_right_mem (b := e.reduce p) _ ((e.deg_eq a).ge ⟨p, h, rfl⟩), ← s, map_add, e.reduce_eq_zero.2 z, add_zero]
    exact Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ k)

variable (Z) in
abbrev degree (a : S.ι → ℚ) (i : τ) := e.degree fun k => (⌈τ.N i * a k⌉₊ : ℤ)

variable {a : S.ι → ℚ}

theorem ceil_le (i : τ) (t : ℚ) : ⌈τ.N i * t⌉₊ ≤ ⌈t⌉₊ * τ.N i := Nat.ceil_le.2 (by grw [Nat.cast_mul, mul_comm, ← Nat.le_ceil])

theorem short_degree : Digit.ShortDeg τ.N (degree Z a) := .map (f := e.degree.toAddMonoidHom) (.pi fun k => ⟨⌈a k⌉₊, fun i => (ceil_le i _).trans (by gcongr; simp)⟩)

theorem ceil_eq (l : 0 ≤ a) : ∀ᶠ i in τ.𝒰, ∀ k, (⌈τ.N i * a k⌉₊ : ℚ) = τ.N i * a k := eventually_all.2 fun k => (Divisible.out _ (a k).den_pos).mono fun i ⟨n, e⟩ => by
  obtain ⟨m, k⟩ := Int.eq_ofNat_of_zero_le (Rat.num_nonneg.2 (l k))
  rw [e, Nat.cast_mul, mul_right_comm, Rat.den_mul_eq_num, k]; norm_cast; rw [Nat.ceil_natCast]

theorem entries_coords (B : Digit.Frame Z d) (l : 0 ≤ a) {c : ∀ i : τ, _ →ₗ[ℂ] B.V (degree Z a i) → ℂ} (cov : ∀ i, ∀ f ∈ Z.deg (degree Z a i), ∀ p, c i (toComplex Z f) p = algebraMap Qbar ℂ (B.cov _ p f))
    {J} {b : ∀ i, V i → _} (h : Fine J a b) : Entries Moderate fun i => of fun k => c i (b i k) := fun x m => by
  classical
  obtain ⟨⟨C, lift⟩, n, h⟩ := S.locus.exists_lift, h
  obtain ⟨p, k⟩ := (skolem (P := fun i p => p ∈ S.locus.forms (fun k => (⌈τ.N i * a k⌉₊ : ℕ)) ∧ (∃ q, c i (S.locus.reduce p) q = x i) ∧
      ∀ m, ‖p.coeff m‖ ≤ Real.exp (n * τ.N i + C * (∑ k, ⌈τ.N i * a k⌉₊ + 1)))).1 <| by
    filter_upwards [m, h, ceil_eq l] with i ⟨u, q, m⟩ h eq
    obtain ⟨p, a, b, c⟩ := lift (⌈τ.N i * a ·⌉₊) (n * τ.N i) (b i u) ⟨by simpa [eq] using! (h u).2.1, (h u).2.2⟩
    exact ⟨p, a, ⟨q, b ▸ m⟩, c⟩
  let T (i : τ) := Σ m : {m : S.Var →₀ ℕ // Finsupp.weight (fun s : S.Var => Pi.single s.1 1) m = fun k => (⌈τ.N i * a k⌉₊ : ℤ)}, B.V (degree Z a i)
  have le (i : τ) (m : S.Var →₀ ℕ) (h : Finsupp.weight (fun s : S.Var => Pi.single s.1 1) m = fun k => (⌈τ.N i * a k⌉₊ : ℤ)) : m.degree ≤ (∑ k, ⌈a k⌉₊) * τ.N i := by
    grw [sum_mul, ← ceil_le]; zify; have := congr(∑ k, $h k)
    simp only [Finsupp.weight_apply, Finsupp.sum, Finset.sum_apply] at this; rw [← this, sum_comm]; simp [Finsupp.degree_apply, Pi.single_apply]
  have digits := B.cov_digits (I := Sigma T) (u := (τ.N ·.1)) (·.2.2) ((short_degree (a := a)).comp _)
    ((Digits.monomial (m := fun t : Sigma T => t.2.1.1) ⟨∑ k, ⌈a k⌉₊, fun t => (le _ _ t.2.1.2).trans (by gcongr; simp)⟩ (.const (1 : Qbar))).map e.reduce)
  obtain ⟨u, ⟨D, few⟩, bound⟩ := (digits.map (algebraMap Qbar ℂ)).norm_le
  let L := ∑ k, ⌈a k⌉₊
  refine ⟨1 + (n + ⌈C⌉₊ * (L + 1) + 2 * D), ?_⟩
  filter_upwards [k, (Maass.Scale.Poly.pow (σ := τ) (.add (.mul (.const L) .N) (.const 1)) (card S.Var)).le_exp one_pos] with i ⟨h, ⟨q, eq⟩, coeff⟩ poly
  have card : #(p i).support ≤ (L * τ.N i + 1) ^ card S.Var := (card_le_card_of_injOn (t := Fintype.piFinset fun _ => Iic (L * τ.N i)) _
    (fun m k => by simpa using! fun s => (m.le_degree s).trans (le i m (monomial_mem h k))) DFunLike.coe_injective.injOn).trans (by simp)
  have N : (1 : ℝ) ≤ τ.N i := mod_cast τ.N_pos i
  grw [← eq, reduce_eq Z, map_sum, Finset.sum_apply, norm_sum_le_of_le (n := fun _ => Real.exp ((n + ⌈C⌉₊ * (L + 1) + 2 * D : ℕ) * τ.N i)) _ fun m k => ?_]
  · grw [sum_const, nsmul_eq_mul, card, poly, ← Real.exp_add, ← add_mul]; simp
  rw [map_smul, Pi.smul_apply, cov i (e.reduce (.monomial m 1)) ((e.deg_eq _).ge ⟨_, MvPolynomial.isWeightedHomogeneous_monomial _ _ _ (monomial_mem h k), rfl⟩)]
  refine (norm_mul_le_of_le (coeff m) (bound ⟨i, ⟨m, monomial_mem h k⟩, q⟩)).trans ?_
  grw [few, Nat.cast_pow, (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp D), ← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp]
  have : C * (∑ k, ⌈τ.N i * a k⌉₊ + 1) ≤ ⌈C⌉₊ * ((L * τ.N i : ℕ) + τ.N i) := mul_le_mul (Nat.le_ceil C) (by gcongr; grw [ceil_le, sum_mul]) (by positivity) (by simp)
  push_cast at this ⊢; nlinarith [D.cast_nonneg (α := ℝ)]

end Arakelov.Current
