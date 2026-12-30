import Gln.GaussianModel.Arakelov.FlagBundles.ChernRoots
import Gln.GaussianModel.Varieties.CycleClasses.BaseChange
import Gln.GaussianModel.Arakelov.Statement.ZerosAndHeights

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Arakelov.Flag
open RamanujanBound RamanujanBound.Variety Function GaussianCohomology GaussianVarieties GaussianVarieties.Statement GaussianFoundations.Laurent Filter Finset Topology
open CategoryTheory hiding Over Free
open Weil (obj image degree form toH)
open ClassSpace (ord)
open IsNilpotent (exp)
open MvPolynomial (aeval IsHomogeneous)
variable {F R : Type} [OpField F] [Algebra Qbar F] [OpField R] [Algebra Qbar R] [IsHard (lin R)] [AlgClosed R] {γ : Germs F R} {X : Factor} {ι J : Type} [Fintype ι] [Fintype J]

theorem eq_zero_of_lim {y : ClassSpace (obj X).var R} {r a} (h : γ.LimCl (fun i => (γ.n i : ℝ) ^ r • y) a) (l : X.d < r) : y = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt l
  obtain ⟨B, b⟩ := h.bounded
  obtain ⟨C, p, le⟩ := Class.exists_norm_push_le (R := R) (.id (obj X).var) 1
  refine (Λ.frame _ γ 1).map_eq_zero_iff.1 (norm_le_zero_iff.1 (nonpos_of_mul_nonpos_left ((Λ.norm_frame γ one_pos y).1.trans <| ge_of_tendsto
    (((tendsto_pow_atTop k.succ_ne_zero).comp (tendsto_natCast_atTop_atTop.comp γ.tendsto)).const_div_atTop (C * B)) (b.mono fun i b => ?_)) (Blocks.volAt_pos _ one_pos)))
  have := γ.pos i
  refine .trans (by rw [ClassSpace.push_id]) ((le (X.blocks.units 1) (X.blocks.units (γ.n i)) (by
    convert Class.generated_unit (X := (obj X).var) fun _ => γ.n i - 1; rw [one_smul]; exact funext fun _ => (Nat.cast_sub this).symm) y).trans ?_)
  rw [mul_div_assoc]; gcongr
  rw [Function.comp_apply, Function.comp_apply, le_div_iff₀ (by positivity), ← mul_le_mul_iff_of_pos_right (by positivity : (0 : ℝ) < γ.n i ^ X.d)]
  convert b using 1
  · rw [map_smul_eq_mul]; simp; ring
  simp [Blocks.volAt, Blocks.vol, Blocks.units]

theorem exp_sum {A : Type*} [CommRing A] [Algebra ℚ A] {x : ι → A} (h : ∀ i, IsNilpotent (x i)) : exp (∑ i, x i) = ∏ i, exp (x i) := by
  induction (univ : Finset ι) using Finset.cons_induction with
  | empty => simp
  | cons i _ _ ih => rw [sum_cons, prod_cons, IsNilpotent.exp_add_of_commute (.all ..) (h i) (isNilpotent_sum fun i _ => h i), ih]

theorem exists_degree (g : (obj X).var.G) : ∃ n : ℤ, g = n • degree (𝟙 (obj X)) := ⟨g (), funext fun _ => (mul_one (g ())).symm⟩

theorem form_surjective : Surjective (aeval (R := Qbar) (form (𝟙 (obj X)))) := (obj X).e.surjective.forall.2 fun f => ⟨_, Weil.aeval_rename_snd _ f⟩

theorem ker_form : RingHom.ker (aeval (R := Qbar) (form (𝟙 (obj X)))) = .span (MvPolynomial.map (Int.castRingHom Qbar) '' X.eqs) := by
  refine le_antisymm (fun p m => ?_) (Ideal.span_le.2 (Set.forall_mem_image.2 fun f m => (MvPolynomial.aeval_map_algebraMap Qbar _ f).trans ((obj X).e.aeval_system () f m)))
  let π := Ideal.Quotient.mkₐ Qbar (.span (MvPolynomial.map (Int.castRingHom Qbar) '' X.eqs))
  let ψ : X.blocks.Poly Qbar →ₐ[Qbar] _ := aeval fun s => π (MvPolynomial.X s.2)
  have le := Blocks.ideal_le_ker (φ := ψ) fun _ f m => by
    simp only [ψ, MvPolynomial.aeval_X]
    exact (Weil.map_aeval_int π _ f).symm.trans (Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span ⟨f, m, (MvPolynomial.aeval_X_left_apply _).symm.trans (MvPolynomial.aeval_map_algebraMap Qbar _ f)⟩))
  let φ := (obj X).e.desc ψ le
  have : φ.comp (aeval (form (𝟙 (obj X)))) = π := MvPolynomial.algHom_ext fun j => 
    (congrArg φ (MvPolynomial.aeval_X ..)).trans (((obj X).e.desc_reduce ψ le (.X ⟨(), j⟩)).trans (MvPolynomial.aeval_X ..))
  exact Ideal.Quotient.eq_zero_iff_mem.1 (congr($this p).symm.trans ((congrArg φ m).trans (map_zero _)))

variable (X J) in
structure Base where
  deg : ℕ
  val : J → MvPolynomial X.Var Qbar
  homogeneous (j) : (val j).IsHomogeneous deg

namespace Base
variable (B : Base X J)

def toForm (j : J) : (obj X).var.Form := ⟨_, _, Weil.aeval_mem (Weil.form_mem (𝟙 _)) (B.homogeneous j)⟩

abbrev ideal := Ideal.span (.range fun j => (B.toForm j).val)

structure Spans (v : X.points Qbar → J → Qbar) : Prop where
  free : Free (ent v)
  mem (x : X.points Qbar) : (aeval x.1.rep <| B.val ·) ∈ Qbar ∙ v x
  dense {n} {p : MvPolynomial X.Var Qbar} : p.IsHomogeneous n → (∀ (x : X.points Qbar) j, aeval x.1.rep (B.val j) * aeval x.1.rep p = 0) → ∀ x : X.points Qbar, aeval x.1.rep p = 0

theorem exists_value (w : (obj X).Pt) : ∃ t ≠ 0, ∀ {n} {p : MvPolynomial X.Var Qbar}, p.IsHomogeneous n → w.eval (aeval (form (𝟙 _)) p) = t ^ n * aeval (image (𝟙 _) w).1.rep p := by
  obtain ⟨t, e⟩ := Weil.on_image (𝟙 _) w; obtain ⟨j, n⟩ := Weil.exists_value (𝟙 _) w
  exact ⟨t, left_ne_zero_of_mul (e j ▸ n), fun h => by rw [MvPolynomial.comp_aeval_apply, show (fun j => w.eval (form (𝟙 _) j)) = _ from funext e, Weil.aeval_smul h]⟩

variable {B} in
theorem Spans.ord_mul {v} (h : B.Spans v) (K : Ideal (obj X).var.A) [(obj X).var.Homog K] :
    ord R ((obj X).var.O.sub (K * B.ideal)) * cl R 0 (𝟙 _) (Qbar ∙ v ·) = ClassSpace.twist (-(B.deg • degree (𝟙 (obj X)))) (ord R ((obj X).var.O.sub K)) := by
  have b := IsSub.line h.free
  let L := sheaf fun w => Qbar ∙ v (image (𝟙 (obj X)) w)
  let u : L := ⟨(B.toForm · |>.val), b.mem_sections.2 fun w => have ⟨t, _, e⟩ := exists_value w
    Set.mem_of_eq_of_mem (funext fun j => e (B.homogeneous j)) (Submodule.smul_mem _ (t ^ B.deg) (h.mem _))⟩
  have minor (s : L) (j) : (B.toForm j).val • s = (show (obj X).var.A from s.1 j) • u := b.minor _ u s j
  let φ : ((obj X).var.O.sub (K * B.ideal)).tensor L ⟶ L := Mod.tensorMap (Mod.incl ..) (𝟙 _) ≫ L.tensorLid.hom
  let ψ : ((obj X).var.O.sub K).twist (-(B.deg • degree (𝟙 (obj X)))) ⟶ L := ⟨K.subtype.smulRight u, fun m => L.smul_mem' m (Mod.mem_pi.2 (B.toForm · |>.mem)) (neg_add_cancel_right ..)⟩
  have val (a s) : φ (a ⊗ₜ s) = (show (obj X).var.A from a.1) • s := rfl
  have inj := (InjOn.of_injective (TensorProduct.lid (obj X).var.A L).injective).comp ((b.bundle (𝟙 _)).2.injOn_rTensor (.of_injective (K * B.ideal).subtype_injective))
  rw [ClassSpace.twist_ord]
  refine (ClassSpace.ord_mul_bundle .of_finite (b.bundle _)).trans ((ClassSpace.ord_of_isoOn (Mod.lift φ ψ.hom.range fun z => ?_) (.mk (.of_comp (g := Submodule.subtype _)
    inj) (surjOn_iff.2 ?_))).trans
    (ClassSpace.ord_of_isoOn (Mod.lift ψ _ ψ.hom.mem_range_self) (.of_bijective ⟨.of_comp (f := Subtype.val) (LinearMap.ker_eq_bot (f := ψ.hom) |>.1 ?_), ψ.hom.surjective_rangeRestrict⟩)).symm)
  · refine z.inductionOn (fun a s => Submodule.mul_le (P := ψ.hom.range.comap (.toSpanSingleton _ _ s)) |>.2 (fun k m c i => ?_) a.2) fun _ _ p q => (map_add φ.hom ..).symm ▸ add_mem p q
    obtain ⟨c, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.1 i
    exact ⟨⟨k * ∑ j, c j * s.1 j, K.mul_mem_right _ m⟩, by simp only [LinearMap.toSpanSingleton_apply, mul_smul, sum_smul, minor]; simp [ψ, mul_smul, sum_smul]⟩
  · rintro x _ ⟨y, k, e⟩; subst y
    obtain ⟨s, j, n⟩ := b.exists_unimodular (𝟙 _) x
    exact ⟨_, n, ⟨_, Ideal.mul_mem_mul k.2 (Ideal.subset_span ⟨j, rfl⟩)⟩ ⊗ₜ s, Subtype.ext ((val ..).trans ((mul_smul ..).trans ((congrArg _ (minor s j)).trans (smul_comm ..))))⟩
  refine bot_unique (Mod.le_of_homog _ ?_)
  rintro d ⟨k, _⟩ (m : k ∈ (obj X).var.deg _) z
  refine Subtype.ext (ext_coords (V := (obj X).var) fun w => ?_)
  obtain ⟨n, e⟩ := exists_degree (d + -(B.deg • degree (𝟙 (obj X))))
  obtain ⟨p, d, -, rfl⟩ := Weil.exists_poly (e ▸ m)
  obtain ⟨t, -, e⟩ := exists_value w
  refine (e d).trans ((mul_eq_zero_of_right _ (h.dense d (Weil.image_surjective.forall.2 fun w j => ?_) _)).trans (map_zero _).symm)
  obtain ⟨t, n, e⟩ := exists_value w
  have : w.eval (aeval (form (𝟙 _)) p * aeval (form (𝟙 _)) (B.val j)) = w.eval 0 := congr(w.eval ($z.1 j))
  simpa only [map_mul, e d, e (B.homogeneous j), map_zero, mul_eq_zero, pow_ne_zero _ n, false_or, or_comm, or_false] using this

end Base

variable (R) in
def Scales (I : Ideal (obj X).var.A) (y : ClassSpace (obj X).var R) : Prop :=
  (obj X).var.Homog I ∧ ∀ (K L : Ideal _) [(obj X).var.Homog K] [(obj X).var.Homog L], L = K * I → ord R ((obj X).var.O.sub L) = ord R ((obj X).var.O.sub K) * y

theorem Base.Spans.scales {B : Base X J} {v} (h : B.Spans v) {f : Σ Y, Morphism X Y} (g : Gives (ent v) f.2) : Scales R B.ideal (exp (pullCl f.2 (log R _) - B.deg • log R X)) := by
  refine ⟨inferInstance, ?_⟩
  rintro K _ _ _ rfl
  have nil := (nil_log (R := R)).map (pullCl f.2)
  have : -(B.deg • log R X) = ClassSpace.logLine (-(B.deg • degree (𝟙 (obj X)))) := by rw [logLine_neg, ClassSpace.logLine_nsmul, Nat.cast_smul_eq_nsmul, log]
  rw [sub_eq_neg_add, this, IsNilpotent.exp_add_of_commute (.all ..) (exp_logLine _).1 nil, ← mul_assoc, (exp_logLine _).2, ClassSpace.mul_twist, mul_one, ← h.ord_mul, g.cl h.free,
    mul_assoc, nil.exp_neg_mul_exp_self, mul_one]

variable {J : ι → Type} [∀ i, Fintype (J i)] (B : ∀ i, Base X (J i)) (a : ι → ℝ)

def markOf : X.Mark := univ.toList.map fun i => (.range (B i).val, a i)

abbrev powers (n : ℕ) := ∏ i, (B i).ideal ^ ⌈a i * n⌉₊

instance (n) : (obj X).var.Homog (powers B a n) := 
  Finset.prod_induction _ _ (fun _ _ _ _ => inferInstance) (Ideal.one_eq_top (R := (obj X).var.A) ▸ inferInstance) fun _ _ => inferInstance

theorem mem_markOf {n p} : p ∈ (markOf B a).ideal n ↔ ∀ j, ∃ k : ℕ, form (𝟙 (obj X)) j ^ k * aeval (form (𝟙 _)) p ∈ powers B a n := by
  have : (markOf B a).product n ⊔ .span (MvPolynomial.map (Int.castRingHom Qbar) '' X.eqs) = (powers B a n).comap (aeval (R := Qbar) (form (𝟙 (obj X)))) := by
    rw [← ker_form, RingHom.ker, ← Ideal.comap_map_of_surjective _ form_surjective]; congr 1
    simp only [Factor.Mark.product, markOf, List.map_map, prod_map_toList, comp_apply]
    refine (map_prod (Ideal.mapHom _) ..).trans (prod_congr rfl fun i _ => ?_)
    rw [Set.sep_eq_self_iff_mem_true.2 (Set.forall_mem_range.2 fun j => ⟨_, (B i).homogeneous j⟩), map_pow, Ideal.mapHom_apply, Ideal.map_span, ← Set.range_comp]; rfl
  simp only [Factor.Mark.mem_ideal, this, Ideal.mem_comap, map_mul, map_pow, MvPolynomial.aeval_X]

theorem eventually_good_powers : ∀ᶠ c : ℕ in atTop, ∀ n > (0 : ℕ), ∀ g : Unit → ℤ, c * n ≤ g () → ((obj X).var.O.sub (powers B a n)).Good g := by
  obtain ⟨g, h⟩ := Jets.exists_goodFrom_prod (obj X).var.O (B · |>.ideal) (fun i => (B i).deg • degree (𝟙 (obj X))) fun i =>
    Ideal.span_mono (Set.range_subset_iff.2 fun j => ⟨Ideal.subset_span ⟨j, rfl⟩, 0, by erw [sub_zero]; exact ((B i).toForm j).mem⟩)
  filter_upwards [eventually_ge_atTop (g () + ∑ i, ⌈a i⌉₊ * (B i).deg)] with c l n pos d le
  obtain ⟨v, e⟩ := Int.le.dest (.trans (Nat.cast_le.2 (show g () + ∑ i, ⌈a i * n⌉₊ * (B i).deg ≤ c * n by
    grw [← l, add_mul, sum_mul]; gcongr ?_ + ∑ i, ?_ with i; · exact Nat.le_mul_of_pos_right _ pos
    rw [mul_right_comm]; gcongr; exact Nat.ceil_le.2 (by push_cast; gcongr; exact Nat.le_ceil _))) le)
  refine (h (⌈a · * n⌉₊) _ (Ideal.mul_top _).symm).good (fun _ => v) (show (fun u => (g u : ℤ)) + ∑ i, _ • (B i).deg • Pi.single () (1 : ℤ) + (fun _ => (v : ℤ)) = d from ?_)
  ext ⟨⟩; simp [← e]

variable (γ) in
theorem cutsOut : Class.CutsOut (S := X.blocks) γ {fun _ => markOf B a} fun i => powers B a (γ.n i) := by
  have eq (u) : (Blocks.Mark.ideal (S := X.blocks) (fun _ => markOf B a) u).map (obj X).e.reduce = ((markOf B a).ideal (u ())).map (aeval (R := Qbar) (form (𝟙 (obj X)))) := by
    rw [Blocks.Mark.ideal, iSup_unique, Ideal.map_mapₐ]; congr 1; ext; simp; rfl
  have sub : ∀ m ∈ ({fun _ => markOf B a} : Set X.blocks.Mark), ∀ᶠ i in γ.filter, powers B a (γ.n i) ≤ (m.ideal (X.blocks.units (γ.n i))).map (obj X).e.reduce := by
    rintro _ rfl
    exact .of_forall fun i => form_surjective.forall.2 fun p m => (eq _).ge (Ideal.mem_map_of_mem _ ((mem_markOf B a).2 fun _ => ⟨0, Ideal.mul_mem_left _ _ m⟩))
  have good (a) : ∀ᶠ b : Unit → ℝ in atTop, ∀ i, ((obj X).var.O.sub (powers B a (γ.n i))).Good fun j => ⌈b j * γ.n i⌉ := have ⟨c, h⟩ := (eventually_good_powers B a).exists
    (eventually_ge_atTop fun _ => (c : ℝ)).mono fun b l i => h _ (γ.pos i) _ (Int.cast_le (R := ℝ) |>.1 (.trans (by push_cast; gcongr; exact l ()) (Int.le_ceil _)))
  refine ⟨sub, ((good a).and (good 0)).mono fun b ⟨g, o⟩ => Class.CutsOut.tendsto_of_le sub fun ε p => ⟨_, subset_rfl, by simp, .of_forall fun i => le_add_of_le_of_nonneg
    (div_le_div_of_nonneg_right (Nat.cast_le.2 (Submodule.finrank_mono fun f ⟨m, d⟩ => ⟨?_, d⟩)) (γ.volAt_pos ..).le) p.le⟩, good a⟩
  rw [Class.meet, _root_.iInf_singleton, eq] at m
  obtain ⟨p, k, rfl⟩ := (Ideal.mem_map_iff_of_surjective _ form_surjective).1 m
  exact Weil.mem_of_good _ (g i) ((Mod.good_congr ((obj X).var.O.incl _) ⟨Subtype.val_injective, fun a => ⟨⟨a, by simp [powers, Ideal.top_pow]⟩, rfl⟩⟩).1 (o i)) d fun x i =>
    (((obj X).e.system ()).irr_le.trans (Ideal.radical_le_radical_iff.2 (Ideal.span_le (I := Ideal.radical (Submodule.comap (.toSpanSingleton _ _ _) _)) |>.2
      (Set.range_subset_iff.2 ((mem_markOf B a).1 k))))) i

variable {B a} in
theorem cl_markOf {x : ι → _} {c : ι → _} (h : ∀ i, Scales R (B i).ideal (exp (x i))) (r : ∀ i, Rate γ (x i) (toH γ (c i))) (pos : 0 ≤ a) :
    γ.IsCycle (S := X.blocks) (α := Unit) {(fun _ => markOf B a, 1)} ∧
      γ.cl (S := X.blocks) (α := Unit) (obj X).var {(fun _ => markOf B a, 1)} = ∑ k ∈ range (X.d + 1), (k.factorial : ℝ)⁻¹ • (∑ i, a i • c i) ^ k := by
  have lim (j) : γ.LimCl (fun i => (γ.n i : ℝ) • x j) (c j) := have ⟨_, l, e⟩ := (r j).2; Weil.toH_injective γ e ▸ l
  have zero (t : ι → ℕ) : (∑ j, (t j : ℝ) • x j) ^ (X.d + 1) = 0 :=
    eq_zero_of_lim (((Germs.LimCl.sum univ fun j _ => (lim j).const_smul (t j)).pow (X.d + 1)).congr fun i => by rw [← smul_pow, smul_sum]; simp only [smul_comm (γ.n i : ℝ)]) X.d.lt_succ_self
  let N : Submonoid (Ideal (obj X).var.A × ClassSpace _ R) := ⟨⟨{p | Scales R p.1 p.2}, fun {p _} ⟨_, h⟩ ⟨_, k⟩ => ⟨inferInstanceAs ((obj X).var.Homog (_ * _)), fun K L _ _ e => by
    rw [k (K * p.1) L (e.trans (mul_assoc ..).symm), h K _ rfl, mul_assoc]; rfl⟩⟩, (Ideal.one_eq_top (R := (obj X).var.A) ▸ inferInstance : (obj X).var.Homog 1), fun K L _ _ e => by obtain rfl := e.trans (mul_one _); simp⟩
  rw [← Set.image_singleton (f := fun m : X.blocks.Mark => (m, (1 : Unit → F)))]
  refine ⟨(cutsOut γ B a).isCycle, (cutsOut γ B a).cl_eq ((Germs.LimCl.sum _ fun k _ => ((Germs.LimCl.sum univ fun j _ =>
    (lim j).smul ((tendsto_nat_ceil_mul_div_atTop (pos j)).comp (tendsto_natCast_atTop_atTop.comp γ.tendsto))).pow k).const_smul _).congr fun i => ?_)⟩
  rw [(N.prod_mem (t := univ) fun j _ => N.pow_mem (x := ((B j).ideal, exp (x j))) (h j) ⌈a j * γ.n i⌉₊).2 ⊤ (powers ..) (by rw [Ideal.top_mul, Prod.fst_prod]; rfl),
    ClassSpace.ord_of_isoOn (Mod.incl _ ⊤) (.of_bijective Submodule.topEquiv.bijective), ClassSpace.ord_O, one_mul, Prod.snd_prod]
  simp only [Prod.pow_mk, ← exp_nsmul (r _).1, ← Nat.cast_smul_eq_nsmul ℝ]
  refine .trans ?_ ((IsNilpotent.exp_eq_sum (zero _)).symm.trans (exp_sum fun j => (r j).1.smul (⌈a j * γ.n i⌉₊ : ℝ)))
  simp [smul_smul, (γ.pos i).ne', inv_natCast_smul_eq ℚ ℝ]

end Arakelov.Flag
