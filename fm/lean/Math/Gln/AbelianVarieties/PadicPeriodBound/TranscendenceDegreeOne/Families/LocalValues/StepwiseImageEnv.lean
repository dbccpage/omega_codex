import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Families.LocalValues.NearModulesEnv
import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.ModuleSystems.AllLaws

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr HeightLimitLattices.WF FiniteLengthSystem PeriodBoundConeSystems JetModuleSystems JetModuleSystems.Vl JetModuleSystems.UltrafilterModuleSystem PP Classical
open MumfordTateTateForms.N (mx Tri)
open MumfordTateTateForms.LU (PadicSubfieldElementCondition)
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
variable {b : Base} {A : Arith} {dg : Degree A} {K : Type} [Field K] [NumberField K] {p : ℕ} [Fact p.Prime] {W : BoundedHeightWordSystem dg b (cF K)}
  {io : K →+* ℂ_[p]} {r : ℕ → ℕ} {m : LevelwiseModuleStructure W.L} {o : Pw io r} {w : FixedPlaceWindow m o} {V : Type} [Fintype V] [DecidableEq V] {ι κ β ν B B' : ExponentialSizeIndexSets b}
  {c : Cov (fun _ => K) V β} {e e' : BoxSides b V} {t : ℝ} {C : ℝ}
theorem length_add_le_length_map_add {R ι B B' : Type} [CommRing R] [Fintype ι] [Fintype B] [Fintype B'] [DecidableEq ι] [DecidableEq B] {M : FiniteLengthSystem.{0} R} (f : B' ↪ B) {Y : M.Sub (ι × B)} {P : B → M.Sub ι}
    {s : ℝ} (h : Y ≤ Sub.pi P) (l : ∀ q, lg (P q) ≤ s) : lg Y + s * card B' ≤ lg (Y.map (mx R fun a : ι × B' => (a.1, f a.2))ᵀ : M.Sub _) + s * card B := by
  have a : Y ⊓ Sub.comap (mx R fun a : ι × B' => (a.1, f a.2))ᵀ ⊥ ≤ Sub.pi fun q => if q ∈ Finset.univ.map f then ⊥ else P q := fun x hx => Sub.mem_pi.2 fun q => by
    split_ifs with n
    · obtain ⟨q, -, rfl⟩ := Finset.mem_map.1 n
      have : act M.W _ x = 0 := hx.2
      exact funext fun i => by simpa [act_apply, mx] using congrFun this (i, q)
    · exact Sub.mem_pi.1 (h hx.1) q
  have c := (sub_length_mono a).trans ((length_pi₂ _).trans_le (Finset.sum_le_sum (g := fun q => s - if q ∈ Finset.univ.map f then s else 0) fun q _ => by
    split_ifs; exacts [by rw [length_bot₂, sub_self], by simpa using l q]))
  rw [Finset.sum_sub_distrib, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, Finset.sum_const, Finset.card_map, nsmul_eq_mul, nsmul_eq_mul] at c
  simp only [Finset.card_univ] at c
  linarith [length_eq_map_add_ker (mx R fun a : ι × B' => (a.1, f a.2))ᵀ Y]
theorem cl_red {y} {x : m.ms.X ι} (h : cl ι y = x.step t) : cl ι (fun j => w.D.r j _ (y j)) = (w.D.red x).step t := by
  rw [Dg.red, LengthPreservingMonotoneMap.fil_step, ← h, cl, cl, ultraproductMap_class]
  exact congrArg _ (funext fun j => w.S.ext' (by rw [w.D.e_v, OrderIso.apply_symm_apply, OrderIso.apply_symm_apply]))
theorem cl_img {y y' : w.S.SubobjectSequence ι} (θ : Mat o.O κ ι) (s : ∀ᶠ j in (b.U : Filter ℕ), (card (ι.ι j) : ℝ) ≤ C * card (κ.ι j)) (h : cl ι y ≤ cl ι y') :
    cl κ (fun j => (y j).map (θ j)) ≤ cl κ fun j => (y' j).map (θ j) := UltrafilterModuleSystem.cl_le_iff.2 ((UltrafilterModuleSystem.cl_le_iff.1 h).of_abs (|C| + 1) (by positivity) (s.mono fun j s => by
  have a := length_map_sub_length_map_le (inf_le_left (a := y j) (b := y' j)) (θ j)
  have d := sub_length_mono (le_inf (Sub.map_mono (θ j) (inf_le_left (a := y j) (b := y' j))) (Sub.map_mono _ inf_le_right))
  have g := sub_nonneg.2 (sub_length_mono (inf_le_left (a := y j) (b := y' j)))
  rw [abs_of_nonneg (sub_nonneg.2 (sub_length_mono inf_le_left)), abs_of_nonneg g, mul_comm (_ + _), mul_assoc]
  exact mul_le_mul (by linarith) (by nlinarith [le_abs_self C, κ.pos j]) (ι.pos j).le g))
variable (w) in
def Im (θ : Mat o.O κ ι) (x : w.S.X ι) (z : w.S.X κ) : Prop := ∀ t y, cl ι y = x.step t → cl κ (fun j => (y j).map (θ j)) = z.step t
abbrev integerMatrixTensorOne (R : ℕ → Type) [∀ j, CommRing (R j)] (ν ν' : ExponentialSizeIndexSets b) (s : Mat (fun _ => ℤ) κ ι) : Mat R ((κ.mul ν).mul ν') ((ι.mul ν).mul ν') :=
  fun j => ((s j).map (Int.cast : ℤ → R j) ⊗ₖ (1 : Matrix (ν.ι j) (ν.ι j) (R j))) ⊗ₖ (1 : Matrix (ν'.ι j) (ν'.ι j) (R j))
def Uni (s : Mat (fun _ => ℤ) κ ι) : Prop := ∃ s' : Mat (fun _ => ℤ) ι κ, ∀ j, s j * s' j = 1 ∧ s' j * s j = 1
variable {s : Mat (fun _ => ℤ) κ ι}
theorem Uni.card (h : Uni s) (j) : card (ι.ι j) = card (κ.ι j) := let ⟨s', h⟩ := h; by
  have := trace_mul_comm (s j) (s' j); rw [(h j).1, (h j).2] at this; simpa using this.symm
theorem Uni.qi (h : Uni s) {R G : ℕ → Type} [∀ j, CommRing (R j)] [∀ j, Group (G j)] (S : UltrafilterModuleSystem b R G) : S.AsymptoticMatrixCondition (ι := ι) (κ := κ) fun j => (s j).map (↑) := let ⟨s', k⟩ := h
  .left (.of_eq (.of_forall h.card)) (.of_forall fun j => ⟨(s' j).map (↑), by
    exact (Matrix.map_mul (f := Int.castRingHom (R j))).symm.trans (by rw [(k j).2]; simp)⟩)
variable {a a' : m.ms.N ((ι.mul β).mul e.ix)} {F F' : c.FamiliesOverIndex m.ms ι} {u u' : m.ms.X ((ι.mul β).mul e.ix)}
theorem Cov.Gd.mv (g : c.Gd e (u.step t) F) (h : Uni s) (γ) : c.Gd e ((m.ms.op (integerMatrixTensorOne _ β e.ix s) (m.ms.ren γ u)).step t)
    fun j => ((F j).rn (m.ms.a j) (γ j)).map (((s j).map (↑)).map (c.o j)) := by
  obtain ⟨x, φ, a, l, k⟩ := g
  have q := ((h.qi m.ms).kron1 β).kron1 e.ix
  refine ⟨_, φ, cl_op q (cl_rn γ a), l.mono_right (congrArg 𝓝 ((val_op q).trans (LengthPreservingMonotoneMap.hv _ _))).ge, k.mono fun j k => ⟨fun _ _ _ ψ => le_trans (le_of_eq ?_)
    (Sub.map_mono _ (Hom.mono _ (k.1 _ ψ))), fun _ _ _ _ => (length_map_le₆ _ _).trans (((m.ms.a j).lg _ _ _).trans_le (h.card j ▸ k.2 _ _))⟩⟩
  rw [Hom.app_map, Hom.app_pi, ValueSubmodule, copy_map_eq_map_kronecker_one, Sub.map_map, Sub.map_map, ← evalOnModule_map_const_eq_kronecker_one (ψ := ψ), ← evalOnModule_mul, ← evalOnModule_mul]; congr 2
  ext i ⟨⟨i', x⟩, y⟩
  simp [Matrix.mul_apply, Cov.gen, rowS, sum_prod_type, one_apply, apply_ite (c.y j), apply_ite MvPolynomial.C, mul_comm]
variable (p c ν) in
abbrev ChW (j : ℕ) := c.S j →+* Matrix (ν.ι j) (ν.ι j) ℂ_[p]
variable {χ : ∀ j, B.ι j → ChW p ν c j} {χ' : ∀ j, B'.ι j → ChW p ν c j} {ψ : ∀ j, ChW p ν c j} {P P' : ∀ j, B.ι j → (w.S.M j).Sub ((ι.mul ν).ι j)}
  {z z' : w.S.X ((ι.mul ν).mul B)} {y y' : w.S.X (ι.mul ν)}
variable (χ F P) in
def UnB : Prop := ∀ᶠ j in (b.U : Filter ℕ), ∀ q, Alq o j (c.o j) (χ j q) ∧ LiesInNearModuleValues w (χ j q) (F j) (P j q)
variable (P) in
abbrev pcl : w.S.N ((ι.mul ν).mul B) := cl _ fun j => Sub.pi (P j)
variable (χ u z) in
def Vw : Prop := ∀ t, val (z.step t) = val (u.step t) ∧ ∃ F P, c.Gd e (u.step t) F ∧ UnB F χ P ∧ pcl P = z.step t
variable (ψ u y) in
def V1 : Prop := ∀ t : ℚ, val (y.step t) = val (u.step t) ∧ ∃ (F : _) (P : w.S.SubobjectSequence (ι.mul ν)), c.Gd e (u.step t) F ∧
  (∀ᶠ j in (b.U : Filter ℕ), Alq o j (c.o j) (ψ j) ∧ LiesInNearModuleValues w (ψ j) (F j) (P j)) ∧ cl _ P = y.step t
theorem UnB.vle (h : UnB F χ P) (g : c.Gd e a F) : val (pcl P) ≤ val a := let ⟨_, _, _, l, k⟩ := g
  val_cl_le l ((k.and h).mono fun j k => by
    rw [length_pi₂]; exact (Finset.sum_le_sum fun q _ => (k.2 q).2.lg (k.2 q).1 k.1.2).trans_eq (by simp; ring))
theorem UnB.two (h : UnB F χ P) (h' : UnB F' χ P') : UnB (fun j => (F j).two (F' j)) χ fun j q => P j q ⊔ P' j q :=
  (h.and h').mono fun _ k q => ⟨(k.1 q).1, (k.1 q).2.two (k.2 q).2⟩
theorem stepwise_class_sup : pcl (fun j q => P j q ⊔ P' j q) = pcl P ⊔ pcl P' := by simp only [pcl, Sub.pi_sup]; exact Cov.cl_sup
theorem Vw.max (N : c.Nice) (h : Vw u χ z) (g : c.Gd e a F) (l : a ≤ u.step t) (k : UnB F χ P) : pcl P ≤ z.step t := by
  obtain ⟨v, F', P', g', k', d⟩ := h t
  have := (k.two k').vle (g.two N g')
  rw [stepwise_class_sup, d, sup_eq_right.2 l, ← v] at this
  exact le_sup_left.trans (ValLat.eq_of_le_of_val_le le_sup_right this).ge
theorem stepwiseImage_of_steps (h : ∀ t, val (u.step t) ≤ val (z.step t) ∧ ∃ F P, c.Gd e (u.step t) F ∧ UnB F χ P ∧ z.step t ≤ pcl P) : Vw u χ z := fun t =>
  let ⟨v, F, P, g, k, d⟩ := h t
  ⟨((ValLat.val_mono d).trans (k.vle g)).antisymm v, F, P, g, k, (ValLat.eq_of_le_of_val_le d ((k.vle g).trans v)).symm⟩
theorem Vw.lip (N : c.Nice) (h : Vw u χ z) (h' : Vw u' χ z') : dist z z' ≤ dist u u' :=
  PeriodBoundGradedLattices.joinProperty_holds _ _ _ _ (w.S.mass_N.trans m.ms.mass_N.symm) (fun t => (h t).1) (fun t => (h' t).1) fun t t' => by
    obtain ⟨-, F, P, g, k, d⟩ := h t
    obtain ⟨-, F', P', g', k', d'⟩ := h' t'
    rw [← d, ← d', ← stepwise_class_sup]; exact (k.two k').vle (g.two N g')
theorem Vw.uniq (N : c.Nice) (h : Vw u χ z) (h' : Vw u χ z') : z = z' := dist_le_zero.1 ((h.lip N h').trans_eq (dist_self _))
theorem Vw.congr (h : Vw u χ z) {χ₁} (l : ∀ᶠ j in (b.U : Filter ℕ), χ j = χ₁ j) : Vw u χ₁ z := fun t => let ⟨v, F, P, g, k, d⟩ := h t
  ⟨v, F, P, g, (k.and l).mono fun _ k => k.2 ▸ k.1, d⟩
theorem Vw.mv (h : Vw u χ z) (U : Uni s) (γ) : Vw (m.ms.op (integerMatrixTensorOne _ β e.ix s) (m.ms.ren γ u)) χ (w.S.op (integerMatrixTensorOne _ ν B s) (w.S.ren γ z)) := stepwiseImage_of_steps fun t => by
  obtain ⟨v, F, P, g, k, d⟩ := h t
  have q := ((U.qi w.S).kron1 ν).kron1 B
  refine ⟨((val_op (((U.qi m.ms).kron1 β).kron1 e.ix)).trans ((LengthPreservingMonotoneMap.hv _ _).trans (v.symm.trans ((val_op q).trans (LengthPreservingMonotoneMap.hv _ _)).symm))).le, _, _, g.mv U γ,
    k.mono fun j k q => ⟨(k q).1, ((k q).2.rn (γ j)).int (s j)⟩, (cl_op q (cl_rn γ d)).ge.trans (UltrafilterModuleSystem.cl_mono (.of_forall fun j => ?_))⟩
  rw [rnR, Hom.app_pi]
  refine pi_map_pi fun q' q => ?_
  by_cases n : q' = q
  · subst n; exact (congrArg (Sub.map · _) (by ext; simp)).le
  · exact (congrArg (Sub.map · _) (show _ = 0 by ext; simp [n])).le.trans ((Sub.map_zero_matrix _).trans_le bot_le)
theorem V1.mv (h : V1 u ψ y) (U : Uni s) (γ) : V1 (m.ms.op (integerMatrixTensorOne _ β e.ix s) (m.ms.ren γ u)) ψ
    (w.S.op (ι := ι.mul ν) (κ := κ.mul ν) (fun j => (s j).map (Int.cast : ℤ → o.O j) ⊗ₖ (1 : Matrix (ν.ι j) (ν.ι j) (o.O j))) (w.S.ren γ y)) := fun t =>
  let ⟨v, _, _, g, k, d⟩ := h t; have q := (U.qi w.S).kron1 ν
  ⟨((val_op (((U.qi m.ms).kron1 β).kron1 e.ix)).trans ((LengthPreservingMonotoneMap.hv _ _).trans (v.symm.trans ((val_op q).trans (LengthPreservingMonotoneMap.hv _ _)).symm))).symm, _, _, g.mv U γ,
    k.mono fun j k => ⟨k.1, (k.2.rn (γ j)).int (s j)⟩, cl_op q (cl_rn γ d)⟩
theorem val_rat {L L' : Type} [RkLat L] [RkLat L'] {u : Fil L} {z : Fil L'} (h : ∀ a : ℚ, val (u.step a) ≤ val (z.step a)) (a : ℝ) : val (u.step a) ≤ val (z.step a) := by
  simpa using join_rat (u := u) (u' := u) (z := z) (z' := z) (fun a c => by
    rcases le_total (a : ℝ) c with l | l
    · rw [sup_eq_left.2 (u.anti l), sup_eq_left.2 (z.anti l)]; exact h a
    · rw [sup_eq_right.2 (u.anti l), sup_eq_right.2 (z.anti l)]; exact h c) a a
theorem V1.lip (N : c.Nice) (h : V1 u ψ y) (h' : V1 u' ψ y') : dist y y' ≤ dist u u' :=
  PeriodBoundGradedLattices.joinProperty_holds _ _ _ _ (w.S.mass_N.trans m.ms.mass_N.symm) (fun t => (val_rat (fun a => (h a).1.le) t).antisymm (val_rat (fun a => (h a).1.ge) t))
    (fun t => (val_rat (fun a => (h' a).1.le) t).antisymm (val_rat (fun a => (h' a).1.ge) t)) (join_rat fun t t' => by
      obtain ⟨-, F, P, g, k, d⟩ := h t
      obtain ⟨-, F', P', g', k', d'⟩ := h' t'
      obtain ⟨_, _, _, l, i⟩ := g.two N g'
      rw [← d, ← d', ← Cov.cl_sup]
      exact val_cl_le l ((i.and (k.and k')).mono fun j k => ((k.2.1.2.two k.2.2.2).lg k.2.1.1 k.1.2).trans_eq (by simp; ring)))
theorem Vw.pc (h : Vw u χ z) : (∃ Y, w.S.IsDirectSumOfPieces z Y) ∧ ∀ Y, w.S.IsDirectSumOfPieces z Y → ∀ᶠ q in most B, V1 u (fun j => χ j (q j)) (Y q) := by
  choose v F P g k d using fun t : ℚ => h t
  choose x f a l i using id g
  have d' := d
  simp only [pcl, class_pi_eq_productClass] at d'
  refine ⟨((piecesStatement_holds _ _ _ w.S).ex z (fun j q => equivFin _ q) fun j => Fin.val_injective.comp (equivFin _).injective).2
    (show (um (w.S.U _) (w.S.U _) (w.S.gV _ fun j q => equivFin _ q)).fil z = z from fil_rat fun c => by rw [LengthPreservingMonotoneMap.fil_step, ← d', pl, ultraproductMap_class]; simp only [blockGraded_pi]), ?_⟩
  rintro Y ⟨Z, ui, rfl, D⟩
  have up : ∀ t, ∀ᶠ j in (b.U : Filter ℕ), ∀ q, lg (P t j q) ≤ f t j * card ((ι.mul ν).ι j) := fun t => ((i t).and (k t)).mono fun j k q =>
    ((k.2 q).2.lg (k.2 q).1 k.1.2).trans_eq (by simp; ring)
  have M : ∀ᶠ q in most B, ∀ t : ℚ, val (u.step t) = val (cl (ι.mul ν) fun j => P t j (q j)) := eventually_countable_forall.2 fun t => by
    have T := (l t).sub (cl_val (ι := (ι.mul ν).mul B) fun j => Sub.pi (P t j))
    rw [show cl _ _ = _ from d t, v, sub_self] at T
    refine (most_zero (f := fun j q => |f t j - lg (P t j q) / card ((ι.mul ν).ι j)|) (fun _ _ => abs_nonneg _) (T.congr' ((up t).mono fun j k => ?_))).mono
      fun q z => sub_eq_zero.1 (tendsto_nhds_unique ((l t).sub (cl_val _)) ((tendsto_zero_iff_abs_tendsto_zero _).2 z))
    have := (B.pos j).ne'; have := ((ι.mul ν).pos j).ne'
    beta_reduce
    rw [Finset.sum_congr rfl fun q _ => abs_of_nonneg (sub_nonneg.2 ((div_le_iff₀ (ExponentialSizeIndexSets.pos _ j)).2 (k q))),
      length_pi₂, Finset.sum_sub_distrib, ← Finset.sum_div, card_prod _ (B.ι j), Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.cast_mul]
    field_simp
  have a₁ : ∀ a : ℚ, w.S.pl (fun j q => (Z j q).step a) ≤ w.S.pl fun j q => w.S.e.symm (P a j q) := fun a => (cls_le_lim _ ui a).trans (d' a).ge
  have a₂ : ∀ a' a : ℚ, (a' : ℝ) < a → w.S.pl (fun j q => w.S.e.symm (P a j q)) ≤ w.S.pl fun j q => (Z j q).step a' := fun a' a l => (d' a).le.trans (lim_le_cls _ ui l)
  filter_upwards [D, M, most_rat fun a' a l => (productClass_le_iff.1 (a₁ a')).and (productClass_le_iff.1 (a₂ a' a l))] with q D M n t
  have A : (cl (ι.mul ν) fun j => P t j (q j)) ≤ (Y q).step t := (Y q).left t ▸ le_iInf₂ fun c l => let ⟨a', l₁, l₂⟩ := exists_rat_btwn (Set.mem_Iio.1 l)
    ((n a' t l₂).2.trans (D.2 ▸ cls_le_lim _ D.1 _)).trans ((Y q).anti l₁.le)
  have G : val ((Y q).step t) ≤ val (u.step t) := le_of_forall_pos_le_add fun ε e => by
    obtain ⟨c, l, n'⟩ := left_near u t e
    obtain ⟨a', l₁, l₂⟩ := exists_rat_btwn l
    have := (ValLat.val_mono ((D.2 ▸ lim_le_cls _ D.1 l₂ : (Y q).step t ≤ _).trans (n a' t l₂).1)).trans ((M a').ge.trans (ValLat.val_mono (u.anti l₁.le)))
    rw [ValLat.rel, inf_eq_right.2 (u.anti l.le)] at n'; linarith
  have H := ValLat.eq_of_le_of_val_le A (G.trans (M t).le)
  exact ⟨H ▸ (M t).symm, _, _, g t, (k t).mono fun j k => k _, H⟩
variable (f : ∀ j, B'.ι j ↪ B.ι j) (sh : ∀ᶠ j in (b.U : Filter ℕ), (card (B.ι j) : ℝ) ≤ C * card (B'.ι j)) {x x' : w.S.X ((ι.mul ν).mul B')}
variable (o) in
abbrev resM (ι : ExponentialSizeIndexSets b) : Mat o.O (ι.mul B') (ι.mul B) := fun j => (mx _ fun a => (a.1, f j a.2))ᵀ
theorem res_le (j) : (Sub.pi (P j)).map (resM o f (ι.mul ν) j) ≤ Sub.pi fun q => P j (f j q) := pi_map_pi fun q' q => by
  by_cases n : q = f j q'
  · subst n; exact scal_le 1 fun _ _ => by simp [mx, eq_comm]
  · exact (congrArg (Sub.map · _) (show _ = 0 by ext; simp [n, mx])).le.trans ((Sub.map_zero_matrix _).trans_le bot_le)
include sh
theorem UnB.part (h : UnB F χ P) (g : c.Gd e a F) : val a + C * val (pcl P) ≤ val (cl ((ι.mul ν).mul B') fun j => (Sub.pi (P j)).map (resM o f _ j)) + C * val a := by
  obtain ⟨_, φ, -, l, k⟩ := g
  refine le_of_tendsto_of_tendsto (l.add ((cl_val _).const_mul _)) ((cl_val _).add (l.const_mul _)) ((k.and (h.and sh)).mono fun j ⟨k, h, n⟩ => ?_)
  have L := fun q => (h q).2.lg (h q).1 k.2
  have A := length_add_le_length_map_add (f j) le_rfl L
  have D : lg (Sub.pi (P j)) ≤ φ j * card (ι.ι j) * card (ν.ι j) * card (B.ι j) := by rw [length_pi₂]; exact (Finset.sum_le_sum fun q _ => L q).trans_eq (by simp [mul_comm])
  have := mul_le_mul_of_nonneg_left n (sub_nonneg.2 D)
  have := ι.pos j; have := ν.pos j; have := B'.pos j; have := B.pos j
  simp only [card_prod, Nat.cast_mul]
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right A (B.pos j).le]
theorem eventually_card_mul_le : ∀ᶠ j in (b.U : Filter ℕ), (card ((κ.mul B).ι j) : ℝ) ≤ C * card ((κ.mul B').ι j) := sh.mono fun j l => by
  simp only [card_prod, Nat.cast_mul]; nlinarith [κ.pos j]
theorem Vw.part (h : Vw u χ z) : ∃ x, Vw u (fun j q => χ j (f j q)) x ∧ Im w (resM o f _) z x := by
  choose v F P g k d using h
  have U : ∀ t, UnB (F t) (fun j q => χ j (f j q)) fun j q => P t j (f j q) := fun t => (k t).mono fun _ k _ => k _
  have L := fun t => UltrafilterModuleSystem.cl_mono (S := w.S) (ι := (ι.mul ν).mul B') (.of_forall (res_le (P := P t) f))
  obtain ⟨x, hx⟩ := fil_ex (u := u) (w.S.mass_N.trans m.ms.mass_N.symm) (s := fun t => cl ((ι.mul ν).mul B') fun j => (Sub.pi (P t j)).map (resM o f _ j))
    (fun t t' l => cl_img _ (eventually_card_mul_le sh) ((d t').trans_le ((z.anti l).trans (d t).ge))) fun t => ((ValLat.val_mono (L t)).trans ((U t).vle (g t))).antisymm (by
      have := (k t).part f sh (g t); rw [d, v] at this; linarith)
  refine ⟨x, stepwiseImage_of_steps fun t => ⟨?_, _, _, g t, U t, hx ▸ L t⟩, fun t y a => hx ▸ (cl_img _ (eventually_card_mul_le sh) (a.trans (d t).symm).le).antisymm (cl_img _ (eventually_card_mul_le sh) (a.trans (d t).symm).ge)⟩
  have := (k t).part f sh (g t); rw [d, v] at this; rw [hx]; linarith
theorem Vw.iso (N : c.Nice) (h : Vw u χ z) (h' : Vw u' χ z') (k : Vw u (fun j q => χ j (f j q)) x) (k' : Vw u' (fun j q => χ j (f j q)) x')
    (D : dist z z' = dist u u') : dist x x' = dist u u' :=
  (k.lip N k').antisymm (join3 (C := C) (fun t => (h t).1) (fun t => (h' t).1) (fun t => (k t).1) (fun t => (k' t).1) (fun t t' => by
    obtain ⟨-, F, P, g, i, d⟩ := h t
    obtain ⟨-, F', P', g', i', d'⟩ := h' t'
    rw [← d, ← d', ← stepwise_class_sup]
    have a := k.max N g le_rfl (P := fun j q => P j (f j q)) (i.mono fun _ i _ => i _)
    have a' := k'.max N g' le_rfl (P := fun j q => P' j (f j q)) (i'.mono fun _ i _ => i _)
    have L := ValLat.val_mono ((UltrafilterModuleSystem.cl_mono (S := w.S) (ι := (ι.mul ν).mul B') (.of_forall (res_le (P := fun j q => P j q ⊔ P' j q) f))).trans
      ((stepwise_class_sup (P := fun j q => P j (f j q)) (P' := fun j q => P' j (f j q))).trans_le (sup_le_sup a a')))
    linarith [(i.two i').part f sh (g.two N g')]) D)
theorem Vw.sub (N : c.Nice) (h : Vw u χ z) (k : Vw u (fun j q => χ j (f j q)) x) {Y} (a : w.S.IsDirectSumOfPieces z Y) : w.S.IsDirectSumOfPieces x fun q => Y fun j => f j (q j) :=
  let ⟨Y', a'⟩ := k.pc.1
  ((piecesStatement_holds _ _ _ w.S).congr x _ _ a').2 (((k.pc.2 _ a').and ((most_emb f C sh).eventually (h.pc.2 _ a))).mono fun _ l =>
    dist_le_zero.1 ((l.1.lip N l.2).trans_eq (dist_self _)))

end TranscendenceDegreeOne.E
