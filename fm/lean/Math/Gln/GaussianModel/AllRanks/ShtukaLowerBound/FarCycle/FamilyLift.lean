import Gln.GaussianModel.AllRanks.ShtukaLowerBound.FarCycle.PositiveVolume
import Gln.GaussianModel.AllRanks.CountingFunctions.RuzsaInequalityFieldExtensions
import Gln.GaussianModel.MaassForms.RichFields.UltraproductRepresentatives

noncomputable section
namespace Grand.Lower.Cycle
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Finset Varieties
variable {Ω : Lin} [Tensor Ω] {k : SubField Ω} {ι κ : Type} [Fintype ι] [Finite κ] (C : Cycle k ι) (d : Densities) {Λ s : ℝ}

def lim : SitedFieldEmbedding Ω (FieldUltrapower d.𝒰 C.Φ) := (C.emb d).choose

theorem ultralimit_val_eq_lim (A : Ω.Sub κ) : (ulim d.𝒰 fun n => C.val (d.r n) A) = C.lim d A := ((C.emb d).choose_spec A).symm

theorem lim_const {A : Ω.Sub κ} (a : k A) : C.V.const.upow d.𝒰 (C.lim d A) := ⟨_, inferInstance, fun _ => C.const _ a, C.ultralimit_val_eq_lim d A⟩

structure IsLimit (c : ℕ → Cost C.V.const) (h : Cost k) : Prop where
  lip : ∃ Λ, ∀ n, (c n).Lip Λ
  out {κ : Type} [Finite κ] (A : Ω.Sub κ) : Tendsto (fun n => c n (C.val (d.r n) A)) d.𝒰 (𝓝 (h A))

structure Lifts (X : Sys Ω) (Y : ℕ → Sys C.Φ) : Prop where
  «over» : (C.family d).Over Y
  tendsto {c h} : C.IsLimit d c h → Tendsto (fun n => (c n).sys (Y n)) d.𝒰 (𝓝 (h.sys X))

def valSys (r : ℝ) (X : Sys Ω) : Sys C.Φ := sys (C.val r X.source) (C.val r X.kernel)

def lift (X : Sys Ω) (n : ℕ) : Sys C.Φ := C.valSys (d.r n) X

structure Same (Y Y' : ℕ → Sys C.Φ) : Prop where
  left : (C.family d).Over Y
  right : (C.family d).Over Y'
  eq {M κ Λ} : (C.family d).Over M → (∀ n, 0 < κ n) → 0 ≤ Λ → (C.family d).hullIn (M * Y) κ Λ = (C.family d).hullIn (M * Y') κ Λ

def LiftsMatrix (v : InvertibleMatrixClass Ω) (y : ℕ → InvertibleMatrixClass C.Φ) : Prop :=
  ∃ (a : Auto Ω) (b : ℕ → Auto C.Φ), matrixClass a = v ∧ (fun n => matrixClass (b n)) = y ∧ (ulim d.𝒰 fun n => (b n).1.graph) = C.lim d a.1.graph

variable {C d} {c : ℕ → Cost C.V.const} {X X' : Sys Ω} {Y Y' Z Z' : ℕ → Sys C.Φ} {H : ι → Height k ⊤}

theorem tendsto_of_ultralimit_eq {A : Ω.Sub κ} {A' t} (l : ∀ n, (c n).Lip Λ) (e : ulim d.𝒰 A' = C.lim d A) (h : Tendsto (fun n => c n (C.val (d.r n) A)) d.𝒰 (𝓝 t)) :
    Tendsto (fun n => c n (A' n)) d.𝒰 (𝓝 t) :=
  h.congr_dist (squeeze_zero (fun _ => dist_nonneg) (fun n => (l n).dist_le ..) (by simpa using (ultralimit_eq_iff.1 ((C.ultralimit_val_eq_lim d A).trans e.symm)).const_mul Λ))

theorem IsLimit.tendsto {h} (l : C.IsLimit d c h) {A : Ω.Sub κ} {A'} (e : ulim d.𝒰 A' = C.lim d A) : Tendsto (fun n => c n (A' n)) d.𝒰 (𝓝 (h A)) :=
  tendsto_of_ultralimit_eq l.lip.choose_spec e (l.out A)

variable (d) in
theorem exists_isLimit (l : ∀ n, (c n).Lip Λ) : ∃ h, C.IsLimit d c h :=
  have t {κ : Type} [Finite κ] (A : Ω.Sub κ) := cost_tendsto_limUnder_of_lip d.𝒰 l fun n => C.val (d.r n) A
  have u {κ : Type} [Finite κ] {A : Ω.Sub κ} {A'} (e : ulim d.𝒰 A' = C.lim d A) := tendsto_of_ultralimit_eq l e (t A)
  ⟨{ toFun A := limUnder (d.𝒰 : Filter ℕ) fun n => c n (C.val (d.r n) A)
     const a := tendsto_nhds_unique (t _) (tendsto_const_nhds.congr fun n => ((c n).const (C.const _ a)).symm)
     map_le f A := le_of_tendsto_of_tendsto' (u (by simp [ultralimit_val_eq_lim])) (t A) fun n => (c n).map_le f _
     comap_le f A := le_of_tendsto_of_tendsto' (u (by simp [ultralimit_val_eq_lim])) (t A) fun n => (c n).comap_le f _
     inf_le A B := le_of_tendsto_of_tendsto' (u (by simp [ultralimit_val_eq_lim])) ((t A).add (t B)) fun n => (c n).inf_le ..
     perm_eq g A := tendsto_nhds_unique (u (by simp [ultralimit_val_eq_lim, SitedFieldEmbedding.map_perm])) ((t A).congr fun n => ((c n).perm_eq g _).symm)
     inf_pow_le q := fun ⟨S, a, b⟩ => by
       obtain ⟨A, _, o, e⟩ := exists_ultralimit_on ((C.lim d).on a)
       obtain ⟨Q, _, m, o', e'⟩ := exists_ultralimit_mem_on (C.lim_const d q) ((C.lim d).on b)
       have r := tendsto_rk_ultralimit d.𝒰 Q
       rw [e', Emb.rk_eq] at r
       exact le_of_tendsto_of_tendsto' (u (by simp [e, e'])) (r.mul (u e)) fun n => (c n).inf_pow_le (m n) ⟨S, o n, o' n⟩ }, ⟨Λ, l⟩, t⟩

theorem HasHeights.isLimit (h : C.HasHeights d H) (i) (l : 0 ≤ Λ) :
    C.IsLimit d (fun n => (tiltedCostHeight (C.V.height i) (Λ * d.r n) C.top).div (d.r n)) (tiltedCostHeight (H i) Λ rfl) :=
  ⟨⟨Λ, fun n => (lip_tiltedCostHeight _ (mul_nonneg l (d.pos n).le) _).div (d.pos n)⟩, fun A => by simpa [abs_of_nonneg l, abs_of_pos (d.pos _)] using h i A Λ l⟩

theorem sys_div {Ω : Lin} [Tensor Ω] {k : SubField Ω} (h : Cost k) (p : 0 < s) (X : Sys Ω) : (h.div s).sys X = h.sys X / s := by
  simp only [Cost.sys, Cost.div_toFun, abs_of_pos p, div_right_comm]

theorem lifts_sys {N A N' A'} (x : (sys N A).Over k ⊤) (m : ∀ n, C.V.const (N' n)) (e : ulim d.𝒰 N' = C.lim d N) (e' : ulim d.𝒰 A' = C.lim d A) :
    C.Lifts d (sys N A) fun n => sys (N' n) (A' n) := by
  have r := tendsto_exc_ultralimit d.𝒰 N' A'
  have p := (Sys.over_sys.1 x).2.2
  rw [e, e', Emb.excess_hom_eq] at r
  refine ⟨(r.eventually_const_lt p).mono fun n h => Sys.over_sys.2 ⟨m n, C.top.ge trivial, h⟩, fun l => ?_⟩
  simp only [Cost.sys_sys]; exact (l.tendsto (by simp [e, e'])).div r p.ne'

variable (C d) in
theorem lifts (x : X.Over k ⊤) : C.Lifts d X (C.lift d X) := by
  conv => arg 3; rw [← X.sys_source]
  exact lifts_sys (by rwa [X.sys_source]) (fun _ => C.const _ x.source) (C.ultralimit_val_eq_lim ..) (C.ultralimit_val_eq_lim ..)

theorem Lifts.tilt (y : C.Lifts d X Y) (h : C.HasHeights d H) (i) (l : 0 ≤ Λ) : (C.family d).tilt Y i Λ = (H i).tilt X Λ :=
  tendsto_nhds_unique (y.over.tendsto_tilt i l) <| by
    simpa only [sys_div _ (d.pos _), sys_tiltedCostHeight _ l, sys_tiltedCostHeight _ (mul_nonneg l (d.pos _).le)] using y.tendsto (h.isLimit i l)

theorem Lifts.same (y : C.Lifts d X Y) (y' : C.Lifts d X Y') : C.Same d Y Y' := by
  refine ⟨y.over, y'.over, fun {M κ Λ} m p l => ?_⟩
  have l' (n) := mul_nonneg l (p n).le
  obtain ⟨h, lim⟩ := exists_isLimit d fun n => Cost.Lip.div (fun _ _ => excess_le_add (M := M n) C.V.rich (l' n)) (p n)
  have e {Y} (y : C.Lifts d X Y) := tendsto_nhds_unique_of_eventuallyEq (tendsto_hullIn (m.mul y.over) p l) ((tendsto_hullIn m p l).add (y.tendsto lim)) <| by
    filter_upwards [m, y.over] with n m y
    rw [Pi.mul_apply, mul_comm (M n), hull_mul_eq C.V.rich (l' n) y m, sys_div _ (p n), add_div]
  rw [e y, e y']

namespace Same

theorem refl (y : (C.family d).Over Y) : C.Same d Y Y := ⟨y, y, fun _ _ _ => rfl⟩
theorem trans (h : C.Same d Y Y') (h' : C.Same d Y' Z) : C.Same d Y Z := ⟨h.left, h'.right, fun m p l => (h.eq m p l).trans (h'.eq m p l)⟩

theorem mul (h : C.Same d Y Y') (h' : C.Same d Z Z') : C.Same d (Y * Z) (Y' * Z') := ⟨h.left.mul h'.left, h.right.mul h'.right, fun m p l => by
  rw [← mul_assoc, h'.eq (m.mul h.left) p l, mul_right_comm, h.eq (m.mul h'.right) p l, mul_right_comm, mul_assoc]⟩

theorem hullAt (h : C.Same d Y Y') (p : 0 < s) (l : 0 ≤ Λ) : (C.family d).hullAt Y (fun _ => s) Λ = (C.family d).hullAt Y' (fun _ => s) Λ := by
  obtain ⟨P, κ, pad, e⟩ := exists_isPad (𝓕 := C.family d) (X := ![Y, Y']) (Fin.forall_fin_two.2 ⟨h.left, h.right⟩) fun _ => p
  exact ((e 0).2 Λ l).symm.trans ((h.eq pad.box.even.over pad.unit_pos l).trans ((e 1).2 Λ l))

end Same

theorem lift_mul (x : X.Over k ⊤) (y : X'.Over k ⊤) : C.Same d (C.lift d (X * X')) (C.lift d X * C.lift d X') := by
  obtain ⟨N, A, N', A', S, -, n, a, n', a', rfl, rfl⟩ := Sys.exists_pair X X'
  obtain ⟨M, _, m, o₁, e₁⟩ := exists_ultralimit_mem_on (C.lim_const d (Sys.over_sys.1 x).1) ((C.lim d).on n)
  obtain ⟨M', _, m', o₂, e₂⟩ := exists_ultralimit_mem_on (C.lim_const d (Sys.over_sys.1 y).1) ((C.lim d).on n')
  obtain ⟨B, _, o₃, e₃⟩ := exists_ultralimit_on ((C.lim d).on a)
  obtain ⟨B', _, o₄, e₄⟩ := exists_ultralimit_on ((C.lim d).on a')
  refine ((C.lifts d (x.mul y)).same ?_).trans (((lifts_sys x m e₁ e₃).same (C.lifts d x)).mul ((lifts_sys y m' e₂ e₄).same (C.lifts d y)))
  have z := x.mul y
  simp only [sys_mul n a n' a', Pi.mul_def, sys_mul (o₁ _) (o₃ _) (o₂ _) (o₄ _)] at z ⊢
  exact lifts_sys z (fun n => C.V.const.inf (m n) (m' n)) (by simp [e₁, e₂]) (by simp [e₃, e₄])

theorem lift_prod {α : Type*} {X : α → Sys Ω} {Y : α → ℕ → Sys C.Φ} (x : ∀ j, (X j).Over k ⊤) (h : ∀ j, C.Same d (C.lift d (X j)) (Y j)) (s : Finset α) :
    C.Same d (C.lift d (∏ j ∈ s, X j)) (∏ j ∈ s, Y j) := by
  induction s using Finset.cons_induction with
  | empty => exact (C.lifts d .one).same (lifts_sys (N := ⊤) (A := ⊥) (A' := fun _ => ⊥) .one (fun _ => C.V.const.top) (by simp) (by simp))
  | cons j s _ ih => rw [prod_cons, prod_cons]; exact (lift_mul (x j) (.prod fun j _ => x j)).trans ((h j).mul ih)

theorem lift_pow (x : X.Over k ⊤) (h : C.Same d (C.lift d X) Y) (p : ℕ) : C.Same d (C.lift d (X ^ p)) (Y ^ p) := by
  simpa using lift_prod (fun _ => x) (fun _ => h) (range p)

theorem isMeter [Complete Ω] (r : k.Rich) (y : (C.family d).Over Y) (p : 0 < s) :
    Count.IsMeter k fun X => (C.family d).hullAt (Y * C.lift d X) fun _ => s := by
  refine ⟨fun {X W u Λ t} x w u0 l t0 => ?_⟩
  obtain ⟨P, κ, pad, e⟩ := exists_isPad (𝓕 := C.family d) (X := ![Y * C.lift d X, Y * C.lift d W])
    (Fin.forall_fin_two.2 ⟨y.mul (C.lifts d x).over, y.mul (C.lifts d w).over⟩) fun _ => p
  have o := pad.box.even.over.mul y
  have m := Count.isMeter_of_ultraproduct (S := P * Y) (m := fun X => (C.family d).hullIn (P * Y * C.lift d X) κ) (C.lim d) r (fun _ => C.V.rich) (fun _ => C.lim_const d)
    pad.unit_pos (Eventually.mono o fun _ h => h.top) fun N A Λ N' A' x l m e e' => by
      have z := lifts_sys x m e e'
      rw [((C.lifts d x).same z).eq o pad.unit_pos l]; exact (tendsto_hullIn (o.mul z.over) pad.unit_pos l :)
  convert m.ruzsa x w u0 l t0 using 3 <;> rw [mul_assoc]
  exacts [((e 1).2 _ (by positivity)).symm, ((e 0).2 _ (by positivity)).symm]

variable {v v' : InvertibleMatrixClass Ω} {y y' : ℕ → InvertibleMatrixClass C.Φ}

variable (C d v) in
theorem exists_liftsMatrix : ∃ y, C.LiftsMatrix d v y := by
  have r : (⊤ : SubField C.Φ).Rich := ⟨C.V.packings.mono le_top, (C.top ▸ C.V.swaps : C.V.const.Swaps ⊤).mono le_top le_rfl⟩
  choose f _ b near using fun n => r.exists_bijective_near (R := C.val (d.r n) v.rep.1.graph) trivial
  refine ⟨_, v.rep, fun n => Auto.ofMap (f n) (b n), v.matrixClass_rep, rfl, (ultralimit_eq_iff.2 (squeeze_zero (fun _ => dist_nonneg) near ?_)).trans (C.ultralimit_val_eq_lim ..)⟩
  have z : v.rep.1.graph.comap .inl = ⊥ := by rw [← relPreimage_bot]; exact (Lin.Map.injective_iff _).1 (Auto.bijective _).1
  convert (((tendsto_rk_ultralimit d.𝒰 fun n => (C.val (d.r n) v.rep.1.graph).comap .inl).add (tendsto_rk_ultralimit d.𝒰 fun n =>
    (C.val (d.r n) v.rep.1.graph).comap .inr)).const_mul 2).add ((tendsto_rk_ultralimit d.𝒰 fun n => C.val (d.r n) v.rep.1.graph).const_sub _) using 2
  simp only [ultralimit_comap, ultralimit_val_eq_lim, ← Hom.map_comap, Emb.rk_eq]; simp [z, rk_bot]

namespace LiftsMatrix

protected theorem one : C.LiftsMatrix d 1 1 := ⟨1, 1, rfl, rfl, by
  simp only [Pi.one_apply, Auto.graph_one, Hom.map_relOfMat]; exact (udiag d.𝒰 C.Φ).map_relOfMat⟩

protected theorem inv (h : C.LiftsMatrix d v y) : C.LiftsMatrix d v⁻¹ y⁻¹ := by
  obtain ⟨a, b, rfl, rfl, e⟩ := h
  exact ⟨a⁻¹, b⁻¹, by simp, by simp [Pi.inv_def], by simp only [Pi.inv_apply, Auto.graph_inv, relSymm, ultralimit_comap, e, Hom.map_comap]⟩

protected theorem mul (h : C.LiftsMatrix d v y) (h' : C.LiftsMatrix d v' y') : C.LiftsMatrix d (v * v') (y * y') := by
  obtain ⟨a, b, rfl, rfl, e⟩ := h
  obtain ⟨a', b', rfl, rfl, e'⟩ := h'
  have all (a : Auto Ω) (b : ℕ → Auto C.Φ) := Site.exists_large ((eventually_on a.1.graph).and (eventually_countable_forall.2 fun n => eventually_on (b n).1.graph))
  obtain ⟨S, s, p, q⟩ := all a b
  obtain ⟨T, t, p', q'⟩ := all a' b'
  obtain ⟨g, dis⟩ := Site.exists_disjoint t s
  have m {Ω : Lin} [Tensor Ω] {a a' : Auto Ω} (p : On S a.1.graph) (p' : On T a'.1.graph) : matrixClass (a * Auto.copy g a') = matrixClass a * matrixClass a' := by
    rw [matrixClass_mul_of_indep (by rw [Auto.graph_copy]; exact On.indep p (On.image p' g) dis), matrixClass_copy]
  exact ⟨_, _, m p p', funext fun n => m (q n) (q' n), by
    simp only [Auto.graph_mul, Auto.graph_copy]; simp [relComp, relSymm, e, e', SitedFieldEmbedding.map_perm, -Hom.map_graph]⟩

protected theorem div (h : C.LiftsMatrix d v y) (h' : C.LiftsMatrix d v' y') : C.LiftsMatrix d (v / v') (y / y') := by simpa only [div_eq_mul_inv] using h.mul h'.inv

protected theorem pow (h : C.LiftsMatrix d v y) : ∀ p : ℕ, C.LiftsMatrix d (v ^ p) (y ^ p)
  | 0 => by simpa using .one
  | p + 1 => by simpa only [pow_succ] using (h.pow p).mul h

theorem exists_graph (h : C.LiftsMatrix d v y) : ∃ b : ℕ → Auto C.Φ, (∀ n, matrixClass (b n) = y n) ∧ (ulim d.𝒰 fun n => (b n).1.graph) = C.lim d v.graph := by
  obtain ⟨a, b, rfl, rfl, e⟩ := h
  obtain ⟨g, h⟩ := InvertibleMatrixClass.exists_perm a
  exact ⟨fun n => Auto.copy g (b n), by simp, by simp only [Auto.graph_copy, ultralimit_perm, e, ← h, SitedFieldEmbedding.map_perm]⟩

theorem tendsto (h : C.LiftsMatrix d v y) {t} (l : C.IsLimit d c t) : Tendsto (fun n => c n (y n).graph) d.𝒰 (𝓝 (t v.graph)) := by
  obtain ⟨b, m, e⟩ := h.exists_graph
  simpa only [← m, Cost.apply_graph_matrixClass] using l.tendsto e

theorem pair [Complete Ω] (h : C.LiftsMatrix d v y) (r : k.Rich) (p : IsPair k X v) : C.Lifts d X fun n => pairSys C.V.const (y n) :=
  ⟨over_pairs (top := C.top) d.pos y, fun l => by simpa only [cost_sys_pairSys_eq_graph C.V.rich, p.cost r] using h.tendsto l⟩

theorem imitates (h : C.LiftsMatrix d v y) {x ρ ε} (m : C.Imitates d H x ρ) (i) (l : disc (v.map (H i).emb) (ρ i) < ε) :
    ∀ᶠ n in d.𝒰, tiltedCostHeight (C.V.height i) (d.r n) C.top (y n / x n).graph ≤ ε * d.r n := by
  obtain ⟨b, eq, e⟩ := h.exists_graph
  simpa [eq, abs_of_pos (d.pos _)] using m v b (ultralimit_eq_iff.1 (e.trans (C.ultralimit_val_eq_lim ..).symm)) i ε l

end LiftsMatrix

end Grand.Lower.Cycle
