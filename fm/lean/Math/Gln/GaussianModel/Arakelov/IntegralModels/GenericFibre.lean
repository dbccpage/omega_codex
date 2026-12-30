import Gln.GaussianModel.Arakelov.IntegralModels.Defs
import Gln.GaussianModel.Arakelov.IntegralModels.ConjugatePoints
import Gln.GaussianModel.Varieties.WeilCohomology.MapsDefinedByForms

noncomputable section
namespace Arakelov.Statement.Model
open MvPolynomial GaussianVarieties GaussianVarieties.Weil RamanujanBound RamanujanBound.Variety Filter
variable {X : Factor} (𝒳 : Model X) (K : Type) [Field K] [CharZero K]

theorem idealOver_int : 𝒳.idealOver ℤ = 𝒳.ideal := by
  rw [idealOver, show MvPolynomial.map (Int.castRingHom ℤ) = RingHom.id (𝒳.Poly ℤ) from RingHom.ext map_id, Ideal.map_id]

instance : IsAddTorsionFree (𝒳.var ℤ).A := ⟨fun n z => (𝒳.reduce_surjective ℤ).forall₂.2 fun f g e => by
  dsimp only at e
  rw [← map_nsmul, ← map_nsmul] at e
  rw [← sub_eq_zero, ← map_sub, reduce_eq_zero, idealOver_int, mem_ideal] at e ⊢
  simpa [sub_eq_zero, z] using e⟩

abbrev coords (x : X.points Qbar) (s : 𝒳.Var) := (𝒳.map s.1 x).1.rep s.2

theorem coords_mem (x) : 𝒳.coords x ∈ 𝒳.points Qbar :=
  ⟨fun i => have ⟨j, n⟩ := exists_rep (𝒳.map i x); ⟨⟨i, j⟩, rfl, n⟩, fun _ m => by simpa using! mem_ideal.1 m x 1⟩

variable {𝒳} in
theorem mem_ideal_on {f} : f ∈ 𝒳.ideal ↔ ∀ x (v : 𝒳.Var → Qbar), (∀ i, LiesOnLine₂ (v ⟨i, ·⟩) (𝒳.map i x)) → aeval v f = 0 :=
  mem_ideal.trans <| forall_congr' fun x => ⟨fun h v o => by choose t e using o; convert h t; apply e, fun h t => h _ fun i => ⟨t i, fun _ => rfl⟩⟩

theorem _root_.Arakelov.exists_ratio {J K : Type} [Field K] {u v : J → K} (h : ∀ j l, u j * v l = u l * v j) : (∃ j, v j ≠ 0) → ∃ c, ∀ j, u j = c * v j :=
  fun ⟨l, n⟩ => ⟨u l / v l, fun j => by rw [div_mul_eq_mul_div, ← h, mul_div_cancel_right₀ _ n]⟩

theorem _root_.Arakelov.IsFormula.on {X Y : Factor} {f : X.points Qbar → Y.points Qbar} {n F v x} (h : IsFormula f n F) (o : LiesOnLine₂ v x) :
    LiesOnLine₂ (fun j => aeval v (F j)) (f x) ∧ ((∃ j, v j ≠ 0) → (∃ j, aeval x.1.rep (F j) ≠ 0) → ∃ j, aeval v (F j) ≠ 0) := by
  obtain ⟨c, e⟩ := o
  simp only [funext e, aeval_smul (h.1 _)]
  exact ⟨(h.2 x).mul _ fun _ => rfl, by simp +contextual⟩

variable {𝒳 K} in
theorem exists_ne {v} (h : v ∈ 𝒳.points K) (i) : ∃ j, v ⟨i, j⟩ ≠ 0 := by obtain ⟨⟨_, j⟩, rfl, n⟩ := h.1 i; exact ⟨j, n⟩

structure Chart where
  n : 𝒳.ι → ℕ
  a : 𝒳.ι → ℤ
  f : 𝒳.Var → MvPolynomial X.Var ℤ
  g : X.Var → 𝒳.Poly ℤ
  formula (i) : IsFormula (𝒳.map i) (n i) (f ⟨i, ·⟩)
  mem (j) : g j ∈ 𝒳.forms ℤ a
  on {x} {v : 𝒳.Var → Qbar} : (∀ i, LiesOnLine₂ (v ⟨i, ·⟩) (𝒳.map i x)) → LiesOnLine₂ (fun j => aeval v (g j)) x

namespace Chart
variable {𝒳 K} (c : 𝒳.Chart) {v : 𝒳.Var → K}

def Covers (v : 𝒳.Var → K) : Prop := (∀ i, ∃ j, aeval v (aeval c.g (c.f ⟨i, j⟩)) ≠ 0) ∧ ∃ j, aeval v (c.g j) ≠ 0

theorem inverse (h : v ∈ 𝒳.points K) : (∀ p ∈ X.eqs, aeval v (aeval c.g p) = 0) ∧ ∀ i, ∃ t, ∀ j, aeval v (aeval c.g (c.f ⟨i, j⟩)) = t * v ⟨i, j⟩ := by
  refine ⟨fun p m => h.2 _ (mem_ideal_on.2 fun x w o => (comp_aeval_apply ..).trans ((c.on o).eqs m)), fun i => exists_ratio (fun j l => ?_) (exists_ne h i)⟩
  simpa only [map_sub, map_mul, aeval_X, sub_eq_zero] using h.2 (aeval c.g (c.f ⟨i, j⟩) * .X ⟨i, l⟩ - aeval c.g (c.f ⟨i, l⟩) * .X ⟨i, j⟩) <| mem_ideal_on.2 fun x w o => by
    simpa only [map_sub, map_mul, aeval_X, sub_eq_zero, comp_aeval_apply] using ((c.formula i).on (c.on o)).1.minor (o i) j l

end Chart

theorem exists_covers_rat {v} (h : v ∈ 𝒳.points Qbar) : ∃ (x : _) (c : 𝒳.Chart), c.Covers v ∧ ∀ i, LiesOnLine₂ (v ⟨i, ·⟩) (𝒳.map i x) := by
  obtain ⟨i, g, e⟩ := 𝒳.embeds
  obtain ⟨y, o⟩ := exists_on (P := 𝒳.target i) (v := (v ⟨i, ·⟩)) (exists_ne h i) fun f m => by
    simpa only [aeval_rename, Function.comp_def] using! h.2 (rename (Sigma.mk i) f) (mem_ideal_on.2 fun x w o => by rw [aeval_rename]; exact (o i).eqs m)
  obtain ⟨m, G, p, q⟩ := (eventually_formula g y).exists
  choose n F r s using fun i => (eventually_formula (𝒳.map i) (g y)).exists
  have val (v : 𝒳.Var → Qbar) (j) : aeval v (aeval (fun j => (.X ⟨i, j⟩ : 𝒳.Poly ℤ)) (G j)) = aeval (v ⟨i, ·⟩) (G j) := by simp only [comp_aeval_apply, aeval_X]
  let c : 𝒳.Chart := ⟨n, m • hyper i, fun s => F s.1 s.2, fun j => aeval (fun j => (.X ⟨i, j⟩ : 𝒳.Poly ℤ)) (G j), r, fun j => forms.homogeneous (p.1 j) fun j => forms.X_mem (⟨i, j⟩ : 𝒳.Var),
    fun o => by simpa only [val, e] using (p.on (o i)).1⟩
  have k (l) : LiesOnLine₂ (fun j => aeval v (aeval c.g (c.f ⟨l, j⟩))) (𝒳.map l (g y)) ∧ ∃ j, aeval v (aeval c.g (c.f ⟨l, j⟩)) ≠ 0 := by
    simpa only [c, comp_aeval_apply, aeval_X] using ((r l).on (p.on o).1).imp_right (· ((p.on o).2 (exists_ne h i) q) (s l))
  refine ⟨g y, c, ⟨(k · |>.2), ((p.on o).2 (exists_ne h i) q).imp fun j => (val v j).trans_ne⟩, fun l => ?_⟩
  obtain ⟨t, e⟩ : ∃ t, ∀ j, aeval v (aeval c.g (c.f ⟨l, j⟩)) = t * v ⟨l, j⟩ := (c.inverse h).2 l
  obtain ⟨o, j, z⟩ := k l
  exact o.mul t⁻¹ fun _ => by rw [e, inv_mul_cancel_left₀ (left_ne_zero_of_mul (e j ▸ z))]

theorem mem_points {v} : v ∈ 𝒳.points Qbar ↔ ∃ x, ∀ i, (∃ j, v ⟨i, j⟩ ≠ 0) ∧ LiesOnLine₂ (v ⟨i, ·⟩) (𝒳.map i x) :=
  ⟨fun h => (𝒳.exists_covers_rat h).imp fun _ ⟨_, _, o⟩ i => ⟨exists_ne h i, o i⟩,
    fun ⟨x, h⟩ => ⟨fun i => have ⟨j, n⟩ := (h i).1; ⟨⟨i, j⟩, rfl, n⟩, fun _ m => mem_ideal_on.1 m x v (h · |>.2)⟩⟩

variable {K} in
theorem exists_covers {v} (h : v ∈ 𝒳.points K) : ∃ c : 𝒳.Chart, c.Covers v := by
  by_contra! n
  refine one_ne_zero ((map_one _).symm.trans (aeval_int_of_vanishes (b := Sigma.fst) (S := {f | aeval v f = 0}) ⟨h.1, fun _ => id⟩ fun w k => ?_))
  obtain ⟨_, c, ⟨p, l, q⟩, -⟩ := 𝒳.exists_covers_rat ⟨k.1, fun f m => k.2 f (h.2 f m)⟩
  choose j p using p
  have := mt (k.2 (c.g l * ∏ i, aeval c.g (c.f ⟨i, j i⟩)))
  simp only [Set.mem_ofPred, map_mul, map_prod, mul_ne_zero_iff, Finset.prod_ne_zero_iff, Finset.mem_univ, true_imp_iff, ← ne_eq] at this
  exact (n c ⟨fun i => ⟨_, (this ⟨q, p⟩).2 i⟩, l, (this ⟨q, p⟩).1⟩).elim

theorem mem_ideal_of_points {f} (h : ∀ v ∈ 𝒳.points Qbar, aeval v f = 0) : f ∈ 𝒳.ideal := mem_ideal.2 fun x t => by
  have e (t : 𝒳.ι → Qbar) : eval t (aeval (fun s : 𝒳.Var => .X s.1 * C (𝒳.coords x s)) f) = aeval (fun s => t s.1 * 𝒳.coords x s) f := by simp [Weil.map_aeval_int, -map_aeval]
  rw [← e, MvPolynomial.funext_set (p := aeval _ f) (q := 0) (fun _ => {0}ᶜ) (fun _ => (Set.finite_singleton _).infinite_compl), map_zero]
  exact fun t n => (e t).trans (h _ (𝒳.mem_points.2 ⟨x, fun i => ⟨(exists_rep (𝒳.map i x)).imp fun _ => mul_ne_zero (n i trivial), t i, fun _ => rfl⟩⟩))

theorem mem_idealOver [IsAlgClosed K] {f} : f ∈ 𝒳.idealOver K ↔ ∀ v ∈ 𝒳.points K, eval v f = 0 := by
  refine ⟨fun m v h => Ideal.map_le_iff_le_comap (K := RingHom.ker (eval v)) |>.2 (fun g m => (eval_map ..).trans (h.2 g m)) m, fun h => ?_⟩
  refine Ideal.map_le_iff_le_comap.2 (fun g k => ?_) (mem_map_of_conj (AlgebraicClosure.isAlgebraic ℚ) (V := 𝒳.points Qbar) fun v m σ =>
    h _ ⟨by simpa using m.1, fun p k => by rw [← Weil.map_aeval_int σ, m.2 p k, map_zero]⟩)
  obtain ⟨c, z, G, q⟩ := exists_multiple fun _ : Unit => g
  refine ((𝒳.idealOver K).restrictScalars K).smul_mem_iff (Int.cast_ne_zero (α := K).2 z) |>.1 (Set.mem_of_eq_of_mem ?_
    (Ideal.mem_map_of_mem (MvPolynomial.map (Int.castRingHom K)) (I := 𝒳.ideal) (x := G ()) (𝒳.mem_ideal_of_points fun v m => ?_)))
  · rw [Int.cast_smul_eq_zsmul, ← map_zsmul, ← q (), MvPolynomial.map_map]; congr 2; exact Subsingleton.elim ..
  rw [← aeval_map_algebraMap ℚ, q, map_zsmul]; exact smul_eq_zero_of_right c (k v m)

variable {K} in
theorem exists_chart {v} (h : v ∈ 𝒳.points K) : ∃ (n : 𝒳.ι → ℕ) (a : 𝒳.ι → ℤ) (f : 𝒳.Var → MvPolynomial X.Var ℤ) (g : X.Var → 𝒳.Poly ℤ),
    (∀ s, (f s).IsHomogeneous (n s.1)) ∧ (∀ j, g j ∈ 𝒳.forms ℤ a) ∧ (∀ i, ∃ j, aeval v (aeval g (f ⟨i, j⟩)) ≠ 0) ∧ (∃ j, aeval v (g j) ≠ 0) ∧
    (∀ w ∈ 𝒳.points K, (∀ p ∈ X.eqs, aeval w (aeval g p) = 0) ∧ ∀ i, ∃ c, ∀ j, aeval w (aeval g (f ⟨i, j⟩)) = c * w ⟨i, j⟩) ∧
    ∀ x : X.Var → K, x ≠ 0 → (∀ p ∈ X.eqs, aeval x p = 0) →
      (∀ p ∈ 𝒳.ideal, aeval x (aeval f p) = 0) ∧ ∃ c, ∀ j, aeval x (aeval f (g j)) = c * x j := by
  obtain ⟨c, k⟩ := 𝒳.exists_covers h
  refine ⟨c.n, c.a, c.f, c.g, fun s => (c.formula _).1 _, c.mem, k.1, k.2, fun _ => c.inverse, fun x n z => ?_⟩
  have key (p : MvPolynomial X.Var ℤ) (h : ∀ y u, LiesOnLine₂ u y → aeval u p = 0) : aeval x p = 0 :=
    aeval_int_of_vanishes (b := fun _ => ()) ⟨by simpa using Function.ne_iff.1 n, z⟩ fun u m => h _ u (exists_on (by simpa using m.1) m.2).choose_spec
  refine ⟨fun p m => key _ fun y u o => (comp_aeval_apply ..).trans (mem_ideal_on.1 m y _ fun i => ((c.formula i).on o).1), exists_ratio (fun j l => ?_) (Function.ne_iff.1 n)⟩
  simpa only [map_sub, map_mul, aeval_X, sub_eq_zero] using key (aeval c.f (c.g j) * .X l - aeval c.f (c.g l) * .X j) fun y u o => by
    simpa only [map_sub, map_mul, aeval_X, sub_eq_zero, comp_aeval_apply] using (c.on (v := (aeval u <| c.f ·)) fun i => ((c.formula i).on o).1).minor o j l

variable (V : Variety Qbar) {m : Bool} [e : Embedded V (X.blocks m)]

theorem toRing_eq : 𝒳.toRing V = aeval fun s => aeval (e.system ()).val ((𝒳.formula s.1).val s.2) := by
  ext; simp only [toRing, subst, AlgHom.comp_apply, aeval_X]; exact aeval_map_algebraMap Qbar ..

theorem toRing_mem {a f} (h : f ∈ 𝒳.forms Qbar a) : 𝒳.toRing V f ∈ V.deg (e.degree fun _ => 𝒳.twist a) := by
  rw [toRing, subst, comp_aeval]
  refine V.aeval_mem (e.degree.toAddMonoidHom.comp ((Pi.constAddMonoidHom ..).comp 𝒳.twist)) (fun s => ?_) h
  convert Weil.aeval_mem (e.system ()).mem (((𝒳.formula s.1).homogeneous s.2).map (Int.castRingHom _))
  exact (congrArg e.degree (by ext; simp [twist, Pi.single_apply])).trans (map_nsmul ..)

theorem toRing_eq_zero {a f} (h : f ∈ 𝒳.forms Qbar a) : 𝒳.toRing V f = 0 ↔ f ∈ 𝒳.idealOver Qbar := by
  have val (v : V.Coords Qbar) : v.eval (𝒳.toRing V f) = aeval (fun s : 𝒳.Var => aeval (v.eval <| (e.system ()).val ·) ((𝒳.formula s.1).val s.2)) f := by
    simp only [toRing_eq, comp_aeval_apply, Weil.map_aeval_int v.eval]
  refine ⟨fun z => (𝒳.mem_idealOver _).2 fun v k => ?_, fun k => eq_of_coords (𝒳.toRing_mem V h) (zero_mem _) fun v => ?_⟩; swap
  · obtain ⟨x, o⟩ := exists_on (P := X) (v := (v.eval <| (e.system ()).val ·))
      (not_forall.1 fun z => v.relevant ((e.irr_le_iff (h := RingHom.ker_isPrime _)).2 ⟨(), z⟩)) fun p m => by rw [← Weil.map_aeval_int v.eval, e.aeval_system () p m, map_zero]
    rw [val, map_zero]
    exact Ideal.map_le_iff_le_comap (K := RingHom.ker (eval _)) |>.2 (fun g m => (eval_map ..).trans
      (mem_ideal_on.1 m x _ fun i => (IsFormula.on ⟨(𝒳.formula i).homogeneous, (𝒳.formula i).on⟩ o).1)) k
  have same {x} {u : 𝒳.Var → Qbar} (o : ∀ i, (∃ j, u ⟨i, j⟩ ≠ 0) ∧ LiesOnLine₂ (u ⟨i, ·⟩) (𝒳.map i x)) : aeval u f = 0 ↔ aeval (𝒳.coords x) f = 0 := by
    choose n t q using o
    have n (i) : t i ≠ 0 := left_ne_zero_of_mul ((q i _).symm.trans_ne (n i).choose_spec)
    rw [show u = fun s => t s.1 * 𝒳.coords x s from funext fun s => q .., forms.scale h n, mul_eq_zero_iff_left (Finset.prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ (n i))]
  have dense (s : Finset 𝒳.ι) : ∀ {n} (p : MvPolynomial X.Var Qbar), p.IsHomogeneous n →
      (∀ x : X.points Qbar, (∀ i ∈ s, ∃ j, aeval x.1.rep ((𝒳.formula i).val j) ≠ 0) → eval x.1.rep p = 0) → ∀ x : X.points Qbar, eval x.1.rep p = 0 := by
    induction s using Finset.induction with
    | empty => simp
    | insert i s _ ih =>
      refine fun p d z => (𝒳.formula i).dense p d fun x j => ?_
      have := ih _ ((((𝒳.formula i).homogeneous j).map (algebraMap ..)).mul d)
      simp only [map_mul, eval_map, ← aeval_def] at this
      exact this (fun x k => mul_eq_zero.2 ((em _).imp_right fun n => z x ((Finset.forall_mem_insert ..).2 ⟨⟨j, n⟩, k⟩))) x
  obtain ⟨x, o⟩ := 𝒳.mem_points.1 k
  obtain ⟨n, p⟩ := (eventually_all.2 fun i => eventually_formula (𝒳.map i) x).exists
  choose F p j q using p
  let G (s : 𝒳.Var) := MvPolynomial.map (algebraMap ℤ Qbar) (F s.1 s.2)
  have := dense .univ ((∏ i, G ⟨i, j i⟩) * aeval G f) (.mul (.prod _ _ _ fun i _ => ((p i).1 _).map _) ((forms.isHomogeneous h).aeval G fun s => ((p _).1 _).map _))
  have ev (u) : eval u (aeval G f) = aeval (eval u <| G ·) f := comp_aeval_apply G (aeval u) f
  simp only [map_mul, map_prod, ev, mul_eq_zero, Finset.prod_eq_zero_iff, Finset.mem_univ, true_and, true_imp_iff, or_iff_not_imp_left, not_exists] at this
  simp only [G, eval_map, ← aeval_def] at this
  refine (same o).2 ((same fun i => ⟨⟨_, q i⟩, (p i).2 x⟩).1 (this (fun y k l => (same (x := y) fun i => ⟨⟨_, l i⟩, (p i).2 y⟩).2 ?_) x q))
  obtain ⟨w, r⟩ := exists_coords e (y.1.rep ·.2) (fun _ => exists_rep y) fun _ => y.2
  refine (same (u := fun s => aeval y.1.rep ((𝒳.formula s.1).val s.2)) fun i => ⟨k i, (𝒳.formula i).on y⟩).1 ?_
  simpa only [z, map_zero, Embedded.system, r] using (val w).symm

end Arakelov.Statement.Model
