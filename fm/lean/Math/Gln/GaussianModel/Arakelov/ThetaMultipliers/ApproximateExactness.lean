import Gln.GaussianModel.Arakelov.ThetaMultipliers.KanExtension.Defs
import Gln.GaussianModel.Arakelov.ThetaMultipliers.Main
import Gln.GaussianModel.Arakelov.GradedModules.KoszulEstimates

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Arakelov.Theta
open Finset Function GaussianVarieties Arakelov.Graded Arakelov.Graded.Mod
open GaussianVarieties.Heart (Bundle toric)
open QuaternionForms (Gauge)
open scoped ENNReal

attribute [default_instance 101] Matrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {G A A' Λ R : Type} [AddCommGroup G] [Ring A] [Ring A'] [Ring Λ] [Ring R] [Algebra Qbar R] {𝒜 : Graded G A} {𝒜' : Graded G A'} {r : ℕ}
  (K : Bundle R r) (x : 𝒜.Axes r) (c : Const R 𝒜) (μ : Gauge Λ) (T : 𝒜.Mod Λ) {a b : G} {ε : ℝ≥0∞}

theorem from_erase {U : Finset (Fin (r + 1))} {j} (h : j ∈ U) : x.from a (U.erase j) + x.unit = x.from a U := by
  simp only [Axes.from, ← card_erase_add_one h]; module

theorem homology_eq_koszulDefect {S : 𝒜'.Mod Λ} {T : 𝒜.Mod Λ} (s : Fin (r + 1) → A') (φ : ∀ a, S a →ₗ[Λ] T a) (bij : ∀ a, Bijective (φ a))
    (comm : ∀ a b j m, a + x.unit = b → φ b (S.act a b (s j) m) = T.act a b (x.form j) (φ a m)) : S.homology μ s (x.from a) = T.koszulDefect μ x a := by
  let f := LinearEquiv.piCongrRight fun U => LinearEquiv.ofBijective _ (bij (x.from a U))
  have := μ.homology_map (f := f.toLinearMap) (d := S.koszul s (x.from a)) (d' := T.koszul x.form (x.from a)) (P := ⊤) (Q := ⊤) (fun m => funext fun U => by
    change φ _ (S.koszul _ _ m U) = _
    rw [koszul_apply, koszul_apply, map_sum]
    exact sum_congr rfl fun j h => by rw [map_zsmul, comm _ _ _ _ (from_erase x h)]; rfl) f.injective
  simp at this; exact this.symm

namespace Near

inductive Poly : G → A → Prop
  | one : Poly 0 1
  | zero : ∀ a, Poly a 0
  | form (j) : Poly x.unit (x.form j)
  | neg : ∀ {a f}, Poly a f → Poly a (-f)
  | add : ∀ {a f g}, Poly a f → Poly a g → Poly a (f + g)
  | mul : ∀ {a b f g}, Poly a f → Poly b g → Poly (a + b) (f * g)

variable {x} in
theorem Poly.mem {f} (h : Poly x a f) : f ∈ 𝒜.deg a ∧ ∀ g, Commute f g := by
  induction h with
  | one => exact ⟨𝒜.one_mem, .one_left⟩
  | zero => simp
  | form j => exact ⟨x.mem j, x.central j⟩
  | neg _ h => simpa
  | add _ _ h k => exact ⟨add_mem h.1 k.1, fun g => (h.2 g).add_left (k.2 g)⟩
  | mul _ _ h k => exact ⟨𝒜.mul_mem' h.1 k.1, fun g => (h.2 g).mul_left (k.2 g)⟩

def centre : Graded G A := ⟨fun a => ⟨⟨⟨{f | Poly x a f}, .add⟩, .zero a⟩, .neg⟩, .one, .mul⟩

abbrev axes : (centre x).Axes r := ⟨x.cone, x.unit, x.unit_mem, x.form, .form, x.central⟩

abbrev shift (e : G) : (centre x).Mod Λ := T.comap ⟨.id A, .id G, (Poly.mem · |>.1)⟩ (· + e)

theorem koszulDefect_shift (e) : (shift x T e).koszulDefect μ (axes x) a = T.koszulDefect μ x (e + a) := by
  rw [← koszulDefect_twist]
  refine homology_eq_koszulDefect x μ (S := shift x T e) (T := T.twist e) x.form (fun _ => T.act _ _ 1) (fun _ => bijective_act_one (add_comm ..)) fun a b j m h => ?_
  simp only [dite_eq_left ((axes x).maps j h)]
  exact (act_one_act (add_comm ..) _).trans (act_act_one (add_comm ..) _).symm

abbrev rows (p : ℕ) := Mod.pi fun _ : K.cx.V p => shift x T (K.tw p • x.unit)

theorem rows_act {p f} (h : f ∈ (centre x).deg (b - a)) (m) : (rows K x T p).act a b f m = mat T (term x K a p) (term x K b p) (.diagonal fun _ => f) m := by
  ext i; rw [mat_apply, Fintype.sum_eq_single i] <;> simp +contextual [h]

def d (p : ℕ) : (rows K x T (p + 1)).Hom (rows K x T p) := .of (fun a => mat T (term x K a _) (term x K a _) (c.diff K x p)) fun a b f h m => by
  rw [rows_act K x T h, rows_act K x T h]
  obtain ⟨h, k⟩ := Poly.mem h
  refine (mat_mat T (Has.diagonal h).maps (c.has_diff K x p).maps m).trans (.trans ?_ (mat_mat T (c.has_diff K x p).maps (Has.diagonal h).maps m).symm)
  congr 2; ext; simpa using (k _).eq

theorem dd (p a m) : d K x c T p a (d K x c T (p + 1) a m) = 0 :=
  (mat_mat T (c.has_diff K x _).maps (c.has_diff K x p).maps m).trans (by rw [c.diff_mul]; exact mat_zero ..)

def complex (p : ℕ) : Mod.Complex Λ (centre x) := ⟨fun q => rows K x T (p + q), fun q => d K x c T (p + q), fun _ => Hom.isOp _, fun q => dd K x c T (p + q)⟩

theorem kills {k} (h : ∀ n, K.cx.Split k n) (p q j a) : (complex K x c T p).Kills q ((axes x).axis j ^ (k + 1)) a := by
  rintro b (e : a + (k + 1) • x.unit = b) m (z : mat T (term x K a (p + q + 1)) (term x K a _) (c.diff K x (p + q)) m = 0)
  obtain ⟨s, u, v⟩ := h (p + q + 1) j
  let t (p) := (s p).map (eval x c.ring) * Matrix.diagonal fun _ => x.form j
  have ht (p) : Maps 𝒜 (term x K a p) (term x K b (p + 1)) (t p) :=
    (Has.mul (fun i l => eval_mem x c.mem (u p i l)) (.diagonal (x.mem j)) rfl).maps (by subst e; intros; module)
  have w := congr(Matrix.map $(v (p + q) (by simp)) (eval x c.ring) * Matrix.diagonal fun _ => x.form j)
  refine ⟨mat T (term x K a _) (term x K b _) (t (p + q + 1)) m, (mat_mat T (ht _) (c.has_diff K x _).maps m).trans
    (.trans ?_ (rows_act K x T (((axes x).axis j ^ (k + 1)).maps e) m).symm)⟩
  have o := mat_mat T (a := term x K a _) (c.has_diff K x (p + q)).maps (ht _) m
  rw [z, map_zero] at o
  refine (zero_add _).symm.trans ((congrArg (· + _) o).trans ((mat_add T (.mul (c.has_diff K x _).maps (ht _)) ((ht _).mul (c.has_diff K x _).maps) m).symm.trans ?_))
  congr 2
  have this (U V : Jets.Idx) (m : Matrix U V A) : Matrix.diagonal (fun _ : U => x.form j) * m = m * Matrix.diagonal fun _ : V => x.form j := by ext; simpa using (x.central j _).eq
  simp [this, t, Const.diff, Matrix.map_add, Matrix.add_mul, Matrix.mul_assoc, Jets.Scale.pow, pow_succ, -Algebra.TensorProduct.tmul_pow] at w ⊢
  exact w

def Bounded (F : ∀ {G A Λ : Type} [AddCommGroup G] [Ring A] [Ring Λ] {𝒜 : Graded G A}, 𝒜.Axes r → Const R 𝒜 → Gauge Λ → 𝒜.Mod Λ → G → ℝ≥0∞) : Prop :=
  ∃ C n : ℕ, ∀ {G A Λ : Type} [AddCommGroup G] [Ring A] [Ring Λ] {𝒜 : Graded G A} (x : 𝒜.Axes r) (c μ) (T : 𝒜.Mod Λ) a,
    F x c μ T a ≤ C * T.defect μ x (x.near n {a})

theorem koszulDefect_rows_le (p) (q : ℕ) {n : ℕ} (l : |K.tw p| + q ≤ n) :
    (rows K x T p).koszulDefect μ (axes x) (a + q • x.unit) ≤ Fintype.card (K.cx.V p) * T.defect μ x (x.near n {a}) := by
  refine (homology_pi ..).trans ((sum_le_card_nsmul _ _ _ fun _ _ => (koszulDefect_shift x μ T _).trans_le (koszulInexactness_le_defect μ ?_)).trans_eq (nsmul_eq_mul ..))
  exact Axes.mem_near (Set.mem_singleton a) (K.tw p + q) (l := by grind)

theorem koszulInexactness_submodule_comparison {S : (centre x).Mod Λ} {I J : S.Sub} (l : I ≤ J) :
    I.mod.koszulDefect μ (axes x) a ≤ J.mod.koszulDefect μ (axes x) a + ∑ U, μ (J (x.from a U)) (I (x.from a U)) ∧
      J.mod.koszulDefect μ (axes x) a ≤ I.mod.koszulDefect μ (axes x) a + ∑ U, μ (J (x.from a U)) (I (x.from a U)) := by
  have ⟨p, q, _⟩ := Mod.homology_le μ (J.mod.koszul_sq (x := axes x) (a := a)) fun _ => Sub.short_layer l _
  have := (J.layer I).homology_le_length μ (s := x.form) (d := x.from a)
  simp only [Sub.length_layer] at this
  exact ⟨p.trans (add_le_add le_rfl this), q.trans (add_le_add le_rfl this)⟩

end Near
open Near

theorem small_homology (p) : Bounded fun x c μ T a =>
    μ (mat T (term x K a (p + 1)) (term x K a p) (c.diff K x p)).ker (mat T (term x K a (p + 2)) _ (c.diff K x (p + 1))).range := by
  obtain ⟨k, h⟩ := K.split
  let m := (range (r + 2)).sup fun q => Fintype.card (K.cx.V (p + (q + 1))) + (K.tw (p + (q + 1))).natAbs
  refine ⟨Axes.loss r (k + 1) * m, m + Axes.reach r (k + 1), fun x c μ T a => ?_⟩
  rw [Nat.cast_mul, mul_assoc]
  refine (axes x).complex_le μ (complex K x c T p) k.succ_pos (fun _ _ _ _ _ => kills K x c T h _ _ _ _) fun q l s _ => ?_
  have : _ ≤ m := le_sup (b := q) (mem_range.2 (by omega))
  exact (koszulDefect_rows_le K x μ T _ s (n := m + Axes.reach r (k + 1)) (by grind)).trans (by gcongr; omega)

theorem small_sum (p) : Bounded fun x c μ T a => ∑ U, μ (d K x c T p (x.from a U)).ker (d K x c T (p + 1) (x.from a U)).range := by
  obtain ⟨C, n, h⟩ := small_homology K p
  refine ⟨2 ^ (r + 1) * C, r + 1 + n, fun x c μ T a => (sum_le_card_nsmul _ _ (C * T.defect μ x (x.near (r + 1 + n) {a})) fun U _ => (h x c μ T _).trans ?_).trans
    (by simp [mul_assoc])⟩
  have := U.card_le_univ
  gcongr
  exact defect_mono μ (Axes.near_near (m := r + 1) (Set.singleton_subset_iff.2 (Axes.mem_near (Set.mem_singleton a) #U (l := by simp at this; omega))))

theorem small_image (h : IsLinear K) (p) : Bounded fun x c μ T a => (d K x c T p).range.mod.koszulDefect μ (axes x) a := by
  by_cases l : r + 3 ≤ p
  · have : IsEmpty (K.cx.V (p + 1)) := by convert h.finite (p - 1) (by omega) using 3; omega
    refine ⟨0, 0, fun x c μ T a => (μ.eq_zero ?_).trans_le zero_le⟩
    refine fun m _ => ⟨0, (map_zero _).trans (funext fun U => ?_)⟩
    obtain ⟨v, e⟩ := (m U).2
    exact Subtype.ext (by rw [← e, Subsingleton.elim (α := K.cx.V (p + 1) → _) v 0]; exact (map_zero _).symm)
  obtain ⟨C, n, u⟩ := small_image h (p + 1)
  obtain ⟨C', n', v⟩ := small_sum K p
  refine ⟨C + C' + Fintype.card (K.cx.V (p + 1)), n + n' + (K.tw (p + 1)).natAbs, fun x c μ T a => ?_⟩
  refine (Mod.homology_le μ ((rows K x T _).koszul_sq (x := axes x)) fun _ => (d K x c T p).short _).2.2.trans ?_
  simp only [Nat.cast_add, add_mul]
  refine add_le_add ((koszulInexactness_submodule_comparison x μ (I := (d K x c T (p + 1)).range) (by rintro _ _ ⟨m, rfl⟩; exact dd ..)).2.trans
    (add_le_add ((u x c μ T a).trans ?_) ((v x c μ T a).trans ?_))) (by simpa using koszulDefect_rows_le K x μ T (a := a) (p + 1) 0 (by grind))
  all_goals gcongr; exact defect_mono μ (Axes.near_mono le_rfl)
termination_by r + 3 - p

theorem exists_homology_le_mul_defect (h : IsLinear K) : ∃ C n : ℕ, ∀ {G A A' Λ : Type} [AddCommGroup G] [Ring A] [Ring A'] [Ring Λ] {𝒜 : Graded G A} {𝒜' : Graded G A'}
    (x : 𝒜.Axes r) (c : Const R 𝒜) (μ) (T : 𝒜.Mod Λ) (S : 𝒜'.Mod Λ) (s : Fin (r + 1) → A') (φ : ∀ a, S a →ₗ[Λ] ∀ i, T (term x K a 1 i)),
    (∀ a, Injective (φ a) ∧ (mat T (term x K a 2) _ (c.diff K x 1)).range ≤ (φ a).range ∧ (φ a).range ≤ (mat T _ (term x K a 0) (c.diff K x 0)).ker) →
    (∀ a b j m i, a + x.unit = b → φ b (S.act a b (s j) m) i = T.act _ _ (x.form j) (φ a m i)) →
      ∀ a, S.homology μ s (x.from a) ≤ C * T.defect μ x (x.near n {a}) := by
  obtain ⟨C, n, u⟩ := small_image K h 1
  obtain ⟨C', n', v⟩ := small_sum K 0
  refine ⟨C + C', n + n', fun {G A _ Λ _ _ _ _ 𝒜 _} x c μ T S s φ e comm a => ?_⟩
  let J : (rows K x T 1).Sub := .of (φ · |>.range) fun a b f (p : Poly x _ f) => by
    simp only [Mod.pi, dite_eq_left (show f ∈ (centre x).deg _ from p)]
    generalize w : b - a = z at p
    induction p generalizing a b with
    | one => obtain rfl := sub_eq_zero.1 w; intro m h; convert h; ext; simp
    | zero => intro m _; convert zero_mem (φ b).range; ext; simp
    | form j => rintro _ ⟨m, rfl⟩; exact ⟨_, funext fun i => comm a b j m i (by simp [← w])⟩
    | neg _ h => intro m k; convert neg_mem (h a b w m k); ext; simp
    | add p q h k =>
      intro m l; convert add_mem (h a b w m l) (k a b w m l); ext
      exact T.act_add (Graded.cast p.mem.1 (by simp [w])) (Graded.cast q.mem.1 (by simp [w])) _
    | @mul u v _ _ p q h k =>
      obtain rfl := eq_add_of_sub_eq w
      intro m l; convert k (a + u) (u + v + a) (by abel) _ (h a _ (by simp) m l); ext
      exact (T.act_act (Graded.cast p.mem.1) (Graded.cast q.mem.1) _).symm
  rw [show S.homology μ s (x.from a) = _ from homology_eq_koszulDefect (axes x) μ (T := J.mod) s (φ · |>.rangeRestrict) (fun a => (LinearEquiv.ofInjective _ (e a).1).bijective)
    fun a b j m h => Subtype.ext (funext fun i => (comm a b j m i h).trans (by simp [show x.form j ∈ _ from (axes x).maps j h]; rfl)), Nat.cast_add, add_mul]
  refine (koszulInexactness_submodule_comparison x μ (I := (d K x c T 1).range) (J := J) (e · |>.2.1)).2.trans (add_le_add ((u x c μ T a).trans ?_)
    ((sum_le_sum fun _ _ => μ.mono_left (e _).2.2).trans ((v x c μ T a).trans ?_)))
  all_goals gcongr; exact defect_mono μ (Axes.near_mono le_rfl)

theorem exists_koszulInexactness_mod_le_defect (h : IsLinear K) : ∃ C n : ℕ, ∀ {G A Λ : Type} [AddCommGroup G] [Ring A] [Ring Λ] {𝒜 : Graded G A} {x : 𝒜.Axes r} {ρ : x.Room R}
    (H : Ends K ρ) (μ) (T : 𝒜.Mod Λ) (a), (H.mod T).koszulDefect μ H.axes a ≤ C * T.defect μ x (x.near n {a}) :=
  (exists_homology_le_mul_defect K h).imp fun _ => .imp fun _ h _ _ _ _ _ _ _ x ρ H μ T => h x ⟨_, ρ.const_mem⟩ μ T (H.mod T) _ (image K ρ T · |>.subtype)
    (fun a => ⟨Subtype.val_injective, (Submodule.range_subtype _).ge, by rintro _ ⟨⟨_, m, rfl⟩, rfl⟩; exact dd K x ⟨_, ρ.const_mem⟩ T 0 a m⟩)
    fun _ _ j m i e => (H.act_incl T (x.maps j e) m i).trans (by rw [ρ.copy_form]; rfl)

theorem small_powers (w : ℕ) : μ ⊤ (⨆ j, (T.act (a - w • x.unit) a (x.form j ^ w)).range) ≤ 2 ^ ((r + 1) * w) * T.defect μ x (x.near ((r + 1) * w) {a}) := by
  obtain rfl | pos := w.eq_zero_or_pos
  · exact (μ.eq_zero (le_iSup_of_le 0 fun m _ => by rw [pow_zero]; exact (bijective_act_one (by simp)).2 m)).trans_le zero_le
  let b := a - ((r + 1) * w) • x.unit
  have e : b + ∑ j, (x.axis j ^ w).deg = a := by simp [b, mul_smul]
  refine le_trans ?_ (x.along_pow μ (a := b) pos fun q l => koszulInexactness_le_defect μ (Axes.mem_near (Set.mem_singleton a) (q - ((r + 1) * w : ℕ)) (by dsimp only [b]; module)))
  refine μ.le_of_onto (T.act _ a 1 ∘ₗ .proj univ) (fun m _ => ⟨Pi.single univ (T.act a _ 1 m), funext fun U => ?_, ?_⟩) ?_
  · exact (koszul_apply ..).trans (sum_eq_zero fun j _ => by rw [Pi.single_eq_of_ne (ne_of_mem_of_not_mem' (mem_univ j) (notMem_erase j U)).symm, LinearMap.map_zero, smul_zero])
  · simp only [LinearMap.comp_apply, LinearMap.proj_apply, Pi.single_eq_same]; rw [act_one_act e, act_one]
  rintro _ ⟨m, rfl⟩
  simp only [LinearMap.comp_apply, LinearMap.proj_apply, koszul_apply, map_sum, map_zsmul, act_one_act e]
  exact sum_mem fun j _ => zsmul_mem (Submodule.mem_iSup_of_mem j (LinearMap.mem_range.2 ⟨_, act_act_one (by simp [b]; module) _⟩)) _

theorem small_cover (w : ℕ) : Bounded (R := R) (r := r) fun x c μ T a => μ (mat T (term x K a 1) (term x K a 0) (c.diff K x 0)).ker
    (mat T ((low K x w).twist a).src (term x K a 1) (Pres.val (cover K x c w) :)).range := by
  obtain ⟨C, n, h⟩ := small_homology K 0
  refine ⟨C + Fintype.card (K.cx.V 2) * 2 ^ ((r + 1) * w), n + (K.tw 2).natAbs + (r + 1) * w, fun x c μ T a => ?_⟩
  push_cast; rw [add_mul, mul_assoc]
  refine (μ.triangle _ _ _).trans (add_le_add ((h x c μ T a).trans (by gcongr; exact defect_mono μ (Axes.near_mono le_rfl))) ?_)
  rw [μ.range_left]
  refine (μ.anti_right (Y' := .pi .univ fun i => ⨆ j, (T.act (term x K a 2 i - w • x.unit) _ (x.form j ^ w)).range) ?_).trans ?_
  · rw [← Submodule.iSup_map_single]
    refine iSup_le fun i => Submodule.map_le_iff_le_comap.2 (iSup_le fun j => ?_)
    rintro _ ⟨m, rfl⟩
    refine ⟨Pi.single (j, i) (T.act _ _ 1 m), funext fun l => ?_⟩
    rw [mat_apply, mat_apply, Fintype.sum_eq_single (j, i) (by simp +contextual [-Prod.forall]), Fintype.sum_eq_single i (by simp +contextual)]
    simp only [Pi.single_eq_same, LinearMap.coe_single]
    rw [act_act_one (by module), T.act_act (x.pow_mem j w) ((c.has_diff K x 1).maps (a := term x K a 2) (b := term x K a 1) (by intros; module) i l)]; rfl
  rw [← Submodule.pi_top .univ, μ.pi]
  refine (sum_le_card_nsmul _ _ _ fun i _ => (small_powers x μ T w).trans ?_).trans_eq (nsmul_eq_mul ..)
  gcongr
  exact defect_mono μ (Axes.near_near (m := (K.tw 2).natAbs) (Set.singleton_subset_iff.2 (Axes.mem_near (Set.mem_singleton a) (K.tw 2))))

end Arakelov.Theta
