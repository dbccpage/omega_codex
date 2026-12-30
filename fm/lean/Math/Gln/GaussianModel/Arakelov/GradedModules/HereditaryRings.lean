import Gln.GaussianModel.Arakelov.GradedModules.PowerComplex

noncomputable section
namespace Arakelov.Graded
open Finset Function RamanujanBound Arakelov.Graded.Mod
open QuaternionForms (Gauge)
open scoped ENNReal
variable {G A Λ : Type} [AddCommGroup G] [Ring A] [Ring Λ] {𝒜 : Graded G A} {r k m n c : ℕ} {a b e : G} {S T : 𝒜.Mod Λ} {W : Set G} {x : 𝒜.Axes r}

attribute [local instance 10] AddCommGroup.toIntModule

theorem self_act {f} (h : f ∈ 𝒜.deg (b - a)) (g) : (𝒜.self.act a b f g).1 = g.1 * f := by simp only [h, ↓reduceDIte]; rfl

namespace Mod

variable (T) in
abbrev forget : 𝒜.Mod ℤ :=
  ⟨T, fun a b f => (T.act a b f).toAddMonoidHom.toIntLinearMap, T.act_of_notMem, T.act_one, T.act_add, T.act_act⟩

abbrev Hom.forget (φ : S.Hom T) : S.forget.Hom T.forget := ⟨fun a => (φ a).toAddMonoidHom.toIntLinearMap, φ.comm⟩

variable (T) in
abbrev finsupp (ι : Type) : 𝒜.Mod Λ where
  obj a := ι →₀ T a
  act a b f := Finsupp.mapRange.linearMap (T.act a b f)
  act_of_notMem h _ := Finsupp.ext fun _ => T.act_of_notMem h _
  act_one _ _ := Finsupp.ext fun _ => T.act_one ..
  act_add h k _ := Finsupp.ext fun _ => T.act_add h k _
  act_act h k _ := Finsupp.ext fun _ => T.act_act h k _

@[simps] def linear {M N : Type} [AddCommGroup M] [AddCommGroup N] [i : Module ℤ M] [j : Module ℤ N] (f : M → N) (h : ∀ y z, f (y + z) = f y + f z) : M →ₗ[ℤ] N :=
  ⟨⟨f, h⟩, map_intCast_smul (AddMonoidHom.mk' f h) ℤ ℤ⟩

@[simps! app] def span (P : 𝒜.Mod ℤ) (z : P a) : (𝒜.self.twist (-a)).Hom P :=
  .of (fun b => linear (P.act a b ·.1 z) fun f g => P.act_add (cast f.2) (cast g.2) z) fun b c f h g => by
    simp only [linear_apply]; rw [P.act_act (cast g.2) h, self_act (cast h)]

end Mod

namespace Axes

theorem vanishes_iff : x.Vanishes m T k a ↔ ∀ z, (∀ V, #V ≠ k + 1 → z V = 0) → T.koszul (x.form · ^ m) (x.jump m a) z = 0 →
    ∃ y, T.koszul (x.form · ^ m) (x.jump m a) y = z := by
  rw [← diff_eq]
  exact ⟨fun h z t e => (h z ⟨t, e⟩).imp fun _ => And.right, fun h z c => by obtain ⟨y, rfl⟩ := h z c.1 c.2; exact exists_term c.1⟩

theorem Vanishes.twist (h : x.Vanishes m T k (e + a)) : x.Vanishes m (T.twist e) k a := by
  rw [vanishes_iff, show x.jump m (e + a) = (e + x.jump m a ·) from funext fun _ => add_assoc ..] at h
  exact vanishes_iff.2 h

theorem koszulExact_iff : T.KoszulExact x.form (x.from a) ↔ ∀ z, x.diff 1 T a z = 0 → ∃ y, x.diff 1 T a y = z := by
  rw [diff_eq]; exact iff_of_eq (congrArg₂ T.KoszulExact (by simp) (funext fun _ => by simp))

theorem exists_finsupp {ι : Type} {z : x.chains m (T.finsupp ι) a} (c : x.diff m _ a z = 0)
    (h : ∀ i, x.diff m T a (z · i) = 0 → ∃ y, x.diff m T a y = (z · i)) : ∃ y, x.diff m _ a y = z := by
  classical
  have e (z : x.chains m (T.finsupp ι) a) (i) : x.diff m T a (z · i) = (x.diff m _ a z · i) :=
    diff_chainMap (S := T.finsupp ι) ⟨fun _ => Finsupp.lapply i, fun _ _ _ _ => rfl⟩ z
  choose y h using fun i => h i (by rw [e, c]; rfl)
  refine ⟨fun V => .indicator (univ.biUnion (z · |>.support)) fun i _ => y i V, funext fun V => Finsupp.ext fun i => (congrFun (e ..) V).symm.trans ?_⟩
  by_cases n : i ∈ univ.biUnion (z · |>.support)
  · simp only [Finsupp.indicator_of_mem n, h]
  · simp only [Finsupp.indicator_of_notMem n, ← Pi.zero_def, map_zero]; simp at n; exact (n V).symm

theorem Vanishes.exists_sum (h : x.Vanishes m T r a) (p : a + r • m • x.unit = b) (q : b + m • x.unit = e) (z : T e) :
    ∃ y : _ → T b, ∑ j, T.act b e (x.form j ^ m) (y j) = z := by
  obtain rfl : e = x.jump m a univ := by simp only [← q, ← p, jump, card_fin]; module
  have t : Pi.single univ z ∈ x.term m T (r + 1) a := fun V n => Pi.single_eq_of_ne (by rintro rfl; simp at n) _
  obtain ⟨y, -, f⟩ := h _ ⟨t, eq_zero_of_mem (diff_mem t).1 (by simp)⟩
  refine ⟨fun j => Koszul.sign j univ • T.act _ _ 1 (y (univ.erase j)), Eq.trans ?_ ((congrFun f univ).trans (Pi.single_eq_same ..))⟩
  rw [diff_apply]; exact sum_congr rfl fun j _ => by rw [map_zsmul, T.act_act_one (by simp [← p])]

theorem top_le (μ : Gauge Λ) (h : T.Regular x W) (I : T.Sub) (q : ℕ) (p : a + q • x.unit = b) (l : ∀ i < q, a + (i - r : ℤ) • x.unit ∈ W) :
    μ ⊤ (I b) ≤ (r + 1) ^ q * μ ⊤ (I a) := by
  induction q generalizing b with
  | zero => obtain rfl : a = b := by simpa using p
            simp
  | succ q ih =>
    have v : x.Vanishes 1 T r (a + (q - r : ℤ) • x.unit) := fun z c => by
      obtain ⟨y, rfl⟩ := koszulExact_iff.1 (h _ (l q (by simp))) z c.2; exact exists_term c.1
    calc _ ≤ μ (.pi .univ fun _ : Fin (r + 1) => ⊤) (.pi .univ fun _ => I (a + q • x.unit)) :=
          μ.le_of_onto (∑ j, T.act _ b (x.form j ^ 1) ∘ₗ .proj j) (fun z _ => by simpa using v.exists_sum (b := a + q • x.unit) (by module) (by rw [← p]; module) z)
            fun z i => by simpa using sum_mem fun j _ => I.mem _ _ (i j trivial)
      _ ≤ _ := by
          rw [μ.pi, sum_const, card_fin, nsmul_eq_mul, pow_succ', mul_assoc]; push_cast; gcongr; exact ih rfl fun i j => l i (by omega)

variable (x) in
structure IsHereditary (c n : ℕ) : Prop where
  regular : 𝒜.self.Regular x (x.above c)
  vanishes {m k : ℕ} {a : G} : a ∈ x.above (-n) → a ∈ x.above (c - m) → 2 ≤ k → x.Vanishes m 𝒜.self k a

theorem IsHereditary.vanishes_two (H : x.IsHereditary c n) {P : 𝒜.Mod ℤ} {i : ℕ} (h : P.Regular x {b | ∃ q ≥ i, b = a + q • x.unit}) (two : 2 ≤ k) (j : ℕ)
    (top : r < k + j) (l : i + j * (r + c) ≤ min m n) : x.Vanishes m P k a := by
  induction j generalizing P i k with
  | zero => exact vanishes_top top
  | succ j ih =>
    rw [add_one_mul] at l
    let b := a + (i + r) • x.unit
    let F := (𝒜.self.twist (-b)).finsupp (P b)
    let φ : F.Hom P := ⟨fun e => Finsupp.lsum ℕ (P.span · e), fun _ _ _ z => by
      induction z using Finsupp.induction_linear with
      | zero => simp only [map_zero]
      | add _ _ p q => simp only [map_add, p, q]
      | single => simp only [F, Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_single, Finsupp.lsum_single]; exact (P.span _).comm ..⟩
    have z : (0 : G) ∈ x.above 0 := by simp [above]
    have s (q) (p : i + r ≤ q) {e} (f : e = a + q • x.unit) : Short φ.ker.incl φ e := ⟨Subtype.val_injective, (φ e).exact_subtype_ker_map, by
      obtain ⟨q, rfl⟩ := exists_add_of_le p
      have := top_le (.strict ℤ) h φ.range q (a := b) (b := e) (by rw [f]; module) fun q _ => ⟨i + q, by omega, by module⟩
      rw [Gauge.eq_zero _ (Y := φ.range b) fun y _ => ⟨.single y ⟨1, cast 𝒜.one_mem⟩, (Finsupp.lsum_single ℕ (P.span · b) ..).trans (P.act_one ..)⟩] at this
      simpa [LinearMap.range_eq_top] using this⟩
    refine .right (fun p _ => s (p * m) (le_mul_of_one_le_of_le (by omega) (by omega)) (by module))
      (ih (i := i + r + c) (.left (ψ := φ) (φ := φ.ker.incl) ?_ ?_ (h.mono fun _ ⟨q, _, e⟩ => ⟨q, by omega, e⟩)) (by omega) (by omega) (by omega)) fun y c => ?_
    · rintro _ ⟨q, _, rfl⟩ V; exact s (q + #V) (by omega) (by module)
    · rintro _ ⟨q, _, rfl⟩
      exact koszulExact_iff.2 fun _ c => exists_finsupp c fun _ => koszulExact_iff.1
        (H.regular.twist (W' := {e | -b + e ∈ x.above _}) (fun _ => id) _ (climb z (q - i - r) (by module))) _
    · obtain ⟨y, rfl⟩ := exists_finsupp c.2 fun p e => ((H.vanishes (climb z (-i - r) (by module)) (climb z (-i - r) (by module)) two).twist _
        ⟨fun V n => congrArg (fun f : _ →₀ _ => f p) (mem_term.1 c.1 V n), e⟩).imp fun _ => And.right
      exact exists_term c.1

def keep (k : ℕ) (z : x.chains m T a) : x.chains m T a := fun V => if #V = k then z V else 0

theorem keep_mem (z : x.chains m T a) : keep k z ∈ x.term m T k a := fun _ n => ite_eq_right n

theorem keep_cycles {z} (h : x.diff m T a z = 0) : keep k z ∈ x.cycles m T k a := by
  refine ⟨keep_mem z, funext fun V => (em (#V = k + 1)).elim (fun e => Eq.trans ?_ (congrFun h V)) ((diff_mem (keep_mem z)).1 V)⟩
  rw [diff_apply, diff_apply]
  exact sum_congr rfl fun j i => by rw [keep, ite_eq_left (by simp [i, e])]

theorem sum_keep (z : x.chains m T a) : ∑ k ∈ range (r + 2), keep k z = z := funext fun V => by
  have := card_le V
  simp [keep]; omega

theorem keep_eq {i} {z : x.chains m T a} (h : z ∈ x.term m T i a) : keep k z = if i = k then z else 0 := funext fun V => by
  have := mem_term.1 h V
  split
  exacts [ite_eq_left_iff.2 (by grind), ite_eq_right_iff.2 fun _ => this (by omega)]

theorem regular_ker (h : ∀ k, (x.cycles m T k).mod.Regular x W) : (x.diff m T).ker.mod.Regular x W := by
  let φ := ∑ k : Fin (r + 2), (Sub.inclusion inf_le_right).comp (Hom.eval (fun k : Fin _ => (x.cycles m T k).mod) k)
  have e (a z) : (φ a z).1 = ∑ k, (z k).1 := by rw [Hom.sum_app, LinearMap.sum_apply, AddSubmonoidClass.coe_finsetSum]; rfl
  refine (Regular.congr φ fun a _ V => ⟨fun y z q => funext fun k => Subtype.ext ?_, fun z => ⟨fun k => ⟨_, keep_cycles z.2⟩, Subtype.ext ?_⟩⟩).1 (.pi (h ·))
  · have key (z) : keep k (φ (x.from a V) z).1 = z k := by
      rw [e, show ∀ f : Fin _ → _, keep k (∑ i, f i) = ∑ i, keep k (f i) from fun _ => funext fun _ => by simp [keep]]
      simp only [keep_eq (z _).2.1, Fin.val_inj, Fintype.sum_ite_eq']
    rw [← key, q, key]
  · rw [e]; exact (sum_range (keep · z.1)).symm.trans (sum_keep _)

variable (x m a) in
abbrev dual := (x.chains m 𝒜.self).twist (-(a + (r + 1) • m • x.unit))

def dualSign (V : Finset (Fin (r + 1))) : ℤ := ∏ i ∈ V, Koszul.sign i univ

@[simp] theorem dualSign_sq (V : Finset (Fin (r + 1))) : dualSign V * dualSign V = 1 := by simp [dualSign, ← prod_mul_distrib, Koszul.sign_mul_self]

theorem jump_compl (V) : x.jump m (-(a + (r + 1) • m • x.unit) + b) Vᶜ = b - x.jump m a V := by
  have : (r + 1) • m • x.unit = (#V + #Vᶜ) • m • x.unit := by simp
  rw [this]; module

theorem dual_mem (w : x.dual m a b) (V) : (w Vᶜ).1 ∈ 𝒜.deg (b - x.jump m a V) := cast (w _).2 (jump_compl V)

variable {P : 𝒜.Mod ℤ}

def pair (y : x.chains m P a) : (x.dual m a).Hom P :=
  .of (fun b => linear (fun w => ∑ V, dualSign V • P.act _ b (w Vᶜ).1 (y V)) fun v w => by
    simp only [← sum_add_distrib, ← zsmul_add, ← P.act_add (dual_mem v _) (dual_mem w _)]; rfl) fun b c f h w => by
    simp only [linear_apply, map_sum, map_zsmul, P.act_act (dual_mem w _) h]
    exact sum_congr rfl fun V _ => congrArg (_ • P.act _ _ · _) (self_act (cast h) _)

theorem pair_apply (y : x.chains m P a) (w) : pair y b w = ∑ V, dualSign V • P.act _ b (w Vᶜ).1 (y V) := rfl

theorem pair_diff (y : x.chains m P a) (w : x.dual m a b) : pair y b (x.diff m 𝒜.self _ w) = pair (x.diff m P a y) b w := by
  have d {V j} (i : j ∈ Vᶜ) : (w (Vᶜ.erase j)).1 * x.form j ^ m ∈ 𝒜.deg (b - x.jump m a V) :=
    mul_mem (w _).2 (x.maps_jump i) ((add_sub_cancel ..).trans (jump_compl V))
  have e (V) : P.act _ b (x.diff m 𝒜.self _ w Vᶜ).1 (y V) = ∑ j ∈ Vᶜ, Koszul.sign j Vᶜ • P.act _ b ((w (Vᶜ.erase j)).1 * x.form j ^ m) (y V) := by
    rw [diff_apply, AddSubmonoidClass.coe_finsetSum, sum_congr rfl fun j i => by rw [AddSubgroup.coe_zsmul, self_act (x.maps_jump i)],
      P.act_sum fun j i => zsmul_mem (d i) _]
    exact sum_congr rfl fun j i => P.act_zsmul (d i) ..
  rw [pair_apply, pair_apply]
  simp only [e]
  simp only [diff_apply, map_sum, map_zsmul, ← sum_zsmul, ← mul_zsmul]
  conv_rhs => enter [2, V]; rw [diff_apply, map_sum, ← sum_zsmul]
  simp only [map_zsmul, ← mul_zsmul, sum_sigma']
  refine sum_nbij' (fun p => ⟨insert p.2 p.1, p.2⟩) (fun p => ⟨p.1.erase p.2, p.2⟩) (by simp) (by simp) (by simp +contextual) (by simp +contextual) fun ⟨V, j⟩ i => ?_
  have n : j ∉ V := by simpa using i
  dsimp only
  rw [P.act_act (x.maps_jump (mem_insert_self ..)) (dual_mem w _), erase_insert n, compl_insert, ((x.central j _).pow_left m).eq]
  congr 1
  rw [dualSign, dualSign, prod_insert n, Koszul.sign_insert _ n, ite_eq_right (lt_irrefl _),
    show Koszul.sign j univ = Koszul.sign j V * Koszul.sign j Vᶜ from (prod_mul_prod_compl ..).symm]
  linear_combination (-(∏ i ∈ V, Koszul.sign i univ) * Koszul.sign j Vᶜ) * Koszul.sign_mul_self j V

variable (x m a) in
def generic : x.chains m (x.dual m a) a := fun V => dualSign V • Pi.single Vᶜ ⟨1, cast 𝒜.one_mem (by rw [jump_compl, sub_self])⟩

theorem generic_apply (V U) : (x.generic m a V U).1 = if U = Vᶜ then dualSign V • 1 else 0 := by
  obtain rfl | n := eq_or_ne U Vᶜ <;> simp [generic, *]

theorem pair_generic (y : x.chains m P a) (V) : pair y _ (x.generic m a V) = y V := by
  rw [pair_apply, Fintype.sum_eq_single V fun U n => by simp [generic_apply, n, zsmul_zero], generic_apply, ite_eq_left rfl, P.act_zsmul (cast 𝒜.one_mem), ← mul_zsmul]; simp

theorem generic_pair (w) : pair (x.generic m a) b w = w := funext fun U => Subtype.ext <| by
  have this (V) : ((x.dual m a).act _ b (w Vᶜ).1 (x.generic m a V) U).1 = (x.generic m a V U).1 * (w Vᶜ).1 := self_act (cast (dual_mem w V)) _
  rw [pair_apply, Finset.sum_apply, AddSubmonoidClass.coe_finsetSum]
  simp only [Pi.smul_apply, AddSubgroup.coe_zsmul, this, generic_apply, eq_compl_comm (x := U), ite_mul, zero_mul, smul_ite, smul_zero, Fintype.sum_ite_eq']
  rw [compl_compl, smul_mul_assoc, smul_smul]; simp

theorem diff_generic (V) : x.diff m _ a (x.generic m a) V = x.diff m 𝒜.self _ (x.generic m a V) := by
  rw [← pair_generic (x.diff m _ a _), ← pair_diff, generic_pair]

end Axes
end Arakelov.Graded
