import Gln.GaussianModel.Arakelov.ThetaMultipliers.KanExtension.SolutionSubmodule
import Gln.GaussianModel.Arakelov.ThetaMultipliers.Main

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Arakelov.Theta
open GaussianVarieties
open GaussianVarieties.Heart (Bundle)

variable {G A R : Type} [AddCommGroup G] [Ring A] [Ring R] [Algebra Qbar R] {𝒜 : Graded G A} {r : ℕ} (K : Bundle R r) {x : 𝒜.Axes r} (ρ : x.Room R)
  (Λ : Type) [Ring Λ]

variable {Λ} in
abbrev ambient (T : 𝒜.Mod Λ) : 𝒜.Mod Λ := .pi fun i => T.comap ρ.map (term x K · 1 i)

variable (x) {Λ} in
def TorsionFree (T : 𝒜.Mod Λ) (W : Set G) : Prop := ∀ a ∈ W, ∀ m, (∀ j, T.act a (a + x.unit) (x.form j) m = 0) → m = 0

structure Closure (n w N : ℕ) where
  sub (T : 𝒜.Mod Λ) : (ambient K ρ T).Sub
  natural {S T : 𝒜.Mod Λ} (φ : S.Hom T) {a m} : m ∈ sub S a → (fun i => φ _ (m i)) ∈ sub T a
  cover_le (T a) : (mat T ((low K x w).twist a).src (term x K a 1) (Pres.val (cover K x ⟨_, ρ.const_mem⟩ w) :)).range ≤ sub T a
  le_ker {T} : TorsionFree x T (x.ball N) → ∀ a ∈ x.ball (n + r + 1), sub T a ≤ (mat T (term x K a 1) (term x K a 0) (diff K ρ 0)).ker
  regular {T} : TorsionFree x T (x.ball N) → (sub T).mod.Regular x (x.ball n)

namespace Core
open CategoryTheory Pres Tate
variable {Λ} (T : 𝒜.Mod Λ) {a b : G} {f : A}

abbrev beside : (𝒜.tensor R).Mod Λ := T.comap ⟨room ρ, .id G, room_mem ρ⟩ (·)

theorem mat_beside {ι κ : Type} [Fintype ι] {a : ι → G} {b : κ → G} {m} (h : Maps (𝒜.tensor R) a b m) (v) :
    mat (beside ρ T) a b m v = mat T a b (m.map (room ρ)) v :=
  funext fun j => (mat_apply ..).trans (.trans (Finset.sum_congr rfl fun i _ => LinearMap.congr_fun (dite_eq_left (h i j)) _) (mat_apply T (m := m.map (room ρ)) v j).symm)

theorem room_diff (p) : ((fresh R 𝒜).diff K (x.tensor R) p).map (room ρ) = diff K ρ p :=
  congrArg (fun φ : _ →+* A => (K.cx.d p).map φ) (toric_ext (ψ := eval x ρ.const) (φ := (room ρ).comp (eval (x.tensor R) (fresh R 𝒜).ring)) (by simp) (by simp [ρ.copy_form]))

set_option maxHeartbeats 800000 in
theorem nonempty_closure {n w N k : ℕ} {H : G} {𝒢 : Probes (x.tensor R)} (size : ∀ p ≤ 1, |K.tw p| + (n + r + 1) + k ≤ N)
    (high : ∀ p ≤ 1, (K.tw p - (n + r + 1) + k) • x.unit - H ∈ x.cone)
    (free : ∀ a ∈ x.ball (n + r + 1), ∀ (T : (𝒜.tensor R).Mod Λ) m, m ∈ pure H T 𝒢 ((low K _ w).twist a))
    (exact : ∀ a ∈ x.ball (n + r + 1), ∀ T : (𝒜.tensor R).Mod Λ, letI X := system K (x.tensor R) (fresh R 𝒜); letI Φ := top (x.tensor R) (tors (x.tensor R) H T).quot
      (Φ.push 𝒢 (total X a)).ker ≤ (Φ.push 𝒢 (total X a)).range ∧ Function.Injective (Φ.value 𝒢 (X.twist a))) : Nonempty (Closure K ρ Λ n w N) := by
  let X := system K (x.tensor R) (fresh R 𝒜)
  let e := twistMap (cover K (x.tensor R) (fresh R 𝒜) w)
  let S (T : 𝒜.Mod Λ) (a) := pure H (beside ρ T) 𝒢 (X.twist a) ⊔ (mat (beside ρ T) ((low K (x.tensor R) w).twist a).src _ (val (e a))).range
  have eq (T) {a} (h : a ∈ x.ball (n + r + 1)) : S T a = pure H (beside ρ T) 𝒢 (X.twist a) :=
    sup_eq_left.2 (by rintro _ ⟨m, rfl⟩; exact mat_mem_pure (free a h _ m) _)
  have zero {T : 𝒜.Mod Λ} (t : TorsionFree x T (x.ball N)) {a} (h : a ∈ x.ball (n + r + 1)) (p) (l : p ≤ 1) := tors_eq_zero (x.tensor R) H (beside ρ T) (N := N)
    (fun a l m z => t a l m fun j => by simpa [Graded.tmul_mem (x.mem j), ρ.copy_form] using z j) k (a + K.tw p • x.unit)
    (Graded.Axes.move (x := x.tensor R) h (K.tw p) rfl (by have := size p l; have := abs_le.1 (le_refl |K.tw p|); omega)) (Set.mem_of_eq_of_mem (by module) (add_mem h.1 (high p l)))
  have act (T : 𝒜.Mod Λ) {a b f} (h : f ∈ 𝒜.deg (b - a)) (m i) : (ambient K ρ T).act a b f m i = (beside ρ T).act _ _ (f ⊗ₜ 1) (m i) := by
    simp [h, Graded.tmul_mem h]
  refine ⟨fun T => .of (S T) fun a b f h m k => ?_, fun φ a m k => ?_, fun T a => ?_, fun t a h m k => funext fun j => zero t h 0 zero_le_one _ ?_,
    fun {T} t a h z (o : _ = _) => ?_⟩
  · have d {ι : Jets.Idx} (c : G) : Maps (𝒜.tensor R) (fun _ : ι => a + c) (fun _ => b + c) (.diagonal fun _ => f ⊗ₜ 1) := (Has.diagonal (Graded.tmul_mem h 1)).maps
    let g : X.twist a ⟶ X.twist b := homMk _ (d _) (mem_null (d _) (by ext1; simpa using! (commute_eval x f _).eq.symm))
    rw [show (ambient K ρ T).act a b f m = mat (beside ρ T) (X.twist a).src (X.twist b).src (val g) m from funext fun i => by
      rw [act T h, mat_apply, Fintype.sum_eq_single i] <;> simp +contextual [g, X, Graded.tmul_mem h]]
    obtain ⟨u, p, _, ⟨v, rfl⟩, rfl⟩ := Submodule.mem_sup.1 k
    rw [map_add]
    refine Submodule.add_mem_sup (mat_mem_pure p g) ⟨_, (mat_mat _ (d _) (maps_val (e b)) v).trans (.trans ?_ (mat_mat _ (maps_val (e a)) (d _) v).symm)⟩
    congr 2; ext1 i j; rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
    exact (((x.tensor R).central i.1 _).pow_left w).symm.mul_right (commute_eval x f (K.cx.d 1 i.2 j))
  · let ψ := φ.comap ⟨room ρ, .id G, room_mem ρ⟩ (·) (by simp)
    obtain ⟨u, p, _, ⟨v, rfl⟩, rfl⟩ := Submodule.mem_sup.1 k
    exact Submodule.mem_sup.2 ⟨_, hom_mem_pure p ψ, _, ⟨_, funext fun _ => (hom_mat ψ v _).symm⟩, funext fun _ => (map_add ..).symm⟩
  · rintro _ ⟨v, rfl⟩
    refine Submodule.mem_sup_right ⟨v, (mat_beside ρ T (maps_val (e a)) v).trans (congrArg (mat T _ _ · v) (Matrix.ext fun i j => ((room ρ).map_mul _ _).trans ?_))⟩
    exact congrArg₂ (· * ·) (by simp [ρ.copy_form]) (congrFun₂ (room_diff K ρ 1) i.2 j)
  · rw [← room_diff]; erw [← mat_beside ρ _ (X.twist a).maps]; exact rel_mem_tors ((eq _ h).le k) j
  have mem (U) : x.from a U ∈ x.ball (n + r + 1) := Graded.Axes.move h U.card (l := by have := U.card_le_univ; simp at this; omega)
  have key (I : (ambient K ρ T).Sub) (z U i) : (I.mod.koszul x.form (x.from a) z U).1 i =
      (beside ρ T).koszul (x.tensor R).form (x.from a · + X.src i) (z · |>.1 i) U := by
    simp only [Graded.Mod.koszul_apply, Submodule.coe_sum, Finset.sum_apply]
    exact Finset.sum_congr rfl fun j k => congrArg (RamanujanBound.Koszul.sign j U • ·) (act T (form_mem a k) ..)
  obtain ⟨y, p, q⟩ := exact_pure (X := X) (exact a (Graded.Axes.widen h) _).1 (fun U => (exact _ (mem U) _).2) (fun U _ => zero t (mem U) 1 le_rfl)
    (fun U => (eq T (mem U)).le (z U).2) fun i => funext fun U => (key _ z U i).symm.trans (by rw [o]; rfl)
  exact ⟨fun U => ⟨y U, Submodule.mem_sup_left (p U)⟩, funext fun U => Subtype.ext (funext fun i => (key ..).trans (congrFun (q i) U))⟩

end Core

variable (R r) in
theorem exists_closure [Multipliers R] (n) : ∃ (K : Bundle R r) (w N : ℕ), IsLinear K ∧ ∀ {G A : Type} [AddCommGroup G] [Ring A] {𝒜 : Graded G A}
    (x : 𝒜.Axes r) (ρ : x.Room R) (Λ : Type) [Ring Λ], x.IsRegular → Nonempty (Closure K ρ Λ n w N) := by
  obtain ⟨m, e⟩ : ∃ m, m = n + r + 1 := ⟨_, rfl⟩
  obtain ⟨k, h⟩ := Multipliers.out (R := R) r
  obtain ⟨Θ, -, h⟩ := h (2 * m + r + 3 + (r + 1) * (r + 1))
  have high := h.high
  have : 0 ≤ ((r + 1) * (r + 1) : ℤ) := by positivity
  push_cast at high
  have t : 0 ≤ Θ.t := by omega
  refine ⟨_, 2 * m + r + 4, Θ.t.toNat + Θ.c + m + (r + 1) * Θ.c, isLinear Θ, fun {_ _ _ _ 𝒜} x ρ Λ _ reg => ?_⟩
  have big := Core.isRegular_tensor (R := R) reg
  obtain ⟨𝒢, -, free, exact⟩ := Θ.exists_kanExtension_regularity_data (c := Core.fresh R 𝒜) (n := 2 * m) (𝓕 := pure 0) big t
    (fun e l => Core.fine_tensor (b := 2 * m + 1) Θ.1 h.two reg (Set.mem_of_eq_of_mem (by module) l) (by push_cast; omega)) (-(m • x.unit))
    (by simpa [Graded.Axes.ball] using (x.tensor R).zsmul_mem_window (m := -1) (n := 1) 0) le_rfl (by simp)
  refine Core.nonempty_closure _ ρ (𝒢 := 𝒢) (H := -(m • x.unit) + (Θ.t + (r + 1) * Θ.c) • x.unit) (k := (r + 1) * Θ.c) (by rintro (_ | _ | _) _ <;> simp at * <;> grind) (fun p l => ?_) (fun a l T => ?_) fun a l T =>
    (exact a ⟨Set.mem_of_eq_of_mem (by rw [e]; module) l.1, Set.mem_of_eq_of_mem (by rw [e]; module) l.2⟩ _).imp_right (· (Core.closed_top _ _ T))
  · exact Set.mem_of_eq_of_mem (by rw [e]; module) (x.zsmul_mem_cone (m := Θ.bundle.tw p - Θ.t) (by interval_cases p <;> simp))
  have low : -(m • x.unit) - (r + 5) • x.unit - (a + (Θ.bundle.tw 2 - (2 * m + r + 4 : ℕ)) • x.unit) ∈ x.cone := Set.mem_of_eq_of_mem (by rw [e, Θ.tw_two]; module) l.2
  refine Core.pure_free (free _ rfl fun _ => low) fun b o u k => ?_
  obtain ⟨s, z⟩ := (Filter.eventually_all.2 k.2).exists
  have := (Core.fine_cols (e := b - Θ.t • x.unit) (P := (Theta.low Θ.bundle _ (2 * m + r + 4)).twist a) (Core.fresh R 𝒜) Θ big t fun _ =>
    Set.mem_of_eq_of_mem (by module) (add_mem (add_mem o low) (x.zsmul_mem_cone (m := (r + 1) * Θ.c + 1) (by positivity)))).reg.eq_zero (v := (u · ()))
      ((Core.mem_cols ..).2 fun i => Graded.cast (k.1 i ())) (fun j => (Core.rels_pow _ _ _ j s _).trans (funext fun i => by
        obtain ⟨_, -, z⟩ := z j; simpa using congr($z i ()).symm)) le_rfl
  exact Matrix.ext fun i _ => congrFun this i

end Arakelov.Theta
