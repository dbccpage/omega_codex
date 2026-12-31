import Gln.GaussianModel.Arakelov.GradedModules.MultiplierProduct
import Gln.GaussianModel.Arakelov.GradedModules.Statement

noncomputable section
namespace Arakelov.Layers.Inner
open Finset Function Arakelov.Graded Arakelov.Graded.Mod Arakelov.Graded.Axes
open Theta (Ends IsLinear)
open GaussianVarieties (Qbar)
open QuaternionForms (Gauge)
open scoped ENNReal NNReal

section
variable {G A Λ : Type} [AddCommGroup G] [Ring A] [Ring Λ] {𝒜 : Graded G A} {r : ℕ} (x : 𝒜.Axes r) (p h t : ℤ) (m : ℕ) {S : 𝒜.Mod Λ} (T : 𝒜.Mod Λ) {a : G}

def rounded : (x.chains m (T.cofree (x.above t))).Sub := (whole x p h t T).image.map (x.raise m _) ⊓ (x.chainMap m (T.toCofree _)).range

def toRounded : (whole x p h t T).sub.mod.Hom (rounded x p h t m T).mod :=
  Sub.lift _ ((x.raise m _).comp ((T.toCofree _).comp (Sub.incl _))) fun _ z => ⟨⟨_, z.2, rfl⟩, _, (raise_map ..).symm⟩

variable {x p h t m T} (φ : S.Hom T)

theorem map_whole {z} : z ∈ (whole x p h t S).image a → φ.cofree _ a z ∈ (whole x p h t T).image a := fun ⟨P, ψ, y, k, e⟩ =>
  ⟨P, (φ.cofree _).forget.comp ψ, y, ⟨k.1, fun b i z => have ⟨v, e⟩ := k.2 b i z; ⟨_, (φ.toCofree _ v).symm.trans (congrArg _ e)⟩⟩, congrArg (φ.cofree _ a) e⟩

def roundedMap : (rounded x p h t m S).mod.Hom (rounded x p h t m T).mod := Sub.lift _ ((x.chainMap m (φ.cofree _)).comp (Sub.incl _)) fun _ ⟨_, ⟨_, k, e⟩, y, f⟩ =>
  ⟨⟨_, map_whole φ k, (raise_map ..).trans (congrArg _ e)⟩, x.chainMap m φ _ y, funext fun V => (φ.toCofree _ _).symm.trans (congrArg _ (congrFun f V))⟩

theorem regular_rounded {c d} (Z : Zone x c d p h t) (l : h - p ≤ m) (inj : ∀ a ∈ x.window p h, Injective (x.raise m (T.cofree (x.above t)) a)) :
    (rounded x p h t m T).mod.Regular x (x.window p (h - c - r - 1)) := by
  have up {a} (i : a ∈ x.window p (h - c - r - 1)) (V) : x.from a V ∈ x.window p h := have := card_le V; move i #V
  refine (Regular.congr (Sub.inclusion inf_le_left) fun a i V => ⟨Submodule.inclusion_injective inf_le_left, ?_⟩).2 <|
    (Regular.map (x.raise m _) le_rfl (fun _ _ _ => le_rfl) (Sieve.regular_image _ Z)).1 fun a i z _ =>
      ⟨0, (map_zero _).trans (funext fun V => Subtype.ext (inj _ (up i V) ((map_zero _).trans (z V).2.2.symm)))⟩
  rintro ⟨_, z, k, rfl⟩
  choose y e using mem_of_within (m := m) k (climb (p := p) (up i V).1 0)
  exact ⟨⟨_, ⟨z, k, rfl⟩, y, funext e⟩, rfl⟩

variable {μ : Gauge Λ} {𝒦 : Set (𝒜.Mod Λ)} {w : ℕ}

theorem twist_mem (k : Stable 𝒦) (h : T ∈ x.torsion μ 𝒦 (w + r)) (i : Fin (r + 1)) : T.twist (i.1 • x.unit) ∈ x.torsion μ 𝒦 w :=
  have up (a) (m : a ∈ x.ball w) : i.1 • x.unit + a ∈ x.ball (w + r) := move m i (by module)
  ⟨k.twist _ h.1, h.2.1.twist up, fun a m => h.2.2 _ (up a m)⟩

theorem sum_twists (c : G →₀ ℝ) (κ : Fin (r + 1) → ℝ) :
    ∑ a ∈ c.support, c a * ∑ i, κ i * T.len μ (a + i.1 • x.unit) = ∑ i, κ i * (T.twist (i.1 • x.unit)).count μ c 0 := by
  simp only [count, Finsupp.sum, mul_sum]
  exact sum_comm.trans (sum_congr rfl fun i _ => sum_congr rfl fun a _ => by rw [mul_left_comm, zero_add, add_comm]; rfl)

theorem enorm_sum_mul {ι : Type} {s : Finset ι} {κ f : ι → ℝ} {ε} (h : ∀ i ∈ s, ‖f i‖ₑ ≤ ε) : ‖∑ i ∈ s, κ i * f i‖ₑ ≤ (∑ i ∈ s, ‖κ i‖₊ : ℝ≥0) * ε := by
  rw [ENNReal.ofNNReal_finsetSum, sum_mul]
  exact (enorm_sum_le ..).trans (sum_le_sum fun i m => (enorm_mul ..).trans_le (mul_le_mul_right (h i m) _))

theorem iSup_le_sum {f : G → ℝ≥0∞} {n : ℕ} : ⨆ b ∈ x.near n {a}, f b ≤ ∑ j ∈ Icc (-n : ℤ) n, f (a + j • x.unit) :=
  iSup₂_le <| by rintro _ ⟨b, rfl, j, k, rfl⟩; exact single_le_sum (f := fun j : ℤ => f (b + j • x.unit)) (by simp) (mem_Icc.2 (abs_le.1 k))

theorem iSup_ne_top {f : G → ℝ≥0∞} {n : ℕ} (h : ∀ b ∈ x.near n {a}, f b ≠ ⊤) : ⨆ b ∈ x.near n {a}, f b ≠ ⊤ :=
  ne_top_of_le_ne_top (ENNReal.sum_ne_top.2 fun j k => h _ (mem_near (Set.mem_singleton a) j rfl (mem_Icc.1 k))) iSup_le_sum

theorem le_of_toReal {u v : ℝ≥0∞} {B : ℝ≥0} (f : u ≠ ⊤) (h : u.toReal ≤ B * v.toReal) : u ≤ B * v :=
  (ENNReal.ofReal_toReal f).ge.trans (ENNReal.ofReal_le_of_le_toReal (by simpa))
end

variable {R : Type} [Ring R] [Algebra Qbar R] (r w : ℕ)

theorem exists_rounding (c) : ∃ N, ∀ K : GaussianVarieties.Heart.Bundle R r, IsLinear K → ∃ n C : ℕ, ∀ {G A : Type} (Λ : Type) [AddCommGroup G] [Ring A] [Ring Λ] {𝒜 : Graded G A}
    {x : 𝒜.Axes r} {ρ : x.Room R} (H : Ends K ρ), H.axes.IsHereditary c N → ∃ (F : 𝒜.Mod Λ → H.graded.Mod Λ) (map : ∀ {S T}, Hom S T → (F S).Hom (F T)) 
    (zero : ∀ a {S T U} {φ : Hom S T} {ψ : Hom T U}, (∀ a z, ψ a (φ a z) = 0) → ∀ z, map ψ a (map φ a z) = 0),
    (∀ {S T} (φ : Hom S T), (∀ a, Injective (φ a)) → ∀ a, Injective (map φ a)) ∧ (∀ T, (F T).Regular H.axes (H.axes.ball w)) ∧
    (∀ 𝒦, ρ.Closed 𝒦 → ∀ T ∈ 𝒦, F T ∈ back H ⁻¹' 𝒦) ∧
    ∀ {μ δ fin}, ∀ a ∈ x.ball w, Sees x μ n a δ fin → Func.Models ⟨(F · a), (map · a), zero a⟩ μ δ fin (hilbert K x μ a 0 (r + 2)) C := by
  obtain ⟨h, _⟩ : ∃ h : ℤ, h = w + c + r + 1 := ⟨_, rfl⟩
  obtain ⟨m, _⟩ := exists_nat_gt (h + w + c)
  obtain ⟨t, _⟩ : ∃ t : ℤ, t = h + c + (r + 1) * m := ⟨_, rfl⟩
  have : (0 : ℤ) ≤ (r + 1) * m := by positivity
  obtain ⟨n₁, C₁, near⟩ := exists_near r c (-w) h (-w) t (m := m) (by omega)
  refine ⟨m + slack r c, fun K lin => ?_⟩
  obtain ⟨C₂, n₂, flaw⟩ := Theta.exists_koszulInexactness_mod_le_defect K lin
  obtain ⟨n₃, C₃, models⟩ := models_image lin (r + 2) 0 (by simp)
  refine ⟨n₁ + n₂ + n₃, C₃ + C₁ * C₂ + C₁ * C₂ + C₁ * C₂ + C₁ * C₂, fun {G A} Λ _ _ _ 𝒜 x ρ H her => ?_⟩
  have Z : Zone H.axes c (-w) (-w) h t := ⟨by omega, _, her, by omega⟩
  have inj (M : H.graded.Mod Λ) {a} (i : a ∈ H.axes.window (-w) h) := Z.injective_raise (T := M) (m := m) (q := -w) (by omega) (widen i)
  have zero {S T U : 𝒜.Mod Λ} {φ : S.Hom T} {ψ : T.Hom U} (e : ∀ a z, ψ a (φ a z) = 0) (a z) : H.hom ψ a (H.hom φ a z) = 0 := entries_injective (funext fun _ => e ..)
  refine ⟨fun T => (rounded H.axes (-w) h t m (H.mod T)).mod, (roundedMap <| H.hom ·),
    fun _ _ _ _ _ _ e _ => Subtype.ext (funext₂ fun _ _ => AddMonoidHom.ext fun _ => zero e ..), fun φ i a y z e => ?_, fun T => (regular_rounded Z (by omega) fun _ => inj _).mono window_mono,
    fun 𝒦 k T i => have s := k.stable.back (H := H); s.sub (Sub.inclusion inf_le_right) (fun _ => Submodule.inclusion_injective inf_le_right)
      (s.quot (Hom.onto _) (Hom.short _ · |>.surjective) (s.chains (mem_back k i))), fun {μ δ fin} a i s => ?_⟩
  · exact Subtype.ext (funext₂ fun V b => AddMonoidHom.ext fun f => entries_injective (funext fun j => i _ (congrArg (entries H _ _ <| ·.1 V b f) e |> (congrFun · j))))
  have j : a ∈ H.axes.window (-w) h := widen (x := H.axes) i
  have le (T) : C₁ * (H.mod T).defect μ H.axes (H.axes.near n₁ {a}) ≤ (C₁ * C₂ : ℕ) * δ T := by
    rw [Nat.cast_mul, mul_assoc]
    exact mul_le_mul_right (iSup₂_le fun b k => (flaw ..).trans (mul_le_mul_right ((defect_mono μ (near_near (x := x) (Set.singleton_subset_iff.2 k) le_rfl)).trans (s.le T)) _)) _
  let Φ : Func Λ 𝒜 := .sub ⟨(H.mod · a), (H.hom · a), (zero · a)⟩ (fun T => (whole H.axes (-w) h t (H.mod T)).sub a)
    fun _ T φ z k => (congrArg (· ∈ (whole H.axes (-w) h t (H.mod T)).image a) ((H.hom φ).toCofree _ z)).mp (map_whole _ k)
  refine (Func.Models.near (Φ := Φ) ⟨fun T => toRounded H.axes (-w) h t m (H.mod T) a, fun φ z => Subtype.ext ?_⟩ (fun T => ((near Z μ _ a j).1.trans (le T)).trans' ?_)
    fun T => ((near Z μ _ a j).2.1.trans (le T)).trans' ?_).1 ((Func.Models.near Func.incl (fun T => by simp)
      fun T => ((near Z μ _ a j).2.2.trans (le T)).trans' ?_).2 (models ρ (s.move 0 (b := a))))
  · exact (congrArg _ ((H.hom φ).toCofree _ z.1).symm).trans (raise_map ..)
  · exact μ.le_of_map (Submodule.subtype _) (fun z e => (map_eq_zero_iff _ (inj _ j)).1 (congrArg Subtype.val e)) fun z _ (e : z.1 = 0) => (Subtype.ext e : z = 0)
  · refine (μ.self_inf ..).le.trans' ((μ.map_le (H.axes.raise m _ a) _ _).trans' (μ.le_of_map (rounded H.axes (-w) h t m (H.mod T) a).subtype (fun z _ => z.2.1) ?_))
    rintro z - ⟨_, ⟨k, y, rfl⟩, e⟩; exact ⟨⟨y, k⟩, Subtype.ext e⟩
  · exact (congrArg (μ ⊤) (Submodule.range_subtype _)).trans_le (μ.range_left ..).ge

variable {r} in
theorem Func.Models.length_le {G A Λ : Type} [AddCommGroup G] [Ring A] [Ring Λ] {𝒜 : Graded G A} {x : 𝒜.Axes r} {K : GaussianVarieties.Heart.Bundle R r} (lin : IsLinear K)
    {Φ : Func Λ 𝒜} {μ n b C T} (m : Φ.Models μ (defect · μ x (x.near n {b})) (Mod.Finite · μ (x.near n {b})) (hilbert K x μ b 0 (r + 2)) C)
    (f : Mod.Finite T μ (x.near (n + r + 2) {b})) :
    Φ.length T μ ≤ (∑ q ∈ range (r + 2), Fintype.card (K.cx.V (q + 2)) + C * 2 ^ (r + 1) : ℝ≥0) * T.size μ (x.near (n + r + 2) {b}) := by
  obtain ⟨γ, like⟩ := m
  have fin : T.size μ _ ≠ ⊤ := iSup_ne_top f
  have le : T.defect μ x (x.near n {b}) ≤ 2 ^ (r + 1) * T.size μ (x.near (n + r + 2) {b}) := iSup₂_le fun a i => (homology_le_length ..).trans <| sum_le_pow fun V =>
    have := card_le V; length_le_size μ (near_near (n := r + 1) le_rfl (by omega) (mem_near i #V))
  have ne := ne_top_of_le_ne_top (by finiteness) le
  obtain ⟨p, e⟩ := like.length T ne fun a i => f a (near_mono le_rfl (by omega) i)
  refine le_of_toReal p ?_
  push_cast; rw [e, add_mul, sum_mul, mul_assoc]
  refine add_le_add (sum_le_sum fun q k => mul_le_mul ((le_abs_self _).trans (by simp)) (ENNReal.toReal_mono fin (length_le_size μ ?_)) (len_nonneg μ) (by simp))
    ((le_abs_self _).trans ((like.le T ne).trans (by gcongr; simpa using ENNReal.toReal_mono (by finiteness) le)))
  have := lin.tw q; have := mem_range.1 k
  exact mem_near (Set.mem_singleton b) (K.tw (q + 2))

variable (R) [Theta.Multipliers R]

theorem index : ∃ (n : ℕ) (C : ℝ≥0), ∀ {G A Λ : Type} [AddCommGroup G] [Ring A] [Ring Λ] {𝒜 : Graded G A} (x : 𝒜.Axes r) (ρ : x.Room R)
    (μ : Gauge Λ) (𝒦 : Set (𝒜.Mod Λ)) (c : G →₀ ℝ) (s : Set G) (α : ℝ≥0), x.IsRegular → ρ.Closed 𝒦 → ↑c.support ⊆ s → s ⊆ x.ball w →
    (∀ T ∈ x.torsion μ 𝒦 w, ‖T.count μ c 0‖ₑ ≤ α * T.size μ s) → ∃ ind, x.IsIndex μ 𝒦 n c (x.near n s) (C * c.sum fun _ t => ‖t‖ₑ) (C * α) ind := by
  obtain ⟨c, ends⟩ := Theta.exists_ends R r
  obtain ⟨n₀, C₀, two⟩ := exists_two r c (w + r)
  obtain ⟨N, round⟩ := exists_rounding (R := R) r (w + r + n₀) c
  obtain ⟨K, lin, ends⟩ := ends (N + n₀)
  obtain ⟨n₁, C₁, round⟩ := round K lin
  obtain ⟨κ, n₂, like⟩ := exists_like lin
  obtain ⟨B, like⟩ := like C₁
  let V : ℝ≥0 := ∑ q ∈ range (r + 2), Fintype.card (K.cx.V (q + 2))
  obtain ⟨C, l₁, l₂, l₃⟩ : ∃ C, B ≤ C ∧ (∑ i, ‖κ i‖₊) * (V + C₁ * 2 ^ (r + 1)) ≤ C ∧ (∑ i, ‖κ i‖₊) * (2 * (C₀ * C₁)) ≤ C := ⟨_, le_max_left .., sup_le_iff.1 (le_max_right ..)⟩
  obtain ⟨n, hn⟩ : ∃ n, n = r + n₀ + n₁ + n₂ + r + 2 := ⟨_, rfl⟩
  refine ⟨w + n + r + 1, C, fun {G A Λ _ _ _ 𝒜} x ρ μ 𝒦 c s α reg closed supp ball hyp => ?_⟩
  obtain ⟨H, her⟩ := ends x ρ reg
  obtain ⟨F, map, zero, inj, reg, mem, models⟩ := round Λ H (hereditary her)
  have sees (a) : Sees x μ n a (defect · μ x _) (Mod.Finite · μ _) := fun _ b k => ⟨koszulInexactness_le_defect μ k, (· b k)⟩
  choose! γ one add using fun a (i : a ∈ s) => like ((sees a).move 0 (b := a)) fun j => models _ (move (ball i) j) ((sees a).move j)
  have tame {T a q} (t : T ∈ x.tame μ 𝒦 (w + n + r + 1)) (i : a ∈ x.ball q) (k) (l : q + k ≤ w + n) : T.defect μ x (x.near k {a}) ≠ ⊤ :=
    iSup_ne_top fun _ j => t.2 _ (near_subset (Set.singleton_subset_iff.2 i) (by omega) j)
  have count {P : H.graded.Mod Λ} {ε} (k : back H P ∈ 𝒦) (u : P.Regular H.axes (H.axes.ball (w + r))) (f : P.Finite μ (x.ball (w + r)))
      (l : ∀ a ∈ s, ∀ i : Fin (r + 1), P.length μ (i.1 • x.unit + a) ≤ ε) : ‖∑ a ∈ c.support, c a * ∑ i, κ i * P.len μ (a + i.1 • x.unit)‖ₑ ≤ (∑ i, ‖κ i‖₊ : ℝ≥0) * (α * ε) :=
    (congrArg _ (sum_twists (T := back H P) c κ)).trans_le (enorm_sum_mul fun i _ =>
      (hyp _ (twist_mem closed.stable ⟨k, regular_back u, f⟩ i)).trans (mul_le_mul_right (iSup₂_le (l · · i)) _))
  refine ⟨fun T => ∑ a ∈ c.support, c a * γ a T, fun {T} t => ?_, fun {T} k f => ?_, fun {S T U} φ ψ t₁ t₂ t₃ short => ?_⟩
  · refine (enorm_sum_mul (ε := C * T.defect μ x (x.near (w + n + r + 1) s)) fun a i => ?_).trans_eq (by push_cast; rw [mul_left_comm, mul_assoc]; rfl)
    exact (le_of_toReal enorm_ne_top (by simpa using (one a (supp i) T (tame t (ball (supp i)) n le_rfl)).1)).trans
      (mul_le_mul' (mod_cast l₁) (defect_mono μ (near_mono (Set.singleton_subset_iff.2 (supp i)))))
  · have t : T ∈ x.tame μ 𝒦 (w + n + r + 1) := ⟨k, fun a i => ne_top_of_le_ne_top (ENNReal.sum_ne_top.2 fun V _ => have := card_le V; f _ (move i #V)) (homology_le_length ..)⟩
    have fin {a q} (i : a ∈ x.ball q) (k) (l : q + k ≤ w + n) : T.Finite μ (x.near k {a}) := fun _ j => f _ (near_subset (Set.singleton_subset_iff.2 i) (by omega) j)
    have le {a} (i : a ∈ x.ball (w + r)) := (models a (widen i) (δ := (defect · μ x _)) (fin := (Mod.Finite · μ _))
      fun _ b k => ⟨koszulInexactness_le_defect μ k, (· b k)⟩).length_le lin (fin i _ (by omega))
    have := count (ε := (V + C₁ * 2 ^ (r + 1) : ℝ≥0) * T.size μ (x.near (w + n + r + 1) s)) (mem 𝒦 closed T k) ((reg T).mono window_mono)
      (fun a i => ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top (iSup_ne_top (fin i _ (by omega)))) (le i)) fun a i j =>
        (le (move (ball i) j (by module))).trans (mul_le_mul' (by simp [V]) (size_mono μ (near_near (m := r) (Set.singleton_subset_iff.2 (mem_near i j (by module))))))
    refine le_of_eq_of_le (congrArg _ (sum_add_distrib.symm.trans (sum_congr rfl fun a i => ?_))) (this.trans (by grw [← l₂]; push_cast; exact Eq.le (by ring)))
    rw [← mul_add, zero_add]; exact congrArg _ ((one a (supp i) T (tame t (ball (supp i)) n le_rfl)).2 (fin (ball (supp i)) n le_rfl))
  replace inj := inj φ (short · |>.injective)
  obtain ⟨θ, ker, range⟩ : ∃ θ : (map φ).range.quot.Hom (F U), (∀ b, μ (θ b).ker ⊥ = μ (map ψ b).ker (map φ b).range) ∧ ∀ b, μ ⊤ (θ b).range = μ (map φ b).ker ⊥ + μ ⊤ (map ψ b).range :=
    ⟨(map φ).range.desc (map ψ) fun a _ ⟨z, e⟩ => e ▸ zero a (short · |>.exact.apply_apply_eq_zero) z,
      fun b => (congrArg (μ · ⊥) (Submodule.ker_liftQ ..)).trans ((μ.map_bot ..).trans (congrArg _ (Submodule.ker_mkQ _))),
      fun b => by rw [LinearMap.ker_eq_bot.2 (inj b), μ.self, zero_add]; exact congrArg _ (Submodule.range_liftQ ..)⟩
  obtain ⟨P, Q, eq, pieces⟩ := two θ (hereditary her) ((Regular.right (fun _ _ _ => short_quot _ (inj _)) (reg S) (reg T)).mono window_mono) ((reg U).mono window_mono)
  let δ (W) := S.defect μ x W + T.defect μ x W + U.defect μ x W
  have tames {a q} (i : a ∈ x.ball q) (k l) := And.intro (tame t₁ i k l) (And.intro (tame t₂ i k l) (tame t₃ i k l))
  have small (b) (i : b ∈ x.ball (w + r + n₀)) : μ (θ b).ker ⊥ + μ ⊤ (θ b).range ≠ ⊤ ∧ μ (θ b).ker ⊥ + μ ⊤ (θ b).range ≤ (C₁ : ℝ≥0) * δ (x.near n₁ {b}) := by
    obtain ⟨_, like⟩ := models b i (δ := (defect · μ x _)) (fin := (Mod.Finite · μ _)) fun _ b k => ⟨koszulInexactness_le_defect μ k, (· b k)⟩
    have t := tames i n₁ (by omega)
    obtain ⟨p, q, l, -⟩ := like.euler short t
    rw [ker, range]
    refine ⟨ENNReal.add_ne_top.2 ⟨q, p⟩, le_of_toReal (ENNReal.add_ne_top.2 ⟨q, p⟩) ((ENNReal.toReal_add q p).trans_le ((add_comm ..).trans_le (l.trans_eq ?_)))⟩
    rw [← ENNReal.toReal_add t.1 t.2.1, ← ENNReal.toReal_add (ENNReal.add_ne_top.2 ⟨t.1, t.2.1⟩) t.2.2]; rfl
  have bound (X) (k : X ∈ [P, Q]) (a) : X.length μ a ≤ C₀ * ⨆ b ∈ x.near n₀ {a}, μ (θ b).ker ⊥ + μ ⊤ (θ b).range := by
    refine le_of_eq_of_le (by rw [sub_zero, rank_one]) (((pieces X k).2.2 μ a 0 1).trans (mul_le_mul_right (iSup₂_mono fun b _ => ?_) _))
    exact add_le_add ((μ.anti_right (by simp)).trans (μ.map_le _ _ ⊥) |>.trans_eq (by rw [sub_zero])) (μ.mono_left le_top)
  have fin (X) (k : X ∈ [P, Q]) : X.Finite μ (x.ball (w + r)) := fun a i => ne_top_of_le_ne_top (ENNReal.mul_ne_top (by simp)
    (iSup_ne_top fun b j => (small b (near_subset (Set.singleton_subset_iff.2 i) (by omega) j)).1)) (bound X k a)
  have st := closed.stable.back (H := H)
  have last (X k) := count (ε := C₀ * ((C₁ : ℝ≥0) * δ (x.near (w + n + r + 1) s))) ((pieces X k).2.1 _ st (st.quotient (mem 𝒦 closed T t₂.1) _) (mem 𝒦 closed U t₃.1))
    (pieces X k).1 (fin X k) fun a i j => (bound X k _).trans <| mul_le_mul_right (iSup₂_le fun b m => by
      replace m : b ∈ x.near (r + n₀) s := near_near (m := r) (Set.singleton_subset_iff.2 (mem_near i j (by module))) le_rfl m
      have sub : x.near n₁ {b} ⊆ x.near (w + n + r + 1) s := near_near (Set.singleton_subset_iff.2 m)
      exact (small b (near_subset ball (by omega) m)).2.trans (mul_le_mul_right (add_le_add_three (defect_mono μ sub) (defect_mono μ sub) (defect_mono μ sub)) _)) _
  refine le_of_eq_of_le (congrArg _ ?_) (enorm_sub_le.trans ((add_le_add (last P (by simp)) (last Q (by simp))).trans (by grw [← l₃]; push_cast; exact Eq.le (by ring))))
  simp only [← sum_add_distrib, ← sum_sub_distrib, ← mul_add, ← mul_sub]
  refine sum_congr rfl fun a i => congrArg _ ?_
  rw [show γ a T - (γ a S + γ a U) = -(γ a S - γ a T + γ a U) by ring, add a (supp i) short (tames (ball (supp i)) n le_rfl), ← sum_neg_distrib]
  refine sum_congr rfl fun j _ => ?_
  have m : a + j.1 • x.unit ∈ x.ball (w + r) := move (ball (supp i)) j
  have f := ENNReal.add_ne_top.1 (small _ (widen m)).1
  have := congrArg ENNReal.toReal (eq μ _ m)
  rw [ENNReal.toReal_add f.2 (fin P (by simp) _ m), ENNReal.toReal_add f.1 (fin Q (by simp) _ m), ker, range] at this
  rw [← mul_neg, neg_sub]; exact congrArg _ (sub_eq_sub_iff_add_eq_add.2 (this.symm.trans (add_comm ..)))

end Arakelov.Layers.Inner
