import Gln.GaussianModel.Arakelov.GradedModules.AlmostExactFunctors
import Gln.GaussianModel.Arakelov.GradedModules.EulerCharacteristic
import Gln.GaussianModel.Arakelov.GradedModules.MappingCone
import Gln.GaussianModel.Arakelov.ThetaMultipliers.ApproximateExactness

noncomputable section
namespace Arakelov.Layers.Inner
open Finset Function Arakelov.Graded Arakelov.Graded.Mod Arakelov.Graded.Axes
open Theta (Ends IsLinear)
open GaussianVarieties (Qbar)
open GaussianVarieties.Heart (Bundle)
open QuaternionForms (Gauge)
open Fintype (card)
open scoped ENNReal

open Polynomial in
theorem exists_inverse (r : ℕ) (θ : ℕ → ℝ) (h : ∑ q ∈ range (r + 2), θ q ≠ 0) : ∃ (κ : Fin (r + 1) → ℝ) (n : ℕ) (l : ℕ → ℝ),
    ∀ {G : Type} [AddCommGroup G] (f : G → ℝ) (a u : G), ∑ i, κ i * ∑ q ∈ range (r + 2), θ q * f (a + i.1 • u + (-1 - q : ℤ) • u) =
      f a + ∑ k ∈ range n, l k * (fwdDiff u)^[r + 1] f (a + (k - (r + 2) : ℤ) • u) := by
  let P : ℝ[X] := ∑ q ∈ range (r + 2), θ q • X ^ (r + 1 - q)
  obtain ⟨v, w, e⟩ : IsCoprime ((X - C 1) ^ (r + 1)) P :=
    ((irreducible_X_sub_C 1).coprime_iff_not_dvd.2 (by rw [dvd_iff_isRoot]; simpa [P, eval_finsetSum] using h)).pow_left
  obtain ⟨κ, l, d, e⟩ : ∃ κ l : ℝ[X], κ.degree < (r + 1 : ℕ) ∧ κ * P = X ^ (r + 2) + l * (X - C 1) ^ (r + 1) :=
    ⟨_, -(X ^ (r + 2) * v + X ^ (r + 2) * w /ₘ (X - C 1) ^ (r + 1) * P),
      (degree_modByMonic_lt (X ^ (r + 2) * w) ((monic_X_sub_C 1).pow (r + 1))).trans_eq (by rw [degree_pow, degree_X_sub_C, nsmul_one]),
      by rw [modByMonic_eq_sub_mul_div]; linear_combination X ^ (r + 2) * e⟩
  refine ⟨(κ.coeff ·), l.natDegree + 1, l.coeff, fun f a u => ?_⟩
  let L : ℝ[X] →ₗ[ℝ] ℝ := lsum fun k => .toSpanSingleton _ _ (f (a + (k - (r + 2) : ℤ) • u))
  have pow (k : ℕ) : L (X ^ k) = f (a + (k - (r + 2) : ℤ) • u) := by simp [L, X_pow_eq_monomial]
  have diff (m k : ℕ) : L (X ^ k * (X - C 1) ^ m) = (fwdDiff u)^[m] f (a + (k - (r + 2) : ℤ) • u) := by
    induction m generalizing k with
    | zero => simpa using pow k
    | succ m ih =>
      rw [pow_succ', ← mul_assoc, mul_sub, sub_mul, ← pow_succ, map_sub, ih, iterate_succ_apply', fwdDiff, ← ih k, C_1, mul_one]
      exact congrArg ((fwdDiff u)^[m] f · - _) (by module)
  rw [← sum_monomial_eq κ, ← sum_fin _ (by simp) d, l.as_sum_range, sum_mul, sum_mul] at e
  replace e := congrArg L e
  simp only [← smul_X_eq_monomial, smul_mul_assoc, P, mul_sum _ _ (X ^ _ : ℝ[X]), mul_smul_comm, ← pow_add, map_add, map_sum, map_smul, pow, diff, smul_eq_mul] at e
  convert e using 2
  · exact congrArg _ (sum_congr rfl fun q k => by rw [add_assoc, ← natCast_zsmul, ← add_smul]; congr 4; rw [mem_range] at k; omega)
  · simp

variable {R : Type} [Ring R] [Algebra Qbar R] {r : ℕ} {K : Bundle R r}

section
variable {G A Λ : Type} [AddCommGroup G] [Ring A] [Ring Λ] {𝒜 : Graded G A} {x : 𝒜.Axes r} {ρ : x.Room R} (H : Ends K ρ) (μ : Gauge Λ) {S T : 𝒜.Mod Λ}
  {a b : G} {f : A} {c n N : ℕ}

theorem _root_.Arakelov.Graded.Axes.Room.Closed.stable {𝒦 : Set (𝒜.Mod Λ)} (h : ρ.Closed 𝒦) : Stable 𝒦 := ⟨h.pi, h.twist, h.sub, h.quot⟩

variable {H} in
theorem hereditary (h : H.IsHereditary c N) (l : n ≤ N := by omega) : H.axes.IsHereditary c n :=
  .mono (n := N) ⟨h.regular.mono fun _ i => by simpa [above] using i, fun i j _ => vanishes_iff.2 fun z t e =>
    h.exact _ _ (by simpa [above] using i) (by change _ - _ • x.unit ∈ x.cone at j; convert j using 1; module) z e fun V _ => t V (by omega)⟩

abbrev back (M : H.graded.Mod Λ) : 𝒜.Mod Λ := M.comap H.map (·)

variable {H}

theorem back_act {M : H.graded.Mod Λ} (h : f ∈ 𝒜.deg (b - a)) : (back H M).act a b f = M.act a b (H.incl f) := by simp [h]

theorem koszulInexactness_back_eq_axes (M : H.graded.Mod Λ) : (back H M).koszulDefect μ x a = M.koszulDefect μ H.axes a :=
  Theta.homology_eq_koszulDefect (S := back H M) (T := M) H.axes μ x.form (fun _ => .id) (fun _ => bijective_id) fun _ _ j _ e => by rw [back_act (x.maps j e)]; rfl

theorem regular_back {M : H.graded.Mod Λ} {W} (h : M.Regular H.axes W) : (back H M).Regular x W := regular_iff.2 fun _ i => (koszulInexactness_back_eq_axes ..).trans (h.koszulDefect_eq_zero_of_regular _ i)

def backSub {M : H.graded.Mod Λ} (I : M.Sub) : (back H M).Sub := .of (T := back H M) I.obj fun _ _ _ h _ i => by rw [back_act h]; exact I.mem _ _ i

theorem regular_backSub {M : H.graded.Mod Λ} {I : M.Sub} {W} (h : I.mod.Regular H.axes W) : (backSub I).mod.Regular x W := regular_iff.2 fun _ i =>
  (Theta.homology_eq_koszulDefect (S := (backSub I).mod) (T := I.mod) H.axes _ x.form (fun _ => .id) (fun _ => bijective_id)
    fun _ _ j z e => Subtype.ext (LinearMap.congr_fun (back_act (x.maps j e)) z.1)).trans (h.koszulDefect_eq_zero_of_regular _ i)

theorem Stable.back {𝒦 : Set (𝒜.Mod Λ)} (h : Stable 𝒦) : Stable (back H ⁻¹' 𝒦) where
  pi {_ _ U} k := h.sub (.pi fun i => (Hom.eval U i).comap ..) (fun _ => injective_id) (h.pi k)
  twist e k := h.sub (V := (Inner.back H _).twist e) (.of (fun _ => .id) fun _ _ _ m _ => by simp [m]) (fun _ => injective_id) (h.twist e k)
  sub φ := h.sub (φ.comap ..)
  quot φ := h.quot (φ.comap ..)

variable (H T a) in
def entries : H.mod T a →ₗ[Λ] K.cx.V 1 → T (a + K.tw 1 • x.unit) := (Theta.image K ρ T a).subtype

variable (H T a) in
def generate : (K.cx.V 2 → T (a + K.tw 2 • x.unit)) →ₗ[Λ] H.mod T a := (Theta.mat T (Theta.term x K a 2) _ (Theta.diff K ρ 1)).rangeRestrict

theorem entries_injective : Injective (entries H T a) := Subtype.val_injective

theorem generate_surjective : Surjective (generate H T a) := LinearMap.surjective_rangeRestrict _

theorem entries_act (h : f ∈ 𝒜.deg (b - a)) (z i) : entries H T b ((H.mod T).act a b (H.incl f) z) i = T.act _ _ (ρ.copy f) (entries H T a z i) := H.act_incl T h z i

theorem entries_hom (φ : S.Hom T) (z i) : entries H T a (H.hom φ a z) i = φ _ (entries H S a z i) := rfl

theorem hom_generate (φ : S.Hom T) (z) : H.hom φ a (generate H S a z) = generate H T a (φ _ <| z ·) := entries_injective (funext fun _ => Theta.hom_mat ..)

theorem act_generate (h : f ∈ 𝒜.deg (b - a)) (z) : (H.mod T).act a b (H.incl f) (generate H T a z) = generate H T b (T.act _ _ (ρ.copy f) <| z ·) := by
  classical
  have d := Theta.Has.diagonal (ι := K.cx.V 2) (ρ.copy_mem h)
  have e : H.val (H.incl f) = .diagonal (fun _ => ρ.copy f) * Theta.diff K ρ 1 := (H.val_incl f).trans <| Matrix.ext fun i j => by
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    exact Theta.toric_induction (C := fun _ g => Commute (Theta.eval x ρ.const g) (ρ.copy f)) (by simp) (by simp [ρ.commute])
      (fun _ _ _ p q => by simpa using p.add_left q) (fun _ j _ p => by simpa using p.mul_left (x.central j _)) (K.cx.maps 1 i j)
  refine entries_injective ((H.act_eq T (H.incl_mem h) _ (k := z) rfl).trans ?_)
  rw [e, ← Theta.mat_mat T d.maps (Theta.maps_diff K ρ b 1)]
  exact congrArg (Theta.mat ..) (funext fun i => (Theta.mat_apply ..).trans ((Fintype.sum_eq_single i (by simp +contextual)).trans (by simp)))

theorem mem_back {𝒦 : Set (𝒜.Mod Λ)} (h : ρ.Closed 𝒦) (k : T ∈ 𝒦) : H.mod T ∈ back H ⁻¹' 𝒦 := by
  refine h.sub (S := back H (H.mod T)) (T := .pi fun _ : K.cx.V 1 => (T.comap ρ.map (·)).twist (K.tw 1 • x.unit))
    (.of (fun a => (T.act (a + K.tw 1 • x.unit) (K.tw 1 • x.unit + a) 1).compLeft (K.cx.V 1) ∘ₗ entries H T a) fun a b f m z => funext fun i => ?_)
    (fun a _ _ e => entries_injective (H := H) (funext fun i => (T.bijective_act_one (add_comm ..)).1 (congrFun e i))) (h.pi fun _ : K.cx.V 1 => h.twist (K.tw 1 • x.unit) (h.copy k))
  simp [m, entries_act m, T.act_one_act (add_comm b _), T.act_act_one (add_comm a _)]

theorem map_act_le (h : f ∈ 𝒜.deg (b - a)) {I : Submodule Λ (H.mod T a)} {J} (mem : ∀ z ∈ I, ∀ i, entries H T a z i ∈ J) :
    μ (I.map ((H.mod T).act a b (H.incl f))) ⊥ ≤ card (K.cx.V 1) * μ (Submodule.map (T.act _ (b + K.tw 1 • x.unit) (ρ.copy f)) J) ⊥ := by
  rw [← nsmul_eq_mul, ← card_univ, ← sum_const, ← μ.pi]
  exact μ.le_of_map (entries H T b) (by rintro _ ⟨z, k, rfl⟩ i -; exact ⟨_, mem z k i, (entries_act h z i).symm⟩) fun z _ k => entries_injective (funext (k · trivial))

theorem rank_le (h : f ∈ 𝒜.deg (b - a)) : rank a b (H.mod T) μ (H.incl f) ≤ card (K.cx.V 1) * rank (a + K.tw 1 • x.unit) (b + K.tw 1 • x.unit) T μ (ρ.copy f) := by
  simpa using map_act_le (H := H) (T := T) μ h (I := ⊤) (J := ⊤) (by simp)

theorem length_le : (H.mod T).length μ a ≤ card (K.cx.V 1) * T.length μ (a + K.tw 1 • x.unit) := by
  simpa only [map_one, rank_one] using rank_le (H := H) (T := T) (a := a) (b := a) μ (cast 𝒜.one_mem)

theorem generate_le (I J : Submodule Λ (T _)) {I' J' : Submodule Λ _} (onto : ∀ z ∈ I', ∃ y, (∀ i, y i ∈ I) ∧ generate H T a y = z)
    (mem : ∀ y, (∀ i, y i ∈ J) → generate H T a y ∈ J') : μ I' J' ≤ card (K.cx.V 2) * μ I J := by
  rw [← nsmul_eq_mul, ← card_univ, ← sum_const, ← μ.pi]
  exact μ.le_of_onto (generate H T a) (by simpa using onto) (by simpa using mem)

variable (H) in
@[simps] def central (s : 𝒜.Central) : H.graded.Central := ⟨_, _, H.incl_mem s.mem, H.central s.comm⟩

variable (K ρ Λ) in
def differential (a : G) (p : ℕ) : (Func.free Λ 𝒜 (K.cx.V (p + 1)) (a + K.tw (p + 1) • x.unit)).Hom (.free Λ 𝒜 (K.cx.V p) (a + K.tw p • x.unit)) :=
  ⟨fun T => Theta.mat T (Theta.term x K a _) (Theta.term x K a _) (Theta.diff K ρ p), fun φ _ => funext fun _ => (Theta.hom_mat φ ..).symm⟩

variable (K x) in
def hilbert (a : G) (p j : ℕ) (T : 𝒜.Mod Λ) : ℝ := ∑ q ∈ range j, (-1) ^ q * card (K.cx.V (q + p + 2)) * T.len μ (a + K.tw (q + p + 2) • x.unit)

variable (x) in
def Sees (n : ℕ) (a : G) (δ : 𝒜.Mod Λ → ℝ≥0∞) (fin : 𝒜.Mod Λ → Prop) : Prop := ∀ T, ∀ b ∈ x.near n {a}, T.koszulDefect μ x b ≤ δ T ∧ (fin T → T.length μ b ≠ ⊤)

variable {μ} {δ : 𝒜.Mod Λ → ℝ≥0∞} {fin : 𝒜.Mod Λ → Prop}

theorem Sees.move (h : Sees x μ N a δ fin) (i : ℤ) (e : b = a + i • x.unit := by degrees) (l : i.natAbs + n ≤ N := by omega) : Sees x μ n b δ fin :=
  fun T _ k => h T _ (near_near (m := i.natAbs) (Set.singleton_subset_iff.2 (mem_near (Set.mem_singleton a) i e)) l k)

theorem Sees.le (h : Sees x μ N a δ fin) (T) (l : n ≤ N := by omega) : Mod.defect T μ x (x.near n {a}) ≤ δ T := iSup₂_le fun _ k => (h T _ (near_mono le_rfl l k)).1
end

variable (h : IsLinear K)
include h

theorem models_image (j p : ℕ) (l : r + 2 ≤ p + j) : ∃ n C : ℕ, ∀ {G A Λ : Type} [AddCommGroup G] [Ring A] [Ring Λ] {𝒜 : Graded G A} {x : 𝒜.Axes r} (ρ : x.Room R)
    {μ : Gauge Λ} {a δ fin}, Sees x μ n a δ fin → (differential K Λ ρ a (p + 1)).range.Models μ δ fin (hilbert K x μ a p j) C := by
  induction j generalizing p with
  | zero =>
    have := h.finite p l
    exact ⟨0, 0, fun _ _ _ _ _ _ => .small fun T => (Gauge.eq_zero _ (by rintro ⟨_, z, rfl⟩ -; simp [Subsingleton.elim z 0])).trans_le bot_le⟩
  | succ j ih =>
    obtain ⟨n, C, ih⟩ := ih (p + 1) (by omega)
    obtain ⟨B, m, small⟩ := Theta.small_homology K (p + 1)
    refine ⟨n + m + (K.tw (p + 2)).natAbs, 0 + (C + B + B), fun {G A Λ _ _ _ 𝒜 x} ρ μ a δ fin s => ?_⟩
    have le (T) : ((differential K Λ ρ a (p + 2)).app T).range ≤ ((differential K Λ ρ a (p + 1)).app T).ker := fun _ ⟨z, e⟩ => e ▸ Theta.Near.dd K x ⟨_, ρ.const_mem⟩ T (p + 1) a z
    have := (Func.Models.near (Ψ := (differential K Λ ρ a (p + 1)).ker) (K := B) ⟨(Submodule.inclusion <| le ·), fun _ _ => rfl⟩ (by simp [Submodule.ker_inclusion])
      fun T => by rw [Submodule.range_inclusion, μ.top_comap_subtype]; exact (small x ⟨_, ρ.const_mem⟩ μ T a).trans (mul_le_mul_right (s.le T) _)).1 (ih ρ (s.move 0 (b := a)))
    convert Func.Models.right (differential K Λ ρ a (p + 1)).short (.free fun T => (s T _ (mem_near (Set.mem_singleton a) (K.tw (p + 2)))).2) this using 1
    funext T
    simp only [hilbert, sum_range_succ', Pi.sub_apply, sub_eq_neg_add, ← sum_neg_distrib]
    exact congrArg₂ _ (sum_congr rfl fun q _ => by rw [add_right_comm q 1, ← add_assoc q]; ring) (by rw [zero_add]; ring)

theorem exists_like : ∃ (κ : Fin (r + 1) → ℝ) (n : ℕ), ∀ C : ℕ, ∃ B : NNReal, ∀ {G A Λ : Type} [AddCommGroup G] [Ring A] [Ring Λ] {𝒜 : Graded G A} {x : 𝒜.Axes r}
    {μ : Gauge Λ} {a δ fin} {Φ : Fin (r + 1) → Func Λ 𝒜}, Sees x μ n a δ fin → (∀ i, (Φ i).Models μ δ fin (hilbert K x μ (a + i.1 • x.unit) 0 (r + 2)) C) →
    ∃ γ : 𝒜.Mod Λ → ℝ, (∀ T, δ T ≠ ⊤ → |γ T| ≤ B * (δ T).toReal ∧ (fin T → T.len μ a + γ T = ∑ i, κ i * ((Φ i).length T μ).toReal)) ∧
    ∀ {S T U} {φ : Hom S T} {ψ : Hom T U}, (∀ a, Short φ ψ a) → δ S ≠ ⊤ ∧ δ T ≠ ⊤ ∧ δ U ≠ ⊤ →
      γ S - γ T + γ U = ∑ i, κ i * (((Φ i).even μ φ ψ).toReal - ((Φ i).odd μ φ ψ).toReal) := by
  obtain ⟨κ, n, l, inv⟩ := exists_inverse r _ h.rank.ne'
  refine ⟨κ, n + r + 2, fun C => ⟨⟨∑ i, |κ i| * C + ∑ k ∈ range n, |l k|, by positivity⟩, fun {G A Λ _ _ _ 𝒜 x μ a δ fin Φ} s m => ?_⟩⟩
  choose γ like using m
  let b (k : ℕ) := a + (k - (r + 2) : ℤ) • x.unit
  have small {k} (i : k ∈ range n) (T) := (s T (b k) (have := mem_range.1 i; mem_near (Set.mem_singleton a) _ rfl)).1
  refine ⟨fun T => ∑ i, κ i * γ i T + ∑ k ∈ range n, l k * ((-1) ^ (r + 1) * T.euler μ x.form (x.from (b k))), fun T f => ⟨?_, fun g => ?_⟩, fun short f => ?_⟩
  · refine (abs_add_le ..).trans (le_of_le_of_eq (add_le_add ?_ ?_) (add_mul ..).symm) <;> rw [sum_mul] <;> refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun i k => ?_)
    · rw [abs_mul, mul_assoc]; gcongr; exact (like i).le T f
    · rw [abs_mul]; gcongr; simpa using ENNReal.toReal_mono f ((T.euler_le μ).trans (small k T))
  · simp only [((like _).length T f g).2, mul_add, sum_add_distrib]
    rw [add_left_comm, add_comm]; congr 1
    refine Eq.trans (congrArg _ (sum_congr rfl fun k i => ?_)) ((inv (T.len μ) a x.unit).symm.trans (sum_congr rfl fun i _ => congrArg _ (sum_congr rfl fun q k => ?_)))
    · rw [T.euler_eq_fwdDiff μ fun j _ => (s T _ (have := mem_range.1 i; mem_near (Set.mem_singleton a) (k - (r + 2) + j) (by module))).2 g]
    · rw [Nat.add_zero q, h.tw, min_eq_left (mem_range.1 k).le]
  · simp only [((like _).euler short f).2.2.2]
    rw [sum_congr rfl fun k i => congrArg (fun v => l k * ((-1) ^ (r + 1) * v)) (euler_add μ (koszul_sq _) (short <| x.from (b k) ·) (ne_top_of_le_ne_top f.1 (small i _))
      (ne_top_of_le_ne_top f.2.1 (small i _)) (ne_top_of_le_ne_top f.2.2 (small i _)))]
    simp only [mul_add, mul_sub, sum_add_distrib, sum_sub_distrib]; ring

theorem exists_product (w : ℕ) : ∃ κ : Fin (r + 1) → ℝ, ∃ n ≥ w + (K.tw 1).natAbs + (K.tw 2).natAbs, ∀ {G A Λ : Type} [AddCommGroup G] [Ring A] [Ring Λ] {𝒜 : Graded G A}
    {x : 𝒜.Axes r} {ρ : x.Room R} (H : Ends K ρ) {T : 𝒜.Mod Λ}, T.Regular x (x.ball n) → (H.mod T).Regular H.axes (H.axes.ball w) ∧ ∀ μ, T.Finite μ (x.ball n) →
    ∀ a ∈ x.ball w, (H.mod T).length μ a ≠ ⊤ ∧ T.len μ a = ∑ i, κ i * (H.mod T).len μ (a + i.1 • x.unit) := by
  obtain ⟨n, C, m⟩ := models_image h (r + 2) 0 (by simp)
  obtain ⟨κ, k, like⟩ := exists_like h
  obtain ⟨B, like⟩ := like C
  obtain ⟨_, j, flaw⟩ := Theta.exists_koszulInexactness_mod_le_defect K h
  refine ⟨κ, w + (K.tw 1).natAbs + (K.tw 2).natAbs + (n + k + j + r), by omega, fun {G A Λ _ _ _ 𝒜 x ρ} H T u => ?_⟩
  have zero {a} (i : a ∈ x.ball w) (μ q) (_ : q ≤ n + k + j + r) : T.defect μ x (x.near q {a}) = 0 :=
    le_bot_iff.1 (iSup₂_le fun _ k => (u.koszulDefect_eq_zero_of_regular _ (near_subset (Set.singleton_subset_iff.2 i) (by omega) k)).le)
  refine ⟨regular_iff.2 fun a i => by simpa [zero i _ j (by omega)] using flaw H (.strict Λ) T a, fun μ f a i =>
    ⟨ne_top_of_le_ne_top (ENNReal.mul_ne_top (by simp) (f _ (move i _ rfl))) (length_le μ), ?_⟩⟩
  have s : Sees x μ (n + k + j + r) a (defect · μ x _) (Mod.Finite · μ _) := fun _ b k => ⟨koszulInexactness_le_defect μ k, (· b k)⟩
  obtain ⟨γ, e, -⟩ := like (s.move 0 (b := a)) fun i => m ρ (s.move i)
  have := e T (by simp [zero i])
  simp only [zero i _ _ le_rfl, ENNReal.toReal_zero, mul_zero, abs_nonpos_iff] at this
  exact (add_eq_left.2 this.1).symm.trans (this.2 fun _ k => f _ (near_subset (Set.singleton_subset_iff.2 i) (by omega) k))

end Arakelov.Layers.Inner
