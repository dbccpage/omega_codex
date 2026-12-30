import Gln.GaussianModel.Arakelov.InfinitePlaces.ClosureDecomposition
import Gln.GaussianModel.Arakelov.InfinitePlaces.MultiplierClass

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Arakelov.Arch
open Filter Topology GaussianVarieties Setting Ground MulOpposite GaussianFoundations.Laurent
open QuaternionForms (VField 𝒪 Rk)
open Arakelov.Current (Grid half)
open Arakelov.Current.Infinite (Sheaf)
open Arakelov.Current.Infinite.Sheaf (Divides Fan Loose)
open RamanujanBound (copyAlong)
open Fintype (card)
open scoped TensorProduct
variable [Ground] [Plain] [Current.Divisible τ] [Algebra Qbar ℂ] {E T J κ α ω : Type} [VField E] [Fintype J] [DecidableEq J] [Fintype κ] [DecidableEq κ] [Fintype α] [DecidableEq α] [Fintype ω]
  {S : Blocks} [Nonempty S.ι] {𝔓 : Current.Infinite τ germs E} {𝕊 : PlaceSymmetryFamily 𝔓 J} {Q : Grid T S.locus τ} [Q.Fits] {X : RamanujanBound.Variety Qbar} [Embedded X S] {a : ℚ} {ε : ℝ}

theorem divides_root {m : ℕ} {μ : ℚ≥0} {D} {y : Fin (card S.Var + 1) → _} (h : S.locus.IsBase (m • D) (m * ε) y) (p : 0 < ε) (m0 : 0 < m) (μ0 : 0 < μ) (pos : S.locus.Positive D) (ample : ∀ k, 0 < D.1 k)
    (b : (μ * m : ℚ) • D ∈ S.locus.bounded) (t : ∀ k, ↑(root (y k) μ) ∈ S.locus.tame τ) :
    Divides (fun k => ⟨_, t k⟩) ((μ * m : ℚ) • D) ((μ * m : ℚ) * ((card S.Var + 4) * ε)) :=
  ⟨fun k => Locus.Small.mem (by simpa only [mul_smul, Nat.cast_smul_eq_nsmul] using small_root (h.sec k) μ) b, fun {B _} big b ⟨_, f, s, e⟩ => by
    obtain ⟨g, k⟩ := (((eventually_divide h p m0 μ0 (pos.smul (by positivity)) ample big).and (s (μ * m * ε) (by positivity))).mono fun _ h => h.1 _ _ h.2).choice
    exact ⟨fun j => ↑(g · j), fun j => (Locus.Small.of_sec (k.mono fun _ h => by convert h.1 j using 2; ext <;> simp; ring)).mem (add_mem b Locus.const_mem),
      e ▸ (map_sum (Germ.coeRingHom _) ..).symm.trans (Germ.coe_eq.2 (k.mono fun _ h => by simpa [mul_comm] using h.2))⟩⟩

namespace ShiftedFormFamily
variable (𝒦 : ShiftedFormFamily κ X) (K : Heart.Bundle R (card S.Var))

abbrev step (k : κ) (μ : ℚ≥0) : Multiplicative (κ ⊕ Fin (card S.Var + 1) → ℚ≥0) := .ofAdd (Pi.single (.inl k) μ)

abbrev copy : R →ₐ[Qbar] R := ⟨copyAlong evens, fun _ => RamanujanBound.copyAlong_algebraMap _⟩
def bundle (s : Fin (card S.Var + 1) → Rˣ) (h : ∀ j t, Commute (copy t) (s j)) (k : ∀ i j, Commute (s i) (s j)) : Heart.Bundle R (card S.Var) := ⟨K.tw, _, (exists_twist K copy s h k).choose_spec.choose_spec.choose_spec.2.2, K.finite⟩
set_option linter.defProp false in
def twists := exists_twist K copy (fun k => 𝒦.t (step (𝒦.b k) (1 / (𝒦.q * 𝒦.n)))) (fun _ _ => 𝒦.commute_even ..) fun _ _ => (Commute.all ..).map _
abbrev twist : Heart.Bundle R (card S.Var) := ⟨K.tw, _, (𝒦.twists K).choose_spec.choose_spec.choose_spec.2.2, K.finite⟩

theorem twist_congr (ℒ : ShiftedFormFamily κ X) (h : (fun k => 𝒦.t (step (𝒦.b k) (1 / (𝒦.q * 𝒦.n)))) = fun k => ℒ.t (step (ℒ.b k) (1 / (ℒ.q * ℒ.n)))) : 𝒦.twist K = ℒ.twist K :=
  have k {s t a b c d} (e : s = t) : bundle K s a b = bundle K t c d := by subst e; rfl
  k (a := fun _ _ => 𝒦.commute_even ..) (b := fun _ _ => (Commute.all ..).map _) (c := fun _ _ => ℒ.commute_even ..) (d := fun _ _ => (Commute.all ..).map _) h

variable (𝕊) in
abbrev axis (j k) := 𝒦.form 𝕊 j (𝒦.b k) (1 / (𝒦.q * 𝒦.n))

variable {K}

theorem isLinear_twist (h : Theta.IsLinear K) : Theta.IsLinear (𝒦.twist K) := ⟨h.1, h.2, h.3⟩

theorem mono_mul (k μ j v) : 𝒦.mono 𝕊 Q k μ j * v = (𝔓.space Q.sample).form (𝒦.form 𝕊 j k μ) (𝔓.consts disjointEmbedding (op (𝒦.t (step k μ)).1) • v) := mul_assoc ..

theorem diff_eq (p v j) : (apply (𝒦.rep α 𝕊 Q) (diff K p) v · j) = (𝔓.host α Q).space.diff disjointEmbedding (𝒦.axis 𝕊 j) (𝒦.twist K) p (v · j) := by
  obtain ⟨-, -, const, var, -⟩ := (𝒦.twists K).choose_spec
  suffices ∀ f v, 𝒦.rep α 𝕊 Q (op (Theta.eval ((axes _).tensor R) (Theta.Core.fresh R (roots _)).ring f)) v j = (𝔓.host α Q).space.toric disjointEmbedding (𝒦.axis 𝕊 j) ((𝒦.twists K).choose f) (v j) from
    funext fun k => by rw [apply_eq, Current.Infinite.Space.diff_apply, Finset.sum_apply]; exact Finset.sum_congr rfl fun _ _ => this ..
  generalize (𝒦.twists K).choose = θ at const var
  intro f v
  induction f using Current.Infinite.Space.toric_induction with
  | const t => rw [const, Current.Infinite.Space.toric_const, Theta.eval_const]; exact funext fun _ => congr(($(𝒦.hom_const 𝕊 Q t)).unop j * _)
  | add _ _ a b => simp only [map_add, op_add, LinearMap.add_apply, Pi.add_apply, Current.Infinite.Space.toric_add, a, b]
  | mul f k h =>
    have mul (f g v) : (𝔓.host α Q).space.toric disjointEmbedding (𝒦.axis 𝕊 j) (f * g) v = (𝔓.host α Q).space.toric disjointEmbedding (𝒦.axis 𝕊 j) g ((𝔓.host α Q).space.toric disjointEmbedding (𝒦.axis 𝕊 j) f v) := by
      simp [Current.Infinite.Space.toric]
    rw [map_mul θ, var, ← mul_one (𝒦.t _).1, ← one_mul (MvPolynomial.X k), ← Algebra.TensorProduct.tmul_mul_tmul, ← mul_assoc, Current.Infinite.Space.toric_mul, mul, Current.Infinite.Space.toric_const,
      ← h, one_mul, map_mul, op_mul, map_mul, Theta.eval_axis]
    exact funext fun _ => .trans congr(($(𝒦.hom_root 𝕊 Q k 1)).unop j * _) (𝒦.mono_mul ..)

variable {𝒦} {mark : ω → J → S.Mark} {row : ω → α → F} {w n : ℕ} {o : ℚ} (𝒞 : Closure (𝒦.rep α 𝕊 Q) (𝒦.whole 𝕊 Q mark row) K w n o) {j : J} {q : ℕ+} (ratio : 𝒦.q = 𝕊.q j * q)

theorem map_mono (k μ) : ((part 𝒞 j a).map (flat E T α _).toLinearMap).map ((LinearMap.mulLeft _ (𝒦.mono 𝕊 Q k μ j)).compLeft _) =
    ((part 𝒞 j a).map (((𝔓.host α Q).pi _).space.form (𝒦.form 𝕊 j k μ))).map (flat E T α _).toLinearMap := by
  simp only [← Submodule.map_comp]
  refine le_antisymm (fun _ ⟨x, m, e⟩ => ⟨_, shift_mem 𝒞 m (step k μ), e ▸ funext fun _ => (𝒦.mono_mul ..).symm⟩) fun _ ⟨x, m, e⟩ =>
    ⟨_, inv_mem 𝒞 m (step k μ), e ▸ funext fun _ => (𝒦.mono_mul ..).trans (congrArg _ ((smul_smul ..).trans (by simp [← map_mul, ← op_mul, -map_units_inv])))⟩

theorem root_mem {x} (m : x ∈ part 𝒞 j a) (k) (μ : ℚ≥0) : ((𝔓.host α Q).pi _).space.form (𝒦.form 𝕊 j (𝒦.b k) (μ / (𝒦.q * 𝒦.n))) x ∈ part 𝒞 j (a + μ) := by
  refine (Submodule.map_le_map_iff_of_injective (flat E T α _).injective ..).1 ((map_mono 𝒞 ..).ge.trans ?_) ⟨x, m, rfl⟩
  rintro _ ⟨_, ⟨_, ⟨v, m, rfl⟩, rfl⟩, rfl⟩
  exact ⟨_, ⟨_, 𝒞.stable (single_mem (weight_single k μ) 1) _ _ m, rfl⟩, funext fun _ => congr(($(𝒦.hom_root 𝕊 Q k μ)).unop j * _)⟩

theorem exact_part (h : |a - o| ≤ n) : Current.IsExact (((𝔓.host α Q).pi _).space.form <| 𝒦.axis 𝕊 j ·) (part 𝒞 j) 1 a := Current.isExact_iff.2 fun c m z => by
  let s (V : Finset _) := ∏ k ∈ V, step (S := S) (𝒦.b k) (1 / (𝒦.q * 𝒦.n))
  have back (u : Rˣ) (x : K.cx.V 1 → α → T → E) : 𝔓.consts disjointEmbedding (op u⁻¹.1) • 𝔓.consts disjointEmbedding (op u.1) • x = x := by simp [smul_smul, ← map_mul, ← op_mul, -map_units_inv]
  have eq (b : _ → K.cx.V 1 → J → α → T → E) (V) : Jets.kos (((𝔓.host α Q).pi _).space.form <| 𝒦.axis 𝕊 j ·) (fun V => 𝔓.consts disjointEmbedding (op (𝒦.t (s V))⁻¹.1) • (b V · j)) V =
      𝔓.consts disjointEmbedding (op (𝒦.t (s V))⁻¹.1) • (Jets.kos (Arch.axis (𝒦.rep α 𝕊 Q) · |>.compLeft _) b V · j) := by
    funext i x; simp only [Jets.kos_apply, Finset.sum_apply, Pi.smul_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k m => .trans (congrArg _ ?_) (smul_comm ..)
    change (𝔓.space Q.sample).form _ (𝔓.consts disjointEmbedding _ • b _ i j x) = 𝔓.consts disjointEmbedding _ • ((𝒦.hom 𝕊 Q (.single (Pi.single k 1) 1 ⊗ₜ 1)).unop j * b _ i j x)
    erw [hom_root, mono_mul, (𝔓.space _).comm, (𝔓.space _).comm, smul_smul, ← map_mul (𝔓.consts disjointEmbedding), ← op_mul, ← Units.val_mul]
    simp only [s, ← Finset.prod_erase_mul V _ m, map_mul 𝒦.t, mul_inv_rev, mul_inv_cancel_left]; rfl
  have same (V) : 𝔓.consts disjointEmbedding (op (𝒦.t (s V))⁻¹.1) • (fun i => (Pi.single j ((𝔓.consts disjointEmbedding (op (𝒦.t (s V)).1) • c V) i) : J → _) j) = c V := by simpa only [Pi.single_eq_same] using back ..
  obtain ⟨b, i, e⟩ := Current.isExact_iff.1 (𝒞.exact h) _ (fun V t => (mem_part 𝒞).1 (shift_mem 𝒞 (m V t) (s V))) <| funext₃ fun V i k => by
    obtain rfl | n := eq_or_ne k j; swap; funext _; simp [Jets.kos_apply, rep_apply, n]
    have := congrArg (𝔓.consts disjointEmbedding (op (𝒦.t (s V))⁻¹⁻¹.1) • ·) ((eq _ V).symm.trans (by rw [funext same, z]))
    exact congrFun (((back ..).symm.trans this).trans (smul_zero _)) i
  exact ⟨_, fun V t => inv_mem 𝒞 ⟨_, i V t, rfl⟩ (s V), funext fun V => (eq b V).trans (e ▸ same V)⟩

variable (loose : Loose (𝔓.host α Q) (𝒦.axis 𝕊 j) ((q : ℚ)⁻¹ • 1))

variable (K) in
abbrev theta (W : Problem S F α) := Sheaf.theta (fixed_siteEmbedding_sheaf (𝔓 := 𝔓) Q W) (disjoint_range_siteEmbedding_half 0) loose.mem (𝒦.twist K)

include ratio

set_option maxHeartbeats 400000 in
theorem part_le {x} (h : x ∈ part 𝒞 j a) : x ∈ (theta K loose (.range fun w => (mark w j, 𝕊.act j ∘ row w))).obj ((a / q) • .unit) := by
  obtain ⟨v, m, rfl⟩ := h
  have z := 𝒦.diff_eq (𝕊 := 𝕊) (Q := Q) 0 v j; rw [(𝒞.le v m).2] at z
  refine ⟨fun k _ => ?_, z.symm⟩
  have := (iSup_const_le (a := (twin 𝕊 Q mark row j).obj _)) ((𝒞.le v m).1 k j trivial)
  exact (twin 𝕊 Q mark row j).cast this (by ext <;> simp [ratio]; field_simp)

set_option maxHeartbeats 600000 in
theorem exists_fan {N : ℕ} (wide : q * (N + card S.Var) ≤ n) (pos : 0 < ε) (base : S.locus.IsBase ((𝒦.n : ℕ) • .unit) (𝒦.n * ε) fun k => conjugate X (𝕊.gal j) (𝒦.g (𝒦.b k))) :
    ∃ 𝒩 : Fan ((theta K loose (.range fun w => (mark w j, 𝕊.act j ∘ row w))).shift ((o / q) • 1)) q N ((card S.Var + 4) * ε), ∀ a, 𝒩.obj a = part 𝒞 j (o + q * a) := by
  refine ⟨⟨fun a => part (K := K) 𝒞 j (o + q * a), 𝒦.axis 𝕊 j, fun k => Graded.cast (loose.mem k) (Current.Infinite.ray_eq _).symm, fun a x m => ?_,
    fun c a x m => ?_, fun η p => ?_, fun {a} _ ⟨v, m, e⟩ => ?_, fun {a} l => ?_⟩, fun _ => rfl⟩
  · have := part_le 𝒞 ratio loose m
    rw [Sheaf.shift_obj]; exact Sheaf.cast _ this (by ext <;> simp; field_simp; ring)
  · have k (y) : Commute (copyAlong (half 0) c.unop) (copyAlong disjointEmbedding y) := Apart.commute ⟨_, RamanujanBound.lies_copyAlong .., (RamanujanBound.lies_copyAlong ..).mono (disjoint_range_siteEmbedding_half 0).subset_compl_right⟩
    exact const_mem 𝒞 m (twin ..).fixed (fun _ => k _) fun _ => k _
  · lift η to ℚ≥0 using p.le
    have e : (𝕊.q j * (q * η / (𝒦.q * 𝒦.n)) : ℚ≥0) * 𝒦.n = (η : ℚ) := by simp [ratio]; field_simp
    refine ⟨fun k => 𝒦.form 𝕊 j (𝒦.b k) (q * η / (𝒦.q * 𝒦.n)), e ▸ divides_root base pos 𝒦.n.pos (by norm_cast at p; positivity) .unit (fun _ => one_pos) Sheaf.ray_mem _, fun k a x m => ?_⟩
    simpa [mul_add, add_assoc] using root_mem 𝒞 m k (q * η)
  · filter_upwards [((continuous_const_mul (q : ℚ)).tendsto' 0 0 (mul_zero _)).inf (Set.MapsTo.tendsto (s := .Ici 0) (t := .Ici 0) fun _ => by simp) |>.eventually (eventually_mem 𝒞 m j)] with d h f i
    rw [mul_add, ← add_assoc, ← e]
    exact (mem_part 𝒞).2 (h (𝔓.act Q.sample f) (𝒦.commute_hom 𝕊 Q (fun _ => commute_coef ..) fun _ _ => 𝒦.act_mono 𝕊 Q f.2 ..) fun D v m =>
      (twin ..).cast ((twin ..).stable.mem i D v m) (by congr 2; simp [ratio]; field_simp))
  have := exact_part 𝒞 (j := j) (a := o + q * a) (by grw [add_sub_cancel_left, abs_mul, l, ← wide]; simp)
  rw [Current.IsExact, ← Current.koszulHomologySize_congr _ (L := fun a => part 𝒞 j (o + q * a)) (u := (q : ℚ)⁻¹) (a := a) fun _ _ => congrArg (part 𝒞 j) (by simp; field_simp; ring)] at this
  exact this

set_option maxHeartbeats 600000 in
include loose in
theorem rk_part {W} (le : (𝔓.sheaf Q W).obj ≤ (twin 𝕊 Q mark row j).obj) (h : |a - o| ≤ n) (pos : 0 < a + K.tw 2 - w) (good : (𝔓.sheaf Q W).Good (((a + K.tw 2 - (card S.Var + 1) * w) / q) • 1)) :
    Rk ((Current.Infinite.Space.rows (𝒦.twist K) ((q : ℚ)⁻¹ • 1, 0) (𝔓.sheaf Q W).obj 2 ((a / q) • 1, 0)).map ((𝔓.host α Q).space.diff disjointEmbedding (𝒦.axis 𝕊 j) (𝒦.twist K) 1)) (part (K := K) 𝒞 j a) = 0 := by
  refine bot_unique ((Rk.mono_left (Submodule.map_le_iff_le_comap.2 fun v m => Finset.univ_sum_single v ▸ sum_mem fun i _ => ?_)).trans (Rk.closure_self _).le)
  refine (Rk.closed_closure (part 𝒞 j a)).comap ((𝔓.host α Q).space.diff disjointEmbedding (𝒦.axis 𝕊 j) (𝒦.twist K) 1 ∘ₗ .single _ _ i) (bot_unique ((Rk.anti_right (iSup_le fun k => Submodule.map_le_iff_le_comap.2 fun x m => ?_)).trans
    (loose.dense (a := ((a + K.tw 2 - w) / q) • 1) w (by convert good; ext; simp; ring)).le)) ((𝔓.sheaf Q W).cast (m i trivial) (by ext <;> simp [twist]; ring))
  have pow (w : ℕ) (v) : (Arch.axis (𝒦.rep α 𝕊 Q) k ^ w) v j = (𝔓.host α Q).space.form (𝒦.axis 𝕊 j k ^ w) (𝔓.consts disjointEmbedding (op (𝒦.t (step (𝒦.b k) (1 / (𝒦.q * 𝒦.n)) ^ w)).1) • v j) := by
    induction w generalizing v with
    | zero => simp
    | succ w h =>
      rw [pow_succ, Module.End.mul_apply, h, show Arch.axis (𝒦.rep α 𝕊 Q) k v j = (𝔓.host α Q).space.form (𝒦.axis 𝕊 j k) (𝔓.consts disjointEmbedding (op (𝒦.t (step (𝒦.b k) (1 / (𝒦.q * 𝒦.n)))).1) • v j) from
        funext fun _ => .trans congr(($(𝒦.hom_root 𝕊 Q k 1)).unop j * _) (𝒦.mono_mul ..), pow_succ (𝒦.axis ..), pow_succ' (step _ _)]
      erw [← (𝔓.host α Q).space.comm]; simp only [map_mul, Units.val_mul, op_mul, mul_smul]; rfl
  refine Rk.le_closure _ ⟨_, 𝒞.cover h k (Pi.single i (Pi.single j (𝔓.consts disjointEmbedding (op (𝒦.t (step (𝒦.b k) (1 / (𝒦.q * 𝒦.n)) ^ w))⁻¹.1) • x))) fun i' j' _ => ?_, (𝒦.diff_eq 1 _ j).trans (congrArg _ (funext fun i' => (pow ..).trans ?_))⟩
  · by_cases e : i' = i; swap; simp [e]
    obtain rfl | n := eq_or_ne j' j; swap; simp [e, n]
    simp only [e, Pi.single_eq_same, pos, iSup_true]; exact (twin ..).cast (fixed_siteEmbedding_sheaf Q _ _ _ _ (le _ m)) (by ext <;> simp [ratio]; field_simp)
  obtain rfl | n := eq_or_ne i' i; swap; simp [n]
  simp only [Pi.single_eq_same, smul_smul, ← map_mul, ← op_mul, Units.inv_mul]; simp

end ShiftedFormFamily
end Arakelov.Arch
