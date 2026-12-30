import Gln.GaussianModel.Arakelov.Currents.CycleModels.MultiplierBounds
import Gln.GaussianModel.Arakelov.Currents.CycleModels.LatticeVolumes

noncomputable section
namespace Arakelov.Locus
open Finset hiding slice
open Filter Function MulOpposite Arakelov.Graded QuaternionForms Current
open GaussianVarieties (Qbar)
open scoped ENNReal
variable {σ ι A B R E : Type} [Fintype σ] [Fintype ι] [DecidableEq ι] [Nonempty ι] [CommRing A] [Algebra ℂ A] [Ring B] [Ring R] [Algebra Qbar R] [VField E] {Y : Locus σ ι A}
  {τ : Maass.Scale} {ℬ : Graded (MetrisedLineBundle σ ι) B} {r w : ℕ} {x : ℬ.Axes r} {S T U : ℬ.Mod (𝒪 E)ᵐᵒᵖ} {a b : MetrisedLineBundle σ ι} {t δ : ℝ} {f : (σ → ℂ) → ℝ} {φ : Y.ScalarPowerAction R E τ x}

variable (T x a) in
def koszulHomologyGeneratorCount := share (T.koszul x.form (x.from a)).ker (T.koszul x.form (x.from a)).range

namespace ScalarPowerAction

variable (φ) in
include φ in
theorem units (k : ℤ) : k • x.unit = (fun _ => (k : ℚ), 0) := by rw [φ.unit]; bundles

variable (φ) in
include φ in
theorem shift_mem (m : a ∈ Y.bounded) (k : ℤ) : a + k • x.unit ∈ Y.bounded := add_mem m (φ.units k ▸ degree_mem _)

variable (φ) in
include φ in
theorem from_mem (m : a ∈ Y.bounded) (V) : x.from a V ∈ Y.bounded := add_mem m (nsmul_mem (φ.unit ▸ unit_mem) _)

theorem IsLattice.koszulDefect_slice_le (h : φ.IsLattice T) (p : Y.Below a b) (q : Y.Below b (a + .const t)) (l : 0 ≤ t) {e} (k : a + e = b) (one : 1 ∈ ℬ.deg e) :
    (slice T one).koszulDefect Len x b ≤ .ofReal t * (koszulHomologyGeneratorCount x T a + koszulHomologyGeneratorCount x T b) := by
  have up {a b} (p : Y.Below a b) V : Y.Below (x.from a V) (x.from b V) :=
    ⟨φ.from_mem p.1 V, φ.from_mem p.2 V, by simp [p.3], by simpa using p.4⟩
  let I := LinearMap.piMap fun V => T.act (x.from a V) (x.from b V) 1
  let G := LinearMap.piMap fun V => (Mod.mul T 1 one).range.proj (x.from b V)
  have ker : G.ker = I.range := by
    have e {c V} (k : c = x.from a V) : (T.act c (x.from b V) 1).range = (T.act (x.from a V) _ 1).range := by rw [k]
    ext z
    exact funext_iff.trans ((forall_congr' fun V => (Submodule.Quotient.mk_eq_zero _).trans (SetLike.ext_iff.1 (e (by rw [← k]; degrees)) _)).trans
      (Classical.skolem.trans (exists_congr fun _ => funext_iff.symm)))
  have c z : I (T.koszul x.form _ z) = T.koszul x.form _ (I z) := funext fun V => by
    simp only [I, LinearMap.coe_piMap, Pi.map_apply, Mod.koszul_apply, map_sum, map_zsmul]
    refine sum_congr rfl fun j m => ?_
    rw [T.act_act (x.maps j (Theta.from_erase x m)) (φ.one_mem (up p _)), T.act_act (φ.one_mem (up p _)) (x.maps j (Theta.from_erase x m)), mul_one, one_mul]
  have c' z : G (T.koszul x.form _ z) = (slice T one).koszul x.form _ (G z) := funext ((Mod.mul T 1 one).range.proj.koszul z)
  have inj : Injective I := .piMap fun V => h.injective (up p V)
  set d := T.koszul x.form (x.from b)
  refine (Len.le_of_onto G (X' := I.range.comap d) (Y' := I.range ⊔ d.range) (fun m z => ?_) ?_).trans ((Len_le_mul_share (s := t) (le_sup_of_le_left fun z m => ?_)).trans ?_)
  · obtain ⟨m, rfl : G m = _⟩ := Surjective.piMap (fun _ => Submodule.mkQ_surjective _) m
    exact ⟨m, ker.le ((c' m).trans z), rfl⟩
  · exact sup_le (b := d.range) (c := Submodule.comap G (LinearMap.range _)) (ker.ge.trans G.ker_le_comap) fun _ ⟨y, e⟩ => ⟨_, (c' y).symm.trans (congrArg G e)⟩
  · obtain ⟨z, -, rfl⟩ := (φ.within l).mem_mulϖ.1 m
    exact ⟨fun V => T.act _ _ (φ.ring (varpi A τ t)) (z V), funext fun V =>
      (T.act_act (φ.varpi_mem (add_right_comm a _ (#V • x.unit) ▸ up q V)) (φ.one_mem (up p V)) _).trans (by simp [h.scalar _ l])⟩
  grw [share_triangle _ (I.range ⊔ d.ker)]
  refine mul_le_mul' le_rfl (add_le_add ?_ (share_sup_le.trans (by rw [share_eq_zero (Len.eq_zero le_sup_left), zero_add]; exact share_mono le_rfl le_sup_right)))
  refine le_trans (le_trans ?_ (share_comap_le d _ _)) (share_map_le I)
  refine share_mono (fun z ⟨y, e⟩ => ⟨y, inj (by rw [c, e, map_zero]; exact T.koszul_sq _), e⟩) ?_
  rintro z ⟨_, ⟨y, rfl⟩, e⟩
  exact Submodule.mem_sup.2 ⟨_, ⟨y, rfl⟩, z - I y, by simp [← e, c], by simp⟩

variable (φ w) in
structure Round where
  {K : GaussianVarieties.Heart.Bundle R r}
  {low N : ℕ}
  linear : Theta.IsLinear K
  closure : Theta.Closure K φ.room (𝒪 E)ᵐᵒᵖ w low N
  κ : Fin (r + 1) → ℝ
  n : ℕ
  C : ℝ
  nonneg : 0 ≤ C
  bounds (μ : Gauge (𝒪 E)ᵐᵒᵖ) (T : ℬ.Mod (𝒪 E)ᵐᵒᵖ) (a : MetrisedLineBundle σ ι) (δ : ℝ) : 0 ≤ δ →
    (∀ k : ℤ, |k| ≤ n → T.koszulDefect μ x (a + k • x.unit) ≤ .ofReal δ ∧ T.length μ (a + k • x.unit) ≠ ⊤) → Bounds K φ.room low κ μ T a (C * δ)

instance [Theta.Multipliers R] : Nonempty (φ.Round w) := by
  obtain ⟨K, low, N, lin, h⟩ := Theta.exists_closure R r w
  obtain ⟨κ, n, C, l, k⟩ := exists_bounds lin low
  exact ⟨lin, (h x φ.room _ φ.regular).some, κ, n, C, l, k _⟩

theorem IsLattice.volume_degree (h : φ.IsLattice T) (a) : volume T (a, 0) = 0 :=
  (tendsto_nhds_of_eventually_eq ((eventually_ge_atTop 0).mono fun _ l => sub_eq_zero.2 (h.toReal_gap_const (degree_mem a) l))).limUnder_eq

namespace Round
variable (ρ : φ.Round w)

abbrev obj (T : ℬ.Mod (𝒪 E)ᵐᵒᵖ) := (ρ.closure.sub T).mod

def map (g : S.Hom T) : (ρ.obj S).Hom (ρ.obj T) :=
  (ρ.closure.sub T).lift (.comp (.pi fun i => (g.comap φ.room.map (Theta.term x ρ.K · 1 i) _).comp (.eval _ i)) (Mod.Sub.incl _)) fun _ m => ρ.closure.natural g m.2

theorem map_injective {g : S.Hom T} (h : ∀ a, Injective (g a)) (a) : Injective (ρ.map g a) := fun _ _ e => Subtype.ext (funext fun i => h _ congr(($e).1 i))

theorem isLattice (h : φ.IsLattice T) : φ.IsLattice (ρ.obj T) := .mod (.pi fun _ => h.copy (φ.units _ ▸ degree_mem _)) _

def mean (T : ℬ.Mod (𝒪 E)ᵐᵒᵖ) (a : MetrisedLineBundle σ ι) : ℝ := ∑ i, ρ.κ i * volume (ρ.obj T) (a + (i : ℤ) • x.unit)

theorem rank_bounds (h : φ.IsLattice T) (m : a ∈ Y.bounded) (l : 0 ≤ δ) (small : ∀ k : ℤ, |k| ≤ ρ.n → T.koszulDefect Rk x (a + k • x.unit) ≤ .ofReal δ) :
    Bounds ρ.K φ.room ρ.low ρ.κ Rk T a (ρ.C * δ) := ρ.bounds _ _ _ _ l fun k i => ⟨small k i, (h.embeds _ (φ.shift_mem m k)).rk_ne_top _ _⟩

theorem rank_near (h : φ.IsLattice T) (free : Theta.TorsionFree x T (x.ball ρ.N)) (m : a ∈ x.ball (w + r + 1)) (k : Bounds ρ.K φ.room ρ.low ρ.κ Rk T a δ) :
    |(ρ.obj T).len Rk a - mix ρ.K x.unit (T.len Rk) a| ≤ δ := by
  have fin := ((ρ.isLattice h).embeds a ⟨_, (φ.ball_eq _).le m⟩).rk_ne_top ⊤ ⊥
  rw [Mod.len, Mod.Sub.length_mod, abs_sub_le_iff]
  constructor <;> linarith [k.upper (ρ.closure.le_ker free a m), k.lower,
    ENNReal.toReal_mono ((Rk.top_bot_subtype _).symm.trans_ne fin) (Rk.mono_left (X := covered ρ.K φ.room ρ.low T a) (ρ.closure.cover_le T a))]

theorem exists_near (l : 0 ≤ t) : ∃ C, ∀ {T f δ}, φ.IsLattice T → Theta.TorsionFree x T (x.ball ρ.N) → Y.Below 0 (0, f) → Y.Below (0, f) (.const t) → 0 ≤ δ →
    (∀ e ∈ ({0, (0, f), .const t} : Set (MetrisedLineBundle σ ι)), ∀ k ∈ Icc (-(ρ.n + r) : ℤ) (ρ.n + r), koszulHomologyGeneratorCount x T (e + k • x.unit) ≤ .ofReal δ) → |ρ.mean T (0, f) - volume T (0, f)| ≤ C * δ := by
  refine ⟨(∑ i, |ρ.κ i| + 1) * (3 * ρ.C * t), fun {T f δ} h free p q pos small => ?_⟩
  have up {a b} (p : Y.Below a b) (k : ℤ) : Y.Below (a + k • x.unit) (b + k • x.unit) := ⟨φ.shift_mem p.1 k, φ.shift_mem p.2 k, by simp [p.3], by simpa using p.4⟩
  have small {e} (m : e ∈ ({0, (0, f), .const t} : Set (MetrisedLineBundle σ ι))) (i : Fin (r + 1)) (k : ℤ) (l : |k| ≤ ρ.n) : koszulHomologyGeneratorCount x T (e + (i : ℤ) • x.unit + k • x.unit) ≤ .ofReal δ := by
    rw [add_assoc, ← add_smul]; exact small e m _ (by rw [abs_le] at l; simp only [mem_Icc]; omega)
  have layer {a b} (p : Y.Below a b) (q : Y.Below b (a + .const t)) (s : ∀ k : ℤ, |k| ≤ ρ.n → koszulHomologyGeneratorCount x T (a + k • x.unit) ≤ .ofReal δ)
      (s' : ∀ k : ℤ, |k| ≤ ρ.n → koszulHomologyGeneratorCount x T (b + k • x.unit) ≤ .ofReal δ) : letI m := mix ρ.K x.unit (volume T)
      m b - m a ≤ volume (ρ.obj T) b - volume (ρ.obj T) a + ρ.C * (t * (δ + δ)) ∧
        |∑ i, ρ.κ i * (m (b + (i : ℤ) • x.unit) - m (a + (i : ℤ) • x.unit)) - (volume T b - volume T a)| ≤ ρ.C * (t * (δ + δ)) := by
    have H := ρ.bounds Len (slice T (φ.one_mem p)) b (t * (δ + δ)) (by positivity) fun k i => ⟨by
      grw [h.koszulDefect_slice_le (up p k) (add_right_comm a _ (k • x.unit) ▸ up q k) l (by abel), s k i, s' k i, ENNReal.ofReal_mul l, ENNReal.ofReal_add pos pos],
      (length_slice _ (by abel)).trans_ne (h.gap_ne_top (up p k))⟩
    have len {c d} (k : Y.Below c d) (e : c + (b - a) = d) : (slice T (φ.one_mem p)).len Len d = volume T d - volume T c := by rw [h.volume_sub k, Mod.len, length_slice _ e]
    have eq {c d} (k : Y.Below c d) (e : c + (b - a) = d) : mix ρ.K x.unit ((slice T (φ.one_mem p)).len Len) d = mix ρ.K x.unit (volume T) d - mix ρ.K x.unit (volume T) c := by
      simp only [mix, fun j => len (up k j) (by rw [← e]; abel), mul_sub, sum_sub_distrib]
    refine ⟨?_, by simpa only [← natCast_zsmul x.unit, fun j => eq (up p j) (by abel), len p (by abel)] using H.inverse⟩
    grw [← eq p (by abel), H.lower, (ρ.isLattice h).volume_sub p, add_le_add_iff_right]
    refine ENNReal.toReal_mono ((ρ.isLattice h).gap_ne_top p) (Len.le_of_onto (Submodule.subtype _ ∘ₗ ρ.map (Mod.mul T 1 (φ.one_mem p)).range.proj b) ?_ ?_)
    · rintro _ ⟨y, rfl⟩
      obtain ⟨y, rfl⟩ := Surjective.piMap (fun _ => Submodule.mkQ_surjective _) y
      exact ⟨⟨_, ρ.closure.cover_le T b ⟨y, rfl⟩⟩, trivial, funext fun _ => Theta.hom_mat (Mod.Sub.proj _) ..⟩
    · rintro _ ⟨y, rfl⟩
      refine funext fun i => (Submodule.Quotient.mk_eq_zero _).2 ⟨T.act _ _ 1 (y.1 i), (T.act_act_one (by simp only [Theta.term]; abel) _).trans ?_⟩
      change _ = (T.comap φ.room.map (Theta.term x ρ.K · 1 i)).act a b 1 (y.1 i); simp [φ.one_mem p]
  have p' : Y.Below (0, f) (0 + .const t) := by rwa [zero_add]
  have q' : Y.Below (.const t) ((0, f) + MetrisedLineBundle.const t) := ⟨const_mem, add_mem p.2 const_mem, by simp, by simpa using p.4⟩
  have zero {T} (h : φ.IsLattice T) (k : ℤ) : volume T (0 + k • x.unit) = 0 := by rw [zero_add, φ.units, h.volume_degree]
  have C0 := mul_nonneg ρ.nonneg (mul_nonneg l pos)
  have one (i : Fin (r + 1)) : |volume (ρ.obj T) ((0, f) + (i : ℤ) • x.unit) -
      (mix ρ.K x.unit (volume T) ((0, f) + (i : ℤ) • x.unit) - mix ρ.K x.unit (volume T) (0 + (i : ℤ) • x.unit))| ≤ 3 * ρ.C * t * δ := by
    have m := φ.shift_mem (zero_mem Y.bounded) i
    have a := (layer (up p i) (add_right_comm 0 _ ((i : ℤ) • x.unit) ▸ up p' i) (small (by simp) i) (small (by simp) i)).1
    have b := (layer (up q i) (add_right_comm (0, f) _ ((i : ℤ) • x.unit) ▸ up q' i) (small (by simp) i) (small (by simp) i)).1
    have c := ρ.rank_near h free (by rw [zero_add]; exact x.zsmul_mem_window _) (ρ.rank_bounds h m pos fun k l => Rk_le_share.trans (small (by simp) i k l))
    have const {T a} (h : φ.IsLattice T) (m : a ∈ Y.bounded) : volume T (a + .const t) = volume T a + t * T.len Rk a := by rw [h.volume_const m, Mod.len, h.rk_eq m (degree_mem _) rfl]; rfl
    rw [show MetrisedLineBundle.const t + (i : ℤ) • x.unit = 0 + (i : ℤ) • x.unit + .const t by abel, const (ρ.isLattice h) m,
      show mix _ _ _ (_ + MetrisedLineBundle.const t) = mix ρ.K x.unit (volume T) (0 + (i : ℤ) • x.unit) + t * mix ρ.K x.unit (T.len Rk) (0 + (i : ℤ) • x.unit) by
        simp only [mix, add_right_comm _ (MetrisedLineBundle.const t), const h (φ.shift_mem m _), mul_add, sum_add_distrib, mul_sum, mul_left_comm t]] at b
    rw [zero (ρ.isLattice h)] at a b
    exact abs_le.2 ⟨by linarith, by nlinarith [le_of_abs_le c]⟩
  have inv := (layer p p' (by simpa using small (e := 0) (by simp) 0) (by simpa using small (e := (0, f)) (by simp) 0)).2
  have sum := norm_sum_le_of_le univ fun i _ => norm_mul_le_of_le (le_refl ‖ρ.κ i‖) (one i)
  rw [show volume T 0 = 0 from h.volume_degree 0] at inv
  simp only [Real.norm_eq_abs, ← sum_mul, mul_sub (ρ.κ _) (volume ..), sum_sub_distrib, mean, abs_le] at sum inv ⊢
  constructor <;> linarith

end Round
end ScalarPowerAction
end Arakelov.Locus
