import Gln.GaussianModel.FiniteCovers.Algebraicity.Packing.PowerErrorCount
import Gln.GaussianModel.FiniteCovers.Algebraicity.Noise.Layer
import Gln.GaussianModel.FiniteCovers.Algebraicity.Noise.BoxesClassicalNoises
import Gln.GaussianModel.FiniteCovers.Algebraicity.TameNumbers.Main
open scoped FiniteCoverTheory.Flags

noncomputable section
namespace FiniteCoverTheory.DivisibilityMarkings
open Shtuka₂ Shtuka₂.Count FiniteCoverTheory.Flags Filter

variable {I : Index} {φ ψ : Fibre I} {A : FinAb I}

def Fibre.State.HasVectors (Z : φ.State A) (t ζ c : I.K) : Prop := ∃ Ξ : ∀ i, Finset (A i), (∀ i, (Ξ i).Nonempty) ∧
  I.IsTameRepresentative (fun i => Real.log (Ξ i).card / I.U i) c ∧ ∀ x, (∀ᶠ i in I.𝒰, x i ∈ Ξ i) → t • φ.ray x ζ ≤ Z

namespace Packing
open DivisibilityMarkings.Fibre

theorem isCells {q : ∀ i, Setoid (A i)} {r : I → ℕ} (h : ∀ i, IsCell (q i) (r i)) (tame : I.Tame fun i => r i) : IsCells q := by
  refine ⟨fun i => (h i).isReading_of_isCell, fun i => 5 ^ r i, by simpa using (tame.mul (I.tame_const (Real.log 5))).div_U, fun i y => ?_⟩
  obtain ⟨D⟩ := h i 1
  refine le_trans (Set.ncard_le_ncard (Set.image_mono ?_)) (D.few y)
  rintro _ ⟨_, ⟨_, rfl, _, ⟨a, a', k, rfl⟩, rfl⟩, _, ⟨b, b', l, rfl⟩, rfl⟩
  obtain ⟨e, e', l⟩ := D.diff _ _ l
  exact ⟨a, a', e, e', k, by rw [l]⟩

section
variable {N S : System} {α : Type} [Fintype α] {μ : α → ℝ} {Ψ : Rule N S α} (h : IsMean μ Ψ) {Ω : Type} [Finite Ω] [Nonempty Ω]
include h

theorem exists_dist_le (C C' : α → N.Flag Ω) : ∃ a, dist (Ψ Ω C) (Ψ Ω C') ≤ dist (C a) (C' a) := by
  obtain ⟨a, -, k⟩ := Finset.exists_max_image _ (fun a => dist (C a) (C' a))
    (Finset.nonempty_of_sum_ne_zero (h.total.trans_ne one_ne_zero))
  exact ⟨a, h.dist_le fun b => k b (Finset.mem_univ b)⟩

theorem pair_whole {C : α → N.Flag Ω} {d : α → ℝ} (k : ∀ a b, GaussianFoundations.Flag.pair (C a) (N.whole Ω b) = b * d a) (b : ℝ) :
    GaussianFoundations.Flag.pair (Ψ Ω C) (S.whole Ω b) = b * ∑ a, μ a * d a := by
  have p (b) : ∑ a, μ a * GaussianFoundations.Flag.pair (C a) (N.whole Ω b) ≤ GaussianFoundations.Flag.pair (Ψ Ω C) (S.whole Ω b) := h.le_pair C _ isChart_bot
  have s := GaussianFoundations.Flag.le_pair_add_left (S.whole Ω b) (S.whole Ω (-b)) (Ψ Ω C)
  simp only [k, mul_left_comm (μ _), ← Finset.mul_sum] at p
  rw [S.whole_add_whole, add_neg_cancel, S.whole_zero] at s
  have p1 := p b
  have p2 := p (-b)
  simp only [FiniteCoverTheory.Flags.pair_eq, FiniteCoverTheory.Flags.norm_eq_dist, dist_self, dist_comm] at p1 p2 s ⊢
  linarith

end

variable {α : I → Type} [∀ i, Fintype (α i)] {μ : ∀ i, α i → ℝ} {Ψ : ∀ i, Rule (ψ.S i) (φ.S i) (α i)}
  {q : ∀ i, α i → Setoid (A i)} {r : I → ℕ}

theorem tiny_sheared (h : ∀ i, IsMean (μ i) (Ψ i)) {Ω : Space I} {f : ∀ i, Ω i → A i} {C : ∀ i, α i → (ψ.S i).Flag (Ω i)}
    {C' : ∀ i, α i → (ψ.S i).Flag (A i)}
    (k : ∀ a : ∀ i, α i, I.Tiny fun i => (ψ.S i).sheared (f i) (C i (a i)) (C' i (a i)) ^ 2 / I.U i) :
    I.Tiny fun i => (φ.S i).sheared (f i) (Ψ i _ (C i)) (Ψ i _ (C' i)) ^ 2 / I.U i := by
  choose a le using fun i => exists_dist_le (h i) (fun a => (ψ.S i).move (gate (f i)) ((ψ.S i).oplus (C i a) (C' i a)))
    fun a => (ψ.S i).oplus (C i a) (C' i a)
  refine (k a).of_le (.of_forall fun i => ?_)
  have U0 := I.U_pos i
  have le := le i
  rw [(h i).move, (h i).oplus] at le
  rw [abs_of_nonneg (by positivity), System.sheared, System.sheared]
  gcongr

theorem exists_state (h : ∀ i, IsMean (μ i) (Ψ i)) (cell : ∀ i a, IsCell (q i a) (r i)) (tame : I.Tame fun i => r i) :
    ∃ Z : φ.State A, (Z.RepresentsState fun i => Ψ i (A i) fun a => cellFlag (ψ.S i) (q i a)) ∧ Z ≤ 1 ∧
      I.IsTameRepresentative (fun i => (Real.log (Nat.card (A i)) - ∑ a, μ i a * ent (q i a)) / I.U i) Z.dim := by
  choose Y noise is _ using fun a : ∀ i, α i => ψ.exists_cells (isCells (fun i => cell i (a i)) tame)
  have rd (i a) := (cell i a).isReading_of_isCell
  have p (i) := pair_whole (h i) (C := fun a => cellFlag (ψ.S i) (q i a)) (d := fun a => ent (q i a) - Real.log (Nat.card (A i)))
    fun a b => by
      have c := (rd i a).isChart
      rw [cellFlag, Spaces.read, (ψ.S i).whole_eq_chart c, (ψ.S i).whole_eq_chart c, (ψ.S i).chart_add_chart c, (ψ.S i).pair_chart c,
        ← c.sum_ent]
      simp [complete]
  have t : φ.Tame (Ω := A) fun i => Ψ i (A i) fun a => cellFlag (ψ.S i) (q i a) := by
    choose a le using fun i => exists_dist_le (h i) (fun a => cellFlag (ψ.S i) (q i a)) fun _ => 0
    refine ⟨(is a).tame.size.of_le (.of_forall fun i => ?_), I.tiny_zero.mono (.of_forall fun i => ?_)⟩
    · have U0 := I.U_pos i
      have le := le i
      rw [(h i).zero] at le
      rw [abs_of_nonneg (by positivity), FiniteCoverTheory.Flags.norm_eq_dist, FiniteCoverTheory.Flags.norm_eq_dist]
      gcongr
    · simp [(h i).len_eq, GaussianFoundations.Flag.mean_add, (ψ.S i).len_read (rd i _)]
  have hZ := t.is
  generalize φ.cls A _ = Z at hZ
  have one (b : I.K) : I.IsTameRepresentative (fun i => -b.out i * (∑ a, μ i a * (ent (q i a) - Real.log (Nat.card (A i)))) / I.U i) (Z.pair (φ.one A b)) := by
    simpa only [p] using hZ.pair (is_one b.is_out)
  have le : Flag.Mor (fun _ x => x) Z (φ.one A 1) := by
    have k := tiny_sheared h (Ω := A) (A := A) (f := fun _ x => x) (C := fun i a => cellFlag (ψ.S i) (q i a))
      (C' := fun i _ => (ψ.S i).whole (A i) (-1)) fun a => by
        have k := State.le_iff_mor.1 (noise a).le_one
        rw [show (1 : ψ.State A).flag = ψ.one A 1 from rfl, Flag.RepresentsFlag.mor_iff (is a) (is_one (φ := ψ) (Ω := A) I.is_one)] at k
        simpa only [cellFlag] using k
    simp only [(h _).const_whole] at k
    exact (hZ.mor_iff (is_one I.is_one)).2 k
  have pos : Flag.Mor (fun _ x => x) (0 : φ.Flag A) Z := by
    have k := tiny_sheared h (Ω := A) (A := A) (f := fun _ x => x) (C' := fun i a => cellFlag (ψ.S i) (q i a))
      (C := fun _ _ => 0) fun a => ((Flag.is_zero (φ := ψ) (Ω := A)).mor_iff (is a)).1 (Y a).nonneg
    simp only [(h _).zero] at k
    exact (Flag.is_zero.mor_iff hZ).2 k
  have refl := tiny_sheared h (Ω := A) (A := A) (f := fun _ x => x) (C := fun i a => cellFlag (ψ.S i) (q i a))
    (C' := fun i a => cellFlag (ψ.S i) (q i a)) fun a => (Flag.RepresentsFlag.mor_iff (is a) (is a)).1 (Y a).isState.refl
  have zero : φ.one A 0 = 0 := (is_one I.is_zero).unique (by simpa using Flag.is_zero)
  refine ⟨⟨Z, ⟨(hZ.mor_iff hZ).2 refl,
    ⟨1, Flag.Mor.comp (g := .id A) pos (zero ▸ Flag.mor_one _ (by simp)), le⟩, ((one 1).add (one (-1))).unique I.is_zero ?_⟩, pos⟩,
    hZ, State.le_iff_mor.2 le, (one 1).congr ?_⟩
  · filter_upwards [Index.K.out_neg (1 : I.K)] with i k
    rw [k]; ring
  · filter_upwards [Index.K.out_one I] with i k
    simp only [k, mul_sub, Finset.sum_sub_distrib, (h i).sum_const]; ring

theorem exists_digits (S : System) (hS : S.Exact) (M B : ℕ) [NeZero M] [NeZero B] : ∃ e : Fin M × Fin B ≃ ZMod (M * B),
    (∀ z, e z = (B * z.1 + z.2 : ℕ)) ∧
      cellFlag S (Setoid.ker fun x : ZMod (M * B) => x.val / B) = S.move e (S.oplus 0 (S.whole _ (-1))) := by
  let v : Fin (M * B) ≃ ZMod (M * B) := ⟨fun n => n.1, fun x => ⟨x.val, x.val_lt⟩, fun n => Fin.ext (ZMod.val_natCast_of_lt n.2),
    ZMod.natCast_zmod_val⟩
  refine ⟨finProdFinEquiv.trans v, fun z => congrArg Nat.cast (add_comm _ _), ?_⟩
  have : S.oplus (0 : S.Flag (Fin M)) (S.whole (Fin B) (-1)) = (S.read (Setoid.prod ⊥ ⊤) + S.whole _ (-1)) := by
    rw [← S.oplus_read isReading_bot isReading_top, ← S.oplus_whole, S.oplus_add_oplus₂ _ _ _ _ hS]
    simp [S.whole_add_whole]
  rw [this, S.move_add₂, S.move_whole, S.move_read _ (isReading_bot.prod isReading_top), cellFlag]
  congr 2
  exact Setoid.ext fun x y => (Fin.ext_iff (a := (v.symm x).divNat) (b := (v.symm y).divNat)).symm.trans
    (and_iff_left trivial).symm

theorem isCell_div {N B : ℕ} [NeZero N] (h : B ∣ N) : IsCell (Setoid.ker fun x : ZMod N => x.val / B) 1 := by
  convert isCell_sides (Pi.constAddMonoidHom Unit (ZMod N)) (fun f => ⟨f (), rfl⟩) fun _ => h using 1
  exacts [Setoid.ext fun _ _ => ⟨fun k => funext fun _ => k, (congrFun · ())⟩, rfl]

theorem smul_ray_le {B : I → ℕ} [∀ i, NeZero (B i)] {t ζ : I.K} (hB : I.IsTameRepresentative (fun i => Real.log (B i) / I.U i) ζ) (t0 : 0 ≤ t)
    {Z : φ.State A} {z} (hZ : Z.RepresentsState z) {x : ∀ i, A i} (h : I.Tiny fun i => miss (φ.S i) (B i) (z i) (t.out i) (x i) ^ 2 / I.U i) :
    t • φ.ray x ζ ≤ Z := by
  let M (i) := Nat.card (A i)
  have M0 (i) : NeZero (M i) := ⟨Nat.card_pos.ne'⟩
  let C : FinAb I := { α i := ZMod (M i * B i), tame := (A.tame.add hB.tame).mono (.of_forall fun i => by
    rw [Nat.card_zmod, Nat.cast_mul, Real.log_mul (NeZero.ne _) (NeZero.ne _), add_div]) }
  let H : Space I := ⟨fun i => Fin (M i), by simpa using A.tame⟩
  let L : Space I := ⟨fun i => Fin (B i), by simpa using hB.tame⟩
  let f : C.Hom A := fun i => ZMod.lift (M i * B i) ⟨zmultiplesHom _ (x i), by
    rw [zmultiplesHom_apply, natCast_zsmul, mul_nsmul, card_nsmul_eq_zero', nsmul_zero]⟩
  have hf (i) (n : ℕ) : f i (n : ZMod (M i * B i)) = n • x i := by
    rw [← Int.cast_natCast]; exact (ZMod.lift_coe ..).trans (natCast_zsmul ..)
  obtain ⟨Y, -, hY, sp⟩ := φ.exists_cells (isCells (A := C) (fun i => isCell_div (dvd_mul_left (B i) (M i))) (I.tame_const _))
  have le : φ.ray x ζ ≤ Y.map f := by
    have w : I.IsTameRepresentative (fun i => (Real.log (B i) - 1) / I.U i) ζ := by
      simpa [sub_div] using hB.sub (Index.is_zero_iff.2 (I.tame_const 1).div_U)
    refine (spans_ray w _).2 (((sp.map f _).1 le_rfl).mono le_rfl (.of_forall fun i => ?_))
    rintro _ ⟨n, lt, rfl⟩
    replace lt : |n| < B i := by
      exact_mod_cast lt.trans_lt ((Real.lt_log_iff_exp_lt (Nat.cast_pos.2 (NeZero.pos _))).1 (sub_one_lt _))
    rw [abs_lt] at lt
    have k (m : ℕ) (l : m < B i) : (m : ZMod (M i * B i)).val / B i = 0 :=
      Nat.div_eq_of_lt (((ZMod.val_natCast ..).trans_le (Nat.mod_le ..)).trans_lt l)
    refine ⟨_, ⟨_, _, (k n.toNat (by omega)).trans (k (-n).toNat (by omega)).symm, rfl⟩, ?_⟩
    rw [map_sub, hf, hf, ← natCast_zsmul, ← natCast_zsmul, ← sub_smul, Int.toNat_sub_toNat_neg]
  refine (State.smul_le_smul le_rfl le).trans ?_
  have src := (Flag.is_zero (φ := φ) (Ω := H)).oplus (is_one (Ω := L) t.is_out)
  have high : Flag.Mor (Ω := H) (A := A) (fun i (m : Fin (M i)) => (B i * m) • x i) 0 Z.flag :=
    Flag.Mor.comp (g := .id A) Z.nonneg ((Flag.is_zero.mor_iff Flag.is_zero).2 (by simpa [System.sheared] using I.tiny_zero))
  have a := (src.mor_iff (f := fun i (m : Fin (M i) × Fin (B i)) => (B i * m.1) • x i) hZ).2 <| by
    convert (Flag.is_zero.mor_iff hZ).1 high using 4 with i
    exact moved_slide_fst (φ.exact i) (fun m : Fin (M i) => (B i * m) • x i) _ _ _
  have b := (src.mor_iff (f := fun i (m : Fin (M i) × Fin (B i)) => m.2.1 • x i) hZ).2 <| by
    convert h using 4 with i
    exact moved_slide_snd (φ.exact i) (fun m : Fin (B i) => m.1 • x i) _ _ _
  rw [← State.map_smul, ← State.mor_iff]
  refine ((Flag.RepresentsFlag.smul t.is_out hY).mor_iff hZ).2 (((src.mor_iff hZ).1 (a.add b)).mono ?_)
  filter_upwards [Index.K.out_nonneg t0] with i t0
  obtain ⟨e, v, k⟩ := exists_digits (φ.S i) (φ.exact i) (M i) (B i)
  refine le_of_eq (congrArg (|· ^ 2 / I.U i|) ?_)
  change moved (φ.S i) (slide (Z := ZMod (M i * B i)) (f i)) ((φ.S i).oplus ((t.out i : ℝ) • cellFlag (φ.S i) (Setoid.ker fun x : ZMod (M i * B i) => x.val / B i)) (z i)) =
    moved (φ.S i) (slide fun m : Fin (M i) × Fin (B i) => (B i * m.1) • x i + m.2.1 • x i)
      ((φ.S i).oplus ((φ.S i).oplus 0 ((φ.S i).whole (Fin (B i)) (-t.out i))) (z i))
  rw [k, ← System.move_dil, moved_slide_comp, System.dil_oplus, System.dil_whole _ _ t0, GaussianFoundations.Flag.smul_zero, mul_neg_one]
  congr 2
  exact funext fun m => by rw [Function.comp, v, hf, add_nsmul]

theorem exists_count {Λ : ∀ i, ℝ → Rule (ψ.S i) (φ.S i) (α i)} (flow : ∀ i, IsFlow (μ i) (Λ i))
    (cell : ∀ i a, IsCell (q i a) (r i)) {R ζ : I.K} (hr : I.IsTameRepresentative (fun i => r i) R) (ζ0 : 0 < ζ) :
    ∃ (m : I → ℕ) (s : ∀ i, Fin (m i + 1) → ℝ) (Z : φ.State A), (∀ i j, 1 ≤ s i j) ∧
      (Z.RepresentsState fun i => blend (Λ i) (s i) (A i) fun a => cellFlag (ψ.S i) (q i a)) ∧ Z ≤ 1 ∧ ∃ Φ c : I.K → I.K,
      (∀ f : I.N → I.K, Exact f → Internal fun j => Φ (f j)) ∧ (∀ t t', t ≤ t' → Φ t - Φ t' ≤ (t' - t) * c t) ∧
      (∀ t, c t ≤ A.size) ∧ (∀ t ≥ 0, Z.HasVectors t ζ (c t)) ∧ Z.dim - 2 * R * ζ ≤ Φ 0 - Φ 1 := by
  have U0 := I.U_pos
  obtain ⟨B, _, hB⟩ : ∃ B : I → ℕ, (∀ i, NeZero (B i)) ∧ I.IsTameRepresentative (fun i => Real.log (B i) / I.U i) ζ := by
    refine ⟨fun i => 2 ^ ⌊ζ.out i * I.U i / Real.log 2⌋₊, fun _ => inferInstance,
      ζ.is_out.of_near (I.tame_const (Real.log 2)).div_U ((Index.K.out_pos ζ0).mono fun i k => ?_)⟩
    have U0 := U0 i
    have l : 0 < Real.log 2 := by positivity
    refine le_of_eq_of_le ?_ (mul_le_of_le_one_left (div_pos l U0).le (Nat.abs_floor_sub_le (a := ζ.out i * I.U i / Real.log 2) (by positivity)))
    rw [← abs_of_pos (div_pos l U0), ← abs_mul, Nat.cast_pow, Real.log_pow, Nat.cast_ofNat]
    congr 1; field_simp
  obtain ⟨u, eu⟩ : ∃ u : I → ℝ, u = fun i => I.U i ^ ((8 : ℕ) : ℝ)⁻¹ := ⟨_, rfl⟩
  have u0 (i) : 0 < u i := eu ▸ Real.rpow_pos_of_pos (U0 i) _
  have eU (i) : I.U i = u i ^ 8 := eu ▸ (Real.rpow_inv_natCast_pow (U0 i).le (by simp)).symm
  have small {f} (h : I.Tame f) : ∀ᶠ i in I.𝒰, f i ≤ u i := eu ▸ (h _ (by simp)).mono fun _ => (le_abs_self _).trans
  have tiny (c : ℝ) : I.Tiny fun i => c * (u i)⁻¹ := (I.tame_const c).mul_tiny <| by
    simpa only [eu, Real.rpow_neg (U0 _).le] using I.tiny_rpow (c := ((8 : ℕ) : ℝ)⁻¹) (by simp)
  have ρ0 (i) : 0 ≤ 3 * u i ^ 3 := by have := u0 i; positivity
  have : Nonempty (Σ m, {s : Fin (m + 1) → ℝ // ∀ j, 1 ≤ s j}) := ⟨0, 1, fun _ => le_rfl⟩
  obtain ⟨s, count⟩ := (Index.eventually_exists (I := I) (Q := fun i (s : Σ m, {s : Fin (m + 1) → ℝ // ∀ j, 1 ≤ s j}) =>
      Real.log (Nat.card (A i)) - ∑ a, μ i a * ent (q i a) - 2 * r i * Real.log (B i) - 5 * u i ^ 7 ≤
        ∫ t in 0..1, logCount (φ.S i) (B i) (blend (Λ i) s.2.1 (A i) fun a => cellFlag (ψ.S i) (q i a)) (3 * u i ^ 3) t)).1 (by
    have top : Tendsto u I.𝒰 atTop := eu ▸ (tendsto_rpow_atTop (by simp)).comp I.tendsto
    filter_upwards [top.eventually eventually_count, top.eventually_ge_atTop 1, small hr.tame, small A.tame, small hB.tame,
      small (hB.inv ζ0.ne').tame, hB.eventually_pos ζ0] with i h u1 a b c d pos
    rw [div_le_iff₀ (U0 i), eU, ← pow_succ'] at b c
    rw [inv_div, div_le_iff₀ ((div_pos_iff_of_pos_right (U0 i)).1 pos), eU, pow_succ'] at d
    obtain ⟨m, s, one, k⟩ := h (ψ.exact i) (φ.exact i) (flow i) (cell i) a b
      ((le_self_pow₀ u1 (by simp)).trans (le_of_mul_le_mul_left d (u0 i))) c
    exact ⟨⟨m, s, one⟩, k⟩)
  obtain ⟨Z, hZ, le, dim⟩ := exists_state (fun i => (flow i).blend (φ.exact i) (s i).2.2) cell hr.tame
  refine ⟨_, _, Z, fun i => (s i).2.2, hZ, le, ?_⟩
  obtain ⟨z, ez⟩ : ∃ z : φ.Seq A, ∀ i, (blend (Λ i) (s i).2.1 (A i) fun a => cellFlag (ψ.S i) (q i a)) = z i := ⟨_, fun _ => rfl⟩
  simp only [ez] at hZ count
  let g (i) := logCount (φ.S i) (B i) (z i) (3 * u i ^ 3)
  have anti (i) : Antitone (g i) := logCount_anti (φ.exact i) (ρ0 i)
  have bd (i t) : |g i t| ≤ Real.log (Nat.card (A i)) := logCount_le (ρ0 i) t
  have hc (t : I.K) : ∃ c, I.IsTameRepresentative (fun i => g i (t.out i) / I.U i) c := ⟨_, Index.Tame.is <| A.tame.of_le <| .of_forall fun i => by
    rw [abs_div, abs_of_pos (U0 i)]; exact div_le_div_of_nonneg_right (bd ..) (U0 i).le⟩
  have hΦ (t : I.K) : ∃ c, I.IsTameRepresentative (fun i => (∫ v in t.out i..1, g i v) / I.U i) c :=
    ⟨_, Index.Tame.is <| (A.tame.mul ((I.tame_const 1).sub t.is_out.tame).abs).of_le <| .of_forall fun i => by
      rw [abs_div, abs_of_pos (U0 i), div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right (intervalIntegral.norm_integral_le_of_norm_le_const (f := g i) fun v _ => bd i v) (U0 i).le⟩
  choose c hc using hc
  choose Φ hΦ using hΦ
  have diff (t t' : I.K) : I.IsTameRepresentative (fun i => (∫ v in t.out i..t'.out i, g i v) / I.U i) (Φ t - Φ t') :=
    ((hΦ t).sub (hΦ t')).congr <| .of_forall fun i => by rw [← integral_add (anti i) _ (t'.out i) 1]; ring
  refine ⟨Φ, c, fun f h => (h.indexed.map fun i t => (∫ v in t..1, g i v) / I.U i).internal_of_is fun _ => hΦ _,
    fun t t' k => (diff t t').le ((t'.is_out.sub t.is_out).mul (hc t)) ((Index.K.le_iff_out.1 k).mono fun i k => ?_),
    fun t => (hc t).le A.tame.is (.of_forall fun i => div_le_div_of_nonneg_right (abs_le.1 (bd ..)).2 (U0 i).le), fun t t0 => ?_,
    (dim.sub (((I.is_ofNat 2).mul hr).mul hB)).le_of_near (diff 0 1) (tiny 5) ?_⟩
  · rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (integral_le (anti i) k) (U0 i).le
  · refine ⟨fun i => (Set.toFinite {x | miss (φ.S i) (B i) (z i) (t.out i) x ≤ 3 * u i ^ 3}).toFinset,
      fun i => ⟨0, (Set.Finite.mem_toFinset _).2 ((miss_zero _).trans_le (ρ0 i))⟩,
      (hc t).congr (.of_forall fun i => by rw [← Set.ncard_eq_toFinset_card]; rfl),
      fun x h => smul_ray_le hB t0 hZ (((tiny 3).tame.mul_tiny (tiny 3)).of_le (h.mono fun i k => ?_))⟩
    simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at k
    have u0 := u0 i
    rw [eU, abs_of_nonneg (by positivity)]
    exact (div_le_div_of_nonneg_right (pow_le_pow_left₀ dist_nonneg k 2) (by positivity)).trans_eq (by field_simp)
  · filter_upwards [count, Index.K.out_zero I, Index.K.out_one I] with i k a b
    have e : 5 * (u i)⁻¹ = 5 * u i ^ 7 / I.U i := by have := u0 i; rw [eU]; field_simp
    rw [a, b, e]
    linear_combination div_le_div_of_nonneg_right k (U0 i).le

theorem exists_vectors {Λ : ∀ i, ℝ → Rule (ψ.S i) (φ.S i) (α i)} (flow : ∀ i, IsFlow (μ i) (Λ i))
    (cell : ∀ i a, IsCell (q i a) (r i)) {R ζ e : I.K} (hr : I.IsTameRepresentative (fun i => r i) R) (ζ0 : 0 < ζ) (e0 : 0 ≤ e)
    (few : ∀ (N : φ.State A) c, N.IsSelfPairedStateNoise → N.HasVectors 1 ζ c → c ≤ N.dim + e) :
    ∃ (m : I → ℕ) (s : ∀ i, Fin (m i + 1) → ℝ) (Z : φ.State A), (∀ i j, 1 ≤ s i j) ∧
      (Z.RepresentsState fun i => blend (Λ i) (s i) (A i) fun a => cellFlag (ψ.S i) (q i a)) ∧ Z ≤ 1 ∧
      ∀ t t' N, 0 ≤ t → t ≤ t' → t' ≤ 1 → Z.IsLayer t' N → ∃ c, Z.HasVectors t ζ c ∧ (t' - t) * (N.dim - c) ≤ e + 2 * R * ζ := by
  obtain ⟨m, s, Z, one, hZ, le, Φ, c, int, step, bd, vec, total⟩ := exists_count flow cell hr ζ0
  refine ⟨m, s, Z, one, hZ, le, fun t t' N t0 tt t1 layer => ⟨_, vec t t0, ?_⟩⟩
  have pos (Y : φ.State A) : 0 ≤ Y.dim := State.dim_bot.ge.trans (State.dim_strictMono.monotone bot_le)
  have slab {a b N} (a0 : 0 ≤ a) (k : Z.IsLayer b N) : (b - a) * N.dim ≤ (Z.above a).dim - (Z.above b).dim := by
    linarith [State.pair_le_above (Y := Z) k.isSelfPairedNoise.le_one a0, ((State.isLayer_iff k.pos).1 k).2]
  have self (Y Y' : φ.State A) : Y.map (.id A) ≤ Y' ↔ Y ≤ Y' := State.mor_iff.symm.trans State.le_iff_mor.symm
  have key {a b} (a0 : 0 ≤ a) (ab : a ≤ b) : Φ a - Φ b ≤ (Z.above a).dim - (Z.above b).dim + (b - a) * e := by
    rcases ab.eq_or_lt with rfl | ab
    · simp
    refine le_of_forall_pos_le_add fun ε ε0 => ?_
    obtain ⟨n, hn⟩ : ∃ n : I.N, 2 * (b - a) * A.size ≤ n.val * ε := ⟨_, (div_le_iff₀ ε0).1 (Index.K.le_ceil _)⟩
    have n0 := n.val_nonneg
    obtain ⟨δ, δ0, rfl⟩ : ∃ δ > 0, b = a + (n.val + 2) * δ :=
      ⟨(b - a) / (n.val + 2), div_pos (sub_pos.2 ab) (by positivity), by field_simp; ring⟩
    have := n.le_add_mul (f := fun j => (Z.above (a + j.val * δ)).dim - Φ (a + (j.val + 2) * δ)) (c := δ * e) (fun j _ => by
      have j0 := j.val_nonneg
      obtain ⟨N, k⟩ := Z.exists_layer (u := a + (j.val + 1) * δ) (by positivity)
      have up := few N _ k.isSelfPairedNoise <| (vec (a + (j.val + 2) * δ) (by positivity)).imp fun Ξ h => ⟨h.1, h.2.1, fun x m =>
        State.one_smul.trans_le ((self _ _).1 (k.map_le isSelfPairedNoise_ray ((self _ _).2 (h.2.2 x m)) (by linarith)))⟩
      push_cast
      linear_combination slab (a := a + j.val * δ) (by positivity) k + δ * up +
        step (a + (j.val + 2) * δ) (a + (j.val + 1 + 2) * δ) (by linarith)) (.sub (by fun_prop) (int _ (by fun_prop)))
    obtain ⟨N, k⟩ := Z.exists_layer (a0.trans_lt ab)
    have small : 2 * δ * A.size ≤ ε := le_of_mul_le_mul_left (a := n.val + 2) (by linarith) (by positivity)
    simp only [Index.N.val_zero, zero_mul, zero_add, add_zero] at this
    linear_combination this + slab (a := a + n.val * δ) (by positivity) k + 2 * δ * (pos N + e0 + bd a) + small +
      step a (a + 2 * δ) (by linarith)
  have top : (Z ⊓ (0 : I.K) • 1).dim + (Z.above 0).dim = Z.dim := State.pair_cut Z 1 0
  linarith [key le_rfl t0, key (t0.trans tt) t1, step t t' tt, slab t0 layer, pos (Z ⊓ (0 : I.K) • 1), pos (Z.above 1),
    mul_nonneg (sub_nonneg.2 tt) e0]

end Packing
end FiniteCoverTheory.DivisibilityMarkings
