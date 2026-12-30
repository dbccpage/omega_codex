import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.Cone.BlockTower
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.Cone.BlockHullFiltration

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace FormsAsCovers.Summit.Far.Long
open Filter Topology GaussianFoundations.Laurent QuaternionForms Grand.Variety Diagonal.LatticeTranslates Wide
open Grand.Limit (Divisors IsConvex)
open Boxes (isConvex_congr isConvex_add₂ isConvex_nsmul)
open scoped NNReal ENNReal

local notation "𝔤" => Grand.ParametrisedFamilies.gauge _

variable {K F P J Q I : Type} [OpField K] [OpField F] [Consts K F] {S : Boxes.Surface K F P} {r : ℕ} [NeZero r] [Divisors Q] {X : Summit.Model Q r} (π : Boxes.Link S X) (D₀ : S.Excess)
  (H Z : Q → ℝ) (lv : J → ℝ≥0)

structure Stock {N : Diagonal.Native X} (L : N.Limit) (A R v : P → ℝ) extends Bounds S A R v where
  B : J → Boxes.Rows S r D₀ (Boxes.space ⟨L.R⟩ (L.w.comp π.j))
  scalars : Set X.self.Ring
  gen : J → ℕ → N.Sub
  rel : ℕ → N.Sub
  top : N.Sub
  a : Q → ℝ
  (c m g k k₁ k₂ : ℕ)
  pos : 0 < c ∧ 0 ≤ H ∧ 0 ≤ Z
  convex : IsConvex H ∧ IsConvex Z ∧ IsConvex (a - r • π.pull v⁺)
  ladder (j : J) : IsLadder (acting N) scalars (c ^ 2 * (m + m)) (gen j) rel ∧ gen j (c ^ 2 * (m + m)) ≤ top
  raises : Wide.Raises (acting N) scalars rel ∧ 1 ∈ scalars
  split ⦃D : Q → ℝ⦄ : IsConvex (D - a) → ∀ V, L.hull V (D + π.pull (g • A)) ≤ L.hull (⨆ s ∈ scalars, V.map (acting N s)) D
  rows : ∃ V b, ∃ U ≥ H, ∀ j D, (B j).row D = L.hull V (b + (lv j : ℝ) • U + π.pull D)
  inside (j : J) (D : P → ℝ) : D ∈ S.cone → L.hull top (a + c • Z + (lv j : ℝ) • H + π.pull D) ≤ (B j).row (D + k • A)
  deep (j : J) (t : ℕ) : (B j).row (t • A + k₁ • R) ≤ L.hull (rel 0) (a + (lv j : ℝ) • H + π.pull ((t + k₂) • A))

variable {π D₀ H Z lv}

namespace Stock
variable {N : Diagonal.Native X} {L : N.Limit} {A R v : P → ℝ} (x : Stock π D₀ H Z lv L A R v)

abbrev tower (n e : ℕ) (le : n + (x.m + x.m) ≤ x.c ^ 2 * (x.m + x.m) ∧ e ≤ x.c) : Tower A R v x.B :=
  have split {D} (k : IsConvex (D - (x.a + e • Z))) := x.split (D := D) (isConvex_congr (isConvex_add₂ k (isConvex_nsmul x.convex.2.1 e)))
  { x.toBounds with
    H, lv, a := x.a + e • Z, g := x.g, m := x.m, k := x.k
    gen j i := L.lim (x.gen j (n + i))
    rel i := L.lim (x.rel (n + i))
    convex := ⟨x.convex.1, isConvex_congr (isConvex_add₂ (isConvex_add₂ x.convex.2.2 (map_nsmul π.pull r v⁺ ▸ π.convex (x.room r))) (isConvex_nsmul x.convex.2.1 e)), x.pos.2.1⟩
    mono j := ⟨fun _ _ l => L.mono ((x.ladder j).1.mono (by omega)), fun _ _ l => L.mono (x.raises.1.mono x.raises.2 (by omega))⟩
    step j i _ l k := (x.ladder j).1.twist (k := n + i) L (split k) (by omega)
    raise i _ k := x.raises.1.twist L (split k) (n + i)
    keeps j j' D E l := by
      obtain ⟨V, b, U, more, e⟩ := x.rows
      rw [e, e]; exact spanned_le fun _ m _ k => spanned_keeps (Model.Over.wideSec_mono 
        ((add_le_add_left (smul_le_smul_of_nonneg_left more.le (sub_nonneg.2 l)) _).trans_eq (by rw [map_add]; module)) m) k
    top j D m := (L.hull_mono (((x.ladder j).1.mono (by omega)).trans (x.ladder j).2)).trans ((spanned_mono (by grw [nsmul_le_nsmul_left x.pos.2.2 le.2])).trans (x.inside j D m)) }

structure Reaches (t t' : ℕ) : Prop where
  rungs : 0 < x.m ∧ ∃ s ≥ r, 2 * s + (x.k₁ + r) ≤ x.g ∧ t ≤ x.m * s
  far : x.g + x.k + r + r + t' + x.k₂ ≤ x.m * x.g

end Stock

variable [Fintype J] {l : Filter I} {N : I → Diagonal.Native X} {L : ∀ i, (N i).Limit} {A R v : I → P → ℝ} (x : ∀ i, Stock π D₀ H Z lv (L i) (A i) (R i) (v i))

theorem exists_towers {t t' : I → ℕ} (many : Tendsto (x · |>.c) l atTop) (long : ∀ i, (x i).Reaches (t i) (t' i)) {Y : J → ∀ i, (L i).host.Sub} (bounded : ∀ j, ∃ m : ℝ≥0, ∀ᶠ i in l, 𝔤 (Y j i) ⊥ ≤ m)
    (near : ∀ j (e : ℕ), Tendsto (fun i => 𝔤 ((L i).hull (x i).top ((x i).a + (lv j : ℝ) • H + e • Z)) (Y j i)) l (𝓝 0)) :
    ∃ (n e : I → ℕ) (le : ∀ i, _) (δ : I → ℝ≥0), Tendsto δ l (𝓝 0) ∧ (∀ i, ((x i).tower (n i) (e i) (le i)).HasSmallDefect (x i).k₁ (t i) (t' i) (δ i)) ∧
      IsPlateau l L (fun j i => (x i).gen j) (x · |>.rel) Z (fun j i => (x i).a + (lv j : ℝ) • H + e i • Z) n (fun i => (x i).m + (x i).m) 1 ∧
      ∀ j, Tendsto (fun i => 𝔤 ((L i).hull (x i).top ((x i).a + (lv j : ℝ) • H + e i • Z)) (Y j i)) l (𝓝 0) := by
  obtain _ | ⟨⟨i⟩⟩ := isEmpty_or_nonempty I
  · obtain rfl := l.filter_eq_bot_of_isEmpty; exact ⟨0, 0, isEmptyElim, 0, tendsto_bot, isEmptyElim, by constructor <;> simp, by simp⟩
  obtain ⟨n, e, le, flat, near⟩ := exists_blocks L (B := fun j i => (x i).gen j) (N := (x · |>.rel)) (fun i => (x i).m + (x i).m) 1 many (x i).pos.2.2 (fun _ => one_ne_zero)
    (fun j i => ⟨((x i).ladder j).1.mono, (x i).raises.1.mono (x i).raises.2⟩) (fun j i => by simpa using ((x i).ladder j).2) bounded near
  simp only [Pi.one_apply, one_mul] at le
  obtain ⟨n', e', all, same⟩ : ∃ n' e' : I → ℕ, (∀ i, n' i + ((x i).m + (x i).m) ≤ (x i).c ^ 2 * ((x i).m + (x i).m) ∧ e' i ≤ (x i).c) ∧ ∀ᶠ i in l, n i = n' i ∧ e i = e' i :=
    ⟨fun i => n i ⊓ ((x i).c ^ 2 * ((x i).m + (x i).m) - ((x i).m + (x i).m)), fun i => e i ⊓ (x i).c,
      fun i => ⟨by have := Nat.le_mul_of_pos_left ((x i).m + (x i).m) (pow_pos (x i).pos.1 2); dsimp only; omega, inf_le_right⟩, le.mono fun i h => by dsimp only; omega⟩
  replace flat : IsPlateau l L (fun j i => (x i).gen j) (x · |>.rel) Z (fun j i => (x i).a + (lv j : ℝ) • H + e' i • Z) n' (fun i => (x i).m + (x i).m) 1 := by
    refine ⟨fun j => (flat.step j).congr' ?_, fun j => (flat.torsion j).congr' ?_, fun j a => (flat.deep j a).congr' ?_⟩ <;> exact same.mono fun i h => by simp only [h.1, h.2]
  let T i := (x i).tower _ _ (all i)
  have eq i j V : (T i).hull j ((L i).lim V) 0 = (L i).hull V ((x i).a + (lv j : ℝ) • H + e' i • Z) := congrArg ((L i).hull V) (by rw [map_zero, add_zero]; exact add_right_comm ..)
  let δ i := ∑ j, Words.length ⟨(L i).R⟩ ((T i).hull j ((T i).gen j (T i).m) 0) ((T i).hull j ((T i).gen j 0) 0) +
    ∑ j, Words.length ⟨(L i).R⟩ ((T i).hull j ((T i).gen j 0) 0 ⊓ (T i).hull j ((T i).rel ((T i).m + (T i).m)) 0) ((T i).hull j ((T i).rel 0) 0)
  have fin i : δ i ≠ ∞ := by
    have key j {k U V} (le : k ≤ (T i).m) (sub : U ≤ (T i).hull j ((T i).gen j k) 0) : Words.length ⟨(L i).R⟩ U V ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      ((Gauge.mono _ (sub.trans (((T i).hull_mono j (((T i).mono j).1 le) le_rfl).trans ((T i).top j 0 (zero_mem _)))) bot_le).trans (((x i).B j).small (add_mem (zero_mem _) (nsmul_mem (x i).mem.1 _))))
    exact ENNReal.add_ne_top.2 ⟨ENNReal.sum_ne_top.2 fun j _ => key j le_rfl le_rfl, ENNReal.sum_ne_top.2 fun j _ => key j (Nat.zero_le _) inf_le_left⟩
  have small : Tendsto δ l (𝓝 0) := by
    refine tendsto_nhds_bot_mono' (by simpa only [Finset.sum_const_zero, add_zero] using! (tendsto_finsetSum .univ fun j _ => flat.step j).add (tendsto_finsetSum .univ fun j _ => flat.torsion j))
      fun i => add_le_add (Finset.sum_le_sum fun j _ => ?_) (Finset.sum_le_sum fun j _ => ?_) <;> rw [Pi.one_apply, Nat.cast_one, one_mul, Boxes.length_eq]
    exacts [Gauge.mono _ ((eq ..).trans_le ((L i).hull_mono (((x i).ladder j).1.mono (Nat.add_le_add_left le_self_add _)))) (eq ..).ge,
      Gauge.mono _ (inf_le_inf ((eq ..).trans_le ((L i).hull_mono (((x i).ladder j).1.mono (by omega)))) (eq ..).le) (eq ..).ge]
  refine ⟨n', e', all, (δ · |>.toNNReal), (ENNReal.tendsto_toNNReal ENNReal.zero_ne_top).comp small, fun i => ⟨isConvex_congr (isConvex_add₂ (x i).convex.2.2 (isConvex_nsmul (x i).convex.2.1 (e' i))), (long i).rungs,
    le_self_add.trans (ENNReal.coe_toNNReal (fin i)).ge, le_trans (by omega) (long i).far, fun j => ?_, le_add_self.trans (ENNReal.coe_toNNReal (fin i)).ge⟩, flat,
    fun j => (near j).congr' (same.mono fun i h => by simp only [h.2])⟩
  exact ((x i).deep j _).trans (le_trans (spanned_mono (add_le_add_left (add_le_add_left (le_add_of_nonneg_right (nsmul_nonneg (x i).pos.2.2 (e' i))) _) _))
    (((T i).hull_mono j ((L i).mono ((x i).raises.1.mono (x i).raises.2 (Nat.zero_le _))) ((x i).le (long i).far)).trans ((T i).raise_le j _ _)))

end FormsAsCovers.Summit.Far.Long
