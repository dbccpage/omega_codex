import Gln.GaussianModel.AllRanks.HodgeSign.BoundedFamilies
import Gln.GaussianModel.AllRanks.Limit.ConvexDivisors

namespace Grand.HodgeSignConclusion

open Limit

variable {P ι κ : Type} {R : ι → ℝ} {S : ι → Set P} {u v w H H' D E E' : ι → P → ℝ} {c J : ι → ℝ} {σ : ℝ → ℝ → ℝ}

structure Space (P : Type) (R : ι → ℝ) where
  Mem : (ι → P → ℝ) → Prop
  zero : Mem fun _ _ => 0
  add {u v : ι → P → ℝ} : Mem u → Mem v → Mem fun i p => u i p + v i p
  smul {u : ι → P → ℝ} {c : ι → ℝ} : Mem u → Bounded R c → Mem fun i p => c i * u i p

variable {𝓢 𝓢' 𝓡 : Space P R}

instance : LE (Space P R) := ⟨fun 𝓢 𝓢' => ∀ ⦃u⦄, 𝓢.Mem u → 𝓢'.Mem u⟩

namespace Space.Mem

theorem congr (hv : 𝓢.Mem v) (h : ∀ i p, u i p = v i p := by intros; ring) : 𝓢.Mem u := by rwa [funext₂ h]

theorem add (hu : 𝓢.Mem u) (hv : 𝓢.Mem v) : 𝓢.Mem fun i p => u i p + v i p := 𝓢.add hu hv

theorem smul (hu : 𝓢.Mem u) (hc : Bounded R c) : 𝓢.Mem fun i p => c i * u i p := 𝓢.smul hu hc

theorem neg (hu : 𝓢.Mem u) : 𝓢.Mem fun i p => -u i p := (hu.smul (.const (-1))).congr

theorem sub (hu : 𝓢.Mem u) (hv : 𝓢.Mem v) : 𝓢.Mem fun i p => u i p - v i p := (hu.add hv.neg).congr

end Space.Mem

def IsOp (σ : ℝ → ℝ → ℝ) : Prop := ∀ a b, ∃ c d : ℝ, |c| ≤ 2 ∧ |d| ≤ 2 ∧ c * a + d * b = σ a b ∧ ∀ a' b', c * a' + d * b' ≤ σ a' b'

theorem isOp_max : IsOp max := fun a b => by
  rcases le_total a b with h | h
  · exact ⟨0, 1, by simp [h]⟩
  · exact ⟨1, 0, by simp [h]⟩

theorem exists_isOp_square : ∃ σ, IsOp σ ∧ ∀ a b, |a| ≤ b → σ a b = a ^ 2 / b := by
  have (a b : ℝ) := isCompact_Icc.exists_isMaxOn (s := Set.Icc (-1 : ℝ) 1) (f := fun c => 2 * c * a + -c ^ 2 * b) ⟨0, by simp⟩ (by fun_prop)
  choose c hc hm using this
  have h1 (a b) : |c a b| ≤ 1 := abs_le.2 (hc a b)
  refine ⟨fun a b => 2 * c a b * a + -c a b ^ 2 * b, fun a b => ⟨_, _, ?_, ?_, rfl, fun a' b' => hm a' b' (hc a b)⟩, fun a b h => ?_⟩
  · simpa using h1 a b
  · rw [abs_neg, abs_pow]; grw [h1]; norm_num
  rcases ((abs_nonneg a).trans h).eq_or_lt with rfl | hb
  · simp [abs_nonpos_iff.1 h]
  refine le_antisymm ((le_div_iff₀ hb).2 (by nlinarith [sq_nonneg (a - c a b * b)])) ((le_of_eq ?_).trans (isMaxOn_iff.1 (hm a b) (a / b) (abs_le.1 ?_)))
  · field_simp; ring
  · rwa [abs_div, abs_of_pos hb, div_le_one hb]

theorem IsOp.abs_sub_le (h : IsOp σ) (a b a' b' : ℝ) : |σ a b - σ a' b'| ≤ 2 * (|a - a'| + |b - b'|) := by
  have key (a b a' b' : ℝ) : σ a b - σ a' b' ≤ 2 * (|a - a'| + |b - b'|) := by
    obtain ⟨c, d, hc, hd, e, l⟩ := h a b
    have h1 : c * (a - a') ≤ 2 * |a - a'| := (le_abs_self _).trans (by rw [abs_mul]; gcongr)
    have h2 : d * (b - b') ≤ 2 * |b - b'| := (le_abs_self _).trans (by rw [abs_mul]; gcongr)
    linarith [l a' b']
  exact abs_sub_le_iff.2 ⟨key .., by simpa only [abs_sub_comm] using key a' b' a b⟩

theorem IsOp.abs_le (h : IsOp σ) (a b : ℝ) : |σ a b| ≤ 2 * (|a| + |b|) := by
  obtain ⟨c, d, -, -, e, -⟩ := h 0 0
  simpa [← e] using h.abs_sub_le a b 0 0

theorem IsOp.isOperation (h : IsOp σ) (u v : P → ℝ) : IsOperation 2 ![u, v] fun p => σ (u p) (v p) := fun p => by
  obtain ⟨c, d, hc, hd, e, l⟩ := h (u p) (v p)
  exact ⟨![c, d], by simp [hc, hd, e, l]⟩

variable [Divisors P]

theorem Thin.op (hu : Thin R S w u) (hv : Thin R S w v) (h : IsOp σ) : Thin R S w fun i p => σ (u i p) (v i p) :=
  ((hu.abs.add hv.abs).smul (.const 2)).le fun _ _ _ => h.abs_le _ _

variable (R S w) in
def thin : Space P R := ⟨Thin R S w, .zero, .add, .smul⟩

variable (R) in
abbrev Sized (u : ι → P → ℝ) : Prop := Thin R all (fun _ => majorant) u

structure Std (𝓢 : Space P R) (H : ι → P → ℝ) : Prop where
  convex (i) : IsConvex (H i)
  sized : Sized R H
  mem : 𝓢.Mem H

namespace Std

theorem zero : Std 𝓢 fun _ _ => 0 := ⟨fun _ => .zero, .zero, 𝓢.zero⟩

theorem add (h : Std 𝓢 H) (h' : Std 𝓢 H') : Std 𝓢 fun i p => H i p + H' i p := ⟨fun i => (h.1 i).add (h'.1 i), h.2.add h'.2, h.3.add h'.3⟩

theorem smul (h : Std 𝓢 H) (hc : Bounded R c) (h0 : ∀ i, 0 ≤ c i) : Std 𝓢 fun i p => c i * H i p :=
  ⟨fun i => (h.1 i).const_mul (h0 i), h.2.smul hc, h.3.smul hc⟩

theorem mono (h : Std 𝓢 H) (l : 𝓢 ≤ 𝓢') : Std 𝓢' H := ⟨h.1, h.2, l h.3⟩

end Std

def reg (𝓢 : Space P R) : Space P R where
  Mem u := Sized R u ∧ ∃ H, Std 𝓢 H ∧ ∀ i, Dominates (H i) (u i)
  zero := ⟨.zero, _, .zero, fun _ => IsConvex.zero.dominates⟩
  add := fun ⟨a, _, b, c⟩ ⟨a', _, b', c'⟩ => ⟨a.add a', _, b.add b', fun i => (c i).add (c' i)⟩
  smul := fun ⟨a, _, b, c⟩ h => ⟨a.smul h, _, b.smul h.abs fun _ => abs_nonneg _, fun i => (c i).mul le_rfl⟩

abbrev Reg (𝓢 : Space P R) (u : ι → P → ℝ) : Prop := (reg 𝓢).Mem u

theorem Std.reg (h : Std 𝓢 H) : Reg 𝓢 H := ⟨h.2, H, h, fun i => (h.1 i).dominates⟩

theorem reg_mono (l : 𝓢 ≤ 𝓢') : reg 𝓢 ≤ reg 𝓢' := fun _ ⟨a, H, b, c⟩ => ⟨a, H, b.mono l, c⟩

theorem reg_unit (h : Sized R u) (hu : ∀ i, u i ∈ units P) : Reg 𝓢 u := ⟨h, _, .zero, fun i => IsConvex.zero.dominates_unit (hu i)⟩

def Space.Stable (𝓡 : Space P R) (S : ι → Set P) (w : ι → P → ℝ) : Prop :=
  ∀ ⦃σ u v⦄, IsOp σ → 𝓡.Mem u → 𝓡.Mem v → (Thin R S w fun i p => σ (u i p) (v i p)) → 𝓡.Mem fun i p => σ (u i p) (v i p)

theorem stable_reg (l : thin R S w ≤ 𝓢) : (reg 𝓢).Stable S w := by
  rintro σ u v hσ ⟨a, H, b, c⟩ ⟨a', H', b', c'⟩ t
  have s := (b.add b').smul (.const 4) (by simp)
  have d (i) : Dominates (fun p => σ (u i p) (v i p) + 4 * (H i p + H' i p)) fun p => σ (u i p) (v i p) :=
    ((hσ.isOperation (u i) (v i)).dominates (H := ![H i, H' i]) zero_le_two (by simp [c, c'])).congr (fun p => by simp; ring) fun _ => rfl
  exact ⟨a.op a' hσ, _, ⟨fun i => (d i).convex, (a.op a' hσ).add s.2, (l t).add s.3⟩, d⟩

namespace Space.Stable

protected theorem clip (h : 𝓡.Stable S w) (hu : 𝓡.Mem u) (hE : 𝓡.Mem E) (h0 : ∀ i p, 0 ≤ E i p) (tE : Thin R S w E)
    (tu : Thin R S w fun i p => max (u i p) 0) : 𝓡.Mem fun i p => clip (E i p) (u i p) := by
  have h1 := h isOp_max hu hE.neg ((tE.add tu).le fun i p _ => by have := h0 i p; grind)
  have h2 := h isOp_max hu hE ((tE.add tu).le fun i p _ => by have := h0 i p; grind)
  exact ((h1.sub h2).add hE).congr fun i p => by have := h0 i p; grind [clip]

theorem label (h : 𝓡.Stable S w) (hD : 𝓡.Mem D) (hE' : 𝓡.Mem E') (hE : 𝓡.Mem E) (tE : Thin R S w E) (hJ : Bounded R J)
    (lD : ∀ i p, |D i p| ≤ J i * E i p) (lE : ∀ i p, |E' i p| ≤ J i * E i p) : 𝓡.Mem fun i p => D i p * E' i p / E i p := by
  obtain ⟨σ, hσ, e⟩ := exists_isOp_square
  have tD := (Thin.of_le_mul hJ fun i p _ => lD i p).trans tE
  have tE' := (Thin.of_le_mul hJ fun i p _ => lE i p).trans tE
  have h1 := h hσ (hD.add hE') (hE.smul (hJ.add hJ)) ((tD.add tE').op (tE.smul (hJ.add hJ)) hσ)
  have h2 := h hσ (hD.sub hE') (hE.smul (hJ.add hJ)) ((tD.sub tE').op (tE.smul (hJ.add hJ)) hσ)
  refine ((h1.sub h2).smul (hJ.div_const 2)).congr fun i p => ?_
  have a := lD i p
  have b := lE i p
  rw [e _ _ ((abs_add_le _ _).trans (by linarith)), e _ _ ((abs_sub _ _).trans (by linarith))]
  by_cases h0 : J i * E i p = 0
  · simp [abs_nonpos_iff.1 (a.trans_eq h0)]
  · obtain ⟨_, _⟩ := mul_ne_zero_iff.1 h0
    field_simp; ring

end Space.Stable

end Grand.HodgeSignConclusion
