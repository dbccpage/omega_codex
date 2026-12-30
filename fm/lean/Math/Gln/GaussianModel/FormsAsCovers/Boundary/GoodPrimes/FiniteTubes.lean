import Gln.GaussianModel.FormsAsCovers.Boundary.GoodPrimes.Defs
import Gln.GaussianModel.FormsAsCovers.Boundary.UnitHalves.Basic
import Gln.GaussianModel.FormsAsCovers.SheafTests.GlobalAtlas.StandardLatticeFrames
import Gln.GaussianModel.FormsAsCovers.SheafTests.Tubes.FixedChain

noncomputable section
namespace FormsAsCovers.Boundary.Good
open Grand Grand.Entry Grand.𝔸 Set FormsAsCovers.Tests.Global
open FormsAsCovers.Tube hiding fibre
open scoped Matrix
variable {n : ℕ} {c : Chain n} {w w' s B : ℝ}

def Sparse (c : Chain n) (w s : ℝ) : Prop := ∀ u ∈ points c (c.time 1 s), ‖u‖ ≤ w → u = 0

theorem Sparse.clean (h : Sparse c w s) (z : c.z = 0) (S : c.Atomic s) (hw : 0 < w) : Clean c w s := by
  refine ⟨S, fun {N} A => lt_of_not_ge fun l => ?_⟩
  obtain k | k | ⟨a, ne, ⟨cell, near⟩, e⟩ := A.stop_cases hw
  · exact k (c.isLowerSet_times _ l (S.time_mem _))
  · exact hw.ne (spread_of_sharp z _ ▸ k)
  obtain ⟨y, m, mem⟩ := (A.addr_mem_atoms z).2 fun _ => e.trans_le l
  rw [S.group_time N.mod, ← S.group_time 1] at mem
  rw [cell] at m
  exact ne (A.injective z (by rw [map_zero]; exact Prod.ext (h _ ⟨_, mem, rfl, Window.InCell.mem (N := .int N.mod) (a := 0)
    (Window.inCell_zero.2 (N.inCell_zero.1 m)) |> fun h => by simpa using h⟩ (by simpa using near)) cell))

theorem sparse_of_lt {N : Window} {A : Atoms c N} (z : c.z = 0) (S : c.Atomic s) (hw : 0 < w) (l : c.time N.mod s < A.stop w) (le : w' ≤ w / N.mod) :
    Sparse c w' s := by
  rintro _ ⟨v, mem, rfl, fin⟩ short
  rw [S.group_time 1, ← S.group_time N.mod] at mem
  have := (A.misses_of_sharp z).1 ((A.le_stop hw).1 le_rfl).2.2 _ l (S.time_mem _) _ (nsmul_mem mem N.mod) ?_ ?_
  · rw [map_nsmul, ← Nat.cast_smul_eq_nsmul ℝ] at this; simpa [NeZero.ne] using this
  · rw [map_nsmul, ← Nat.cast_smul_eq_nsmul ℚ, smul_mem_lattice_iff (NeZero.ne _)]; simpa [NeZero.ne] using fin
  · grw [map_nsmul, norm_nsmul_le, short, le, mul_div_cancel₀ _ (NeZero.ne _)]

theorem stop_sub_le {N : Window} (A : Atoms c N) (z : c.z = 0) (S : c.Atomic s) (hw : 0 < w) (le : w' ≤ w / N.mod) (hB : 0 ≤ B)
    (h : ∀ s' ≥ s, c.Atomic s' → Sparse c w' s' → c.time 1 s' - c.time 1 s ≤ B) : A.stop w - c.time N.mod s ≤ B := by
  refine sub_le_iff_le_add.2 (le_of_forall_lt_imp_le_of_dense fun t l => ?_)
  obtain k | k := le_total t (c.time N.mod s)
  · linarith
  have ht := ((A.le_stop hw).1 le_rfl).1 l
  obtain ⟨s', S', rfl⟩ := c.exists_time ht
  have order := ((c.beginsSharp z).timed N.mod).mono.le_iff_le S S' |>.1 k
  have := Half.reparam_sub_le_sub N.mod (((c.beginsSharp z).timed 1).mono.monotoneOn S S' order) (S'.time_mem 1)
  rw [Chain.modulusChangeTime, Chain.modulusChangeTime, S.radius_time 1, S'.radius_time 1] at this
  linarith [h s' order S' (sparse_of_lt z S' hw l le)]

theorem sparse_of_stays {d : Chain n} {h : GL (Fin n) 𝔸} {a : Fin n → Fin n → ℝ} {b : Fin n → Fin n → Zhat} (e : ∀ i j, h.1 i j = (a i j, (b i j).1))
    (le : ∀ i j, |a i j| ≤ B) (small : n * (B * w) < 1) (stab : d.fwd.stab s = (h • c).fwd.stab s) (stays : Stays d) (S : d.Atomic s)
    (l : d.time 1 s < stop d) : c.Atomic s ∧ Sparse c w s := by
  have atomic : c.Atomic s := (atomic_smul (g := h)).1 (by rwa [Chain.Atomic, ← stab])
  refine ⟨atomic, ?_⟩
  rintro _ ⟨x, mem, rfl, fin⟩ short
  rw [atomic.group_time 1] at mem
  have apply (i) : (h.1 *ᵥ x) i = (∑ j, a i j * real x j, ∑ j, (b i j).1 * finite x j) :=
    Prod.ext (Prod.fst_sum.trans (by simp only [e]; rfl)) (Prod.snd_sum.trans (by simp only [e]; rfl))
  obtain ⟨v, hv⟩ := stays.points_le l ⟨h.1 *ᵥ x, by rwa [S.group_time 1, stab, ← inv_inv h, mem_stab_inv, inv_inv, Chain.inv_mulVec_mulVec], rfl,
    mem_lattice.2 fun i => by
      change ((h.1 *ᵥ x) i).2 ∈ _
      rw [apply]; dsimp only
      exact sum_mem fun j _ => mem_multiples_one.2 (mul_mem (b i j).2 (mem_multiples_one.1 (mem_lattice.1 fin j)))⟩
  rw [← real_eq_zero (g := h), ← hv, ι_eq_zero]
  ext i
  have : (v i : ℝ) = ∑ j, a i j * real x j := congr($hv i).trans congr(($(apply i)).1)
  refine Int.abs_lt_one_iff.1 (Int.cast_lt (R := ℝ).1 (lt_of_le_of_lt ?_ (small.trans_eq Int.cast_one.symm)))
  grw [Int.cast_abs, this, Finset.abs_sum_le_sum_abs, Finset.sum_le_card_nsmul _ _ (B * w) fun j _ =>
    (abs_mul ..).trans_le (mul_le_mul (le i j) ((PiLp.norm_apply_le _ j).trans short) (abs_nonneg _) ((abs_nonneg _).trans (le i j)))]
  simp

def IsRound (g : GL (Fin n) ℝ) (ρ r : ℝ) : Prop := ∀ i j, |g.1 i j| ≤ r * ρ ∧ |g⁻¹.1 i j| ≤ r / ρ

theorem IsRound.inTube {x : FormsAsCovers.Tests.Global.Frame n} {ρ r R : ℝ} (h : IsRound x.1 ρ r) (stays : Stays (look c x)) (hρ : 0 < ρ) (hR : 0 < R) (l : n * r < R) :
    InTube c (ρ / R) (ρ⁻¹ / R) := by
  obtain ⟨t, m⟩ := nonempty_Ioo.2 stays.start_lt
  obtain ⟨s, S, rfl⟩ := (look c x).exists_time (stays.mem_times m.2)
  obtain ⟨S', -, e⟩ := stays.flip_time S m
  have small := (div_lt_one hR).2 l
  have a := sparse_of_stays (c := c) (w := ρ / R) (adelic_apply (x := x⁻¹)) (h · · |>.2) (lt_of_eq_of_lt (by field_simp) small) (by rw [map_inv]; rfl) stays S m.2
  have b := sparse_of_stays (c := c.mirror) (d := (look c x).mirror) (w := ρ⁻¹ / R) (h := dualGL (adelic x)⁻¹) (fun i j => adelic_apply (x := x) j i) (fun i j => (h j i).1)
    (lt_of_eq_of_lt (by field_simp) small) mirror_stab stays.mirror S' (by linarith [m.1])
  refine ⟨s, a.2.clean (by simpa [look] using stays.sharp) a.1 (by positivity), b.2.clean ?_ b.1 (by positivity)⟩
  have := stays.mirror.sharp
  have pos := absDet_pos (adelic x)
  simp only [Chain.z, look, mirror_anomaly _ two_ne_zero, div_eq_zero_iff, max_eq_right_iff] at this ⊢
  exact this.imp_left fun h => by nlinarith

end FormsAsCovers.Boundary.Good
