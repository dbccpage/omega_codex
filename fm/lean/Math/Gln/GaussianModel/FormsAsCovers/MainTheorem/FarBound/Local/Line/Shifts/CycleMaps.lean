import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Line.Shifts.MixedModules

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 800000

noncomputable section
namespace FormsAsCovers.Summit.Far.Line
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes Transport Finset Filter Topology GenericFibreTheory.Rational Tests.Filtration Robustness.Ranks
open Grand.Limit (Divisors IsConvex)
open Product (piece partDeg partDeg_eq coe_partDeg back piece_deg piece_set)

variable {P P' ι R : Type} [Divisors P] [Divisors P'] [Nonempty P] [Fintype ι] [DecidableEq ι] [Ring R] [Algebra ℚ R] [BigLength R] {d d' n : ℕ} {X : Summit.Model P d}
  {X' : Summit.Model P' d'} {f : Product ι X X'} {H : (convex P).Convex} {H' : (convex P').Convex} {Y : X'.Over} {W : WideMod Y H' R} {m η ε : ℝ}
  {J : Finset ι} {θ : ι → ℚ} {i : ι} {L : Scale f H H' n} {z : Windows (Fintype.card ι * (d' + 1))}

theorem exists_turns (c : ℕ) [NeZero c] (t : ℚ) : ∃ x : ZMod c → ℚ, x 0 = 0 ∧ ∀ j (z : ℤ), ∃ k : ℤ, x (j + z) = x j + z * t + k * (c * t) :=
  ⟨(·.val * t), by simp, fun j z => by
    obtain ⟨k, e⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub (j.val + z) (j + z).val c).1 (by simp)
    exact ⟨k, by qify at e; linear_combination t * e⟩⟩

theorem exists_maps {c T : ℕ} {t : ℚ} {x : ZMod c → ℚ} {Z : Shifts Y.C (ι → ℚ)} {F G : ZMod c → Piece H' Z} {C : Piece H' Z} {U V : Deg H'} {u} {δ : Deg H' → Deg H'}
    {lo hi : Deg H' → ℝ} (coord : IsCoord Z U V u) (pos : 0 < t) (turn : ∀ j, ∃ k : ℤ, x (j + 1) = x j + t + k * T)
    (first : ∀ D j, (F j).deg D = δ D ∧ (F j).set D = periodicSlab T i (lo D + x j) (hi D + x j) ∩ C.set D)
    (second : ∀ D j, (G j).deg D = δ D - (t : ℝ) • U ∧ (G j).set D = periodicSlab T i (lo D + x j + t) (hi D + x j) ∩ C.set D) (third : ∀ D, C.deg D = δ D + (hi D • U - lo D • V))
    (ring : ∀ j (a b : Deg H'), hi b ≤ lo b + T → ∀ s ∈ X'.self.all.sec ↑(b - a), weights Z (mark u T i (lo b + x j) (hi b + x j)) * (F j).ring s *
      ind Z T i (lo a + x j) (hi a + x j) = C.ring s * weights Z (mark u T i (lo a + x j) (hi a + x j))) (same : ∀ j k, (G j).ring = (F k).ring) (W : WideMod Y H' R) :
    letI φ j D := Piece.map W (F j) C D (weights Z (markAt T u i (lo D) (hi D) (x j)))
    ∃ (α : ∀ j, (G j).mod W ⟶ (F j).mod W) (β : ∀ j, (G j).mod W ⟶ (F (j + 1)).mod W),
      (∀ j D, (α j).app D ≫ (F j).incl W D = (G j).incl W D ≫ by' W _ _ (scalar Z u 0) ∧ (β j).app D ≫ (F _).incl W D = (G j).incl W D ≫ by' W _ _ (scalar Z u t)) ∧
      ∀ j b, hi b ≤ lo b + T → (α j).app b ≫ φ j b = (β j).app b ≫ φ _ b ∧
        ∀ a, ∀ s ∈ X'.self.all.deg H' (b - a), ((F j).mod W).act a b s ≫ φ j b = φ j a ≫ (C.mod W).act a b s := by
  have p : (0 : ℝ) < t := mod_cast pos
  have a j D : (G j).Sends (F j) D (scalar Z u 0) := Piece.sends (coord.mem 0 t ⟨le_rfl, pos.le⟩ (by rw [(first ..).1, (second ..).1]; module))
    (by rw [(first ..).2, (second ..).2]; exact Set.inter_subset_inter_left _ (periodicSlab_mono (by linarith) le_rfl))
  have b j D : (G j).Sends (F (j + 1)) D (scalar Z u t) := Piece.sends (coord.mem t t ⟨pos.le, le_rfl⟩ (by rw [(first ..).1, (second ..).1]; module)) <| by
    obtain ⟨k, e⟩ := turn j
    rw [(first ..).2, (second ..).2, e]; exact Set.inter_subset_inter_left _ fun v ⟨m, _, _⟩ => ⟨m + k, by push_cast; constructor <;> linarith⟩
  have e j D : (F j).Sends C D (weights Z (markAt T u i (lo D) (hi D) (x j))) :=
    Piece.sends (coord.markAt _ (by rw [(first ..).1, third]; module)) ((first D j).2 ▸ Set.inter_subset_right)
  refine ⟨fun j => GrMod.homMk _ fun x y => (a j x).comm W (a j y) fun _ _ => by rw [same j j, (scalar_comm ..).eq],
    fun j => GrMod.homMk _ fun x y => (b j x).comm W (b j y) fun _ _ => by rw [same j (j + 1), (scalar_comm ..).eq],
    fun j D => ⟨(a j D).incl W, (b j D).incl W⟩, fun j D le => ⟨?_, fun D' => (e j D').comm W (e j D) fun s m => ?_⟩⟩
  · refine ((a j D).incl_assoc W _).trans (.trans ?_ ((b j D).incl_assoc W _).symm)
    have m := Y.wide.mul_mem_sub (a j D).1 (e j D).1; have n := Y.wide.mul_mem_sub (b j D).1 (e _ D).1
    rw [by_by_assoc W (a j D).1 (e j D).1, by_by_assoc W (b j D).1 (e _ D).1]
    simp only [scalar_eq, ← map_mul] at m n ⊢
    refine (reassoc_of% Piece.incl_congr W m n) (fun v o => ?_) _
    obtain ⟨⟨⟨m, o⟩, -⟩, k, e⟩ := And.intro ((second D j).2 ▸ o) (turn j)
    rw [Pi.mul_apply, Pi.mul_apply, markAt_eq le m ⟨by linarith [o.1], o.2⟩, e,
      markAt_eq le (m + k) (by push_cast; constructor <;> linarith [o.1, o.2]), ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
    exact congrArg u (by push_cast; ring)
  have k D : weights Z (markAt T u i (lo D) (hi D) (x j)) = scalar Z u (-x j) * weights Z (mark u T i (lo D + x j) (hi D + x j)) :=
    (map_mul (weights Z) _ fun _ => _).trans (commute_weights ..)
  rw [(first ..).2, Set.inter_indicator_one, map_mul, ← mul_assoc, ← mul_assoc, k, k, ← ind, ← (scalar_comm ..).left_comm, ← ring j D' D le s m]
  simp only [mul_assoc, ← mul_assoc (ind ..) (ind ..), ind_mul Z le_rfl le_rfl]

namespace Scale
variable {τ : (L.stage R).Cx → ℝ} {σ : (L.stage R).Mod → ℝ}

theorem small_update {t : ℚ} (small : ∀ i, (θ i : ℝ) ∈ Set.Icc 0 (4 ^ n / 2)) (h : (t : ℝ) ∈ Set.Icc 0 (4 ^ n / 2)) (j) : (Function.update θ i t j : ℝ) ∈ Set.Icc 0 (4 ^ n / 2) := by
  rw [Function.update_apply]; split; exacts [h, small j]

end Scale

def AreSlopes (T : ℝ) (ν : Finset ι → (ι → ℚ) → ℝ) : Prop := ∀ J θ i (t : ℚ), i ∉ J → θ i = 0 → T * (ν J θ - ν J (Function.update θ i t)) = t * ν (insert i J) θ

end FormsAsCovers.Summit.Far.Line
