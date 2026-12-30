import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.LatticeWords

noncomputable section

namespace FormsAsCovers.Summit.Far

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Filter Topology
open Submodule (map_le_iff_le_comap)
open scoped ENNReal

variable {R N ι κ : Type} [Ring R] [AddCommGroup N] [Module R N] (G : Gauge R) {x : ι → Module.End R N} {e : ℕ} {Y Y' S : ℕ → Submodule R N} {f : Module.End R N}

variable (x Y) in
def Raises : Prop := ∀ i n, Y n ≤ (Y (n + 1)).comap (x i)

theorem macaulay (comm : ∀ i j, Commute (x i) (x j)) (y : Raises x Y) (s : Finset ι) (n : ℕ) (h : Raises x S) (gen : ∀ n, G (Y (n + 1)) (S (n + 1) ⊔ ⨆ i ∈ s, (Y n).map (x i)) = 0) :
    (n + 1) * G (Y (n + 1)) (S (n + 1)) ≤ (n + s.card) * G (Y n) (S n) := by
  classical
  induction s using Finset.induction_on generalizing n S with
  | empty => simp [show G (Y (n + 1)) (S (n + 1)) = 0 by simpa using gen n]
  | insert i s out rest =>
    have swap (j v) : x i (x j v) = x j (x i v) := LinearMap.congr_fun (comm i j) v
    have split (n) (U) : G (Y (n + 1)) U = G (Y n) (U.comap (x i)) + G (Y (n + 1)) (U ⊔ (Y n).map (x i)) := by
      rw [← G.map_left, sup_comm, ← G.sup_left, sup_of_le_right (map_le_iff_le_comap.2 (y i n))]
    induction n using Nat.strong_induction_on generalizing S with | _ n ih =>
    have a := rest (S := fun n => S n ⊔ n.casesOn ⊥ fun n => (Y n).map (x i)) n (fun j n => sup_le (fun _ m => Submodule.mem_sup_left (h j n m)) (by
      rcases n with _ | n; exacts [bot_le, map_le_iff_le_comap.2 fun v m => Submodule.mem_sup_right ⟨_, y j n m, swap j v⟩]))
      fun n => by simpa only [Finset.iSup_insert, sup_assoc] using gen n
    have b : n * G (Y n) ((S (n + 1)).comap (x i)) + (n + 1) * G (Y (n + 1)) (S (n + 1) ⊔ (Y n).map (x i)) ≤ (n + s.card) * G (Y n) (S n) := by
      rcases n with _ | n
      · simpa using a
      rw [split n (S (n + 1)), mul_add]
      refine add_le_add ?_ a
      simpa [Finset.card_insert_of_notMem out, add_assoc, add_comm (1 : ℝ≥0∞)] using ih n n.lt_succ_self (S := fun n => (S (n + 1)).comap (x i))
        (fun j n v m => by simpa [swap] using h j _ m) fun n => nonpos_iff_eq_zero.1 ((G.anti_right (sup_le_sup_right (h i _) _)).trans (gen n).le)
    rw [split n, Finset.card_insert_of_notMem out]
    exact le_of_eq_of_le (by ring) ((add_le_add b (G.anti_right (X := Y n) (h i n))).trans_eq (by push_cast; ring))

variable (x Y) in
structure Spreads : Prop where
  raises : Raises x Y
  gen (n : ℕ) : G (Y (n + 1)) (⨆ i, (Y n).map (x i)) = 0

namespace Spreads

variable {G}

theorem map (h : Spreads G x Y) (comm : ∀ i, Commute f (x i)) : Spreads G x (Y · |>.map f) :=
  ⟨fun i n => map_le_iff_le_comap.2 fun v m => ⟨_, h.raises i n m, LinearMap.congr_fun (comm i) v⟩, fun n => by
    simpa only [h.gen n, nonpos_iff_eq_zero, Submodule.map_iSup, ← Submodule.map_comp, ← Module.End.mul_eq_comp, (comm _).eq] using G.map_le f (Y (n + 1)) (⨆ i, (Y n).map (x i))⟩

theorem iSup {Y : κ → ℕ → Submodule R N} (h : ∀ k, Spreads G x (Y k)) : Spreads G x (⨆ k, Y k ·) :=
  ⟨fun i n => iSup_le fun k _ m => Submodule.mem_iSup_of_mem k ((h k).raises i n m), fun n => G.iSup_eq_zero.2 fun k =>
    G.zero_trans ((h k).gen n) (G.eq_zero (iSup_mono fun _ => Submodule.map_mono (le_iSup (Y · n) k)))⟩

variable {x : Fin (e + 1) → Module.End R N} (comm : ∀ i j, Commute (x i) (x j))
include comm

theorem antitone (h : Spreads G x Y) (k : Raises x S) : Antitone fun n => G (Y n) (S n) / (n + e).choose e := antitone_nat_of_succ_le fun n => by
  have eq : ((n + 1) * (n + 1 + e).choose e : ℝ≥0∞) = (n + (e + 1)) * (n + e).choose e := by
    have := Nat.choose_mul_succ_eq (n + e) e
    rw [add_right_comm, Nat.add_sub_cancel] at this
    norm_cast; linarith
  rw [← ENNReal.mul_div_mul_left _ _ (c := n + 1) (by simp) (by simp), eq, ← ENNReal.mul_div_mul_left (G (Y n) _) _ (c := n + (e + 1)) (by simp) (by simp)]
  exact ENNReal.div_le_div_right (by simpa using macaulay G comm h.raises .univ n k fun n => G.zero_trans (h.gen n) (G.eq_zero (by simp only [Finset.mem_univ, iSup_true, le_sup_right]))) _

theorem pure {r} (h : Spreads G x Y) (k : Spreads G x Y') (s : Raises x S) (le : Y' ≤ Y ⊓ S) (near : Tendsto (fun n => G (S n) (Y' n) / (n + e).choose e) atTop (𝓝 0))
    (dense : r ≤ ⨅ n, G (Y n) ⊥ / (n + e).choose e) (n) : G (Y n ⊓ S n) (Y' n) + r * (n + e).choose e ≤ G (Y n) ⊥ := by
  have eq (n) : G (Y n) ⊥ = G (Y n ⊓ S n) (Y' n) + (G (Y' n) ⊥ + G (Y n) (S n)) := by
    rw [← add_assoc, G.add_of_le (X := Y n ⊓ S n) (le n) bot_le, add_comm, ← G.self_inf (Y n) (S n), G.add_of_le inf_le_left bot_le]
  rw [eq]
  refine add_le_add le_rfl (ENNReal.mul_le_of_le_div (le_of_le_of_eq (ge_of_tendsto (near.add_const _) ((eventually_ge_atTop n).mono fun m l => ?_)) (zero_add _)))
  refine (le_iInf_iff.1 dense m).trans ?_
  simp only [eq, ENNReal.add_div]
  exact add_le_add (ENNReal.div_le_div_right (G.mono_left inf_le_right) _) (add_le_add (k.antitone comm (S := ⊥) (fun _ _ => bot_le) l) (h.antitone comm s l))

end Spreads

variable {K Ψ : Type} [OpField K] [OpField Ψ] [Consts K Ψ] {B : Degrees K Ψ} {φ : Ψ →+* Module.End R N} {A : Subring Ψ} {G}

theorem Raises.word (h : Raises x Y) (comm : ∀ i a, Commute (x i) (φ a)) : Raises x (word G φ A <| Y ·) := fun i n =>
  closure_le_comap (G.eq_zero (map_le_iff_le_comap.2 (times_le.2 fun a m v k => by rw [Submodule.mem_comap, ← Module.End.mul_apply, comm]; exact mem_times m (h i n k))))

theorem Spreads.word (h : Spreads G x Y) (comm : ∀ i a, Commute (x i) (φ a)) : Spreads G x (word G φ A <| Y ·) := ⟨h.raises.word comm, fun n =>
  (G.closure_left ..).trans <| G.iSup_eq_zero.2 fun a => G.iSup_eq_zero.2 fun m => G.zero_trans ((h.map (comm · a |>.symm)).gen n)
    (G.eq_zero (iSup_mono fun _ => Submodule.map_mono (map_le_iff_le_comap.2 fun _ k => mem_word m (le_word k))))⟩

variable {x : Fin (e + 1) → Module.End R N}

variable (G B φ x Y Y') in
structure IsRay : Prop extends Spreads G x Y where
  finite : G (Y 0) ⊥ ≠ ∞
  twist : Raises x Y'
  le : Y ≤ Y'
  narrow (c : ℕ) : Tendsto (fun n => G (times φ (B.sec c) (Y' n)) (Y n) / (n + e).choose e) atTop (𝓝 0)

variable (comm : ∀ i j, Commute (x i) (x j)) (t : B.IsTame A)
include comm t

theorem IsRay.tendsto (h : IsRay G Y Y' B φ x) : Tendsto (fun n => G (word G φ A (Y' n)) (word G φ A (Y n)) / (n + e).choose e) atTop (𝓝 0) :=
  ENNReal.tendsto_nhds_zero.2 fun ε p => by
    obtain ⟨δ, z, small⟩ := ENNReal.exists_nnreal_pos_mul_lt h.finite p.ne'
    obtain ⟨c, tame⟩ := t (1 + δ) (ENNReal.lt_add_right (by simp) (mod_cast z.ne'))
    filter_upwards [((ENNReal.Tendsto.const_mul (a := 1 + δ) (h.narrow c) (by simp)).add_const (δ * G (Y 0) ⊥)).eventually_le_const (u := ε) (by simpa)] with n le
    have bound : G (Y n) ⊥ / (n + e).choose e ≤ G (Y 0) ⊥ := by simpa using h.antitone comm (S := ⊥) (fun _ _ => bot_le) n.zero_le
    grw [← le, ← bound, ← mul_div_assoc, ← mul_div_assoc, ← ENNReal.add_div, G.anti_right (le_word (Z := Y n))]
    refine ENNReal.div_le_div_right (ENNReal.le_of_add_le_add_right (a := G (Y n) ⊥) (fun k => h.finite (by simpa [k, ENNReal.top_div] using bound)) ?_) _
    grw [G.add_of_le ((h.le n).trans le_word) bot_le, word, G.closure_left, tame, G.triangle _ (Y n) ⊥]
    exact le_of_eq (by ring)

theorem solutions_lift [Fintype κ] {f : κ → Module.End R N} {U U' : κ → ℕ → Submodule R N} {r} (central : ∀ i a, Commute (x i) (φ a)) (linear : ∀ k i, Commute (f k) (x i))
    (ray : ∀ k, IsRay G (U k) (U' k) B φ x) (h : Spreads G x Y) (into : ∀ k n, (word G φ A (U k n)).map (f k) ≤ word G φ A (Y n))
    (dense : Tendsto (fun n => G (Y n) ⊥ / (n + e).choose e) atTop (𝓝 r)) (n k) : letI W := ⨆ j ≠ k, (word G φ A (U' j n)).map (f j)
    G (word G φ A (U' k n) ⊓ (W ⊔ word G φ A (Y n)).comap (f k)) (W.comap (f k) ⊔ word G φ A (U k n)) + r * (n + e).choose e ≤ G (word G φ A (Y n)) ⊥ := by
  refine le_trans (add_le_add ?_ le_rfl) ((h.word (A := A) central).pure comm (.iSup fun k => ((ray k).word (A := A) central).map (linear k))
    (S := fun n => ⨆ k, (word G φ A (U' k n)).map (f k))
    (fun i n => iSup_le fun k => map_le_iff_le_comap.2 fun v m => Submodule.mem_iSup_of_mem k ⟨_, (ray k).twist.word central i n m, LinearMap.congr_fun (linear k i) v⟩)
    (fun n => le_inf (iSup_le (into · n)) (iSup_mono fun k => Submodule.map_mono (word_mono le_rfl ((ray k).le n))))
    (tendsto_nhds_bot_mono' (by simpa using tendsto_finsetSum .univ fun k _ => (ray k).tendsto comm t) (f := fun n => ∑ k, G (word G φ A (U' k n)) (word G φ A (U k n)) / (n + e).choose e) fun n => ?_)
    (le_iInf fun n => ((h.antitone comm (S := ⊥) fun _ _ => bot_le).le_of_tendsto dense n).trans (ENNReal.div_le_div_right (G.mono_left le_word) _)) n)
  · set W := ⨆ j ≠ k, (word G φ A (U' j n)).map (f j)
    refine ((G.comap_le (f k) (W ⊔ word G φ A (Y n) ⊓ ⨆ k, (word G φ A (U' k n)).map (f k)) (W ⊔ ⨆ k, (word G φ A (U k n)).map (f k))).trans
      ((G.sup_sup ..).trans_eq (by rw [G.self, zero_add]))).trans' (G.mono (fun ξ ⟨m, h⟩ => ?_) fun ξ m => ?_)
    · rw [Submodule.mem_comap, ← sup_inf_assoc_of_le _ (iSup₂_le_iSup ..)]; exact ⟨h, Submodule.mem_iSup_of_mem k ⟨ξ, m, rfl⟩⟩
    rw [iSup_split_single _ k, sup_left_comm, sup_of_le_left (a := W) (iSup₂_mono fun j _ => Submodule.map_mono (word_mono le_rfl ((ray j).le n)))] at m
    obtain ⟨_, ⟨v, a, rfl⟩, w, b, eq⟩ := Submodule.mem_sup.1 m
    exact Submodule.mem_sup.2 ⟨ξ - v, by simpa [← eq], v, a, sub_add_cancel ..⟩
  · simp only [div_eq_mul_inv, ← Finset.sum_mul]
    exact mul_le_mul' ((G.iSup_le_sum ..).trans (Finset.sum_le_sum fun k _ => (G.anti_right (le_iSup _ k)).trans (G.map_le ..))) le_rfl

end FormsAsCovers.Summit.Far
