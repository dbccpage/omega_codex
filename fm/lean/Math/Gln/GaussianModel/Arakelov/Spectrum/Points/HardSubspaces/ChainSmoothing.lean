import Gln.GaussianModel.MaassForms.HardSubspace.Permutations.ProjectorControl

noncomputable section
namespace GaussianFoundations.Points.Hardness
open Maass.HardSubspace₂.Permutations Finset Function
variable {Λ Λ' I J : Type*} [Lattice Λ] [BoundedOrder Λ] [Lattice Λ'] [BoundedOrder Λ'] {F F' : ℕ → Λ} {T d : ℕ}

structure Chain (T : ℕ) (F : ℕ → Λ) : Prop where
  anti : Antitone F
  bot {t} : T ≤ t → F t = ⊥

theorem Chain.map (h : Chain T F) {f : Λ → Λ'} (m : Monotone f) (b : f ⊥ = ⊥) : Chain T fun t => f (F t) :=
  ⟨m.comp_antitone h.anti, fun l => by simp only [h.bot l, b]⟩

theorem sorted_of_antitone (h : Antitone F) (T t) : sorted F T (t + 1) = if t < T then F t else ⊥ := by
  induction T generalizing t with
  | zero => simp
  | succ T ih =>
    rw [sorted_succ, ih]
    obtain l | rfl | l := lt_trichotomy t T
    · simpa [l, l.le] using inf_le_of_right_le (h l.le)
    · simpa using le_sorted (fun _ l => h l.le) le_rfl
    · simp [l.not_gt, l.not_ge, sorted_eq_bot F l]

theorem Chain.sorted (h : Chain T F) (t) : sorted F T (t + 1) = F t := by
  rw [sorted_of_antitone h.anti]; split_ifs with l; exacts [rfl, (h.bot (not_lt.1 l)).symm]

theorem chain_sorted (F : ℕ → Λ) (T) : Chain T fun t => sorted F T (t + 1) :=
  ⟨fun _ _ l => sorted_antitone F T (by omega), fun l => sorted_eq_bot F (by omega)⟩

theorem sorted_add (h : ∀ t, F (t + d) ≤ F' t) (r) : sorted F T (r + d) ≤ sorted F' T r := by
  induction d generalizing F with
  | zero => exact sorted_mono (fun t _ => h t) r
  | succ d ih => exact (sorted_monotone F _ T.le_succ).trans ((sorted_shift (fun _ => le_rfl) ..).trans (ih h))

def sortBy (g : Λ → Λ) (T : ℕ) (F : ℕ → Λ) (t : ℕ) : Λ := g^[t] (sorted (fun s => g^[s] (F s)) T (t + 1))

def smooth (g : J → Λ → Λ) (T : ℕ) (l : List J) (F : ℕ → Λ) : ℕ → Λ := l.foldr (fun j => sortBy (g j) T) F

theorem smooth_cons {g : J → Λ → Λ} {j l} : smooth g T (j :: l) F = sortBy (g j) T (smooth g T l F) := rfl

theorem smooth_append {g : J → Λ → Λ} {l m} : smooth g T (l ++ m) F = smooth g T l (smooth g T m F) := List.foldr_append

theorem smooth_rel (R : Λ → Λ' → Prop) {g : J → Λ → Λ} {g' : J → Λ' → Λ'} {F' : ℕ → Λ'} (top : R ⊤ ⊤) (bot : R ⊥ ⊥)
    (sup : ∀ {a b c d}, R a c → R b d → R (a ⊔ b) (c ⊔ d)) (inf : ∀ {a b c d}, R a c → R b d → R (a ⊓ b) (c ⊓ d))
    (map : ∀ j {a b}, R a b → R (g j a) (g' j b)) (h : ∀ t, R (F t) (F' t)) (l t) : R (smooth g T l F t) (smooth g' T l F' t) := by
  have it j (n) {a b} (h : R a b) : R ((g j)^[n] a) ((g' j)^[n] b) := by induction n <;> simp [iterate_succ_apply', -iterate_succ, *]
  induction l generalizing t with
  | nil => exact h t
  | cons j l ih => exact it j t (sorted_rel R top bot sup inf (fun s _ => it j s (ih s)) _)

theorem map_smooth (f : Λ → Λ') {g : J → Λ → Λ} {g' : J → Λ' → Λ'} (top : f ⊤ = ⊤) (bot : f ⊥ = ⊥) (sup : ∀ a b, f (a ⊔ b) = f a ⊔ f b)
    (inf : ∀ a b, f (a ⊓ b) = f a ⊓ f b) (map : ∀ j a, f (g j a) = g' j (f a)) (l t) : f (smooth g T l F t) = smooth g' T l (fun t => f (F t)) t := by
  apply smooth_rel (f · = ·) <;> simp_all

variable [RankLattice Λ]

structure Reflection (g : Λ → Λ) : Prop where
  mono : Monotone g
  invol : Involutive g
  rk_eq (a) : rk (g a) = rk a

def drop (T d : ℕ) (F F' : ℕ → Λ) : ℝ := ∑ t ∈ range T, exc (F (t + d)) (F' t)

namespace Reflection
variable {g : Λ → Λ} (h : Reflection g)
include h

def iso : Λ ≃o Λ := h.invol.toPerm.toOrderIso h.mono h.mono

theorem iterate (n) : Reflection g^[n] := ⟨h.mono.iterate n, h.invol.leftInverse.iterate n, by induction n <;> simp [h.rk_eq, *]⟩

theorem excess_map_eq₂ (a b) : exc (g a) (g b) = exc a b := by rw [exc, exc, ← h.rk_eq (a ⊔ b), h.rk_eq b]; exact congr(rk $(h.iso.map_sup a b) - _).symm

theorem shift (l : ∀ t, F (t + d) ≤ F' t) (t) : sortBy g T F (t + d) ≤ sortBy g T F' t := by
  rw [sortBy, iterate_add_apply, add_right_comm]
  refine h.mono.iterate t ((iso_sorted (h.iterate d).iso ..).trans_le (sorted_add (fun s => ?_) _))
  change g^[d] (g^[s + d] _) ≤ _
  rw [congrArg (g^[·]) (add_comm s d), iterate_add_apply, (h.iterate d).invol]; exact h.mono.iterate s (l s)

end Reflection

variable {g : J → Λ → Λ} (h : ∀ j, Reflection (g j)) (l : List J)
include h

theorem smooth_shift (o : ∀ t, F (t + d) ≤ F' t) : ∀ t, smooth g T l F (t + d) ≤ smooth g T l F' t := by
  induction l with
  | nil => exact o
  | cons j l ih => exact (h j).shift ih

theorem Chain.smooth (c : Chain T F) : Chain T (smooth g T l F) := by
  refine ⟨antitone_nat_of_succ_le (smooth_shift h l fun t => c.anti t.le_succ), fun {t} o => ?_⟩
  obtain _ | ⟨j, l⟩ := l; exact c.bot o
  rw [smooth_cons, sortBy, sorted_eq_bot _ (by omega)]; exact ((h j).iterate t).iso.map_bot

theorem sum_rk_smooth (F) : ∑ t ∈ range T, rk (smooth g T l F t) = ∑ t ∈ range T, rk (F t) := by
  induction l with
  | nil => rfl
  | cons j l ih => simp only [smooth_cons, sortBy, ((h j).iterate _).rk_eq, sum_rk_sorted, ih]

theorem drop_smooth : drop T d (smooth g T l F) (smooth g T l F') ≤ drop T d F F' := by
  have := sum_rk_smooth (T := T) h l fun t => F (t + d) ⊔ F' t
  simp only [drop, exc, sum_sub_distrib]; rw [← this, sum_rk_smooth h l F']
  refine sub_le_sub_right (sum_le_sum fun t _ => rk_mono (sup_le (smooth_shift h l (fun _ => le_sup_left) t) ?_)) _
  exact smooth_shift (d := 0) h l (fun _ => le_sup_right) t

theorem total_smooth : total T (smooth g T l F) (smooth g T l F') ≤ total T F F' := by
  simp only [total, dist_eq_excess_add_excess, sum_add_distrib]; exact add_le_add (drop_smooth (d := 0) h l) (drop_smooth (d := 0) h l)

theorem cost_total_smooth_le_two_mul_energy_sub (F) : total T F (smooth g T l F) ≤ 2 * (energy T F - energy T (smooth g T l F)) := by
  induction l with
  | nil => simp [smooth]
  | cons j l ih =>
    grw [total_triangle T F (smooth g T l F), ih, smooth_cons]; generalize smooth g T l F = G
    have e t a b : dist a ((g j)^[t] b) = dist ((g j)^[t] a) b := by
      conv_lhs => rw [← ((h j).iterate t).invol a]
      simp only [dist_eq_excess_add_excess, ((h j).iterate t).excess_map_eq₂]
    have := total_sorted_le T fun s => (g j)^[s] (G s)
    simp only [total, energy, sortBy, e, ((h j).iterate _).rk_eq] at this ⊢; linarith

theorem smooth_steps {j} (m : j ∈ l) (c : ∀ i a, g j (g i a) = g i (g j a)) (F) : ∀ t, g j (smooth g T l F (t + 1)) ≤ smooth g T l F t := by
  obtain ⟨l, l', rfl⟩ := List.append_of_mem m
  have e {F} := map_smooth (F := F) (T := T) (g j) (h j).iso.map_top (h j).iso.map_bot (h j).iso.map_sup (h j).iso.map_inf c
  simp only [smooth_append, e]; refine smooth_shift h l fun t => ?_
  rw [← e, smooth_cons, sortBy, iterate_succ_apply', (h j).invol]; exact (h j).mono.iterate t (sorted_antitone _ _ (Nat.le_succ _))

theorem total_smooth_le_two_mul_of_fixed (c : Chain T F) {B : ℕ → Λ} (fix : ∀ j ∈ l, ∀ t, g j (B t) = B t) : total T F (smooth g T l F) ≤ 2 * total T F B := by
  let A t := sorted B T (t + 1)
  have a : total T F A ≤ total T F B := by simpa only [c.sorted, total] using sum_dist_sorted_le F B T
  have e : smooth g T l A = A := by
    induction l with
    | nil => rfl
    | cons j l ih =>
      have e t : g j (A t) = A t := (iso_sorted (h j).iso ..).trans (sorted_congr (fun t _ => fix j (by simp) t) _)
      ext t; rw [smooth_cons, ih (by grind)]
      simp only [sortBy, iterate_fixed (e _)]; rw [(chain_sorted B T).sorted, iterate_fixed (e _)]
  have b := total_smooth (T := T) (F := A) (F' := F) h l
  rw [e, total_comm T A F] at b; linarith [total_triangle T F A (smooth g T l F)]

omit h
variable [Fintype I] [DecidableEq I] [Fintype J]

def pairs (S : Finset I) : List (I × J) := univ.toList.filter (· ∈ S) ×ˢ univ.toList

theorem sum_total_erase {g : I × J → Λ → Λ} (h : ∀ j, Reflection (g j)) (S : Finset I) (F) :
    ∑ i ∈ S, total T (smooth g T (pairs S) F) (smooth g T (pairs (S.erase i)) F) ≤ 2 * T ^ 2 * rk (⊤ : Λ) := by
  let O (l : List I) (S : Finset I) := smooth g T (l.filter (· ∈ S) ×ˢ univ.toList) F
  have key (l : List I) (n : l.Nodup) : ∑ i ∈ l.toFinset, total T (O l S) (O l (S.erase i)) ≤ 2 * (energy T F - energy T (O l S)) := by
    induction l with
    | nil => simp [O, smooth]
    | cons j l ih =>
      obtain ⟨m, n⟩ := List.nodup_cons.1 n
      have e S : O (j :: l) S = smooth g T (if j ∈ S then univ.toList.map (j, ·) else []) (O l S) := by
        by_cases k : j ∈ S <;> simp [O, k, smooth]
      rw [List.toFinset_cons, sum_insert (by simpa), show O (j :: l) (S.erase j) = O l S by simp only [O]; congr 2; simpa using List.filter_congr (by grind), total_comm, e]
      refine (add_le_add (cost_total_smooth_le_two_mul_energy_sub h ..) ((sum_le_sum fun i k => ?_).trans (ih n))).trans (by linarith)
      simp only [e, mem_erase, show j ≠ i by grind [List.mem_toFinset], ne_eq, not_false_eq_true, true_and]; exact total_smooth h _
  have a := key univ.toList (nodup_toList _)
  rw [toList_toFinset] at a
  refine (sum_le_univ_sum_of_nonneg fun _ => sum_nonneg fun _ _ => dist_nonneg).trans (a.trans ?_)
  have b : 0 ≤ energy T (O univ.toList S) := sum_nonneg fun t _ => mul_nonneg t.cast_nonneg (rk_nonneg _)
  have c : energy T F ≤ _ := sum_le_card_nsmul _ _ (T * rk (⊤ : Λ)) fun t m => mul_le_mul (mod_cast (mem_range.1 m).le) (rk_mono le_top) (rk_nonneg _) T.cast_nonneg
  rw [card_range, nsmul_eq_mul] at c; linarith

end GaussianFoundations.Points.Hardness
