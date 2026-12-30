import Gln.GaussianModel.Arakelov.MatrixModules.LocalSummands

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Arakelov.Graded
open Finset Function Graded.Mod Layers
open QuaternionForms (Gauge)
open scoped ENNReal
variable {G A Λ σ : Type} [AddCommGroup G] [Ring A] [Ring Λ] [LinearOrder σ] [Fintype σ] {𝒜 : Graded G A} {r s t n : ℕ} (μ : Gauge Λ) {T : 𝒜.Mod Λ} {a : G} {ε : ℝ≥0∞}

theorem Mod.along_update (z : σ → 𝒜.Central) (j p q) : T.along μ (update z j (p * q)) a ≤ T.along μ (update z j q) (a + p.deg) + T.along μ (update z j p) a := by
  have c (p q) := (Commute.all p q).map T.ops
  have := kosLength_mul μ T.part (z := (T.ops <| z ·)) (fun _ _ => c ..) (fun _ => c p _) (fun _ => c q _) (c ..) (T.acts.raises p) (T.acts.raises q) (z · |>.deg) j a
  simp only [← kosLength_eq, apply_update (fun _ => T.ops), apply_update fun _ => Central.deg, map_mul]
  exact this

namespace Axes
variable (x : 𝒜.Axes r) (y : 𝒜.Axes s)

def pairs : Fin ((r + 1) * s + r + 1) ≃ Fin (r + 1) × Fin (s + 1) := (finProdFinEquiv (m := r + 1) (n := s + 1)).symm

@[simps unit form] def prod : 𝒜.Axes ((r + 1) * s + r) :=
  ⟨⊤, x.unit + y.unit, trivial, fun k => x.form (pairs k).1 * y.form (pairs k).2, fun _ => 𝒜.mul_mem' (x.mem _) (y.mem _), fun _ f => (x.central _ f).mul_left (y.central _ f)⟩

theorem along_le_of_dvd (z : σ → 𝒜.Central) (dvd : ∀ j, ∃ k, ∃ g ∈ 𝒜.deg (x.unit - (z k).deg), x.form j = (z k).val * g)
    (h : ∀ V : Finset σ, ∀ q ≤ reach r 1, T.koszulDefect μ x (a + ∑ k ∈ V, (z k).deg + q • x.unit) ≤ ε) : T.along μ z a ≤ (loss r 1 * 2 ^ Fintype.card σ : ℕ) * ε := by
  refine (x.along_le μ z one_pos (fun _ _ j => ?_) h).trans (by simp)
  obtain ⟨k, g, m, e⟩ := dvd j
  exact ⟨fun i => if i = k then g else 0, fun i => by by_cases h : i = k <;> simp [h, m], by simp [e]⟩

theorem exists_prod (r s : ℕ) : ∃ n C : ℕ, ∀ {G A Λ : Type} [AddCommGroup G] [Ring A] [Ring Λ] {𝒜 : Graded G A} (μ : Gauge Λ) (x : 𝒜.Axes r) (y : 𝒜.Axes s) {T : 𝒜.Mod Λ} {a ε},
    (∀ p ≤ n, ∀ q ≤ n, T.koszulDefect μ x (a + p • x.unit + q • y.unit) ≤ ε ∧ T.koszulDefect μ y (a + p • x.unit + q • y.unit) ≤ ε) → T.koszulDefect μ (x.prod y) a ≤ C * ε := by
  suffices ∀ S : Finset _, ∃ n C : ℕ, ∀ {G A Λ : Type} [AddCommGroup G] [Ring A] [Ring Λ] {𝒜 : Graded G A} (μ : Gauge Λ) (x : 𝒜.Axes r) (y : 𝒜.Axes s) {T : 𝒜.Mod Λ} {a ε} (z : _ → _),
      (∀ k, if k ∈ S then z k = (x.prod y).axis k else z k = x.axis (pairs k).1 ∨ z k = y.axis (pairs k).2) →
      (∀ p ≤ n, ∀ q ≤ n, T.koszulDefect μ x (a + p • x.unit + q • y.unit) ≤ ε ∧ T.koszulDefect μ y (a + p • x.unit + q • y.unit) ≤ ε) → T.along μ z a ≤ C * ε from
    have ⟨n, C, h⟩ := this univ; ⟨n, C, fun μ x y T _ _ k => (T.along_axis μ).ge.trans (h μ x y _ (by simp) k)⟩
  intro S
  induction S using Finset.induction with
  | empty =>
    let m := (r + 1) * s + r + 1
    refine ⟨m + reach r 1 + reach s 1, loss r 1 * 2 ^ Fintype.card (Fin m) + loss s 1 * 2 ^ Fintype.card (Fin m), fun μ x y T a ε z e h => ?_⟩
    simp only [notMem_empty, ite_false] at e
    have sum (V : Finset _) : ∃ p q : ℕ, p + q = #V ∧ ∑ k ∈ V, (z k).deg = p • x.unit + q • y.unit := by
      induction V using Finset.induction with
      | empty => exact ⟨0, 0, by simp⟩
      | insert k V n h =>
        obtain ⟨p, q, c, h⟩ := h
        rw [sum_insert n, card_insert_of_notMem n, h]
        obtain e | e := e k <;> rw [e, axis_deg]
        exacts [⟨p + 1, q, by omega, by module⟩, ⟨p, q + 1, by omega, by module⟩]
    have card (V : Finset (Fin m)) : #V ≤ m := V.card_le_univ.trans (by simp)
    obtain k | k : (∀ i, ∃ k, z k = x.axis i) ∨ ∀ j, ∃ k, z k = y.axis j := by
      by_contra! ⟨⟨i, p⟩, j, q⟩; simpa [p, q] using e (pairs.symm (i, j))
    · refine (x.along_le_of_dvd μ z (ε := ε) (fun i => (k i).imp fun _ e => ⟨1, by simp [e, Graded.one_mem]⟩) fun V t l => ?_).trans (by gcongr; exact le_self_add)
      obtain ⟨p, q, c, e⟩ := sum V
      have := card V
      exact (congrArg _ (by rw [e]; module)).trans_le (h (p + t) (by omega) q (by omega)).1
    · refine (y.along_le_of_dvd μ z (ε := ε) (fun i => (k i).imp fun _ e => ⟨1, by simp [e, Graded.one_mem]⟩) fun V t l => ?_).trans (by gcongr; exact le_add_self)
      obtain ⟨p, q, c, e⟩ := sum V
      have := card V
      exact (congrArg _ (by rw [e]; module)).trans_le (h p (by omega) (q + t) (by omega)).2
  | insert k S m H =>
    obtain ⟨n, C, H⟩ := H
    refine ⟨n + 1, C + C, fun μ x y T a ε z e h => ?_⟩
    have : z k = x.axis (pairs k).1 * y.axis (pairs k).2 := (show _ = (x.prod y).axis k by simpa using e k)
    rw [← update_eq_self k z, this, Nat.cast_add, add_mul _ _ ε]
    refine (along_update ..).trans (add_le_add (H μ x y _ (fun i => ?_) fun p l q l' => ?_) (H μ x y _ (fun i => ?_) fun p l q l' => h p (by omega) q (by omega)))
    on_goal 2 => convert h (p + 1) (by omega) q (by omega) using 3 <;> rw [axis_deg] <;> module
    all_goals by_cases h : i = k; exacts [by simp [h, m], by simpa [h] using e i]

def Divides (z : 𝒜.Axes t) (y : 𝒜.Axes s) : Prop := ∀ j, ∃ k, ∃ g ∈ 𝒜.deg (y.unit - z.unit), y.form j = z.form k * g

end Axes
end Arakelov.Graded
