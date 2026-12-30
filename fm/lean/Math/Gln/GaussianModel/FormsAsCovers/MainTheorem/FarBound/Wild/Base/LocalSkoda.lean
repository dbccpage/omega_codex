import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Base.SiegelLemma
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Refinement.Skoda

noncomputable section

namespace FormsAsCovers.Summit.Far.Wild.Base

open GaussianFoundations.Laurent Grand.Variety Grand.Limit Model.Over Finset
open Fibres.Finer (sec_congr)

variable {P α : Type} [Divisors P] {d : ℕ} {X : Model P d} (Y : X.Over) {E L : P → ℝ}

theorem convex_zero : IsConvex (0 : P → ℝ) := Divisors.unit_mem (zero_mem _)

theorem exists_axes (c : IsConvex L) : ∃ x : Fin (d + 1) → Subring.center Y.flat.Fn, (∀ i, (x i).1 ∈ Y.wideSec L) ∧ ∀ ⦃E s⦄, IsConvex E →
    s ∈ Y.wide.sec (E + (d + 1) • L) → ∃ b : _ → Y.flat.Fn, (∀ i, b i ∈ Y.wide.sec (E + d • L)) ∧ ∑ i, x i * b i = s := by
  refine (Fibres.Finer.exists_exact (F := Y.wide) rfl c).imp fun x => .imp_right fun h E s k m => ?_
  obtain ⟨b, m, e⟩ := h E k (fun S => if S = univ then s else 0) (fun S => by split_ifs with e; exacts [by simpa only [e, card_fin], zero_mem _])
    (funext fun S => sum_eq_zero fun i _ => by simp [show S.erase i ≠ univ from fun e => by simpa using e.ge (mem_univ i)])
  exact ⟨fun i => RamanujanBound.Koszul.sign i univ • b (univ.erase i), fun i => zsmul_mem (by simpa only [card_erase_of_mem (mem_univ i), card_fin] using! m (univ.erase i)) _,
    (sum_congr rfl fun _ _ => mul_smul_comm ..).trans ((congrFun e univ).trans (by simp))⟩

theorem skoda_many {V : α → P → ℝ} (c : ∀ i, IsConvex (V i)) (k : ℕ) {S : Finset α} (ne : S.Nonempty) (e : IsConvex E) :
    Y.wide.sec (E + (k + #S * (k + d)) • S.sup' ne V) ≤ ⨆ i, Y.wide.sec (E + (#S * (k + d)) • S.sup' ne V + k • V i) := by
  induction ne using Nonempty.cons_induction generalizing E with
  | singleton i => exact le_iSup_of_le i fun _ m => sec_congr m (by rw [sup'_singleton]; module)
  | cons i S _ ne h =>
    have w : IsConvex (S.sup' ne V) := sup'_induction _ _ (fun _ a _ => Divisors.sup_mem a) fun i _ => c i
    rw [sup'_cons ne, card_cons]
    intro s m
    obtain ⟨a, x, b, y, rfl⟩ := Fibres.Finer.skoda (F := Y.wide) rfl e (c i) w k (k + #S * (k + d)) (sec_congr m)
    refine add_mem (AddSubgroup.mem_iSup_of_mem i (sec_congr x)) ((h (e.plus (IsConvex.nsmul' (Divisors.sup_mem (c i) w) (k + d)))).trans
      (iSup_mono fun j => wideSec_mono ?_) (sec_congr y))
    exact (le_add_of_nonneg_right (nsmul_nonneg (sub_nonneg.2 (le_sup_right (a := V i) (b := S.sup' ne V))) (#S * (k + d)))).trans_eq (by module)

end FormsAsCovers.Summit.Far.Wild.Base
