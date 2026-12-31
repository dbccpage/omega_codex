import Gln.GaussianModel.FiniteCovers.CostFunction.CellwiseGates
import Gln.GaussianModel.FiniteCovers.Probes.Average

noncomputable section
namespace FiniteCoverTheory
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Rules GaussianFoundations.Motives GaussianFoundations.Graphs MeasureTheory Set Filter Topology Lin.Sub
open Integers (placesOver)

variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow}
open Plane.Band
variable {P : Plane L Z} {w : ℕ} {τ : Aut L} {B : P.Band}

def Plane.Gates.vals (g : P.Gates) : Finset (Aut L) := g.2.1.finite.toFinset

theorem Plane.Gates.mem_of_values {g : P.Gates} (h : τ ∈ vals g) : τ ∈ P.Gate := by
  obtain ⟨z, rfl⟩ := (Finite.mem_toFinset _).1 h; exact g.2.2 z

open Plane.Gates (vals mem_of_values)

namespace Plane.Band
variable {X : L.Sub Unit} {r : ℝ} (h : HasShare (P.K B.w) B.ψ X r) (g : P.Gates)

theorem splits_values (B : P.Band) : Splits B.K (vals g) fun τ => B.cell (cellOf g.1 τ) := B.fibred.splits (g.2.1.isPartition _)

theorem dist_gate_smul_eq_two_mul_excess (X : B.J) : dist (g • X) X = 2 * exc (g • X) X := by simp [dist_eq_two_mul_excess]

include h

theorem glue_values : glue (vals g) (fun τ => B.cell (cellOf g.1 τ)) (fun _ => X) = X ⊔ B.K := by
  have s := B.splits_values g
  refine (eq_of_le_of_rk_le (sup_le (le_glue_self ..) (s.le_glue _)) ?_).symm
  have e := h isOpen_univ
  rw [indicator_univ, exc] at e
  rw [s.rk_glue, Finset.sum_congr rfl fun τ _ => h (isOpen_cellOf g.1 τ), ← Finset.mul_sum, s.sum_jetCorank]
  linarith

theorem corank_mul_excess_gate_le_sum : cork B.K * exc (g • jet B.K X) (jet B.K X) ≤ ∑ τ ∈ vals g, exc (τ • X) (X ⊔ B.cell (cellOf g.1 τ)) := by
  have l : (g • jet B.K X).1 ≤ glue (vals g) (fun τ => B.cell (cellOf g.1 τ)) (· • X) := le_glue_iff.2 fun τ m => by
    have := smul_sup_cell (B := B) (g := g) (isOpen_cellOf g.1 τ) (mem_of_values m) (fun z m _ => eq_of_mem_cellOf m) (jet B.K X)
    rw [val_jet, Aut.smul_sup, Gate.smul_K (mem_of_values m), sup_assoc, sup_eq_right.2 ((B.splits_values g).le τ m)] at this
    exact this ▸ le_sup_left
  rw [Jets.excess_jets_eq_div_corank, mul_div_cancel₀ _ (by rw [B.fibred.jetCorank_eq_mass_div₂]; exact (div_pos B.pos B.fibred.pos).ne'), val_jet, ← glue_values h g]
  refine ((excess_mono₃ l le_rfl).trans (excess_finsetInf_le_sum₆ ..)).trans (Finset.sum_le_sum fun τ _ => (excess_sup_le₂ ..).trans ?_)
  rw [excess_eq_zero₂.2 (le_sup_right (a := X)), add_zero]

end Plane.Band

namespace Marking
variable (M : Marking P) {M' : Marking P} (m : τ ∈ P.Gate)

theorem V_of_le (w) {t} (h : t ≤ -mass M.ψ) : M.V w t = ⊤ := top_le_iff.1 (le_of_eq_of_le (ite_eq_left h).symm (le_reg (M.tame_span w) t))

theorem V_of_pos (w) {t} (h : 0 < t) : M.V w t = ⊥ := le_bot_iff.1 ((reg_le (M.tame_span w) (half_lt_self h)).trans_eq (by
  have : 0 ≤ mass M.ψ := integral_nonneg M.profile.nonneg
  rw [ite_eq_right (by linarith), ite_eq_left (half_pos h)]))

@[simps] def join : Marking P := ⟨M.ψ, fun z => τ • M.N z ⊔ M.N z, M.profile, M.stepwise.comp fun X => τ • X ⊔ X,
  fun z => P.Rat.sup (P.Rat.relImage (P.rat_of_const m.1) (M.rat z)) (M.rat z), fun z => (On _).sup ((On _).relImage m.2 (M.inW z)) (M.inW z)⟩

theorem poly_join (l : mass M.ψ < w) : (M.join m).poly w = τ • M.poly w ⊔ M.poly w := by
  have f := P.fibred M.profile l
  have o z : P.IsSubspaceOfW (τ • M.N z) := (On _).relImage m.2 (M.inW z)
  have e : (fun φ => Aut.toMap τ (P.K w φ)) = P.K w := funext (Plane.Gate.smul_K m w)
  have := f.map_cellwise M.stepwise M.inW (isEmb_aut τ).toIsSpec (Q := P.IsSubspaceOfW) (by rwa [e]) o
  rw [e] at this
  exact (f.cellwise_sup (M.stepwise.comp (τ • ·)) o M.stepwise M.inW).symm.trans (congrArg (· ⊔ _) this.symm)

include m in
theorem smul_V_le (e : M'.ψ = M.ψ) (l : τ • M.poly w ≤ M'.poly w) (t) : τ • M.V w t ≤ M'.V w t := by
  refine le_of_tendsto_of_tendsto' (((Aut.toMap τ).continuous.tendsto _).comp (tendsto_reg (M.tame_span w) t)) (tendsto_reg (M'.tame_span w) t) fun s => ?_
  simp only [Function.comp, e]
  split_ifs <;> try simp
  refine (Aut.iso τ).le_symm_apply.1 (lub_le fun i => (Aut.iso τ).le_symm_apply.2 (le_trans ?_ (le_lub _ i)))
  change τ • (M.poly w ⊓ P.van w _) ≤ M'.poly w ⊓ P.van w _
  rw [Aut.smul_inf, Aut.smul_eq_self (X := P.van w _) m.2 (by simp)]
  exact inf_le_inf_right _ l

theorem V_le_join (l : mass M.ψ < w) (t) : τ • M.V w t ⊔ M.V w t ≤ (M.join m).V w t :=
  sup_le (M.smul_V_le (M' := M.join m) m rfl (le_sup_left.trans (M.poly_join m l).ge) t)
    (by simpa using M.smul_V_le (M' := M.join m) (w := w) (one_mem _) rfl (by simp [M.poly_join m l]) t)

theorem mean_join_le {η : ℝ} (h : ∀ z, M.ψ z ≠ 0 → exc (τ • M.N z) (M.N z) ≤ η) : (M.join m).mean - M.mean ≤ mass M.ψ * η := by
  have i (M : Marking P) : Integrable fun z => M.ψ z * (rk (M.N z) - 1) := (M.stepwise.comp (rk · - 1)).integrable M.profile.profile.integrable
  rw [Marking.mean, Marking.mean, ← integral_sub (i _) (i _), mass, ← integral_mul_const]
  refine integral_mono ((i _).sub (i _)) (M.profile.profile.integrable.mul_const _) fun z => ?_
  by_cases e : M.ψ z = 0
  · simp [e]
  have := mul_le_mul_of_nonneg_left (h z e) (M.profile.nonneg z)
  simp only [exc, join_ψ, join_N] at this ⊢; linarith

variable {M}

theorem Free.lt {β} (f : M.Free w β) : mass M.ψ < w := (le_add_of_nonneg_right (integral_nonneg f.profile.nonneg)).trans_lt f.width

theorem moves_on_le (d : ∀ z, M.ψ z ≠ 0 → B.ψ z = 0) (l : mass M.ψ + mass B.ψ < B.w) {g : P.Gates} {η : ℝ}
    (h : ∀ z, B.ψ z ≠ 0 → ∀ y, M.ψ y ≠ 0 → exc (g.1 z • M.N y) (M.N y) ≤ η) : moves (B := B) g (M.on B.w B.ψ) ≤ 2 * (mass M.ψ * η) := by
  have f : M.Free B.w B.ψ := ⟨B.profile, fun k => d _ k.1, l⟩
  have a (τ : vals g) : ∃ (u : ℝ → ℝ) (c : ℝ), Integrates u c ∧ c ≤ cork (B.cell (cellOf g.1 τ)) * (mass M.ψ * η) ∧
      ∀ t, exc (τ.1 • M.V B.w t) (M.V B.w t ⊔ B.cell (cellOf g.1 τ)) ≤ u t := by
    have m := mem_of_values τ.2
    have f' : (M.join m).Free B.w B.ψ := ⟨B.profile, fun k => d _ k.1, l⟩
    have o := isOpen_cellOf g.1 τ.1
    refine ⟨_, _, (integrates_rk_sub ((M.join m).on B.w B.ψ) (M.on B.w B.ψ)).mul (cork (B.cell (cellOf g.1 τ))), ?_, fun t => ?_⟩
    · by_cases e : (cellOf g.1 τ.1).indicator B.ψ = 0
      · rw [show B.cell (cellOf g.1 τ.1) = ⊤ from (congrArg (P.K B.w) e).trans (P.K_zero _)]; simp
      obtain ⟨z, e⟩ := Function.ne_iff.1 e
      obtain ⟨i, e⟩ := indicator_apply_ne_zero.1 e
      rw [f.mean_on B.pos, f'.mean_on B.pos]
      exact mul_le_mul_of_nonneg_left (M.mean_join_le m (eq_of_mem_cellOf i ▸ h z e)) (jetCorank_nonneg _)
    · have := rk_mono (sup_le_sup_right (M.V_le_join m f.lt t) (B.cell (cellOf g.1 τ)))
      have a := f.hasShare t o
      have b := f'.hasShare t o
      simp only [← law_Ici, f.law_on B.pos, f'.law_on B.pos]
      simp only [exc, sup_assoc] at a b this ⊢; linarith
  choose u c i le ge using a
  have k : 0 < cork B.K := by rw [B.fibred.jetCorank_eq_mass_div₂]; exact div_pos B.pos B.fibred.pos
  have a := ((integrates_dist (g • M.on B.w B.ψ) (M.on B.w B.ψ)).mul (cork B.K)).le ((Integrates.sum .univ i).mul 2) fun t => by
    have a := corank_mul_excess_gate_le_sum (f.hasShare t) g
    rw [← Finset.sum_coe_sort] at a
    rw [gate_smul_apply, dist_gate_smul_eq_two_mul_excess, map_apply]
    linarith [Finset.sum_le_sum (s := .univ) fun τ _ => ge τ t]
  have b := Finset.sum_le_sum (s := .univ) fun τ _ => le τ
  rw [← Finset.sum_mul, Finset.sum_coe_sort (vals g) fun τ => cork (B.cell (cellOf g.1 τ)), (B.splits_values g).sum_jetCorank] at b
  exact le_of_mul_le_mul_left (a.trans (by linarith)) k

end Marking
end FiniteCoverTheory
