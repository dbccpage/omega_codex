import Gln.GaussianModel.AllRanks.Zeros.GeneratingSeriesHypotheses
import Gln.GaussianModel.AllRanks.Zeros.Residue

noncomputable section
namespace Grand.Zero
open Zeta 𝔸 Filter Topology
open RamanujanBound.Cusp (GA global)
open Grand.Cusp (detNorm detNorm_pos)
variable {n k o : ℕ} [HasField n] {s : ℂ} {ι B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B] [CompleteSpace B]

def below (j : ℤ) : ℕ × ι ≃ {a : ℤ × ι // a.1 < j} :=
  ⟨fun a => ⟨(j - 1 - a.1, a.2), by dsimp; omega⟩, fun a => ((j - 1 - a.1.1).toNat, a.1.2), fun _ => by simp, fun a => by have := a.2; ext <;> dsimp; omega⟩

def above (j : ℤ) : ℕ × ι ≃ {a : ℤ × ι // ¬a.1 < j} :=
  ⟨fun a => ⟨(j + a.1, a.2), by dsimp; omega⟩, fun a => ((a.1.1 - j).toNat, a.1.2), fun _ => by simp, fun a => by have := a.2; ext <;> dsimp; omega⟩

def layer (F : ℤ × ι → Test (Fin n × Fin k) B) (j : ℤ) : GA k (Fld n) → B := thetas fun i => (F (j, i)).mat

section
variable {F Z : ℤ × ι → Test (Fin n × Fin k) B}

omit [CompleteSpace B] in
theorem Family.before (h : Family F) (j) : Sparse fun a : {a : ℤ × ι // a.1 < j} => (F a).mat := h.sparse j Subtype.val_injective (·.2.le)

omit [CompleteSpace B] in
theorem Family.after (h : Family F) (j) : Crowded fun a : {a : ℤ × ι // ¬a.1 < j} => (F a).mat := h.crowded j Subtype.val_injective (not_lt.1 ·.2)

theorem Family.hasSum_layer (h : Family F) (j γ) : HasSum (fun i => theta (F (j, i)).mat γ) (layer F j γ) :=
  ((h.sparse j (Prod.mk_right_injective j) fun _ => le_rfl).summable γ).of_norm.hasSum

theorem Closed.hasSum_before (h : Closed F Z) (j γ) : HasSum (fun a : {a : ℤ × ι // a.1 < j} => term F Z a γ)
    (thetas (fun a : {a : ℤ × ι // a.1 < j} => (F a).mat) γ - Real.log (detNorm γ) • thetas (fun a : {a : ℤ × ι // a.1 < j} => (Z a).mat) γ) :=
  ((h.main.before j).summable γ).of_norm.hasSum.sub (((h.log.before j).summable γ).of_norm.hasSum.const_smul _)

theorem Closed.upTo_eq_neg (h : Closed F Z) (j γ) : upTo F Z j γ =
    -(thetas (fun a : {a : ℤ × ι // ¬a.1 < j} => (F a).mat) γ - Real.log (detNorm γ) • thetas (fun a : {a : ℤ × ι // ¬a.1 < j} => (Z a).mat) γ) :=
  eq_neg_of_add_eq_zero_left <| (HasSum.add_compl (f := (term F Z · γ)) (s := {a | a.1 < j}) (h.hasSum_before j γ).summable.hasSum
    (((h.main.after j).summable γ).of_norm.hasSum.sub (((h.log.after j).summable γ).of_norm.hasSum.const_smul (Real.log (detNorm γ))))).tsum_eq.symm.trans (h.total γ)

theorem Closed.hasSum (h : Closed F Z) (j : ℤ) (γ) : HasSum (fun i : ℕ => layer F (j - 1 - i) γ - Real.log (detNorm γ) • layer Z (j - 1 - i) γ) (upTo F Z j γ) := by
  have := (below j).hasSum_iff.2 (h.hasSum_before j γ).summable.hasSum
  refine HasSum.prod_fiberwise this fun i => ?_
  have := (h.main.hasSum_layer (j - 1 - i) γ).sub ((h.log.hasSum_layer (j - 1 - i) γ).const_smul (Real.log (detNorm γ)))
  exact this

theorem Closed.upTo_succ (h : Closed F Z) (j : ℤ) (γ) : upTo F Z (j + 1) γ = upTo F Z j γ + (layer F j γ - Real.log (detNorm γ) • layer Z j γ) :=
  eq_add_of_sub_eq <| HasSum.unique (by simpa [sub_add_eq_sub_sub_swap] using (hasSum_nat_add_iff' 1).2 (h.hasSum (j + 1) γ)) (h.hasSum j γ)

end

variable (f : Root n s o) {F Z : ℤ × ι → Test (Fin n × Fin (frank n)) B}

theorem Closed.entire (h : Closed F Z) (j) : f.Entire (upTo F Z j) := by
  have e : upTo F Z j = _ := funext fun γ => (h.hasSum_before j γ).tsum_eq
  refine f.entire_of_bounds ?_ (((h.main.before j).isSparse.add (h.log.before j).isSparse.log).mono fun γ => ?_)
    (((h.main.after j).isDense.add (h.log.after j).isDense.log).mono fun γ => ?_)
  · rw [e]; exact ((h.main.before j).continuous.sub ((Cusp.continuous_detNorm.log fun γ => (detNorm_pos γ).ne').smul (h.log.before j).continuous)).stronglyMeasurable
  · grw [e, enorm_sub_le, enorm_smul]; gcongr <;> exact enorm_tsum_le_tsum_enorm
  · grw [h.upTo_eq_neg, enorm_neg, enorm_sub_le, enorm_smul]; gcongr <;> exact enorm_tsum_le_tsum_enorm

variable [Countable ι]

theorem Family.hasSum_moment (h : Family F) (j l) : HasSum (fun i => moment (f.period (theta (F (j, i)).mat)) l s) (moment (f.period (layer F j)) l s) :=
  f.hasSum_moment (fun _ => measurable_theta _) (h.sparse j (Prod.mk_right_injective j) fun _ => le_rfl).isSparse (h.crowded j (Prod.mk_right_injective j) fun _ => le_rfl).isDense l s

theorem Family.vanishes (h : Family F) (j) : f.Vanishes (layer F j) :=
  have a := h.sparse j (Prod.mk_right_injective j) fun _ => le_rfl
  ⟨f.entire_of_bounds a.continuous.stronglyMeasurable (a.isSparse.mono fun _ => enorm_tsum_le_tsum_enorm)
    ((h.crowded j (Prod.mk_right_injective j) fun _ => le_rfl).isDense.mono fun _ => enorm_tsum_le_tsum_enorm),
    fun l m => (h.hasSum_moment f j l).unique (hasSum_zero.congr_fun fun _ => (f.vanishes_theta _).moment_eq l m)⟩

theorem Closed.res_faces {F Z : ℤ × ι → Test (Fin n × Fin (frank n + 1)) B} (h : Closed F Z) (a : SparseFaces F) (b : SparseFaces Z) (i) (L : B →L[ℂ] ℂ) :
    f.res (fun γ => L (faces i F γ)) = 0 ∧ f.res (fun γ => L (faces i Z γ)) = 0 := by
  have ser {F : ℤ × ι → Test (Fin n × Fin (frank n + 1)) B} (h : Family F) : IsSeries (fun a : ℕ × ι => push L (F (below 0 a))) fun a : ℕ × ι => push L (F (above 0 a)) :=
    .of_le ((h.push L).1.imp fun _ l => ⟨l.1, fun _ => ⟨l.2 _, l.2 _⟩⟩) (((h.push L).before 0).comp (below 0).injective :) (((h.push L).after 0).comp (above 0).injective :)
  have tot {F : ℤ × ι → Test (Fin n × Fin (frank n + 1)) B} (h : Family F) (γ) : Zeta.total (fun a : ℕ × ι => push L (F (below 0 a))) (fun a : ℕ × ι => push L (F (above 0 a))) γ =
      L (thetas (fun a : {a : ℤ × ι // a.1 < 0} => (F a).mat) γ + thetas (fun a : {a : ℤ × ι // ¬a.1 < 0} => (F a).mat) γ) := by
    simp only [Zeta.total, thetas, theta_push, map_add]
    rw [L.map_tsum ((h.before 0).summable γ).of_norm, L.map_tsum ((h.after 0).summable γ).of_norm, ← (below 0).tsum_eq, ← (above 0).tsum_eq]
  have fin {F : ℤ × ι → Test (Fin n × Fin (frank n + 1)) B} (a : SparseFaces F) {F'} (h : f.Balances s o (fun a : ℕ × ι => push L (F (below 0 a))) F') :
      f.res (fun γ => L (faces i F γ)) = 0 := by
    choose G e using fun a => exists_face i (F a)
    have p (a) : face i (push L (F a)).mat = (push L (G a)).mat := funext fun X => by
      rw [mat_push, e]; cases i; exacts [rfl, L.integral_comp_comm (integrable_face (F a) X)]
    have S := a 0 (Subtype.val_injective (p := (·.1 < 0))) (·.2.le) i
    have := (h i).2 o le_rfl
    simp only [faces, thetas, ← e, p] at S this ⊢
    rw [← f.period_tsum (fun _ => measurable_theta _) ((S.comp (below 0).injective).mono ‖L‖₊ fun a γ => by rw [theta_push]; exact L.le_opNorm _).isSparse.slow] at this
    simpa only [Root.res, theta_push, L.map_tsum (S.summable _).of_norm, fun γ => (below 0).tsum_eq fun a => L (theta (G a.1).mat γ)] using this
  refine (f.balances (ser h.main) (ser h.log) fun γ => ?_).imp (fin a) (fin b)
  rw [tot h.main, tot h.log, ← L.map_smul_of_tower]
  exact congrArg L (by linear_combination (norm := module) (h.hasSum_before 0 γ).tsum_eq.symm.trans (h.upTo_eq_neg 0 γ))

end Grand.Zero
