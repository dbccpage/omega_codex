import Gln.GaussianModel.FiniteCovers.GenericPrime.Fibre.Basic
import Gln.GaussianModel.FiniteCovers.GenericPrime.Fit.Pairings
import Gln.GaussianModel.RankTwo.Square.Kernels.SharpLiouville

noncomputable section
namespace FiniteCoverTheory.Generic
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Rules GaussianFoundations.Graphs Set Filter
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {P : Plane L Z} {w : ℕ} {b H H' ε κ : ℝ} {A B : L.SubspaceFlag} {X X' : L.Sub Unit} {ψ : Z → ℝ}

theorem Meets.mono (h : Meets P A B κ H) (l : H ≤ H') : Meets P A B κ H' := fun _ _ o p m =>
  ⟨(h o p m).1, (h o p m).2.trans (by gcongr)⟩

theorem rk_jet_inf_sections {y : P.c.Point} (g : P.Generic y) (h : P.Sloped 1 X) (x : P.IsSubspaceOfW X') (d : y.Dom (P.Γ w X)) (d' : y.Dom X')
    (o : IsOpenProfile ψ) (p : 0 < mass ψ) (m : mass ψ + 1 ≤ w) :
    rk (jet (P.K w ψ) X' ⊓ jet _ (P.Γ w X)) ∈ Icc (rk (y X' ⊓ X)) (rk (y X' ⊓ X) + ht X / mass ψ) := by
  have q := o.profile
  have n' : (0 : ℝ) < w := by linarith
  have n : 0 < w := mod_cast n'
  have c := (P.fibred o (w := w) (by linarith)).jetCorank_eq_mass_div₂
  have r := g.regular q
  have e : rk (jet (P.K w ψ) X' ⊓ jet _ (P.Γ w X)) = rk X - w * exc (P.Γ w X) (y X' ⊔ P.van w (y.graph ψ)) / mass ψ := by
    have a := excess_eq_rank_sub_rank_inf₂ (jet (P.K w ψ) (P.Γ w X)) (jet _ X')
    have k : exc (P.Γ w X ⊔ P.K w ψ) (X' ⊔ P.K w ψ) = exc (P.Γ w X) (X' ⊔ P.K w ψ) := by simp only [exc]; congr 2; order
    rw [Jets.excess_jets_eq_div_corank, rk_jet, sh, excess_sections_eq h o m, val_jet, val_jet, k, ← y.emb.exc_apply_apply d (y.Dom.sup d' (g.dom_K w q)),
      y.emb.map_sup d' (g.dom_K w q), g.apply_K w q, y.map_const (P.const_Γ w X), c, inf_comm] at a
    field_simp at a ⊢; linarith
  have up := P.excess_sections_van_le n h.rat h.off r (y.const X') (y.on x)
  have low : excMod (y.graph ψ) X (y X') ≤ (P.F w).width * exc (P.Γ w X) (y X' ⊔ _) + h1 ⊥ X ((P.F w).width - ∫ v, y.graph ψ v) :=
    (P.F w).length_le_excess (P.c.reg_of_alg h.rat) h.bdl (On.mono h.off (compl_subset_compl.2 (P.sites_le w))) (y.const X')
      (On.mono (y.on x) (compl_subset_compl.2 (P.sites_le w))) ⟨_, r⟩
  have liou := RankTwoForms.Square.liouville h.bdl (y.isBundle_point_apply X') r.integrable r.nonneg
  rw [← P.van_eq w r, P.width n] at low
  rw [g.integral q] at up low liou
  rw [(sloped_mono h (by linarith)).h1] at low
  rw [(y.neutral X').2] at liou
  rw [excess_eq_rank_sub_rank_inf₂ X, inf_comm X] at up liou
  rw [e]
  constructor <;> field_simp <;> linarith [ht_nonneg (Bdl.inf (y.isBundle_point_apply X') h.bdl), ht_nonneg (Bdl.sup h.bdl (y.isBundle_point_apply X'))]

theorem mean_eq_of_rk {α β : Type*} [Lattice α] [BoundedOrder α] [RankLattice α] [Lattice β] [BoundedOrder β] [RankLattice β] {y : GaussianFoundations.Flag α}
    {z : GaussianFoundations.Flag β} (top : rk (⊤ : α) = rk (⊤ : β)) (e : ∀ t, rk (y t) = rk (z t)) : y.mean = z.mean :=
  (integrates_mean y).unique (integrates_mean z) fun t => by rw [top, e]

theorem exists_meets (a : A.HasFiniteBoundedLaw b) (r : A.In (P.Rat ·)) (x : A.In P.IsSubspaceOfW) (l : Light P b H B) {D : Set (L.Sub Unit)} (fin : D.Finite)
    (c : ∀ X ∈ D, P.Const X) : ∃ A' : L.SubspaceFlag, A'.HasFiniteBoundedLaw b ∧ A'.In (P.Const ·) ∧ A'.mean = A.mean ∧ (∀ s, ∀ X ∈ D, rk (A' s ⊓ X) = rk (A s ⊓ X)) ∧
      Meets P A B (pair A' B) (4 * b ^ 2 * H) := by
  obtain ⟨y, g, dA, dB, dD⟩ : ∃ y, P.Generic y ∧ (∀ X ∈ range A, y.Dom X) ∧ (∀ w, ∀ X ∈ range B, y.Dom (P.Γ w X)) ∧ ∀ X ∈ D, y.Dom X :=
    (P.eventually_generic.and ((a.isFinite.eventually_all.2 (forall_mem_range.2 fun t => P.c.eventually_dom (r t))).and
      ((eventually_countable_forall.2 fun w => l.few.isFinite.eventually_all.2 fun X _ => P.c.eventually_dom (P.rat_of_const (P.const_Γ w X))).and
        (fin.eventually_all.2 fun X m => P.c.eventually_dom (P.rat_of_const (c X m)))))).exists
  simp only [forall_mem_range] at dA dB
  have e := a.through_apply (f := fun X => y X) (fun s t l => y.emb.mono (dA t) (dA s) (A.antitone l)) (by simp) (by simp)
  generalize A.through (fun X => y X) = A' at e
  have a' := a.of_steps (fun X => y X) e
  have k (t) : rk (A' t) = rk (A t) := by rw [e, y.emb.rk_eq (dA t)]
  refine ⟨A', a', fun t => e t ▸ y.const _, mean_eq_of_rk rfl k, fun s X m => ?_, fun w ψ o p m => ?_⟩
  · rw [← y.emb.rk_eq (y.Dom.inf (dA s) (dD X m)), y.emb.map_inf (dA s) (dD X m), y.map_const (c X m), e]
  have f := P.fibred o (w := w) (by linarith)
  have top : rk (⊤ : L.Sub Unit) = rk (⊤ : Jets (P.K w ψ)) := by simp [f.rk_jets_top p]
  have u : A'.mean = (A.map (jet (P.K w ψ))).mean := mean_eq_of_rk top fun t => (k t).trans ((f.sh_eq p (x t)).symm.trans (rk_jet ..).symm)
  have v : B.mean = ((onFibre P w B).map (jet (P.K w ψ))).mean := mean_eq_of_rk top fun t => by
    rw [map_apply, rk_jet, onFibre_apply l.few, sh, excess_sections_eq (l.sloped t) o m, mul_div_cancel_right₀ _ (f.jetCorank_eq_mass_div₂ ▸ div_pos p f.pos).ne']
  have z (s t) := rk_jet_inf_sections g (l.sloped t) (x s) (dB w t) (dA s) o p m
  simp only [← e, ← onFibre_apply l.few] at z
  constructor
  · simpa using a'.pair_le (η := 0) l.few (a.map _) ((few_onFibre_of_few l.few).map _) top u v fun s t => by simpa using (z s t).1
  · refine ((a.map _).pair_le (η := H / mass ψ) ((few_onFibre_of_few l.few).map _) a' l.few top.symm u.symm v.symm fun s t =>
      (z s t).2.trans ?_).trans_eq (by ring)
    gcongr; exact l.ht_le t

theorem Fitted.meets {S u u' F F'} (h : Fitted P S b ε u A F) (k : Fitted P S b ε u' B F') (l : Light P b H B) :
    ∃ κ, Meets P A B κ (4 * b ^ 2 * H) ∧ |κ - avg S fun q' => avg S fun q => pair (F q) (F' q')| ≤ 128 * b ^ 2 * ε := by
  obtain ⟨A', a, c, e, r, m⟩ := exists_meets h.fewHypothesis (fun t => (h.agrees t).rat) h.inW l (D := ⋃ q ∈ S, range (F' q.1))
    (S.finite_toSet.biUnion fun q _ => (k.few' q).isFinite) (by simp only [mem_iUnion]; rintro _ ⟨q, -, t, rfl⟩; exact (k.agrees t).const q)
  have first := k.abs_pair_const a c
  rw [Flag.pair_comm B] at first
  refine ⟨_, m, (abs_sub_le _ (avg S fun q => pair (F' q) A') _).trans ((add_le_add first
    ((abs_avg_sub_le h.nonempty).trans (avg_le (c := 64 * b ^ 2 * ε) h.nonempty fun q s => ?_))).trans_eq (by ring))⟩
  have z (x t) := r x (F' q t) (mem_biUnion s ⟨t, rfl⟩)
  have : pair A' (F' q) = pair A (F' q) := le_antisymm
    (by simpa using a.pair_le (η := 0) (k.few' q) h.fewHypothesis (k.few' q) rfl e rfl (by simp [z]))
    (by simpa using h.fewHypothesis.pair_le (η := 0) (k.few' q) a (k.few' q) rfl e.symm rfl (by simp [z]))
  rw [Flag.pair_comm, this]; exact h.abs_pair_const (k.few' q) fun t => (k.agrees t).const q

end FiniteCoverTheory.Generic
