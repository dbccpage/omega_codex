import Gln.GaussianModel.FiniteCovers.Entropy.FlagCalculus.GaussianFlagLines
import Gln.GaussianModel.FiniteCovers.Entropy.FlagCalculus.Registers
import Gln.GaussianModel.FiniteCovers.Entropy.Shannon.GibbsInequality
import Gln.GaussianModel.Foundations.Motives.Reductions.Automorphisms

noncomputable section
namespace FiniteCoverTheory.Entropy
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Motives ProbabilityTheory Function Rules

variable {L : Lin} [World L] {C : Constants L} {G : Gauss C} {Ω A : Type} {α β κ₀ κ₁ : Type*}

namespace Rules
variable (k : Ω → α) (k' : Ω → β)

def fib : Ω → Quotient (.ker k) := Quotient.mk _

@[simp] theorem fib_iff (x y) : fib k x = fib k y ↔ k x = k y := Quotient.eq

variable [Fintype Ω]

@[simp] theorem ent_fib : ent (fib k) = ent k := ent_congr (by simp)
@[simp] theorem given_fib_left : given (fib k) k' = given k k' := given_congr (by simp) (by simp)
@[simp] theorem given_fib_right : given k (fib k') = given k k' := given_congr (by simp) (by simp)

theorem given_id_eq : given id k = ent (id : Ω → Ω) - ent k := given_of_factors (injective_id.factorsThrough k)

theorem given_id_rest [Fintype A] [Nonempty A] (l : Lens A Ω) : given id (fun x => (k (l.get x), l.rest x)) = given id k := by
  have := Nonempty.map l.get ‹_›
  rw [given_id_eq, given_id_eq, ent_congr (k := id) (k' := fun x => (l.get x, l.rest x)) (by simp [← l.eq_iff]), ent_pair, ent_pair,
    l.given_rest, l.given_rest]
  simp [Function.id_def]

end Rules

namespace Model
variable (M : Model G Ω) (k : Ω → α) (k' : Ω → β) (k₀ : Ω → κ₀) (k₁ : Ω → κ₁) (γ : Equiv.Perm Ω) (s t : ℝ)

theorem flag_restrict (l : Lens Ω A) (k : A → α) : (M.restrict l).flag k = M.flag fun x => k (l.get x) := rfl
theorem gate_restrict_eq_gate_perm (l : Lens Ω A) (γ) : (M.restrict l).gate γ = M.gate (l.perm γ) := rfl

variable {k k'} in
theorem flag_congr (e : ∀ x y, k x = k y ↔ k' x = k' y) : M.flag k = M.flag k' := congrArg G.flag (Setoid.ext fun _ _ => e ..)

def hidden : L.SubspaceFlag := G.neg (.ker fun s => (k (M.lens.get s), M.lens.rest s))

variable {k k'} in
theorem hidden_congr (e : ∀ x y, k x = k y ↔ k' x = k' y) : M.hidden k = M.hidden k' :=
  congrArg G.neg (Setoid.ext fun _ _ => by simp [Setoid.ker_def, e])

theorem hidden_restrict (l : Lens Ω A) (k : A → α) : (M.restrict l).hidden k = M.hidden fun x => (k (l.get x), l.rest x) :=
  congrArg G.neg (Setoid.ext fun _ _ => by simp [Setoid.ker_def, restrict, rest_trans, and_assoc])

theorem whole_flag {T} (k : States T → α) : (whole G T).flag k = G.flag (shows T (fib k)) := flag_congr (whole G T) (k' := fib k) (by simp)

theorem whole_hidden {T} (k : States T → α) : (whole G T).hidden k = G.neg (hides T (fib k)) :=
  congrArg G.neg (Setoid.ext fun _ _ => by rw [hides_iff]; simp only [Setoid.ker_def, Prod.mk.injEq, whole_rest, fib_iff, whole_get])

theorem total_one : M.total 1 = M.flag id := line_one
theorem total_neg_one_eq : M.total (-1) = G.neg (.ker M.lens.rest) := line_neg_one
theorem total_eq_line : M.total t = line (M.total 1) (M.total (-1)) t := by rw [total_one, total_neg_one_eq]; rfl

theorem total_eq_hidden : M.total (-1) = M.hidden fun _ => () :=
  M.total_neg_one_eq.trans (congrArg G.neg (Setoid.ext fun _ _ => by simp [Setoid.ker_def]))

theorem whole_total {T} : (whole G T).total (-1) = G.neg (hides T fun _ => ()) :=
  (total_neg_one_eq _).trans (congrArg G.neg (Setoid.ext fun _ _ => by rw [hides_iff]; simp only [Setoid.ker_def, whole_rest, true_and]))

theorem const_flag : (M.flag k).In (C ·) := by
  obtain ⟨T, l, rfl⟩ := M.exists_whole; rw [flag_restrict, whole_flag]; apply G.const_flag

theorem const_total : (M.total t).In (C ·) := by
  refine line_in (M.const_flag id) ?_ t
  obtain ⟨T, l, rfl⟩ := M.exists_whole; rw [← total_neg_one_eq, total_eq_hidden, hidden_restrict, whole_hidden]; apply G.const_neg

theorem const_neg : (M.neg k).In (C ·) := (M.const_flag k).add (M.const_total _) (isLat_class _) (C.ample.closed _)
theorem const_graph_gate : C (Aut.graph (M.gate γ)) := G.const_gate _
theorem neutral_flag : (M.flag k).In (Neutral ·) := fun _ => C.neutral (M.const_flag k _)
theorem neutral_total : (M.total t).In (Neutral ·) := fun _ => C.neutral (M.const_total t _)
theorem neutral_neg : (M.neg k).In (Neutral ·) := fun _ => C.neutral (M.const_neg k _)

theorem on_flag : (M.flag k).In (On G.sites ·) :=
  let ⟨_, d, _⟩ := M.finitary; fun a => On.mono (M.sited_flag d k a) (Set.image_subset_range ..)

theorem on_total : (M.total t).In (On G.sites ·) :=
  let ⟨_, d, h⟩ := M.finitary; fun a => On.mono (M.sited_total d h t a) (Set.image_subset_range ..)

theorem on_neg : (M.neg k).In (On G.sites ·) := (M.on_flag k).add (M.on_total _) (isLat_class _) (On.closed _ _)

theorem _root_.FiniteCoverTheory.Entropy.Gauss.on_sites_graph_gate (G : Gauss C) (γ) : On G.sites (Aut.graph (G.gate γ)) :=
  On.mono (G.on_gate γ.2.choose_spec) (Set.image_subset_range ..)

theorem on_sites_graph_gate₂ : On G.sites (Aut.graph (M.gate γ)) := G.on_sites_graph_gate _
theorem gate_smul_eq_self_of_on_compl {X : L.Sub Unit} (h : On G.sitesᶜ X) : M.gate γ • X = X := Aut.smul_eq_self (M.on_sites_graph_gate₂ γ) h

theorem smul_flag_eq (γ) : G.gate γ • M.flag k = G.flag (.ker fun s => k (M.lens.get (γ.1.symm s))) := by
  obtain ⟨T, l, rfl⟩ := M.exists_whole
  rw [flag_restrict, whole_flag, G.gate_flag]; exact congrArg _ (Setoid.ext fun _ _ => fib_iff (fun x => k (l.get x)) ..)

theorem smul_total_eq (γ) : G.gate γ • M.total (-1) = G.neg (.ker fun s => M.lens.rest (γ.1.symm s)) := by
  obtain ⟨T, l, e⟩ := M.exists_whole
  have : Setoid.ker M.lens.rest = hides T l.rest := Setoid.ext fun _ _ => by
    rw [hides_iff, e]; simp only [Setoid.ker_def, restrict, rest_trans, whole_rest, whole_get]
  rw [total_neg_one_eq, this, G.gate_smul_neg, ← this]; rfl

theorem gate_smul_flag_eq_flag_comp_symm : M.gate γ • M.flag k = M.flag fun x => k (γ.symm x) := (M.smul_flag_eq k _).trans (by simp [flag])

@[simp] theorem gate_smul_total : M.gate γ • M.total t = M.total t := by
  rw [total_eq_line, aut_line]; congr 1
  · rw [total_one, gate_smul_flag_eq_flag_comp_symm]; exact M.flag_congr (by simp)
  · exact (M.smul_total_eq _).trans (by simp [total_neg_one_eq])

theorem gate_smul_neg : M.gate γ • M.neg k = M.neg fun x => k (γ.symm x) := by simp [neg, aut_add, gate_smul_flag_eq_flag_comp_symm]

namespace Moves
variable {M} {N : Model G Ω} {δ : Gates} (h : Moves δ M N)
include h

theorem flag (k : Ω → α) : G.gate δ • M.flag k = N.flag k := by rw [smul_flag_eq]; simp [← h.get, Model.flag]

theorem total (t) : G.gate δ • M.total t = N.total t := by
  rw [total_eq_line, N.total_eq_line, aut_line, total_one, total_one, h.flag, smul_total_eq, total_neg_one_eq]; congr 2; ext x y
  simp only [Setoid.ker_def, Lens.rest_eq_iff, Equiv.eq_symm_apply, ← h.set, ← h.get, Equiv.apply_symm_apply]

theorem gate (γ) : G.gate δ * M.gate γ * (G.gate δ)⁻¹ = N.gate γ := by
  simp only [mul_inv_eq_iff_eq_mul, Model.gate, MonoidHom.comp_apply, ← map_mul]
  exact congrArg _ (Subtype.ext (Equiv.ext fun s => by simp [h.get, h.set]))

end Moves

theorem exists_split {B : Type} (M : Model G (A × B)) : ∃ (τ : Aut L) (U : Set Site), C (Aut.graph τ) ∧ On G.sites (Aut.graph τ) ∧
    ((∀ k : Setoid A, (τ • (M.restrict .fst).flag (Quotient.mk k)).In (On U ·)) ∧ (∀ t, (τ • (M.restrict .fst).total t).In (On U ·)) ∧
      ∀ γ, On U (Aut.graph (τ * (M.restrict .fst).gate γ * τ⁻¹))) ∧
    (∀ k : Setoid B, (τ • (M.restrict .snd).flag (Quotient.mk k)).In (On Uᶜ ·)) ∧ (∀ t, (τ • (M.restrict .snd).total t).In (On Uᶜ ·)) ∧
      ∀ γ, On Uᶜ (Aut.graph (τ * (M.restrict .snd).gate γ * τ⁻¹)) := by
  have fresh {A} (M : Model G A) (T) := have := M.finite; have := M.nonempty; exists_fresh G A T
  obtain ⟨S, _, a, -⟩ := fresh (M.restrict .fst) ∅
  obtain ⟨T, _, b, d⟩ := fresh (M.restrict .snd) S
  obtain ⟨P, e, f⟩ := a.exists_prod b d
  obtain ⟨δ, h⟩ := exists_moves M P
  have key {A} {M N : Model G A} {T U} (h : Moves δ M N) (w : N.Within T) (l : G.sitesOf T ⊆ U) :
      (∀ k : Setoid A, (G.gate δ • M.flag (Quotient.mk k)).In (On U ·)) ∧ (∀ t, (G.gate δ • M.total t).In (On U ·)) ∧
        ∀ γ, On U (Aut.graph (G.gate δ * M.gate γ * (G.gate δ)⁻¹)) := by
    simp only [h.flag, h.total, h.gate]
    exact ⟨fun k a => On.mono (N.sited_flag w.1 _ a) l, fun t a => On.mono (N.sited_total w.1 w.2 t a) l, fun γ => On.mono (G.on_gate
      ⟨fun s => (w.2 _).writes s, fun {s s'} e => by simpa [w.1 e] using (w.2 (γ (N.lens.get s'))).reads e⟩) l⟩
  exact ⟨_, _, G.const_gate δ, G.on_sites_graph_gate δ, key (h.restrict _) (e ▸ a) le_rfl,
    key (h.restrict _) (f ▸ b) (G.disjoint_sitesOf (Finset.disjoint_coe.2 d)).subset_compl_left⟩

variable {k k'} in
theorem joint_hidden (h : k.FactorsThrough k') : joint (M.flag k) (M.hidden k') = (M.flag k).law.prod (M.hidden k').law := by
  obtain ⟨T, l, rfl⟩ := M.exists_whole
  rw [flag_restrict, whole_flag, hidden_restrict, whole_hidden]
  exact G.joint_neg T fun _ _ => by simpa using fun e _ => h e

variable [Fintype Ω]

theorem law_flag : (M.flag k).law = gaussianReal 0 (ent k).toNNReal := by
  obtain ⟨T, l, rfl⟩ := M.exists_whole; rw [flag_restrict, whole_flag, G.law_flag, ent_fib, l.uniform.ent_eq]

theorem law_hidden : (M.hidden k).law = gaussianReal 0 (given id k).toNNReal := by
  obtain ⟨T, l, rfl⟩ := M.exists_whole; rw [hidden_restrict, whole_hidden, G.law_neg, given_fib_right, given_id_rest]

theorem law_total : (M.total t).law = gaussianReal 0 (t ^ 2 * ent (id : Ω → Ω)).toNNReal :=
  law_line (M.law_flag id) (by rw [← total_neg_one_eq, total_eq_hidden, law_hidden, given_const]) t

theorem exists_part : ∃ y : L.SubspaceFlag, y.In (C ·) ∧ y.In (On G.sites ·) ∧ y.mean = 0 ∧ y.law = gaussianReal 0 (given k k').toNNReal ∧
    joint y (M.flag k') = y.law.prod (M.flag k').law ∧ y + M.flag k' = M.flag (fun x => (k x, k' x)) ∧ d2 y (M.flag k) ≤ √(info k k') := by
  obtain ⟨T, l, rfl⟩ := M.exists_whole
  obtain ⟨y, c, o, law, j, a, d⟩ := G.part T (fun x => fib k (l.get x)) fun x => fib k' (l.get x)
  rw [flag_congr _ (k := k) (k' := fib k) (by simp), flag_congr _ (k := k') (k' := fib k') (by simp),
    flag_congr _ (k := fun x => (k x, k' x)) (k' := fun x => (fib k x, fib k' x)) (by simp)]
  exact ⟨y, c, o, mean_of_law law, by simpa [l.uniform.given_eq] using law, j, a, d.trans_eq (by rw [l.uniform.info_eq]; simp [info])⟩

end Model
end FiniteCoverTheory.Entropy
