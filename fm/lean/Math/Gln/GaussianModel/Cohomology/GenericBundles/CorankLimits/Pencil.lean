import Gln.GaussianModel.Cohomology.Rank.Main
import Gln.GaussianModel.FormsAsCovers.HallTheorem.Angles.FieldExtensionSpaces.TrivialFactors

noncomputable section

namespace GaussianCohomology.Angles.Exact

open Filter Topology RamanujanBound GaussianFoundations.Laurent
open GaussianFoundations (Site)
open FormsAsCovers.Hall.Angles.Values (copy_congr copy_copy copy_commute)

variable {R ι p q : Type} [OpField R] [Fintype ι] [Fintype p] [Fintype q] {S : Set Site}

theorem exists_onto_compl (c : S.Countable) : ∃ e : Site ↪ Site, Set.range e = Sᶜ := by
  obtain ⟨e⟩ := Cardinal.eq.1 (Cardinal.mk_compl_of_infinite S (c.le_aleph0.trans_lt Cardinal.aleph0_lt_mk)).symm
  exact ⟨e.toEmbedding.trans (.subtype _), (e.surjective.range_comp Subtype.val).trans Subtype.range_coe⟩

theorem range_copy (e : Site ↪ Site) : (copyAlong e).range = lying R (.range e) := by
  refine le_antisymm (fun _ ⟨x, h⟩ => h ▸ lies_copyAlong e x) fun x l => ?_
  obtain ⟨T, sub, c, l⟩ := Lies.exists_countable l
  obtain ⟨g, h⟩ := Site.exists_extend (c.preimage e.injective) e.injective.injOn
  refine ⟨g⁻¹ • x, (copyAlong_eq (l.image g⁻¹) ?_).trans (smul_inv_smul g x)⟩
  rintro _ ⟨_, m, rfl⟩
  obtain ⟨s, rfl⟩ := sub m
  simp [← h s m]

theorem copy_centre (e : Site ↪ Site) (a : R) (h : a ∈ Subring.center R) : copyAlong e a = a := by
  refine (copyAlong_eq (S := ∅) (g := 1) (.of_fixed fun g => ?_) nofun).trans (one_smul ..)
  obtain ⟨θ, u, -, e⟩ := OpField.swaps g ∅ (fun _ => a) Set.countable_empty nofun
  exact u.mul_left_injective ((e 0).symm.trans (Subring.mem_center_iff.1 h θ))

theorem exists_reflexive (x : R) : ∃ d, x * d * x = x ∧ d * x * d = d :=
  let ⟨y, e⟩ := OpField.regular x
  ⟨y * x * y, by simp [← mul_assoc, e], by linear_combination (norm := noncomm_ring) y * e * (y * x * y + y)⟩

def halves : Site ⊕ Site ≃ Site := (Cardinal.eq.1 (by simp)).some

def odds : R →+* R := copyAlong (.trans .inl halves.toEmbedding)
@[inherit_doc odds] def evens : R →+* R := copyAlong (.trans .inr halves.toEmbedding)

theorem commute (x y : R) : Commute (evens x) (odds y) := copy_commute (OpField.lies x) (by simp) y

theorem tensor_mul (a b x y : R) : odds a * evens x * (odds b * evens y) = odds (a * b) * evens (x * y) := by
  rw [(commute ..).mul_mul_mul_comm, map_mul, map_mul]

def dot (a y : ι → R) : R := ∑ i, odds (a i) * evens (y i)

def pencilRank (A : p → q → ι → R) (y : ι → R) : ℝ := mrank (.of fun s t => dot (A s t) y)

theorem norm_dot (a y : ι → R) : ‖dot a y‖ = pencilRank (fun _ _ : Unit => a) y := (mrank_unique (.of fun _ _ : Unit => dot a y)).symm

variable (A : p → q → ι → R) (y : ι → R)

theorem pencilRank_copy (e f : Site ↪ Site) : pencilRank (fun s t i => copyAlong e (A s t i)) (fun i => copyAlong f (y i)) = pencilRank A y := by
  refine .trans (congrArg mrank ?_) (mrank_map _ (copyAlong (halves.symm.toEmbedding.trans ((e.sumMap f).trans halves.toEmbedding))))
  ext
  simp only [dot, odds, evens, Matrix.map_apply, Matrix.of_apply, map_sum, map_mul, copy_copy]
  congr! 4 <;> ext <;> simp

theorem copy_perm (g : GaussianFoundations.Laurent.Sym) (x : R) : copyAlong g.toEmbedding x = g • x := copyAlong_eq (OpField.lies x) fun _ _ => rfl

theorem pencilRank_right (e : Site ↪ Site) : pencilRank A (fun i => copyAlong e (y i)) = pencilRank A y := by
  simpa only [copy_perm, one_smul] using pencilRank_copy A y (1 : GaussianFoundations.Laurent.Sym).toEmbedding e

theorem pencilRank_left (e : Site ↪ Site) : pencilRank (fun s t i => copyAlong e (A s t i)) y = pencilRank A y := by
  simpa only [copy_perm, one_smul] using pencilRank_copy A y e (1 : GaussianFoundations.Laurent.Sym).toEmbedding

variable {A y} in
theorem pencilRank_apart (h : ∀ s t i, Lies Sᶜ (A s t i)) (k : ∀ i, Lies S (y i)) : pencilRank A y = mrank (.of fun s t => ∑ i, A s t i * y i) := by
  classical
  let e : Site ↪ Site := ⟨fun s => if s ∈ S then halves (.inr s) else halves (.inl s), fun _ _ => by dsimp only; split_ifs <;> simp⟩
  refine .trans (congrArg mrank ?_) (mrank_map _ (copyAlong e))
  ext
  simp only [Matrix.map_apply, Matrix.of_apply, map_sum, map_mul]
  exact Finset.sum_congr rfl fun i _ => .symm <| congrArg₂ _ (copy_congr (h ..) fun _ m => ite_eq_right m) (copy_congr (k i) fun _ m => ite_eq_left m)

theorem pencilRank_mul_le (u v : R) : pencilRank A (u * y · * v) ≤ pencilRank A y := by
  classical
  refine le_of_eq_of_le (congrArg mrank ?_) (isMatrixRank_mrank.mul_le (.diagonal fun _ => evens u) _ (.diagonal fun _ => evens v))
  ext; simp [dot, Finset.mul_sum, Finset.sum_mul, mul_assoc, (commute u _).left_comm]

theorem pencilRank_conj (u : Rˣ) : pencilRank A (fun i => u * y i * ↑u⁻¹) = pencilRank A y :=
  (pencilRank_mul_le ..).antisymm (by simpa [mul_assoc] using pencilRank_mul_le A (fun i => u * y i * ↑u⁻¹) ↑u⁻¹ u)

theorem pencilRank_spectator (x : R) : pencilRank A (fun i => odds x * evens (y i)) = ‖x‖ * pencilRank A y := by
  have := mrank_kronecker (evens.comp odds) (.of fun _ _ : Unit => x) (D := .of fun s t => dot (A s t) fun i => evens (y i)) fun x s t =>
    .sum_right _ _ _ fun i _ => (commute ..).mul_right ((commute ..).symm.map evens)
  rw [mrank_unique (.of fun _ _ : Unit => x), ← mrank_submatrix _ (Equiv.punitProd p).symm (Equiv.punitProd q).symm] at this
  refine .trans (congrArg mrank ?_) (this.trans (congrArg _ (pencilRank_right A y _)))
  ext; simp [dot, Finset.mul_sum, (commute (odds x) _).left_comm]

theorem continuous_pencilRank : Continuous (pencilRank A) := continuous_iff_continuousAt.2 fun y => tendsto_iff_dist_tendsto_zero.2 <|
  squeeze_zero (fun _ => dist_nonneg) (fun _ => (abs_mrank_sub_le ..).trans (mrank_le_sum _)) <| by
    have := (AddMonoidHomClass.isometry_of_norm _ (Neumann.norm_map (evens (R := R)))).continuous
    exact Continuous.tendsto' (by simp only [Matrix.sub_apply, Matrix.of_apply, dot]; fun_prop) _ _ (by simp)

end GaussianCohomology.Angles.Exact
