import Gln.GaussianModel.FiniteCovers.GenericPrime.CellTests.CellwiseFlags
import Gln.GaussianModel.FiniteCovers.GenericPrime.Fibre.Basic

noncomputable section
namespace FiniteCoverTheory.Generic
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Rules MeasureTheory Set
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow}

structure Below (P : Plane L Z) (w : ℕ) (ψ : Z → ℝ) (b : ℝ) (τ : Z → L.SubspaceFlag) : Prop where
  profile : IsOpenProfile ψ
  pos : 0 < mass ψ
  width : mass ψ + 1 ≤ w
  stepwise : Stepwise τ
  light (z) : Light P b 1 (τ z)

namespace Below
variable {P : Plane L Z} {w : ℕ} {ψ : Z → ℝ} {b a : ℝ} {τ m : Z → L.SubspaceFlag} {ι : Type*} {f : Z → ι} (B : Below P w ψ b τ)
include B

theorem fibred : Fibred (P.K w) ψ w P.IsSubspaceOfW := P.fibred B.profile (by linarith [B.width])

theorem share (z t) : ∃ r, HasShare (P.K w) ψ (onFibre P w (τ z) t) r :=
  ⟨_, onFibre_apply (P := P) (B.light z).few t ▸ hasShare_sections ((B.light z).sloped t) B.profile B.width⟩

theorem cell {i} (p : 0 < mass ((cellOf f i).indicator ψ)) : Below P w ((cellOf f i).indicator ψ) b τ :=
  have o := (B.fibred.restrict (isOpen_cellOf f i)).profile
  have : mass ((cellOf f i).indicator ψ) ≤ mass ψ :=
    integral_mono o.profile.integrable B.profile.profile.integrable (indicator_le_self' fun z _ => B.profile.nonneg z)
  ⟨o, p, by linarith [B.width], B.stepwise, B.light⟩

theorem sh_eq (z t) : sh (P.K w ψ) (P.Γ w (τ z t)) = rk (τ z t) := by
  rw [sh, excess_sections_eq ((B.light z).sloped t) B.profile B.width, B.fibred.jetCorank_eq_mass_div₂, mul_div_cancel_right₀ _ (div_pos B.pos B.fibred.pos).ne']

theorem law_eq (z) : ((onFibre P w (τ z)).map (jet (P.K w ψ))).law = (τ z).law :=
  Flag.law_eq _ fun t => by rw [law_Ici, Flag.map_apply, rk_jet, onFibre_apply (B.light z).few, B.sh_eq]

theorem mean_eq (z) : ((onFibre P w (τ z)).map (jet (P.K w ψ))).mean = (τ z).mean := by rw [Flag.mean, B.law_eq]; rfl

theorem norm_eq (z) : ‖(onFibre P w (τ z)).map (jet (P.K w ψ))‖ = ‖τ z‖ := congrArg (fun μ : Measure ℝ => √(∫ x, x ^ 2 ∂μ)) (B.law_eq z)

theorem glued (n : Stepwise f) : Glued (n.prod B.stepwise).finite.toFinset (cellFlag (P.K w) ψ fun z => onFibre P w (τ z))
    fun i => (onFibre P w i.2).map (jet (P.K w ((cellOf (fun z => (f z, τ z)) i).indicator ψ))) :=
  glued_cellFlag B.fibred ((n.prod B.stepwise).isPartition ψ) (B.stepwise.comp _) B.share fun _ _ _ a => by rw [← eq_of_mem_cellOf a]

theorem glued_mark (c : CellIn P.IsSubspaceOfW m) : Glued (c.stepwise.prod B.stepwise).finite.toFinset (cellFlag (P.K w) ψ m)
    fun i => i.1.map (jet (P.K w ((cellOf (fun z => (m z, τ z)) i).indicator ψ))) :=
  glued_cellFlag B.fibred ((c.stepwise.prod B.stepwise).isPartition ψ) c.stepwise (fun z t => ⟨_, B.fibred.hasShare (c.isIn z t)⟩)
    fun _ _ _ a => by rw [← eq_of_mem_cellOf a]

theorem norm_le (l : ∀ z, ‖τ z‖ ^ 2 ≤ a) : ‖cellFlag (P.K w) ψ fun z => onFibre P w (τ z)‖ ^ 2 ≤ a := by
  have c := (B.stepwise.prod B.stepwise).isPartition ψ
  refine le_of_cells B.profile B.pos c ((B.glued B.stepwise).norm_eq B.fibred c) fun i _ p z m _ => ?_
  obtain rfl := eq_of_mem_cellOf m
  rw [(B.cell p).norm_eq]; exact l z

theorem le_pair {ε} (k : CellIn P.IsSubspaceOfW m) (l : ∀ z, ψ z ≠ 0 → ∃ κ ≥ a, Meets P (m z) (τ z) κ ε) :
    a ≤ pair (cellFlag (P.K w) ψ m) (cellFlag (P.K w) ψ fun z => onFibre P w (τ z)) := by
  have c := (k.stepwise.prod B.stepwise).isPartition ψ
  refine ge_of_cells B.profile B.pos c ((B.glued_mark k).pair_eq B.fibred c (B.glued k.stepwise)) fun i _ p z m n => ?_
  obtain rfl := eq_of_mem_cellOf m
  obtain ⟨κ, l, M⟩ := l z n
  exact le_trans l (M (B.cell p).profile p (B.cell p).width).1

theorem mean_sub_le {N : Z → L.Sub Unit} (n : Stepwise N) (o : ∀ z, P.IsSubspaceOfW (N z)) (l : ∀ z, ψ z ≠ 0 → ∀ φ, Below P w φ b τ →
      ((onFibre P w (τ z)).map (jet (P.K w φ))).mean - ((onFibre P w (τ z)).map (jet (P.K w φ))).meanOn (jet _ (N z)) ≤ a) :
    letI x := cellFlag (P.K w) ψ fun z => onFibre P w (τ z)
    x.mean - x.meanOn (jet _ (cellwise (P.K w) ψ N)) ≤ a := by
  have c := (n.prod B.stepwise).isPartition ψ
  have e := (B.glued n).meanOn_eq B.fibred c (a := jet _ (cellwise (P.K w) ψ N)) (A := fun i => jet _ i.1)
    ((sup_eq_left.2 (le_cellwise ..)).trans (B.fibred.cellwise_eq_glue n o c (X := Prod.fst) fun _ _ _ a _ => by rw [← eq_of_mem_cellOf a]))
  replace e := congrArg₂ (· - ·) ((B.glued n).mean_eq B.fibred c) e
  simp only [← Finset.sum_sub_distrib, ← mul_sub] at e
  refine le_of_cells B.profile B.pos c e fun i _ p z m n => ?_
  obtain rfl := eq_of_mem_cellOf m
  exact l z n _ (B.cell p)

end Below
end FiniteCoverTheory.Generic
