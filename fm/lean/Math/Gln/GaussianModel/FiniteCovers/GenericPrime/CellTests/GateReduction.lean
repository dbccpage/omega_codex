import Gln.GaussianModel.FiniteCovers.GenericPrime.CellTests.Cells
import Gln.GaussianModel.FiniteCovers.CostFunction.CellwiseGates
import Gln.GaussianModel.FiniteCovers.Probes.Layers.Flags

noncomputable section
namespace FiniteCoverTheory.Generic
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Rules GaussianFoundations.Motives MeasureTheory Set
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {P : Plane L Z} {w : ℕ} {ψ : Z → ℝ} {γ : Aut L} {X : L.Sub Unit} {v : L.Place}
  {a b ε : ℝ} {τ m : Z → L.SubspaceFlag}

theorem pair_le_of_steps {α : Type*} [Lattice α] [BoundedOrder α] [RankLattice α] {x x' y y' : GaussianFoundations.Flag α} (f : x.HasFiniteBoundedLaw b) (f' : x'.HasFiniteBoundedLaw b) (g : y.HasFiniteBoundedLaw b)
    (g' : y'.HasFiniteBoundedLaw b) (h : ∀ t, dist (x t) (y t) ≤ ε) (h' : ∀ t, dist (x' t) (y' t) ≤ ε) : pair y y' ≤ pair x x' + 12 * b ^ 2 * ε := by
  have := le_of_abs_le (Probes.Layers.abs_pair_sub_le (e := 2 * ε) rfl f.nonneg f.lawSupportedInIcc f'.lawSupportedInIcc g.lawSupportedInIcc g'.lawSupportedInIcc .zero .zero
    (fun _ => le_rfl) (fun _ => le_rfl) fun s t => by
      constructor
      · linarith [le_of_abs_le ((abs_rk_sub_le _ _).trans (dist_sup_sup (x s) (x' t) (y s) (y' t))), h s, h' t]
      · linarith [le_of_abs_le ((abs_rk_sub_le _ _).trans (dist_inf_inf (x s) (x' t) (y s) (y' t))), h s, h' t])
  nlinarith [neg_le_of_abs_le ((abs_mean_sub_le _ _).trans (f.dist_le g h)), neg_le_of_abs_le ((abs_mean_sub_le _ _).trans (f'.dist_le g' h')), f.nonneg]

theorem smul_sections_le (g : γ ∈ P.Gate) (h : P.Sloped 1 X) : γ • P.Γ w X ≤ P.Γ w (γ • X) := by
  have r : P.Rat (γ • X) := Class.HasMap.image (P.rat_of_const g.1) h.rat
  refine (P.F w).of_values r ((Aut.bundle_smul_iff₂ γ).2 h.bdl) (P.off w r (Aut.on_smul g.2 h.off)).2 (Class.HasMap.image (P := P.Const) g.1 (P.const_Γ w X)) fun ε e =>
    ((P.F w).values h.rat (P.off w h.rat h.off).2 ε e).imp fun δ k => ⟨k.1, fun α t => ?_⟩
  have := k.2 α t
  rwa [← Aut.excess_smul₄ γ, Aut.smul_sup, show γ • (P.F w).K α = (P.F w).K α from Plane.Gate.smul_K g w α] at this

theorem sh_sections_le (r : P.Rat X) (i : P.IsSubspaceOfW X) (o : IsOpenProfile ψ) (m : mass ψ + 1 ≤ w) : sh (P.K w ψ) (P.Γ w X) ≤ rk X := by
  have p := o.profile
  have z : 0 ≤ mass ψ := integral_nonneg o.nonneg
  have n' : (0 : ℝ) < w := by linarith
  have n : 0 < w := mod_cast n'
  have a := P.rk_sections n r i (J := 0) (by simpa [Plane.prime] using P.regular_prime ⟨2, Nat.prime_two⟩ 0) p le_rfl
  have b := P.rk_Γ n r i
  simp only [P.van_zero, P.T_width n, inf_top_eq, Pi.zero_apply, integral_zero, sub_zero] at a
  refine div_le_of_le_mul₀ (jetCorank_nonneg _) (rk_nonneg _) ?_
  rw [excess_eq_rank_sub_rank_inf₂, (P.fibred o (by linarith)).jetCorank_eq_mass_div₂]; field_simp; linarith [h0_le_add' X (sub_le_self (w : ℝ) z)]

variable (P w v a ψ) in
abbrev reduced (A : L.SubspaceFlag) := (A.map (jet (P.K w ψ))).map (redJets v a (P.K w ψ))

theorem pair_reduced_smul (g : γ ∈ P.Gate) (A B : L.SubspaceFlag) :
    pair (reduced P w ψ v a (γ • A)) (reduced P w ψ v a (γ • B)) = pair (reduced P w ψ v a A) (reduced P w ψ v a B) := by
  have e (X : L.Sub Unit) : redAt v a (γ • X ⊔ P.K w ψ) = γ • redAt v a (X ⊔ P.K w ψ) := by simp [Plane.Gate.smul_K g]
  unfold pair; congr 1
  refine joint_eq _ _ fun s t => ?_
  simp only [joint_quadrant, Jets.rk_def, sh, excess_of_ge₂ (Jets.ge _)]
  simp only [Jets.val_inf, Flag.map_apply, val_redJets, val_jet, Aut.smul_apply, e, ← Aut.loc_smul_inf, Aut.rk_loc_smul]

namespace Below
variable (B : Below P w ψ b τ)
include B

theorem dist_sections (g : γ ∈ P.Gate) (z₀ z t) :
    dist (jet (P.K w ψ) (γ • P.Γ w (τ z₀ t))) (jet (P.K w ψ) (P.Γ w (τ z t))) ≤ dist (γ • τ z₀ t) (τ z t) := by
  have s (z) := (B.light z).sloped t
  have a : rk (jet (P.K w ψ) (γ • P.Γ w (τ z₀ t)) ⊔ jet (P.K w ψ) (P.Γ w (τ z t))) ≤ rk (γ • τ z₀ t ⊔ τ z t) := by
    rw [← jet_sup, rk_jet]
    exact (sh_mono (sup_le ((smul_sections_le g (s z₀)).trans (monotone_sections P w le_sup_left)) (monotone_sections P w le_sup_right))).trans
      (sh_sections_le (Class.sup _ (Class.HasMap.image (P.rat_of_const g.1) (s z₀).rat) (s z).rat) (Class.sup _ (Aut.on_smul g.2 (s z₀).off) (s z).off) B.profile B.width)
  have e : sh (P.K w ψ) (γ • P.Γ w (τ z₀ t)) = rk (τ z₀ t) := by
    rw [← B.sh_eq, sh, sh, ← Aut.excess_smul₄ γ (X := P.Γ w _), Plane.Gate.smul_K g]
  have k := rk_sup_add_inf (jet (P.K w ψ) (γ • P.Γ w (τ z₀ t))) (jet (P.K w ψ) (P.Γ w (τ z t)))
  rw [rk_jet, rk_jet, e, B.sh_eq] at k
  have l := rk_sup_add_inf (γ • τ z₀ t) (τ z t)
  rw [Aut.rk_smul] at l; rw [dist_eq_rk, dist_eq_rk]; linarith

theorem pair_reduced_le_pair_reduced_add {A : L.SubspaceFlag} (o : A.In P.IsSubspaceOfW ∧ A.HasFiniteBoundedLaw b) (c : CellIn P.IsSubspaceOfW m) (f : ∀ z, (m z).HasFiniteBoundedLaw b) (g : γ ∈ P.Gate) {z₀ z}
    (d : ∀ t, dist (γ • A t) (m z t) ≤ ε ∧ dist (γ • τ z₀ t) (τ z t) ≤ ε) :
    pair (reduced P w ψ v a (m z)) (reduced P w ψ v a (onFibre P w (τ z))) ≤
      pair (reduced P w ψ v a A) (reduced P w ψ v a (onFibre P w (τ z₀))) + 12 * b ^ 2 * ε := by
  have k (z) := few_onFibre_of_few (P := P) (w := w) (B.light z).few
  have l (X Y : Jets (P.K w ψ)) : dist (redJets v a _ X) (redJets v a _ Y) ≤ dist X Y := by
    have s := (isSpec_redJets v a (P.K w ψ)).rk_eq
    simp only [dist_eq_excess_add_excess, excess_eq_rank_sub_rank_inf₂, s]
    linarith [(s _).symm.trans_le (rk_mono ((redJets v a _).inf_le X Y)), (s _).symm.trans_le (rk_mono ((redJets v a _).inf_le Y X))]
  rw [← pair_reduced_smul g A]
  refine pair_le_of_steps (((o.2.map _).map _).map _) ((((k z₀).map _).map _).map _) (((f z).map _).map _) (((k z).map _).map _)
    (fun t => (l _ _).trans (le_trans (le_of_eq ?_) (d t).1)) fun t => (l _ _).trans (le_trans ?_ (d t).2)
  · have := B.fibred.dist_cellwise (.const (γ • A t)) (fun _ => Aut.on_smul g.2 (o.1 t)) (.const (m z t)) fun _ => c.isIn z t
    rw [B.fibred.cellwise_const, B.fibred.cellwise_const, integral_mul_const] at this
    rw [Jets.dist_def, B.fibred.jetCorank_eq_mass_div₂, div_div_eq_mul_div, div_eq_iff B.pos.ne', mul_comm]
    exact this.trans (mul_comm ..)
  · simpa only [Flag.map_apply, Aut.smul_apply, onFibre_apply (B.light _).few] using B.dist_sections g z₀ z t

theorem pair_reduced_le {ι : Type*} [Fintype ι] {Q} (F : Fibred (fun φ => redAt v a (P.K w φ)) ψ w Q) (k : CellIn P.IsSubspaceOfW m) (f : ∀ z, (m z).HasFiniteBoundedLaw b)
    (A : ι → L.SubspaceFlag) (r : ι → Z) (o : ∀ j, (A j).In P.IsSubspaceOfW ∧ (A j).HasFiniteBoundedLaw b) {κ e H : ℝ}
    (h : ∀ j, ∃ x ≤ κ, Meets P (A j) (τ (r j)) x H ∧ pair (reduced P w ψ v a (A j)) (reduced P w ψ v a (onFibre P w (τ (r j)))) ≤ x + e)
    (g : ∀ z, ψ z ≠ 0 → ∃ j, ∃ γ ∈ P.Gate, ∀ t, dist (γ • A j t) (m z t) ≤ ε ∧ dist (γ • τ (r j) t) (τ z t) ≤ ε) :
    pair ((cellFlag (P.K w) ψ m).map (redJets v a _)) ((cellFlag (P.K w) ψ fun z => onFibre P w (τ z)).map (redJets v a _)) ≤
      κ + 12 * b ^ 2 * ε + Fintype.card ι * e := by
  choose x le M l using h
  have c := (k.stepwise.prod B.stepwise).isPartition ψ
  have sp := isSpec_redMap v a
  have whole := ((B.glued_mark k).map B.fibred c sp F).pair_eq F c ((B.glued k.stepwise).map B.fibred c sp F)
  let R (φ j) := pair (reduced P w φ v a (A j)) (reduced P w φ v a (onFibre P w (τ (r j)))) - x j
  let φ (i) := (cellOf (fun z => (m z, τ z)) i).indicator ψ
  have fixed (j) : ∑ i ∈ (k.stepwise.prod B.stepwise).finite.toFinset, mass (φ i) * R (φ i) j ≤ mass ψ * e := by
    have := ((glued_map B.fibred c fun t => ⟨_, B.fibred.hasShare ((o j).1 t)⟩).map B.fibred c sp F).pair_eq F c
      ((glued_map B.fibred c (B.share (r j))).map B.fibred c sp F)
    simp only [R, φ, mul_sub, Finset.sum_sub_distrib, sum_cells_const B.profile c, sub_le_iff_le_add', ← mul_add]
    exact this.symm.trans_le (mul_le_mul_of_nonneg_left (l j) B.pos.le)
  refine le_of_mul_le_mul_left (whole.trans_le ((sum_cells_le (g := fun i => κ + 12 * b ^ 2 * ε + ∑ j, R (φ i) j) B.profile fun i _ p z u n => ?_).trans ?_)) B.pos
  · obtain rfl := eq_of_mem_cellOf u
    obtain ⟨j, γ, g, d⟩ := g z n
    have := Finset.single_le_sum (f := R (φ (m z, τ z))) (fun j _ => sub_nonneg.2
      ((M j (B.cell p).profile p (B.cell p).width).1.trans ((isSpec_redJets ..).pair_le ..))) (Finset.mem_univ j)
    refine ((B.cell p).pair_reduced_le_pair_reduced_add (o j) k f g d).trans ?_
    have := sub_le_iff_le_add.1 this
    linarith [le j]
  · rw [Finset.sum_congr rfl fun _ _ => mul_add .., Finset.sum_add_distrib, sum_cells_const B.profile c, mul_add _ (κ + _), add_le_add_iff_left]
    simp only [Finset.mul_sum]; rw [Finset.sum_comm]
    exact (Finset.sum_le_sum fun j _ => fixed j).trans_eq (by simp; ring)

end Below
end FiniteCoverTheory.Generic
