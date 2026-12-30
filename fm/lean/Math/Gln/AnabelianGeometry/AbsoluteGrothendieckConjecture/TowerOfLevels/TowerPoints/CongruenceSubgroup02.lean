import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerOfLevels.TowerPoints.CocycleSubgroup02

namespace AbsoluteGrothendieck.LevelTower.Tw
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0
  AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.LevelTower Filter Topology Matrix
noncomputable section
variable {p : ℕ} [Fact p.Prime]

variable {X : Ctx p} {A : Arith X}

theorem tw_open_dvd (k : ℕ) : IsOpen {x : ℤ_[p] | (p : ℤ_[p]) ^ k ∣ x} := by
  have h : {x : ℤ_[p] | (p : ℤ_[p]) ^ k ∣ x} =
      ((Ideal.span {(p : ℤ_[p]) ^ k}).toAddSubgroup : Set ℤ_[p]) := by
    ext x
    change _ ↔ x ∈ Ideal.span {(p : ℤ_[p]) ^ k}
    rw [Ideal.mem_span_singleton]; rfl
  rw [h]
  refine AddSubgroup.isOpen_of_mem_nhds _ (g := 0) ?_
  have hp : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  refine Filter.mem_of_superset (Metric.ball_mem_nhds (0 : ℤ_[p]) (zpow_pos hp (-(k : ℤ)))) fun x hx => ?_
  have : ‖x‖ ≤ (p : ℝ) ^ (-(k : ℤ)) := by
    rw [Metric.mem_ball, dist_zero_right] at hx; exact hx.le
  exact (PadicInt.norm_le_pow_iff_mem_span_pow x k).1 this

def congruenceKernelSubgroup (V : Subgroup X.F) {h : ℕ} (P : X.F → Fin h → ℤ_[p]) (hP : ∀ i, IsHom p V fun v => P v i) (k : ℕ) :
    Subgroup X.F where
  carrier := {v | v ∈ V ∧ ∀ i, (p : ℤ_[p]) ^ k ∣ P v i}
  mul_mem' := fun {v w} hv hw => ⟨V.mul_mem hv.1 hw.1, fun i => by
    have h1 : P (v * w) i = P v i + P w i := (hP i).2 v hv.1 w hw.1
    rw [h1]; exact dvd_add (hv.2 i) (hw.2 i)⟩
  one_mem' := ⟨V.one_mem, fun i => by
    have h1 := (hP i).2 1 V.one_mem 1 V.one_mem
    rw [mul_one] at h1
    have h0 : P 1 i = 0 := by linear_combination -h1
    rw [h0]; exact dvd_zero _⟩
  inv_mem' := fun {v} hv => ⟨V.inv_mem hv.1, fun i => by
    have h1 := (hP i).2 v⁻¹ (V.inv_mem hv.1) v hv.1
    have h2 := (hP i).2 1 V.one_mem 1 V.one_mem
    rw [inv_mul_cancel] at h1
    rw [mul_one] at h2
    have h0 : P v⁻¹ i = - P v i := by linear_combination -h1 - h2
    rw [h0]; exact (dvd_neg).2 (hv.2 i)⟩

theorem tw_congruenceKernelSubgroup_open (V : Subgroup X.F) (hV : IsOpen (V : Set X.F)) {h : ℕ} (P : X.F → Fin h → ℤ_[p])
    (hP : ∀ i, IsHom p V fun v => P v i) (k : ℕ) : IsOpen (congruenceKernelSubgroup V P hP k : Set X.F) := by
  have he : (congruenceKernelSubgroup V P hP k : Set X.F) =
      (V : Set X.F) ∩ ⋂ i, ((V : Set X.F) ∩ (fun v => P v i) ⁻¹' {x : ℤ_[p] | (p : ℤ_[p]) ^ k ∣ x}) := by
    ext v
    simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_preimage, Set.mem_ofPred_eq, SetLike.mem_coe]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, fun i => ⟨h1, h2 i⟩⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, fun i => (h2 i).2⟩
  rw [he]
  exact hV.inter (isOpen_iInter_of_finite fun i => (hP i).1.isOpen_inter_preimage hV (tw_open_dvd k))

theorem mem_gaussField_of_mem_constants₂ {g : ℕ} (G : GaussField₂ p g) {c : G.CC} (hc : c ∈ G.C') : c ∈ G.FF := by
  rw [← SetLike.mem_coe, G.FF_eq]
  exact subset_closure (Subfield.subset_closure (Or.inl hc))

theorem theta_mem_gaussField₅ {g : ℕ} (G : GaussField₂ p g) (j : Fin g) : G.θ j ∈ G.FF := by
  rw [← SetLike.mem_coe, G.FF_eq]
  exact subset_closure (Subfield.subset_closure (Or.inr ⟨j, rfl⟩))

theorem gaussGalois_apply_io {g : ℕ} (G : GaussField₂ p g) (σ : G.De) (c : ℂ_[p]) : σ.1 (G.io c) = G.io c :=
  σ.2.2 _ (mem_gaussField_of_mem_constants₂ G ((G.memIffMemRangeEmbedding _).2 ⟨c, rfl⟩))

theorem tw_fix_θ {g : ℕ} (G : GaussField₂ p g) (σ : G.De) (j : Fin g) : σ.1 (G.θ j) = G.θ j :=
  σ.2.2 _ (theta_mem_gaussField₅ G j)

end
end AbsoluteGrothendieck.LevelTower.Tw
