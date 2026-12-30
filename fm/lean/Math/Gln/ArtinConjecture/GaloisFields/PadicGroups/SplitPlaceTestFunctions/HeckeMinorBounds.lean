import Gln.ArtinConjecture.GaloisFields.PadicGroups.SplitPlaceTestFunctions.MinorBounds
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SplitUnramifiedTestFunctions
open ArtinGalois.EllipticWhittakerLocal ArtinGalois.AutomorphicHeckeAnalysis.Sx ArtinGalois.AutomorphicHeckeAnalysis.HeckeMeanIdentity ArtinGalois.AutomorphicAnalyticInputs

section path
variable {k : Type} [Field k] [NumberField k] {N : ℕ} {w : RamanujanSelberg.Pl k}

theorem norm_entry_le_one_of_mem_integralGL₄ {u : GL (Fin N) (w.adicCompletion k)} (hu : u ∈ RamanujanSelberg.KO w N) (i j : Fin N) : ‖u.val i j‖ ≤ 1 :=
  (congruent_zero_of_mem_integralGL (x := LocalCorrespondence.lf w) hu).1 i j

theorem norm_zpow_unif {ϖ : (w.adicCompletion k)ˣ} (hϖ : RamanujanSelberg.Unif w ϖ) (a : ℤ) :
    ‖((ϖ ^ a : (w.adicCompletion k)ˣ) : w.adicCompletion k)‖ = ((LocalCorrespondence.lf w).q : ℝ) ^ (-a) := by
  rw [Units.val_zpow_eq_zpow_val, norm_zpow, norm_unif' (x := LocalCorrespondence.lf w) ϖ hϖ, ← _root_.zpow_mul]; congr 1; ring

theorem prod_zpow_sum {ι : Type} (a : ℝ) (ha : a ≠ 0) (s : Finset ι) (f : ι → ℤ) :
    ∏ i ∈ s, a ^ f i = a ^ ∑ i ∈ s, f i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, zpow_add₀ ha]

def gain (m : GL (Fin N) (w.adicCompletion k) → (Fin N → ℤ)) (g : GL (Fin N) (w.adicCompletion k)) : ℝ :=
  ((LocalCorrespondence.lf w).q : ℝ) ^ (∑ i, m g i)

theorem scalesMinorBoundLeft_heckeRep {ϖ : (w.adicCompletion k)ˣ} (hϖ : RamanujanSelberg.Unif w ϖ) {g : GL (Fin N) (w.adicCompletion k)} {μ : Fin N → ℤ}
    (hg : dpow w ϖ μ g) (hμ : ∀ i, 0 ≤ μ i) {j : GL (Fin N) (w.adicCompletion k)} (hj : j ∈ Jof w g) (r : ℕ) :
    ScalesMinorBoundLeft (x := LocalCorrespondence.lf w) r j.val 1 ∧ ScalesMinorBoundLeft (x := LocalCorrespondence.lf w) r (j⁻¹).val (((LocalCorrespondence.lf w).q : ℝ) ^ (∑ i, μ i)) := by
  obtain ⟨u, hu, v, hv, rfl⟩ := (Jof_spec w g).1 j hj
  have hq : (1 : ℝ) ≤ (LocalCorrespondence.lf w).q := by
    have : 1 ≤ (LocalCorrespondence.lf w).q := Nat.pos_of_ne_zero fun h => w.ne_bot (Ideal.absNorm_eq_zero_iff.1 h)
    exact_mod_cast this
  have hgd : g.val = diagonal fun i => ((ϖ ^ μ i : (w.adicCompletion k)ˣ) : w.adicCompletion k) := hg
  have hgint : ∀ a b, ‖g.val a b‖ ≤ 1 := by
    intro a b; rw [hgd]; by_cases hab : a = b
    · subst hab; rw [diagonal_apply_eq, norm_zpow_unif hϖ]
      exact zpow_le_one_of_nonpos₀ hq (by linarith [hμ a])
    · rw [diagonal_apply_ne _ hab, norm_zero]; exact zero_le_one
  refine ⟨?_, ?_⟩
  · rw [Units.val_mul, Units.val_mul]
    have := scalesMinorBoundLeft_mul (x := LocalCorrespondence.lf w) (r := r) zero_le_one (scalesMinorBoundLeft_mul (x := LocalCorrespondence.lf w) zero_le_one (scalesMinorBoundLeft_of_integral (x := LocalCorrespondence.lf w) (norm_entry_le_one_of_mem_integralGL₄ hu)) (scalesMinorBoundLeft_of_integral (x := LocalCorrespondence.lf w) hgint)) (scalesMinorBoundLeft_of_integral (x := LocalCorrespondence.lf w) (norm_entry_le_one_of_mem_integralGL₄ hv))
    simpa using this
  · have hinv : ((u * g * v)⁻¹ : GL (Fin N) (w.adicCompletion k)) = v⁻¹ * g⁻¹ * u⁻¹ := by group
    rw [hinv, Units.val_mul, Units.val_mul]
    have hdiag : g.val.IsDiag := by rw [hgd]; exact Matrix.isDiag_diagonal _
    have hgd' : (g⁻¹).val = diagonal fun i => (((ϖ ^ μ i : (w.adicCompletion k)ˣ) : w.adicCompletion k))⁻¹ := by
      rw [inv_val_diag (x := LocalCorrespondence.lf w) hdiag]
      congr 1; funext i; rw [hgd, diagonal_apply_eq]
    have hn : ∀ i, ‖(((ϖ ^ μ i : (w.adicCompletion k)ˣ) : w.adicCompletion k))⁻¹‖ = ((LocalCorrespondence.lf w).q : ℝ) ^ (μ i) := by
      intro i; rw [norm_inv, norm_zpow_unif hϖ, ← _root_.zpow_neg, neg_neg]
    have hd1 : ∀ i, 1 ≤ ‖(((ϖ ^ μ i : (w.adicCompletion k)ˣ) : w.adicCompletion k))⁻¹‖ := by
      intro i; rw [hn]; exact one_le_zpow₀ hq (hμ i)
    have hprod : ∏ i, ‖(((ϖ ^ μ i : (w.adicCompletion k)ˣ) : w.adicCompletion k))⁻¹‖ = ((LocalCorrespondence.lf w).q : ℝ) ^ (∑ i, μ i) := by
      simp only [hn]; exact prod_zpow_sum _ (by linarith) _ _
    have hD := scalesMinorBoundLeft_diagonal (x := LocalCorrespondence.lf w) (r := r) _ hd1
    rw [hprod] at hD
    rw [hgd']
    have h0 : (0 : ℝ) ≤ ((LocalCorrespondence.lf w).q : ℝ) ^ (∑ i, μ i) := by positivity
    have := scalesMinorBoundLeft_mul (x := LocalCorrespondence.lf w) (r := r) zero_le_one (scalesMinorBoundLeft_mul (x := LocalCorrespondence.lf w) h0 (scalesMinorBoundLeft_of_integral (x := LocalCorrespondence.lf w) (norm_entry_le_one_of_mem_integralGL₄ (inv_mem hv))) hD) (scalesMinorBoundLeft_of_integral (x := LocalCorrespondence.lf w) (norm_entry_le_one_of_mem_integralGL₄ (inv_mem hu)))
    simpa using this
end path
end ArtinGaloisProofs.SplitUnramifiedTestFunctions
