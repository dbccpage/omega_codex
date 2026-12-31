import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MultiplicativeFormalGroupLeaf.RankOneDecomposition.Injectivity
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MultiplicativeFormalGroupLeaf.LogSubstitutionSurjectivity.Surjectivity

namespace AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.ADec

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.LeafBundles.LeafBundleExample AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.KummerRestrictionMaps AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Key

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp] (P : discreteValuedGaloisData p Cp G)

theorem tate_OP (h : (rankOneBase P).PS) (hh : h ∈ tateAlgebraEqualRadius Cp 1 1) :
    h ∈ (rankOneBase P).PolydiscTateAlgebra ⊤ := by
  have hrad : (rankOneBase P).rad = fun _ => (1 : ℝ) := funext (rankOneBase_rad_eq_one P)
  refine Subring.mem_inf.2 ⟨?_, fun _ => Subfield.mem_top _⟩
  rw [hrad]
  exact hh

theorem scaledLatticePoint_one_lat (n : ℕ) : scaledLatticePoint P n 1 ∈ (rankOneBase P).lat n := by
  intro i
  show ‖((p : ℚ_[p]) ^ n)⁻¹ * ((1 : ℕ) : ℚ_[p])‖ ≤ (p : ℝ) ^ n
  rw [Nat.cast_one, mul_one, norm_inv, norm_pow, Padic.norm_p, inv_pow, inv_inv]

theorem levelGenerator_mem (n : ℕ) : levelGenerator P n ∈ (rankOneBase P).A n ⊤ :=
  Subring.subset_closure ⟨_, scaledLatticePoint_one_lat P n, 1, one_mem _, rfl⟩

theorem seriesToAinf_mem (n : ℕ) (h : (rankOneBase P).PS) (hh : h ∈ (rankOneBase P).PolydiscTateAlgebra ⊤) :
    seriesToAinf P h ∈ (rankOneBase P).A n ⊤ :=
  Subring.subset_closure ⟨0, zero_mem _, h, hh, rfl⟩

theorem exists_levelRestriction_eq (hp3 : 3 ≤ p) (n : ℕ) (g : MvPowerSeries (Fin 1) Cp)
    (hg : g ∈ tateAlgebraEqualRadius Cp 1 (levelRadius p n)) :
    ∃ x ∈ (rankOneBase P).A n ⊤, levelRestriction P n x = g := by
  have hp : p.Prime := Fact.out
  obtain ⟨π, hπ⟩ := AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.RankOneLeafWitness.exists_norm_eq_levelRadius₂ (Cp := Cp) p P.norm_p n
  have hπ0 : π ≠ 0 := by
    rw [← norm_ne_zero_iff, hπ]
    exact (AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.RankOneLeafWitness.levelRadius_pos₄ p n).ne'
  obtain ⟨f, hf, hfg, -⟩ := AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Surj.scaledLog_substSum_surjective hp hp3 P.norm_p n hπ hg
  obtain ⟨h, hdef⟩ : ∃ h : Fin (p ^ (n + 1)) → MvPowerSeries (Fin 1) Cp,
      h = fun j : Fin (p ^ (n + 1)) => MvPowerSeries.C (π⁻¹ ^ (j : ℕ)) * f j := ⟨_, rfl⟩
  have hh : ∀ j, h j ∈ tateAlgebraEqualRadius Cp 1 1 := by
    intro j
    rw [hdef]
    exact tate_C_mul _ (hf j)
  have hfh : (fun j : Fin (p ^ (n + 1)) => MvPowerSeries.C (π ^ (j : ℕ)) * h j) = f := by
    funext j
    rw [hdef, ← mul_assoc, ← map_mul, ← mul_pow, mul_inv_cancel₀ hπ0, one_pow, map_one,
      one_mul]
  refine ⟨∑ j : Fin (p ^ (n + 1)), (levelGenerator P n - 1) ^ (j : ℕ) * seriesToAinf P (h j), ?_, ?_⟩
  · exact Subring.sum_mem _ fun j _ => mul_mem
      (pow_mem (sub_mem (levelGenerator_mem P n) (one_mem _)) _)
      (seriesToAinf_mem P n _ (tate_OP P _ (hh j)))
  · rw [map_sum]
    refine (Finset.sum_congr rfl fun (j : Fin (p ^ (n + 1))) _ => levelRestriction_levelGenerator_sub_one_pow_mul P n (j : ℕ) (h j)).trans ?_
    rw [← hfg, ← hfh, eq_sum_X_pow_mul_subst_scaledLogSeries n hπ0]

end

end AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.ADec
