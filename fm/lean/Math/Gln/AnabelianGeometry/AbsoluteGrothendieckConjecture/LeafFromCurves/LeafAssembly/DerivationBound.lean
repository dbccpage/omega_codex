import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafFromCurves.LeafAssembly.RestrictionInverse

namespace AbsoluteGrothendieck.TiltCurvesLeaf

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.LeafBundles.LeafBundleExample AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Key AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.RankOneLeafWitness AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.RestrictionMapIdentities AbsoluteGrothendieck.MultivariableSenOperator.Leaf AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.UltrametricPolydiscs
  MvPowerSeries Filter Topology

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

variable {S : W4Base p Cp G} {D : FormalLogarithmData S}

theorem snorm_ainfDerivation_le (hN : W4Norm S) (hd : DiscAll S) (hk : D.RestrictionMapIdentities₂) (hDe : D.PDe) (htb : D.Ptb) :
    ∃ C0 : ℝ, ∀ (n : ℕ) (r : ℝ), S.T ⊆ (S.lat n : Set (padicRationalSpace p S.h)) → r ∈ admissibleNormRadii Cp p →
      D.KAt n r → ∀ x ∈ S.A n ⊤, S.snorm (ainfDerivation S n x) ≤ C0 * S.snorm x := by
  obtain ⟨-, -, -, -, -, -, -, w, hw⟩ := hDe
  refine ⟨(∑ i, ‖w i‖) * (p : ℝ) ^ (1 / 2 : ℝ), fun n r hT hr hK x hx => ?_⟩
  have hr0 := as_rad_pos hr
  choose y hy hyk hyb using fun i : Fin S.g => htb n r hT hr0 hr.2.1 hK x hx (Finsupp.single i 1)
  have hmem : ∀ i, S.mono 0 (C (w i)) * y i ∈ S.A n ⊤ := fun i =>
    Subring.mul_mem _ (monoC_mem S n _) (hy i)
  have key : ainfDerivation S n x = ∑ i, S.mono 0 (C (w i)) * y i := by
    refine as_eq_of_k hk hd hT (dAmem_thm S n x hx) (Subring.sum_mem _ fun i _ => hmem i) ?_
    rw [(hk n).2.2.2.2.1 x, hw]
    have e := map_sum ({ toFun := D.k n, map_zero' := as_k_zero hk n, map_add' := (hk n).1 } :
      S.Ainf →+ S.PS) (fun i => S.mono 0 (C (w i)) * y i) Finset.univ
    simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk] at e
    rw [e]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [(hk n).2.1, (hk n).2.2.1, hyk]
  rw [key]
  have hrk : r⁻¹ ≤ (p : ℝ) ^ (1 / 2 : ℝ) := by
    have hpos : 0 < (p : ℝ) ^ (-(1 / 2 : ℝ)) :=
      Real.rpow_pos_of_pos (by exact_mod_cast (Fact.out : p.Prime).pos) _
    calc r⁻¹ ≤ ((p : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ := inv_anti₀ hpos hr.1
      _ = (p : ℝ) ^ (1 / 2 : ℝ) := by rw [Real.rpow_neg (Nat.cast_nonneg _), inv_inv]
  have hsx := AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.Snorm.snorm_nonneg S x
  refine multiplicativeFormalGroup_lemma7 S hN Finset.univ _ (fun i _ => hmem i)
    (mul_nonneg (mul_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)
      (Real.rpow_nonneg (Nat.cast_nonneg _) _)) hsx) fun i _ => ?_
  refine (AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.Snorm.snorm_mul_le S
    (AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.Snorm.A_le_R0 S n (monoC_mem S n _))
    (AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.Snorm.A_le_R0 S n (hy i))).trans ?_
  have hb := hyb i
  rw [multiplicativeFormalGroup_lemma2, pow_one] at hb
  have hci : ‖w i‖ ≤ ∑ j, ‖w j‖ :=
    Finset.single_le_sum (f := fun j => ‖w j‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ i)
  calc S.snorm (S.mono 0 (C (w i))) * S.snorm (y i)
      ≤ ‖w i‖ * (r⁻¹ * S.snorm x) :=
        mul_le_mul (multiplicativeFormalGroup_lemma6 hN hT _) hb (AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.Snorm.snorm_nonneg S _)
          (norm_nonneg _)
    _ ≤ (∑ j, ‖w j‖) * ((p : ℝ) ^ (1 / 2 : ℝ) * S.snorm x) :=
        mul_le_mul hci (mul_le_mul_of_nonneg_right hrk hsx)
          (mul_nonneg (inv_nonneg.mpr hr0.le) hsx)
          (Finset.sum_nonneg fun _ _ => norm_nonneg _)
    _ = _ := by ring

end

end AbsoluteGrothendieck.TiltCurvesLeaf
