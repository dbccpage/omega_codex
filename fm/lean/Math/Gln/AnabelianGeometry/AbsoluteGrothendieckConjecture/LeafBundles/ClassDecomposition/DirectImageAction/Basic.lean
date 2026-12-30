import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafBundles.ClassDecomposition.DirectImage.ActionDefs

namespace AbsoluteGrothendieck.LeafBundles.ClassDecomposition

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Defs.W4Base AbsoluteGrothendieck.PadicPeriodAnalysis.LeafBundleTheorem MvPowerSeries

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]
    {S : W4Base p Cp G} {L : LeafData S} {Y : leafFunctionData S L}

theorem leafFunctionData_act_zero (σ : G) : Y.act σ 0 = 0 := by
  have h := powerSeries_act_add Y σ 0 0
  rw [add_zero] at h
  calc Y.act σ 0 = Y.act σ 0 + Y.act σ 0 - Y.act σ 0 := by ring
    _ = 0 := by rw [← h, sub_self]

theorem directImageAction_semi (N : leafBundle S L Y) (j : ℕ) (σ : N.H) (f : MvPowerSeries (Fin S.g) Cp)
    (w : Fin N.B.n × (Fin S.h → Fin (p ^ j)) → MvPowerSeries (Fin S.g) Cp) :
    directImageAction N j σ (f • w) = Y.act σ f • directImageAction N j σ w := by
  rw [directImageAction_apply, directImageAction_apply, ← Matrix.mulVec_smul]
  congr 1
  funext x
  simp only [Pi.smul_apply, smul_eq_mul]
  exact powerSeries_act_mul Y _ _ _

theorem rho_cols (N : leafBundle S L Y) (j : ℕ) (σ : N.H) {ι : Type*} (s : Finset ι)
    (f : ι → MvPowerSeries (Fin S.g) Cp)
    (c : ι → Fin N.B.n × (Fin S.h → Fin (p ^ j)) → MvPowerSeries (Fin S.g) Cp) :
    directImageAction N j σ (∑ l ∈ s, f l • c l) = ∑ l ∈ s, Y.act σ (f l) • directImageAction N j σ (c l) := by
  rw [map_sum]
  exact Finset.sum_congr rfl fun l _ => directImageAction_semi N j σ _ _

theorem act_dprime (σ : G) (f : MvPowerSeries (Fin S.g) Cp) :
    Y.act σ (vectorFieldDerivation Y.gc f) =
      MvPowerSeries.C (connectionTwistFactor S Y.cs σ) * vectorFieldDerivation Y.gc (Y.act σ f) := by
  have hd : ∀ h, vectorFieldDerivation Y.gc h = MvPowerSeries.C (Y.cs⁻¹) * Y.ds h := by
    intro h
    rw [Y.derivationEq, ← mul_assoc, ← map_mul, inv_mul_cancel₀ Y.cs_ne, map_one, one_mul]
  rw [hd, hd, powerSeries_act_mul, powerSeries_act_C, Y.leafDeriv_equivariant]
  simp only [← mul_assoc, ← map_mul]
  congr 2
  have hs : σ • Y.cs ≠ 0 := (smul_ne_zero_iff_ne σ).2 Y.cs_ne
  have hc := Y.cs_ne
  unfold connectionTwistFactor
  rw [smul_inv'']
  field_simp

theorem cst_act (j : ℕ) (σ : G) :
    σ • invScaledConstant Y j * S.ι (((S.chi σ)⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) = connectionTwistFactor S Y.cs σ * invScaledConstant Y j := by
  have hs : σ • Y.cs ≠ 0 := (smul_ne_zero_iff_ne σ).2 Y.cs_ne
  have hp : ((p : Cp) ^ j) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  have hpp : σ • ((p : Cp) ^ j) = (p : Cp) ^ j := by
    rw [← MulSemiringAction.toRingHom_apply, map_pow, map_natCast]
  unfold invScaledConstant connectionTwistFactor
  rw [smul_inv'', smul_mul', hpp]
  have hc := Y.cs_ne
  field_simp

end

end AbsoluteGrothendieck.LeafBundles.ClassDecomposition
