import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussPointSenTheory.Jets.TaylorIdentity
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussPointSenTheory.Jets.Truncations
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.Jets.RadiiAndCharacters
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.Jets.Intertwining

namespace AbsoluteGrothendieck.GaussPointSenTheory.J

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.SenModuleBundle.Stmt AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.MultivariableSenOperator.J
  AbsoluteGrothendieck.GaussPointSenTheory.Stmt MvPowerSeries

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

section Leaf

variable {S : W4Base p Cp G} {L : LeafData S} (Y : leafFunctionData S L)

def leafTaylorMap (χ : AddChar (padicRationalSpace p S.h) Cp) (n : ℕ) (f : S.PS) : S.PS :=
  taylorExpansionAtChar S χ (Y.jt n f)

theorem tateAlgebraEqualRadius_mono_and_gaussNorm_le {r r' : ℝ} (hr' : 0 < r') (h : r' ≤ r) {f : S.PS}
    (hf : f ∈ tateAlgebraEqualRadius Cp S.g r) :
    f ∈ tateAlgebraEqualRadius Cp S.g r' ∧
      polyradiusGaussNorm (fun _ : Fin S.g => r') f ≤ polyradiusGaussNorm (fun _ : Fin S.g => r) f := by
  have h := AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm.tateRestrictionBound_thm (C' := Cp) (g := S.g) (fun _ => r) (fun _ => r')
    (fun _ => hr') (fun _ => h)
  exact ⟨h.1 hf, h.2 f hf⟩

theorem norm_addChar_le_one_of_trivial_on_lattice (χ : AddChar (padicRationalSpace p S.h) Cp) (hχ : ∀ t ∈ S.T, χ t = 1)
    (a : padicRationalSpace p S.h) : ‖χ a‖ ≤ 1 := by
  obtain ⟨M, hM⟩ := AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.T_exists S a
  have h1 : χ a ^ (p ^ M) = 1 := by
    rw [← AddChar.map_nsmul_eq_pow]
    apply hχ
    rw [← Nat.cast_smul_eq_nsmul ℚ_[p], Nat.cast_pow]
    exact hM
  have h2 : ‖χ a‖ ^ (p ^ M) = 1 := by rw [← norm_pow, h1, norm_one]
  rw [pow_eq_one_iff_of_nonneg (norm_nonneg _) (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)] at h2
  exact h2.le

theorem leafTaylorMap_add (χ : AddChar (padicRationalSpace p S.h) Cp) (hχ : ∀ t ∈ S.T, χ t = 1) {n : ℕ}
    (hn : L.n0 ≤ n) {f f' : S.PS} (hf : f ∈ tateAlgebraEqualRadius Cp S.g (Y.rho n))
    (hf' : f' ∈ tateAlgebraEqualRadius Cp S.g (Y.rho n)) :
    leafTaylorMap Y χ n (f + f') = leafTaylorMap Y χ n f + leafTaylorMap Y χ n f' := by
  simp only [leafTaylorMap, AbsoluteGrothendieck.SenModuleBundle.GroupRingTaylorExpansion.taylorExpansionAtChar_eq_ainfTaylorHom S χ hχ]
  rw [Y.jt_add n hn f hf f' hf', map_add]

theorem leafTaylorMap_mul (χ : AddChar (padicRationalSpace p S.h) Cp) (hχ : ∀ t ∈ S.T, χ t = 1) {n : ℕ}
    (hn : L.n0 ≤ n) {f f' : S.PS} (hf : f ∈ tateAlgebraEqualRadius Cp S.g (Y.rho n))
    (hf' : f' ∈ tateAlgebraEqualRadius Cp S.g (Y.rho n)) :
    leafTaylorMap Y χ n (f * f') = leafTaylorMap Y χ n f * leafTaylorMap Y χ n f' := by
  simp only [leafTaylorMap, AbsoluteGrothendieck.SenModuleBundle.GroupRingTaylorExpansion.taylorExpansionAtChar_eq_ainfTaylorHom S χ hχ]
  rw [Y.jt_mul n hn f hf f' hf', map_mul]

theorem leafTaylorMap_C (χ : AddChar (padicRationalSpace p S.h) Cp) (hχ : ∀ t ∈ S.T, χ t = 1) {n : ℕ}
    (hn : L.n0 ≤ n) (c : Cp) : leafTaylorMap Y χ n (C c) = C c := by
  simp only [leafTaylorMap, AbsoluteGrothendieck.SenModuleBundle.GroupRingTaylorExpansion.taylorExpansionAtChar_eq_ainfTaylorHom S χ hχ]
  rw [Y.jt_C n hn c, AbsoluteGrothendieck.SenModuleBundle.GroupRingTaylorExpansion.ainfTaylorHom_mono, AddChar.map_zero_eq_one,
    AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.PartA.aedeca_lin_zero, AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.PartA.aedeca_expLin_zero, map_one, one_mul,
    one_mul]

theorem leafTaylorMap_const (χ : AddChar (padicRationalSpace p S.h) Cp) (hχ : ∀ t ∈ S.T, χ t = 1) {n : ℕ}
    (hn : L.n0 ≤ n) {f : S.PS} (hf : f ∈ tateAlgebraEqualRadius Cp S.g (Y.rho n)) :
    ‖constantCoeff (leafTaylorMap Y χ n f)‖ ≤ polyradiusGaussNorm (fun _ : Fin S.g => Y.rho n) f := by
  simp only [leafTaylorMap, AbsoluteGrothendieck.SenModuleBundle.GroupRingTaylorExpansion.taylorExpansionAtChar_eq_ainfTaylorHom S χ hχ]
  calc ‖constantCoeff (AbsoluteGrothendieck.SenModuleBundle.GroupRingTaylorExpansion.ainfTaylorHom S χ hχ (Y.jt n f))‖ ≤ S.snorm (Y.jt n f) :=
        AbsoluteGrothendieck.SenOperatorRankOne.TorsionPointNormalForm.norm_constantCoeff_ainfTaylorHom_le_snorm S χ hχ (norm_addChar_le_one_of_trivial_on_lattice χ hχ) n _ (Y.levelRestriction_mem₂ n hn f hf)
    _ ≤ polyradiusGaussNorm (fun _ : Fin S.g => Y.rho n) f := Y.levelRestriction_norm n hn f hf

theorem leafTaylorMap_sF_mul_ds (χ : AddChar (padicRationalSpace p S.h) Cp) (hχ : ∀ t ∈ S.T, χ t = 1) {n : ℕ}
    (hn : L.n0 ≤ n) {f : S.PS} (hf : f ∈ tateAlgebraEqualRadius Cp S.g (Y.rho n)) :
    leafTaylorMap Y χ n (Y.sF * Y.ds f) = X 0 * pderiv (R := Cp) 0 (leafTaylorMap Y χ n f) := by
  have hsF := Y.leafCoord_mem _ (Y.rho_mem n)
  have hds : Y.ds f ∈ tateAlgebraEqualRadius Cp S.g (Y.rho n) := AbsoluteGrothendieck.PadicPeriodAnalysis.LeafBundleTheorem.ds_mem_tateAlgebraEqualRadius (Y := Y) (Y.rho_mem n) hf
  have hT := (AbsoluteGrothendieck.SenModuleBundle.GroupRingTaylorExpansion.taylorExpansionRingHom_holds S L Y) χ hχ
  simp only [leafTaylorMap]
  rw [Y.jt_mul n hn _ hsF _ hds, hT.2.1, Y.levelRestriction_leafCoord n hn, Y.levelRestriction_leafDeriv n hn f hf, hT.2.2.2, hT.2.2.1,
    AddChar.map_zero_eq_one, AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.PartA.aedeca_lin_zero, AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.PartA.aedeca_expLin_zero,
    map_one, one_mul, one_mul]
  have hp0 : ((p : Cp) ^ n) ≠ 0 := pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
  calc C (((p : Cp) ^ n)⁻¹) * X 0 * (C ((p : Cp) ^ n) * pderiv (R := Cp) 0 (taylorExpansionAtChar S χ (Y.jt n f)))
      = (C (((p : Cp) ^ n)⁻¹) * C ((p : Cp) ^ n)) * (X 0 * pderiv (R := Cp) 0 (taylorExpansionAtChar S χ (Y.jt n f))) := by
        ring
    _ = X 0 * pderiv (R := Cp) 0 (taylorExpansionAtChar S χ (Y.jt n f)) := by
        rw [← map_mul, inv_mul_cancel₀ hp0, map_one, one_mul]

end Leaf

end

end AbsoluteGrothendieck.GaussPointSenTheory.J
