import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.EulerOperator.Twists
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.IwasawaAlgebraModules.BinomialSeries.Main

namespace AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf
open AbsoluteGrothendieck.T0 AbsoluteGrothendieck.L0 AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.IwasawaAlgebraModules MvPowerSeries
noncomputable section
variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] {m h : ℕ}

theorem onL_hs (β : Fin (m + 1) → (Fin h → ℤ_[p]) → CC) :
    HasSubst (fun l : Fin h => (ex fun i => β i (Pi.single l 1)) - 1 : Fin h → PS m CC) :=
  hasSubst_of_constantCoeff_zero fun _ => by rw [map_sub, constantCoeff_expSeries₃, map_one, sub_self]

def leafRestrictionRingHom (io : ℂ_[p] →+* CC) (β : Fin (m + 1) → (Fin h → ℤ_[p]) → CC) : padicComplexPowerSeries p h →+* PS m CC :=
  (substAlgHom (R := CC) (onL_hs β)).toRingHom.comp (MvPowerSeries.map io)

variable (io : ℂ_[p] →+* CC) (β : Fin (m + 1) → (Fin h → ℤ_[p]) → CC)

theorem leafRestrictionRingHom_apply (f : padicComplexPowerSeries p h) : leafRestrictionRingHom io β f = onL io β f := by
  simp [leafRestrictionRingHom, onL, coe_substAlgHom]

theorem onL_add (f g : padicComplexPowerSeries p h) : onL io β (f + g) = onL io β f + onL io β g := by
  simp only [← leafRestrictionRingHom_apply, map_add]

theorem onL_sub (f g : padicComplexPowerSeries p h) : onL io β (f - g) = onL io β f - onL io β g := by
  simp only [← leafRestrictionRingHom_apply, map_sub]

theorem onL_neg (f : padicComplexPowerSeries p h) : onL io β (-f) = -onL io β f := by
  simp only [← leafRestrictionRingHom_apply, map_neg]

theorem onL_mul (f g : padicComplexPowerSeries p h) : onL io β (f * g) = onL io β f * onL io β g := by
  simp only [← leafRestrictionRingHom_apply, map_mul]

theorem onL_pow (f : padicComplexPowerSeries p h) (n : ℕ) : onL io β (f ^ n) = onL io β f ^ n := by
  simp only [← leafRestrictionRingHom_apply, map_pow]

theorem onL_one : onL io β (1 : padicComplexPowerSeries p h) = 1 := by
  rw [← leafRestrictionRingHom_apply, map_one]

theorem onL_zero : onL io β (0 : padicComplexPowerSeries p h) = 0 := by
  rw [← leafRestrictionRingHom_apply, map_zero]

theorem onL_sum {ι : Type} (s : Finset ι) (f : ι → padicComplexPowerSeries p h) :
    onL io β (∑ j ∈ s, f j) = ∑ j ∈ s, onL io β (f j) := by
  simp only [← leafRestrictionRingHom_apply, map_sum]

theorem onL_prod {ι : Type} (s : Finset ι) (f : ι → padicComplexPowerSeries p h) :
    onL io β (∏ j ∈ s, f j) = ∏ j ∈ s, onL io β (f j) := by
  simp only [← leafRestrictionRingHom_apply, map_prod]

theorem onL_C (a : ℂ_[p]) : onL io β (C a : padicComplexPowerSeries p h) = C (io a) := by
  unfold onL
  rw [MvPowerSeries.map_C, subst_C]

theorem onL_X (l : Fin h) : onL io β (X l : padicComplexPowerSeries p h) = (ex fun i => β i (Pi.single l 1)) - 1 := by
  unfold onL
  rw [MvPowerSeries.map_X, subst_X (onL_hs β)]

theorem zA_th_single_eq_one_add_X (l : Fin h) : zA p (th p (Pi.single l 1 : Fin h → ℤ_[p])) = 1 + X l := by
  rw [(AbsoluteGrothendieck.IwasawaAlgebraModules.BinomialCharacter.binomialCharacterProperties_holds p h).2.2.1 l, map_add, map_one, zA, MvPowerSeries.map_X]

theorem onL_th_single (l : Fin h) :
    onL io β (zA p (th p (Pi.single l 1 : Fin h → ℤ_[p]))) = ex fun i => β i (Pi.single l 1) := by
  rw [zA_th_single_eq_one_add_X, onL_add, onL_one, onL_X]
  ring

theorem onL_th_add (a b : Fin h → ℤ_[p]) :
    onL io β (zA p (th p (a + b))) = onL io β (zA p (th p a)) * onL io β (zA p (th p b)) := by
  rw [(AbsoluteGrothendieck.IwasawaAlgebraModules.BinomialCharacter.binomialCharacterProperties_holds p h).1, map_mul, onL_mul]

theorem onL_th_zero : onL io β (zA p (th p (0 : Fin h → ℤ_[p]))) = 1 := by
  rw [(AbsoluteGrothendieck.IwasawaAlgebraModules.BinomialCharacter.binomialCharacterProperties_holds p h).2.1, map_one, onL_one]

theorem onL_constantCoeff (f : padicComplexPowerSeries p h) :
    constantCoeff (onL io β f) = io (constantCoeff f) := by
  have hf : f = C (constantCoeff f) + (f - C (constantCoeff f)) := by ring
  have h0 : constantCoeff (onL io β (f - C (constantCoeff f))) = 0 := by
    unfold onL
    refine constantCoeff_subst_eq_zero (onL_hs β)
      (fun i => by rw [map_sub, constantCoeff_expSeries₃, map_one, sub_self]) ?_
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply, map_sub,
      constantCoeff_C, sub_self, map_zero]
  conv_lhs => rw [hf]
  rw [onL_add, map_add, h0, add_zero, onL_C, constantCoeff_C]

end
end AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf
