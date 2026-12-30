import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.SphericalCommutativity.GlobalRepresentatives
import Gln.ArtinConjecture.GaloisFields.Statements.CochainOperators.SamePlaceCommutation
set_option autoImplicit false
open scoped Classical
open IsDedekindDomain NumberField
noncomputable section
namespace ArtinGaloisProofs.DoubleCosetLeftReps
open ArtinGalois.Fam CategoryTheory

variable {B : Base} {D : Datum B}

lemma exists_unif (w : RamanujanSelberg.Pl D.K) : ∃ π : w.adicCompletion D.K, IsUnif (D := D) π := by
  obtain ⟨π, hπ⟩ := w.valuation_exists_uniformizer D.K
  exact ⟨(π : w.adicCompletion D.K),
    (IsDedekindDomain.HeightOneSpectrum.valuedAdicCompletion_eq_valuation' w π).trans hπ⟩

def dg {w : RamanujanSelberg.Pl D.K} (e : Fin D.N → w.adicCompletion D.K) (he : ∀ i, e i ≠ 0) : GL (Fin D.N) (w.adicCompletion D.K) :=
  ⟨Matrix.diagonal e, Matrix.diagonal fun i => (e i)⁻¹,
    by rw [Matrix.diagonal_mul_diagonal]; convert Matrix.diagonal_one; exact mul_inv_cancel₀ (he _),
    by rw [Matrix.diagonal_mul_diagonal]; convert Matrix.diagonal_one; exact inv_mul_cancel₀ (he _)⟩

lemma diagonalUnit_val_eq_diagonal {w : RamanujanSelberg.Pl D.K} (e : Fin D.N → w.adicCompletion D.K) (he : ∀ i, e i ≠ 0) :
    (dg e he).val = Matrix.diagonal e := rfl

lemma single_reps {w : RamanujanSelberg.Pl D.K} (t0 : GL (Fin D.N) (w.adicCompletion D.K)) (hc : ∀ g, t0 * g = g * t0) :
    IsDoubleCosetLeftReps (IntegralGeneralLinear₄ w D.N) t0 {t0} ∧ ∀ x ∈ ({t0} : Finset _), x * t0⁻¹ ∈ IntegralGeneralLinear₄ w D.N := by
  refine ⟨⟨fun x hx => ?_, fun y hy => ?_⟩, fun x hx => ?_⟩
  · rw [Finset.mem_singleton] at hx; subst hx
    exact ⟨1, one_mem _, 1, one_mem _, by group⟩
  · obtain ⟨k, hk, k', hk', rfl⟩ := hy
    refine ⟨t0, ⟨Finset.mem_singleton_self _, ?_⟩, fun x hx => Finset.mem_singleton.1 hx.1⟩
    have e : t0⁻¹ * (k * t0 * k') = k * k' := by rw [← hc k]; group
    rw [e]; exact mul_mem hk hk'
  · rw [Finset.mem_singleton] at hx; subst hx
    rw [mul_inv_cancel]; exact one_mem _

variable {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]

lemma fn_comp {U : Subgroup (FiniteAdelicGL₁₁ D)} {ρ : Representation R U M} (ψ ψ' : FuR D U ρ ⟶ FuR D U ρ) (f : Fu D U ρ) :
    Rep.fn D (ψ ≫ ψ') f = Rep.fn D ψ' (Rep.fn D ψ f) := rfl

lemma hom_eq {U : Subgroup (FiniteAdelicGL₁₁ D)} {ρ : Representation R U M} {ψ ψ' : FuR D U ρ ⟶ FuR D U ρ}
    (h : ∀ f g, (Rep.fn D ψ f).1 g = (Rep.fn D ψ' f).1 g) : ψ = ψ' := by
  apply Rep.hom_ext
  ext f g
  exact h f g

lemma hom_eq_id {U : Subgroup (FiniteAdelicGL₁₁ D)} {ρ : Representation R U M} {ψ : FuR D U ρ ⟶ FuR D U ρ}
    (h : ∀ f g, (Rep.fn D ψ f).1 g = f.1 g) : ψ = 𝟙 _ := by
  apply Rep.hom_ext
  ext f g
  exact h f g

section op
variable {n cc : ℕ} {w : RamanujanSelberg.Pl D.K} (hw : ¬ D.LiesAbovePlaceSet₂ (↑D.S0 ∪ D.AuxiliaryPlaceSet₂ n) w)
include hw

theorem op_eval (c : Coef B) (W0 : BasicWeightData D) (𝔞 : Ideal (LevelWeightDiamondAlgebra D c n)) (t0 : GL (Fin D.N) (w.adicCompletion D.K))
    {Rb : Finset (GL (Fin D.N) (w.adicCompletion D.K))} (hR : IsDoubleCosetLeftReps (IntegralGeneralLinear₄ w D.N) t0 Rb)
    (hRt : ∀ x ∈ Rb, x * t0⁻¹ ∈ IntegralGeneralLinear₄ w D.N)
    {ψ : FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc) ⟶ FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc)}
    (hψ : ∀ t, IsLocAt D w t0.val t → IsDoubleCosetOperatorOnReps D _ _ t LinearMap.id ψ) (f : Fu D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc))
    (g : FiniteAdelicGL₁₁ D) : (Rep.fn D ψ f).1 g = ∑ x ∈ Rb, f.1 (g * loc w D.N x) := by
  have hl : IsLocAt D w t0.val (loc w D.N t0) := ⟨by rw [localComponent_loc_self], fun w' h => localComponent_loc_of_ne h t0⟩
  obtain ⟨hRs, hUN⟩ := glob_reps (cc := cc) hw t0 hR hRt
  rw [doubleCosetOperator_apply_eq_sum_of_trivial_action (hψ _ hl) hRs (fun x hx => (hUN x hx).1) (ArtinGaloisProofs.DoubleCosetSumOperator.SupportedAtPlaceSubgroup D w) (fun x hx => (hUN x hx).2)
    (ArtinGaloisProofs.DoubleCosetSumOperator.coefficientModuleRep_triv hw c W0 𝔞 cc) f g]
  exact Finset.sum_image fun x _ y _ h => loc_inj w h

lemma f_inv (c : Coef B) (W0 : BasicWeightData D) (𝔞 : Ideal (LevelWeightDiamondAlgebra D c n)) (f : Fu D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc))
    (g : FiniteAdelicGL₁₁ D) {k : GL (Fin D.N) (w.adicCompletion D.K)} (hk : k ∈ IntegralGeneralLinear₄ w D.N) : f.1 (g * loc w D.N k) = f.1 g := by
  have hkU := loc_mem_U (cc := cc) hw hk
  rw [f.2 ⟨_, hkU⟩ g]
  have hN : ((⟨_, hkU⟩ : LevelSubgroup D n cc)⁻¹ : LevelSubgroup D n cc).1 ∈ ArtinGaloisProofs.DoubleCosetSumOperator.SupportedAtPlaceSubgroup D w :=
    inv_mem (ArtinGaloisProofs.DoubleCosetSumOperator.mem_supportedAtPlaceSubgroup_iff.2 fun w' h => localComponent_loc_of_ne h k)
  rw [ArtinGaloisProofs.DoubleCosetSumOperator.coefficientModuleRep_triv hw c W0 𝔞 cc _ hN]
  rfl
end op

end ArtinGaloisProofs.DoubleCosetLeftReps
