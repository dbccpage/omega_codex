import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.CharacteristicPolynomial.RadiusChange.IntermediatePolyradius
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.CharacteristicPolynomial.RadiusChange.BoundedDerivation

namespace AbsoluteGrothendieck.LeafBundles.RadiusChange

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.CharacteristicPolynomial AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm MvPowerSeries

noncomputable section

variable {C' : Type*} [NontriviallyNormedField C'] [IsUltrametricDist C'] {g : ℕ}

theorem U_formula {ρ : Fin g → ℝ} [Fact (∀ i, 0 < ρ i)] {n m : ℕ} (X : gaussPointOperatorData (C' := C') ρ n m)
    {w : Fin n → polyradiusTateAlgebra C' g ρ} (hw : X.e.mulVec w = w) :
    X.U w = X.e.mulVec (fun i => X.D (w i)) + ∑ j, w j • X.U (X.col j) := by
  have hw' : w = ∑ j, w j • X.col j := by
    conv_lhs => rw [← hw]
    funext l
    simp [Matrix.mulVec, dotProduct, gaussPointOperatorData.col, Finset.sum_apply, mul_comm]
  have hU : X.U w = ∑ j, (X.D (w j) • X.col j + w j • X.U (X.col j)) := by
    conv_lhs => rw [hw']
    rw [map_sum]
    exact Finset.sum_congr rfl fun j _ => X.U_leib _ _ (X.col_mem j)
  have he : X.e.mulVec (fun i => X.D (w i)) = ∑ j, X.D (w j) • X.col j := by
    funext l
    simp [Matrix.mulVec, dotProduct, gaussPointOperatorData.col, Finset.sum_apply, mul_comm]
  rw [hU, Finset.sum_add_distrib, he]

def scaledTateDerivation (ρ : Fin g → ℝ) (d : Derivation C' (MvPowerSeries (Fin g) C') (MvPowerSeries (Fin g) C'))
    (κ : C') (hd : ∀ f ∈ polyradiusTateAlgebra C' g ρ, d f ∈ polyradiusTateAlgebra C' g ρ) :
    polyradiusTateAlgebra C' g ρ →+ polyradiusTateAlgebra C' g ρ :=
  AddMonoidHom.mk' (fun f => tateConst ρ κ * ⟨d f, hd f f.2⟩) (by
    intro a b
    rw [← mul_add]
    congr 1
    apply Subtype.ext
    simp [map_add])

theorem scaledTateDerivation_val (ρ : Fin g → ℝ)
    (d : Derivation C' (MvPowerSeries (Fin g) C') (MvPowerSeries (Fin g) C'))
    (κ : C') (hd : ∀ f ∈ polyradiusTateAlgebra C' g ρ, d f ∈ polyradiusTateAlgebra C' g ρ) (f : polyradiusTateAlgebra C' g ρ) :
    (scaledTateDerivation ρ d κ hd f : MvPowerSeries (Fin g) C') = MvPowerSeries.C κ * d f := rfl

theorem scaledTateDerivation_leib (ρ : Fin g → ℝ)
    (d : Derivation C' (MvPowerSeries (Fin g) C') (MvPowerSeries (Fin g) C'))
    (κ : C') (hd : ∀ f ∈ polyradiusTateAlgebra C' g ρ, d f ∈ polyradiusTateAlgebra C' g ρ) (a b : polyradiusTateAlgebra C' g ρ) :
    scaledTateDerivation ρ d κ hd (a * b) = scaledTateDerivation ρ d κ hd a * b + a * scaledTateDerivation ρ d κ hd b := by
  apply Subtype.ext
  simp only [Subring.coe_add, Subring.coe_mul, scaledTateDerivation_val, Derivation.leibniz, smul_eq_mul]
  ring

theorem scaledTateDerivation_le (ρ : Fin g → ℝ) (hρ0 : ∀ i, 0 < ρ i)
    (d : Derivation C' (MvPowerSeries (Fin g) C') (MvPowerSeries (Fin g) C'))
    (κ : C') (hd : ∀ f ∈ polyradiusTateAlgebra C' g ρ, d f ∈ polyradiusTateAlgebra C' g ρ) {s ε : ℝ}
    (hb : ∀ f ∈ polyradiusTateAlgebra C' g ρ, polyradiusGaussNorm ρ (d f) ≤ polyradiusGaussNorm ρ f / s) (hκ : ‖κ‖ / s ≤ ε)
    (a : polyradiusTateAlgebra C' g ρ) :
    polyradiusGaussNorm ρ (scaledTateDerivation ρ d κ hd a : MvPowerSeries (Fin g) C') ≤
      ε * polyradiusGaussNorm ρ (a : MvPowerSeries (Fin g) C') := by
  rw [scaledTateDerivation_val, polyradiusGaussNorm_mul hρ0 (MvPowerSeries.isRestricted_C ρ κ) (hd a a.2), polyradiusGaussNorm_C]
  have h0 : 0 ≤ polyradiusGaussNorm ρ (a : MvPowerSeries (Fin g) C') := polyradiusGaussNorm_nonneg _ _
  calc ‖κ‖ * polyradiusGaussNorm ρ (d a) ≤ ‖κ‖ * (polyradiusGaussNorm ρ (a : MvPowerSeries (Fin g) C') / s) :=
        mul_le_mul_of_nonneg_left (hb a a.2) (norm_nonneg _)
    _ = ‖κ‖ / s * polyradiusGaussNorm ρ (a : MvPowerSeries (Fin g) C') := by ring
    _ ≤ ε * polyradiusGaussNorm ρ (a : MvPowerSeries (Fin g) C') := mul_le_mul_of_nonneg_right hκ h0

section Leib

variable {R : Type*} [CommRing R] {n : ℕ}

def leibnizExtension (e : Matrix (Fin n) (Fin n) R) (D : R →+ R) (u : Fin n → Fin n → R) :
    (Fin n → R) →+ (Fin n → R) :=
  AddMonoidHom.mk' (fun w => e.mulVec (fun i => D (w i)) + ∑ j, w j • u j) (by
    intro v w
    change e.mulVec (fun i => D ((v + w) i)) + ∑ j, (v + w) j • u j =
      (e.mulVec (fun i => D (v i)) + ∑ j, v j • u j) + (e.mulVec (fun i => D (w i)) + ∑ j, w j • u j)
    have h : (fun i => D ((v + w) i)) = (fun i => D (v i)) + (fun i => D (w i)) := by
      funext i; simp [map_add]
    rw [h, Matrix.mulVec_add]
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
    abel)

theorem leibnizExtension_apply (e : Matrix (Fin n) (Fin n) R) (D : R →+ R) (u : Fin n → Fin n → R)
    (w : Fin n → R) : leibnizExtension e D u w = e.mulVec (fun i => D (w i)) + ∑ j, w j • u j := rfl

theorem leibnizExtension_mem {e : Matrix (Fin n) (Fin n) R} (he : e * e = e) (D : R →+ R)
    {u : Fin n → Fin n → R} (hu : ∀ j, e.mulVec (u j) = u j) (w : Fin n → R) :
    e.mulVec (leibnizExtension e D u w) = leibnizExtension e D u w := by
  rw [leibnizExtension_apply, Matrix.mulVec_add, Matrix.mulVec_mulVec, he, Matrix.mulVec_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.mulVec_smul, hu j]

theorem leibnizExtension_leib (e : Matrix (Fin n) (Fin n) R) {D : R →+ R}
    (hD : ∀ a b, D (a * b) = D a * b + a * D b) (u : Fin n → Fin n → R) (f : R)
    {w : Fin n → R} (hw : e.mulVec w = w) :
    leibnizExtension e D u (f • w) = D f • w + f • leibnizExtension e D u w := by
  have h1 : (fun i => D ((f • w) i)) = D f • w + f • (fun i => D (w i)) := by
    funext i
    simp only [Pi.smul_apply, smul_eq_mul, Pi.add_apply, hD]
  rw [leibnizExtension_apply, leibnizExtension_apply, h1, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hw,
    smul_add, Finset.smul_sum]
  simp only [Pi.smul_apply, smul_eq_mul, mul_smul]
  abel

theorem leibnizExtension_map {S : Type*} [CommRing S] (φ : R →+* S) (e : Matrix (Fin n) (Fin n) R) (D : R →+ R)
    (u : Fin n → Fin n → R) (D' : S →+ S) (hD : ∀ a, D' (φ a) = φ (D a)) (w : Fin n → R) :
    leibnizExtension (e.map φ) D' (fun j => φ ∘ u j) (φ ∘ w) = φ ∘ leibnizExtension e D u w := by
  funext i
  simp only [leibnizExtension_apply, Pi.add_apply, Matrix.mulVec, dotProduct, Matrix.map_apply,
    Function.comp_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_add, map_sum, map_mul, hD]

end Leib

end

end AbsoluteGrothendieck.LeafBundles.RadiusChange
