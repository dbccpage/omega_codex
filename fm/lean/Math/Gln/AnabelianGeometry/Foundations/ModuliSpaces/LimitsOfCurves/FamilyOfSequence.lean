import Gln.AnabelianGeometry.Foundations.ModuliSpaces.TowerGroups.BaseChange
import Gln.AnabelianGeometry.Foundations.Families.CurveModels.LimitExistence
import Gln.AnabelianGeometry.Foundations.ModuliSpaces.LimitsOfCurves.CanonicalBases

namespace PadicSections
namespace G
namespace LabelledCurveModuli
open B HR
noncomputable section

def curveSequenceFamily {k : Type} [Field k] (p l g n m : ℕ) (X : ℕ → Cu k (n + 1)) (Q : Type) [Group Q]
    (nu : ∀ i, (X i).TowerGroup₂ l →* Q) : FrattiniFrame.Fam :=
  FrattiniFrame.Fam.mk ℕ k (fun i => (X i).L) (fun i => (X i).A) p g l (n + 1) m 0 Q (fun i => (X i).S) nu (fun _ => 1)

theorem curveSequenceFamily_hypotheses {k : Type} [Field k] {p l g n m : ℕ} (X : ℕ → Cu k (n + 1)) (Q : Type) [Group Q]
    (nu : ∀ i, (X i).TowerGroup₂ l →* Q) (hp : p.Prime) (hl : l.Prime) (hpl : p ≠ l) [CharP k p]
    (hk : PadicSections.V.IsAlgebraicOverFiniteField k) (hR : ∀ i, InRigidRange g (X i)) (hnu : ∀ i, Function.Surjective (nu i))
    (hker : ∀ i, (nu i).ker = FrattiniFrame.frattiniSeries₂ ((X i).TowerGroup₂ l) l m) : GeneralFamilyTypeFiniteness.PrimeCharFamilyHypotheses (curveSequenceFamily p l g n m X Q nu) := by
  refine ⟨⟨(hR 0).1, ‹_›, hk, hl, ?_, fun i => ?_⟩, hp⟩
  · intro h
    have h' : ((l : ℕ) : k) = 0 := h
    rw [CharP.cast_eq_zero_iff k p] at h'
    exact hpl ((Nat.prime_dvd_prime_iff_eq hp hl).1 h')
  · obtain ⟨-, -, hC⟩ := hR i
    exact ⟨hC.1, hC.2.1, hC.2.2.1, hC.2.2.2.1, hC.2.2.2.2.1, hC.2.2.2.2.2, hnu i, hker i, by
      show IsPrimitiveRoot (1 : k) (l ^ 0); rw [pow_zero]; exact IsPrimitiveRoot.one⟩

theorem exists_limit_labelledCurve_inRigidRange (hC6 : ∀ (k k' : Type) [Field k] [Field k'] (g n : ℕ) (X' : Cu k' (n + 1)), C6 k k' g n X')
    {p l g n : ℕ} (hp : p.Prime) (hl : l.Prime) (hpl : p ≠ l) {k k₁ : Type} [Field k] [Field k₁]
    [CharP k p] (hk : PadicSections.V.IsAlgebraicOverFiniteField k) (X : ℕ → Cu k (n + 1)) (x : ∀ i, ℕ → (X i).L) (y : ℕ → CanonicalBasisIndex g n → k)
    (hX : ∀ i, InRigidRange g (X i) ∧ (X i).IsCanonicalBasis g (x i) (y i)) (U : Ultrafilter ℕ) (J : k₁ →+* UltralimitFunctionField.UP U fun _ => k)
    (y₁ : CanonicalBasisIndex g n → k₁) (hU : (U : Filter ℕ) ≤ Filter.cofinite) (hk₁ : IsAlgClosed k₁)
    (hJ : ∀ a, J (y₁ a) = UltralimitFunctionField.mk U fun i => y i a) :
    ∃ (X₁ : Cu k₁ (n + 1)) (x₁ : ℕ → X₁.L), InRigidRange g X₁ ∧ X₁.IsCanonicalBasis g x₁ y₁ := by
  classical
  let F := curveSequenceFamily p l g n 0 X Unit (fun _ => 1)
  have hF : GeneralFamilyTypeFiniteness.PrimeCharFamilyHypotheses F := curveSequenceFamily_hypotheses X Unit _ hp hl hpl hk (fun i => (hX i).1)
    (fun _ u => ⟨1, Subsingleton.elim _ _⟩) (fun i => by rw [MonoidHom.ker_one]; rfl)
  obtain ⟨D⟩ := LimitDataExistence.exists_limit_data_of_sequence F hF U hU id
  have hg : 2 * F.g + 2 ≤ n := (hX 0).1.2.1
  obtain ⟨hRs, xs, -, hCW⟩ := ModCC7C.limit_curves_canonical_bases F hF n rfl hg U id D x y hU (fun i => (hX i).2)
  have h0 : ((p : ℕ) : UltralimitFunctionField.UP U fun _ => k) = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk (UltralimitFunctionField.eventuallyZeroIdeal U fun _ => k)) p]
    have : ((p : ℕ) : ∀ _ : ℕ, k) = 0 := by funext i; simp [CharP.cast_eq_zero]
    rw [this, map_zero]
  have hch : CharP k₁ p := by
    refine (CharP.charP_iff_prime_eq_zero hp).2 (J.injective ?_)
    rw [map_natCast, h0, map_zero]
  refine hC6 k₁ _ g n _ p hp hch hk₁ hRs J y₁ xs ?_
  have hy : (⇑J ∘ y₁) = fun a => UltralimitFunctionField.mk U fun i => y i a := funext hJ
  exact hy ▸ hCW

end
end LabelledCurveModuli
end G
end PadicSections
