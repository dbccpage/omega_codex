import Gln.ArtinConjecture.GaloisFields.Families.ChangeOfDatum.BasePoint
import Gln.ArtinConjecture.GaloisFields.Families.EigenSystemBounds.CharacterValueField
import Gln.ArtinConjecture.GaloisFields.Parts.AuxiliaryFamily
import Gln.ArtinConjecture.GaloisFields.Families.EisensteinPoints.OccurringValuesIntegral
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.Rationality.SatakeAndInfinity
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.DihedralDescent.PowerPolynomials
import Gln.ArtinConjecture.GaloisFields.Families.FamilyThroughPoint.LimitPoint
import Gln.ArtinConjecture.GaloisFields.Families.LevelSubgroups.OpenCompact

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain Filter Polynomial
open scoped Classical
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat)
noncomputable section
namespace ArtinGaloisProofs.F9_two
open ArtinGalois.Fam
variable [CanP] {B : Base} {D : Datum B}

def hx (w : RamanujanSelberg.Pl D.K) (a : Multiset ℂ) (i : ℕ) : Ql B.p :=
  B.iC.symm ((Real.sqrt (RamanujanSelberg.q w) : ℂ) ^ (i * (D.N - i)) * a.esymm i)

theorem sqrt_even (w : RamanujanSelberg.Pl D.K) {i : ℕ} (hi : i ≤ D.N) :
    ∃ k : ℕ, (Real.sqrt (RamanujanSelberg.q w) : ℂ) ^ (i * (D.N - i)) =
      ((Ideal.absNorm w.asIdeal ^ k : ℕ) : ℂ) := by
  have hodd : Odd D.N := (Fact.out : B.p.Prime).odd_of_ne_two (by have := B.h7; omega)
  have hev : Even (i * (D.N - i)) := by
    rcases Nat.even_or_odd i with h | h
    · exact h.mul_right _
    · exact (Nat.Odd.sub_odd hodd h).mul_left _
  obtain ⟨k, hk⟩ := hev
  refine ⟨k, ?_⟩
  rw [hk, ← two_mul, pow_mul, ← Complex.ofReal_pow, RamanujanSelberg.q, Real.sq_sqrt (Nat.cast_nonneg _), Nat.cast_pow]
  norm_num

theorem rat (hI : AutomorphicInputs) {φ : RamanujanSelberg.G D.K D.N → ℂ} (h : IsAlmostSphericalCuspForm φ) {lam : RegularWeightTuple D} (hwt : HasWt lam φ) (E : Subfield (Ql B.p))
    (he : ∀ᶠ w in cofinite, ∀ a, SatAt w φ a → ∀ i, 0 < i → i ≤ D.N → hx w a i ∈ E)
    {w : RamanujanSelberg.Pl D.K} {a : Multiset ℂ} (ha : SatAt w φ a) {i : ℕ} (h0 : 0 < i) (hi : i ≤ D.N) : hx w a i ∈ E := by
  refine ArtinGaloisProofs.DescentRationality.mem_of_fixed E fun σ hσ => ?_
  set τ : ℂ ≃+* ℂ := (B.iC.symm.trans σ).trans B.iC with hτ
  have hσx : ∀ (u : RamanujanSelberg.Pl D.K) (b : Multiset ℂ) (j : ℕ), j ≤ D.N → σ (hx u b j) =
      B.iC.symm ((Real.sqrt (RamanujanSelberg.q u) : ℂ) ^ (j * (D.N - j)) * τ (b.esymm j)) := fun u b j hj => by
    obtain ⟨k, hk⟩ := sqrt_even u hj
    simp [hx, hk, hτ]
  have hn : 0 < D.N := (Fact.out : B.p.Prime).pos
  obtain ⟨φ', hφ', hsat'⟩ := hI.rat B D φ h (ArtinGaloisProofs.DescentRationality.exists_regular_parameter_of_weight hwt) τ
  have hSp : ArtinGalois.Aut.SatakeSpan φ = ArtinGalois.Aut.SatakeSpan φ' := by
    refine ArtinGaloisProofs.DescentsExistUnique.sp_eq h hφ' ?_
    filter_upwards [he] with u hu b b' hb hb'
    obtain ⟨b'', hb'', hτb⟩ := hsat' u b (ArtinGaloisProofs.DescentRationality.satAt_of_sat h hb)
    obtain rfl := satAt_unique hn hI hφ' hb'' (ArtinGaloisProofs.DescentRationality.satAt_of_sat hφ' hb')
    refine ArtinGaloisProofs.DescentRationality.eq_of_esymm ((ArtinGaloisProofs.DescentRationality.sat_card hb).trans (ArtinGaloisProofs.DescentRationality.sat_card hb').symm) fun j hj => ?_
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · simp [Multiset.esymm]
    · have hjN : j ≤ D.N := (ArtinGaloisProofs.DescentRationality.sat_card hb) ▸ hj
      have h1 := hσ _ (hu b (ArtinGaloisProofs.DescentRationality.satAt_of_sat h hb) j hj0 hjN)
      rw [hσx u b j hjN, hτb j] at h1
      have h2 := mul_left_cancel₀ (pow_ne_zero _ ?_) (B.iC.symm.injective h1)
      · exact h2.symm
      · exact Complex.ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 (ArtinGaloisProofs.WeakTransferDataEquality.q_pos u))
  obtain ⟨a', ha', hτa⟩ := hsat' w a ha
  have ha'' : SatAt w φ a' := by
    obtain ⟨ψ, h1, h2, h3⟩ := ha'
    exact ⟨ψ, hSp ▸ h1, h2, h3⟩
  obtain rfl := satAt_unique hn hI h ha ha''
  rw [hσx w a i hi, hτa i]
  rfl

theorem evalWeight_mem_integers {c : Coef B} {χ : Arith D} (hμ : IsOfFinOrder χ.μ) (hδ : χ.δ = 1)
    (hO : ∀ g, (χ.μ g : Ql B.p) ∈ Oof B c.Ep) {n : ℕ} {g : LevelWeightDiamondAlgebra D c n →+* Ql B.p} (hg : EvS χ n g) (x : LevelWeightDiamondAlgebra D c n) :
    g x ∈ Oof B c.Ep := by
  refine ⟨?_, ?_⟩
  · have hv : ArtinGaloisProofs.ComplexRankBound.characterValueField₂ c χ ≤ c.Ep := sup_le le_rfl (IntermediateField.adjoin_le_iff.2 (by
      rintro _ (⟨u, rfl⟩ | ⟨u, rfl⟩)
      · exact (hO u).1
      · show ((χ.δ u : _) : Ql B.p) ∈ c.Ep
        rw [hδ]; exact one_mem _))
    exact hv (ArtinGaloisProofs.ComplexRankBound.evaluation_mem_characterValueField χ hμ hg x)
  · refine (Valuation.mem_valuationSubring_iff _ _).2 ?_
    induction x using ArtinGaloisProofs.ComplexRankBound.levelRing_induction_on with
    | single d a =>
      rw [map_mul, hg.2, hδ]
      simp only [MonoidHom.one_apply, Units.val_one, mul_one]
      obtain ⟨v, hv, h1, -⟩ := ArtinGaloisProofs.ComplexRankBound.gen_approx (Oof B c.Ep) (fun a : c.O => (a : Ql B.p))
        (fun u => (χ.μ u : Ql B.p)) (fun a => a.2) hO _ _ hg.1.1 hg.1.1 hg.1.2.1 hg.1.2.1 _
        (hg.1.2.2 0) (hg.1.2.2 0) a
      have hv' := (Valuation.mem_valuationSubring_iff _ _).1 hv.2
      rw [pow_zero] at h1
      have h2 : Valued.v ((g (algebraMap (WeightIwasawaAlgebra D c) (LevelWeightDiamondAlgebra D c n) a)) - v) ≤ (1 : NNReal) := h1
      have h3 := Valued.v.map_add ((g (algebraMap (WeightIwasawaAlgebra D c) (LevelWeightDiamondAlgebra D c n) a)) - v) v
      rw [sub_add_cancel] at h3
      exact h3.trans (max_le h2 hv')
    | add x y hx hy => rw [map_add]; exact (Valued.v.map_add _ _).trans (max_le hx hy)

end ArtinGaloisProofs.F9_two
