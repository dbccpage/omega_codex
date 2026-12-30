import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.PotentialDiagonalizability.CrystallinePoints.CrystallineDatum
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.PotentialDiagonalizability.CrystallinePoints.InvariantDatum
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.PotentialDiagonalizability.RationalData.Main
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.PotentialDiagonalizability.PointData.DeterminantDivides
import Gln.ArtinConjecture.AllFieldsProofs.PotentialDiagonalizability.IntegerDivisibility.Lemmas
noncomputable section
namespace ArtinAllFieldsProofs.PotentialDiagonalisability
open PadicHodge
open scoped TensorProduct Matrix Classical
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem lemma8a (B : Base p) (V : LRep p n) (hc : Crys B.𝒦.fixingSubgroup V)
    (lV : ResLiftQ B.𝒦 V) :
    ∀ (E : PadicCoeffField p) [FiniteDimensional ℚ_[p] E] (ϖ : OE E), IsSplittingCoefficientField B E ϖ →
      (∀ g ∈ B.𝒦.fixingSubgroup, ∀ i j, (V g : Matrix (Fin n) (Fin n) (Qp p)) i j ∈ E) →
      ∀ (X : DistinguishedElementData B.𝒦 E), X.u = B.x → ∀ {N : ℕ} (st : Fin N → SgK B.𝒦 E × ℕ), HasSteps B V st →
        ∃ (𝒜 : Matrix (Fin n) (Fin n) (IntegersTensorAinf E)) (δ : Dat (liftLam (lamOfK n st)) (inc (le_refl E)))
          (H : Subgroup (Γ p)), HasBreuilKisinEntries B 𝒜 ∧ (∃ (M : ℕ) (c : IntegersTensorAinf E), c ∈ BreuilKisinCoeffSubmodule B.𝒦 E B.x ∧ 𝒜.det * c = (∏ τ, X.ξ τ) ^ M) ∧ Exact (liftLam (lamOfK n st)) (AlgHom.id ℤ_[p] (OE E)) (𝒜.map (algebraMap _ _)) ∧
          IsDatOf (𝒜.map (toR (inc (le_refl E)))) δ ∧ Rational B.𝒦 B.M ϖ δ H ∧ IsAttachedWithin B.𝒦 B.M ϖ δ V ∧
          ∃ ρV : Γ p → GL (Fin n) (OE E), (∀ g ∈ B.𝒦.fixingSubgroup, toL ρV g = V g) ∧
            (∀ g ∈ B.𝒦.fixingSubgroup, (ρV g).val.map ((rB p _).comp (aR p _)) * δ.P.map (mσ _ g).B = δ.P) ∧
            ∃ Y : GL (Fin n) (OE E ⊗[ℤ_[p]] WittVectorsOfTilt p), Y.val.map (coeffTensorMap _ φW) = Y.val * 𝒜.map (coeffTensorMap _ ainfToWittTilt) ∧
              (∀ g ∈ B.𝒦.fixingSubgroup, σF g B.x = B.x →
                (ρV g).val.map (algebraMap _ _) * Y.val.map (coeffTensorMap _ (σW g)) = Y.val) := by
  intro E _ ϖ hE hVE X hX N st hst
  obtain ⟨𝒜, δ, ρV, hS, ⟨ℬ, hh, hB⟩, hx, hD, hV, hinv, hA0, Y, hY1, hY2⟩ :=
    exists_datum_of_crystalline B V hc lV E ϖ hE hVE X hX st hst
  obtain ⟨m0, c0, hc0, hdet⟩ := exists_det_mul_eq_prod_pow B ϖ hE X hX st 𝒜 hS hx ℬ hh hB
  obtain ⟨δ', hP, hA0', hD', hγ⟩ := l8core B ϖ hE st _ δ ρV hD hinv hA0
  have hKM : B.M.fixingSubgroup ≤ B.𝒦.fixingSubgroup := IntermediateField.fixingSubgroup_le B.hM.le
  have hop : IsOpen (B.𝒦.fixingSubgroup : Set (Γ p)) := hc.1.1
  have hone : ∀ g ∈ B.𝒦.fixingSubgroup, ∀ i j, (inc (le_refl E)) ϖ ∣ ((ρV g).val - 1) i j := by
    intro g hg i j
    have hinc : (inc (le_refl E)) ϖ = ϖ := rfl
    rw [hinc]
    apply ArtinAllFieldsProofs.IntegerRingNormDivisibility.unif_dvd ϖ hE.unif
    rw [ArtinAllFieldsProofs.IntegerRingNormDivisibility.sub_one_apply, hV g hg]
    exact lV.2 g hg i j
  have hhom : ∀ a ∈ B.𝒦.fixingSubgroup, ∀ b ∈ B.𝒦.fixingSubgroup, ρV (a * b) = ρV a * ρV b := by
    intro a ha b hb
    apply ArtinAllFieldsProofs.IntegerRingNormDivisibility.map_mul_of_toLocalRep_mul
    rw [hV _ (mul_mem ha hb), hV a ha, hV b hb]
    exact hc.1.2.1 a ha b hb
  have hgal : GalOnK B.𝒦 ϖ δ' B.𝒦.fixingSubgroup ρV :=
    { op := hop
      le := le_rfl
      hom := hhom
      one := hone
      cont := ArtinAllFieldsProofs.IntegerRingNormDivisibility.cont_of _ V hc.1 ρV hV
      inv := fun g hg => by rw [hP]; exact hinv g hg
      fixγ := hγ }
  have hrat : Rational B.𝒦 B.M ϖ δ' B.M.fixingSubgroup :=
    { geM := le_rfl
      le := hKM
      fixA0 := fun g hg => by rw [hA0']; exact hA0 g hg
      fixγ := fun g hg => hγ g (hKM hg)
      res := fun g hg => ⟨ρV g, hone g (hKM hg), by rw [hP]; exact hinv g (hKM hg)⟩ }
  have hconj : ConjStepM B.M V (toL ρV) :=
    ⟨B.𝒦.fixingSubgroup, 1, ⟨hop, hKM⟩, hc, lV.2,
      fun g hg i j => by rw [hV g hg]; exact lV.2 g hg i j,
      fun g hg => by rw [hV g hg]; simp⟩
  have hatt : IsAttachedWithin B.𝒦 B.M ϖ δ' V := fun κ m =>
    ⟨δ', B.𝒦.fixingSubgroup, ρV, rfl, fun i j => ⟨0, 0, by simp⟩, hgal, ⟨hop, hKM⟩,
      Relation.ReflTransGen.single (Or.inl hconj)⟩
  exact ⟨𝒜, δ', B.M.fixingSubgroup, hS, ⟨m0, c0, hc0, hdet⟩, hx, hD', hrat, hatt, ρV, hV,
    fun g hg => by rw [hP]; exact hinv g hg, Y, hY1, hY2⟩
end ArtinAllFieldsProofs.PotentialDiagonalisability
