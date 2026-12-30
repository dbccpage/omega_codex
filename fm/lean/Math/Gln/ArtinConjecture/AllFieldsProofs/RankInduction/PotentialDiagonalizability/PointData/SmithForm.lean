import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.PotentialDiagonalizability.AuxiliaryFields.Frame
import Gln.ArtinConjecture.AllFieldsProofs.PotentialDiagonalizability.PointSmithForm.ComponentMatrices
import Gln.ArtinConjecture.AllFieldsProofs.PotentialDiagonalizability.PointSmithForm.ExponentUniqueness
import Gln.ArtinConjecture.AllFieldsProofs.PotentialDiagonalizability.PointSmithForm.SmithNormalForm
import Gln.ArtinConjecture.AllFieldsProofs.PotentialDiagonalizability.PointSmithForm.LocalRing
noncomputable section
namespace ArtinAllFieldsProofs.PotentialDiagonalisability
open PadicHodge
open scoped TensorProduct Matrix Classical
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem ptSmith (B : Base p) {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] (ϖ : OE E) (hE : IsSplittingCoefficientField B E ϖ) (X : DistinguishedElementData B.𝒦 E) (hX : X.u = B.x) {N : ℕ} (st : Fin N → SgK B.𝒦 E × ℕ) (h : Fin (N + 1) → GL (Fin n) (IntegersTensorAinf E)) (hP : X.ExactPositionPoint st h) :
    ∃ H H' : GL (Fin n) (BdRPlusWithCoefficients p (OE E)),
      ((X.mat st h).map (toR (inc (le_refl E)))).map (coeffAinfToBdRPlus p (OE E)) =
        H.val * Del (liftLam (lamOfK n st)) (inc (le_refl E)) * H'.val ∧
      ∀ g ∈ B.M.fixingSubgroup, H'.val.map (gD (OE E) g) = H'.val := by
  classical
  obtain ⟨K, K', hK, hK'⟩ : ∃ K K' : Sg E → GL (Fin n) (BdRPlus p),
      (∀ σ, (((X.mat st h).map (toR (inc (le_refl E)))).map (coeffAinfToBdRPlus p (OE E))).map (G.piD σ) =
        (K σ).val * Matrix.diagonal (fun l => G.xiBdRPlus p ^ liftLam (lamOfK n st) σ l) * (K' σ).val) ∧
      ∀ g ∈ B.M.fixingSubgroup, ∀ σ,
        (K' σ).val.map (σDp g) = (K' ((g : Qp p →ₐ[ℚ_[p]] Qp p).comp σ)).val := by
    have uniq : ∀ (σ : Sg E) (τ τ' : SgK B.𝒦 E), Lies σ τ → Lies σ τ' → τ = τ' := by
      intro σ τ τ' hτ hτ'
      ext b
      exact congrArg Subtype.val ((σ : E →+* Qp p).injective ((hτ b).trans (hτ' b).symm))
    have ex : ∀ σ : Sg E, ∃ τ : SgK B.𝒦 E, Lies σ τ := fun σ => ArtinAllFieldsProofs.SmithFormComponentLift.exists_lies hE.split σ
    choose τσ hτσ using ex
    have hlam : ∀ σ, liftLam (lamOfK n st) σ = lamOfK n st (τσ σ) := fun σ => by
      funext l
      have hx : ∃ τ : SgK B.𝒦 E, Lies σ τ := ⟨_, hτσ σ⟩
      simp only [liftLam, dif_pos hx]
      rw [uniq σ _ _ hx.choose_spec (hτσ σ)]
    have gLies : ∀ g ∈ B.M.fixingSubgroup, ∀ (σ : Sg E) (τ : SgK B.𝒦 E), Lies σ τ →
        Lies ((g : Qp p →ₐ[ℚ_[p]] Qp p).comp σ) τ := by
      intro g hg σ τ hτ b
      have hb : (b : Qp p) ∈ B.M := B.hM.le b.2
      simp only [AlgHom.comp_apply, hτ b]
      exact (IntermediateField.mem_fixingSubgroup_iff _ _).1 hg _ hb
    have hinc : inc (le_refl E) = AlgHom.id ℤ_[p] (OE E) := by ext; rfl
    have hmat : ((X.mat st h).map (toR (inc (le_refl E)))).map (coeffAinfToBdRPlus p (OE E)) =
        ((X.mat st h).map (algebraMap (IntegersTensorAinf E) (AinfWithCoefficients p (OE E)))).map (coeffAinfToBdRPlus p (OE E)) := by
      congr 1; ext i j; simp only [Matrix.map_apply]; rw [hinc]; exact tensorAinfMap_id _
    obtain ⟨H0, H0', e0⟩ := hP.2.2
    rw [← hinc, ← hmat] at e0
    have hanti : ∀ τ, Antitone (lamOfK n st τ) := fun τ a b hab =>
      Finset.card_le_card fun i hi => by
        simp only [Finset.mem_filter] at hi ⊢
        exact ⟨hi.1, hi.2.1, lt_of_le_of_lt (Fin.le_def.1 hab) hi.2.2⟩
    have S : ∀ τ : SgK B.𝒦 E, ∃ (R : Type) (_ : CommRing R) (ι : {σ : Sg E // Lies σ τ} → R →+* BdRPlus p) (P Q : GL (Fin n) R) (d : R)
        (w : {σ : Sg E // Lies σ τ} → (BdRPlus p)ˣ) (𝒜τ : Matrix (Fin n) (Fin n) R),
        (∀ σ, 𝒜τ.map (ι σ) =
          (((X.mat st h).map (toR (inc (le_refl E)))).map (coeffAinfToBdRPlus p (OE E))).map (G.piD σ.1)) ∧
        𝒜τ = P.val * Matrix.diagonal (fun l => d ^ lamOfK n st τ l) * Q.val ∧
        (∀ σ, ι σ d = G.xiBdRPlus p * (w σ).val) ∧
        (∀ g (hg : g ∈ B.M.fixingSubgroup) σ,
          (σDp g).comp (ι σ) = ι ⟨(g : Qp p →ₐ[ℚ_[p]] Qp p).comp σ.1, gLies g hg σ.1 τ σ.2⟩) := by
      intro τ
      by_cases hI : Nonempty {σ : Sg E // Lies σ τ}
      · obtain ⟨R, _, _, _, d, ι, w, 𝒜τ, hnf, hι1, hι3, hι4⟩ :=
          ArtinAllFieldsProofs.SmithFormComponentLift.ringTau B X hX st h hP τ hI gLies
        obtain ⟨σ0⟩ := hI
        have hl0 : liftLam (lamOfK n st) σ0.1 = lamOfK n st τ := by
          funext l
          have hx : ∃ τ' : SgK B.𝒦 E, Lies σ0.1 τ' := ⟨_, σ0.2⟩
          simp only [liftLam, dif_pos hx]
          rw [uniq σ0.1 _ _ hx.choose_spec σ0.2]
        have uH : ∀ K : GL (Fin n) (BdRPlusWithCoefficients p (OE E)), IsUnit (K.val.map (G.piD σ0.1)).det := fun K => by
          rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
          exact ((Matrix.isUnit_iff_isUnit_det _).1 K.isUnit).map _
        have e1 : 𝒜τ.map (ι σ0) = ((Matrix.isUnit_iff_isUnit_det _).2 (uH H0)).unit.val *
            Matrix.diagonal (fun l => G.xiBdRPlus p ^ lamOfK n st τ l) *
            ((Matrix.isUnit_iff_isUnit_det _).2 (uH H0')).unit.val := by
          rw [IsUnit.unit_spec, IsUnit.unit_spec, hι1, ← hl0, ← ArtinAllFieldsProofs.SmithFormComponentLift.component_weightMatrix_eq_diagonal, ← Matrix.map_mul,
            ← Matrix.map_mul, e0]
        obtain ⟨P', Q', hPQ⟩ := ArtinAllFieldsProofs.SmithFormComponentLift.smith_tau hnf (ι σ0) (w σ0) (hι3 σ0) 𝒜τ _ (hanti τ) _ _ e1
        exact ⟨R, inferInstance, ι, P', Q', d, w, 𝒜τ, hι1, hPQ, hι3, hι4⟩
      · exact ⟨ℤ, inferInstance, fun σ => (hI ⟨σ⟩).elim, 1, 1, 0, fun σ => (hI ⟨σ⟩).elim,
          Matrix.diagonal (fun l => (0 : ℤ) ^ lamOfK n st τ l), fun σ => (hI ⟨σ⟩).elim, by simp,
          fun σ => (hI ⟨σ⟩).elim, fun g _ σ => (hI ⟨σ⟩).elim⟩
    choose R instR ι P Q d w 𝒜τ h1 h2 h3 h4 using S
    have dU : ∀ v : Fin n → (BdRPlus p)ˣ, ∃ D : GL (Fin n) (BdRPlus p), D.val = Matrix.diagonal fun l => (v l).val :=
      fun v => ⟨⟨Matrix.diagonal fun l => (v l).val, Matrix.diagonal fun l => (v l)⁻¹.val, by simp, by simp⟩, rfl⟩
    choose Dw hDw using fun σ : Sg E => dU fun l => w (τσ σ) ⟨σ, hτσ σ⟩ ^ lamOfK n st (τσ σ) l
    refine ⟨fun σ => Matrix.GeneralLinearGroup.map (ι (τσ σ) ⟨σ, hτσ σ⟩) (P (τσ σ)) * Dw σ,
      fun σ => Matrix.GeneralLinearGroup.map (ι (τσ σ) ⟨σ, hτσ σ⟩) (Q (τσ σ)), fun σ => ?_, fun g hg σ => ?_⟩
    · rw [← h1 (τσ σ) ⟨σ, hτσ σ⟩, h2, Matrix.map_mul, Matrix.map_mul, Matrix.diagonal_map (map_zero _), hlam]
      simp only [Units.val_mul, hDw, map_pow, h3 _ ⟨σ, hτσ σ⟩, mul_pow]
      show _ = ((P (τσ σ)).val.map (ι (τσ σ) ⟨σ, hτσ σ⟩) * Matrix.diagonal (fun l =>
          ((w (τσ σ) ⟨σ, hτσ σ⟩ ^ lamOfK n st (τσ σ) l : (BdRPlus p)ˣ) : BdRPlus p)) *
          Matrix.diagonal (fun l => G.xiBdRPlus p ^ lamOfK n st (τσ σ) l)) *
          (Q (τσ σ)).val.map (ι (τσ σ) ⟨σ, hτσ σ⟩)
      rw [show (Matrix.diagonal fun m => G.xiBdRPlus p ^ lamOfK n st (τσ σ) m *
          ((w (τσ σ) ⟨σ, hτσ σ⟩ : BdRPlus p)) ^ lamOfK n st (τσ σ) m) =
          Matrix.diagonal (fun l => ((w (τσ σ) ⟨σ, hτσ σ⟩ ^ lamOfK n st (τσ σ) l : (BdRPlus p)ˣ) : BdRPlus p)) *
          Matrix.diagonal (fun l => G.xiBdRPlus p ^ lamOfK n st (τσ σ) l) by
        rw [Matrix.diagonal_mul_diagonal]; congr 1; funext l; rw [Units.val_pow_eq_pow_val, mul_comm]]
      simp only [Matrix.mul_assoc]
    · have e : τσ ((g : Qp p →ₐ[ℚ_[p]] Qp p).comp σ) = τσ σ :=
        uniq _ _ _ (hτσ _) (gLies g hg σ _ (hτσ σ))
      have tr : ∀ (τ' : SgK B.𝒦 E) (e' : τ' = τσ σ) (h' : Lies ((g : Qp p →ₐ[ℚ_[p]] Qp p).comp σ) τ'),
          (Q τ').val.map (ι τ' ⟨_, h'⟩) = (Q (τσ σ)).val.map (ι (τσ σ) ⟨_, gLies g hg σ _ (hτσ σ)⟩) := by
        intro τ' e' h'; subst e'; rfl
      show ((Q (τσ σ)).val.map (ι (τσ σ) ⟨σ, hτσ σ⟩)).map (σDp g) =
        (Q (τσ ((g : Qp p →ₐ[ℚ_[p]] Qp p).comp σ))).val.map
          (ι (τσ ((g : Qp p →ₐ[ℚ_[p]] Qp p).comp σ)) ⟨_, hτσ ((g : Qp p →ₐ[ℚ_[p]] Qp p).comp σ)⟩)
      rw [tr _ e, Matrix.map_map, ← RingHom.coe_comp, h4 _ g hg ⟨σ, hτσ σ⟩]
  obtain ⟨U, hU⟩ := ArtinAllFieldsProofs.SmithFormComponentLift.exists_lift_GL K
  obtain ⟨U', hU'⟩ := ArtinAllFieldsProofs.SmithFormComponentLift.exists_lift_GL K'
  refine ⟨U, U', ArtinAllFieldsProofs.SmithFormComponentLift.mat_ext fun σ => ?_, fun g hg =>
    ArtinAllFieldsProofs.SmithFormComponentLift.matrix_map_gD_eq_of_components_permuted g (fun σ => (K' σ).val) _ hU' fun σ => hK' g hg σ⟩
  rw [Matrix.map_mul, Matrix.map_mul, hU, hU', ArtinAllFieldsProofs.SmithFormComponentLift.component_weightMatrix_eq_diagonal, hK]
end ArtinAllFieldsProofs.PotentialDiagonalisability
