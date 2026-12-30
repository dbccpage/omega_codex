import Gln.Functoriality.SmallRank.AutomorphicForms.SystemsOfForms.MatrixAveraging
import Gln.Functoriality.SmallRank.AutomorphicForms.SolubleTransfers.TensorProductBaseCase
open NumberField Filter
open scoped Classical Pointwise
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SolubleTowers.N.Pd
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
open UnitaryConverseTheorem.SolubleBaseChangeInduction (Q0 rationals_le)
open SolubleTowers.Tc (fdQ gal_of placeBelow_primePoint sph_add spherical_of_goodPlace eventually_goodPlace₂ core IsDoubledTensorAt unramified_of_lch_eq_one satake_isobaric_map half_cancel)
variable {F K : Fld} [NumberField F] [NumberField K]
theorem isTotallyComplex_of_le₅ {a b : Fld} (h : a ≤ b) (t : IsTotallyComplex a) : IsTotallyComplex b := by
  let _ : Algebra a b := (incl h).toAlgebra
  exact isTotallyComplex_of_algebra a b
theorem adm_of (tr : IsTotallyReal F) (s : HasSolubleGaloisClosure F K) : Adm K := by
  obtain ⟨h, L, l, st⟩ := s
  exact ⟨F, L, inferInstance, tr, h, l, st⟩
theorem key (I : AutomorphicTensorProduct.In) (T : TPn) (Q : SplitImaginaryQuadraticExists₂) (Cm : Cmp) (TF : TwF) (AO : ComplexCyclicInductionAndBaseChange) (NU : NonUnitaryIsobaricCyclicTransfer) (h : F ≤ K)
    (tr : IsTotallyReal F) (sc : HasSolubleGaloisClosure F K) {X Z : Isob K} (uX : AutomorphicTensorProduct.Unit X) (uZ : AutomorphicTensorProduct.Unit Z) (B : Finset (AutomorphicTensorProduct.Pl K)) :
    ∃ χ A, TotallyRealFunctoriality.Dbl (fun w => tens (satI X w) (satI Z w)) χ A ∧ IsDoubledTensorAt h X Z B A ∧ (∀ v ∈ B, TotallyRealFunctoriality.TrivAt χ v) ∧ ∃ p ∉ B, ¬ χ.Unr p := by
  obtain ⟨E, _, s, σ, χ, cmE, C, hR, hK⟩ := Q K (B.image (und (rationals_le K)))
  obtain ⟨nEK, p, hp, hpu⟩ := hK K le_rfl
  obtain ⟨_, -, -⟩ := TF.2.2.2.2.2.2 K E
  obtain ⟨_, cm2, -⟩ := TF.2.2.2.2.2.2 E F
  have cm := cm2 tr cmE
  rcases Cm Q0 E 2 s σ χ C Nat.prime_two K (K ⊔ E) (rationals_le K) rfl with c | ⟨τ₀, τ, -, D⟩
  · exact absurd c nEK
  obtain ⟨-, L, KL, st⟩ := sc
  have : NumberField L := { to_charZero := inferInstance, to_finiteDimensional := st.2.1 }
  have st' : SolStep (E ⊔ F) (L ⊔ (E ⊔ F)) := (TF.2.2.2.1 F L (E ⊔ F) (fdQ _) le_sup_right st).1
  obtain ⟨_, -, -⟩ := TF.2.2.2.2.2.2 L (E ⊔ F)
  have totC : IsTotallyComplex (K ⊔ E : Fld) := isTotallyComplex_of_le₅ le_sup_right inferInstance
  have admK : Adm K := adm_of tr ⟨h, L, KL, st⟩
  have hF₁ : F ≤ K ⊔ E := h.trans le_sup_left
  have hEK : E ⊔ F ≤ K ⊔ E := sup_le le_sup_right hF₁
  have hKM : K ⊔ E ≤ L ⊔ (E ⊔ F) := sup_le (KL.trans le_sup_left) (le_sup_left.trans le_sup_right)
  have Tp : HasTensorProducts hF₁ := T F (E ⊔ F) (K ⊔ E) (L ⊔ (E ⊔ F)) le_sup_right hEK tr cm st' hKM
  obtain ⟨aAI, aBC, -⟩ := AO K (K ⊔ E) 2 _ _ _ D Nat.prime_two admK (.inr ⟨rfl, totC⟩)
  obtain ⟨nBC, nAI⟩ := NU K (K ⊔ E) 2 _ _ _ D Nat.prime_two
  obtain ⟨X₁, -, uX₁, pX⟩ := nBC aBC X
  obtain ⟨Z₁, -, uZ₁, pZ⟩ := nBC aBC Z
  obtain ⟨T', tT⟩ := Tp X₁ Z₁ (uX₁ uX) (uZ₁ uZ)
  obtain ⟨A, -, pA⟩ := nAI aAI T'
  have tv : ∀ v ∈ B, lch (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm (rationals_le K) χ) v = 1 := fun v hv => by
    rw [localCharacter_nmH_eq_characterCompNorm rfl, hR _ (Finset.mem_image_of_mem _ hv)]; rfl
  have Gx : ∀ w ∈ B, SolubleTowers.Gd h (X + Z) w → ∀ x ∈ ov D.le w, SolubleTowers.Gd hF₁ (X₁ + Z₁) x := fun w hw g x hx P hP e => by
    have e' : (PolarisedDeformation.pt F P hP).v = und h w := by
      rw [e, ← BaseChangeAndInduction.mem_placesOver₆.1 hx]; exact BaseChangeAndInduction.placeUnder_trans₂ h D.le x
    obtain ⟨g1, g2⟩ := g P hP e'
    have e2 : (PolarisedDeformation.pt Q0 P hP).v = und (rationals_le K) w := by
      rw [← placeBelow_primePoint (rationals_le F) P hP, e']; exact (BaseChangeAndInduction.placeUnder_trans₂ (rationals_le F) h w).symm
    have r := hR _ (Finset.mem_image_of_mem (und (rationals_le K)) hw)
    have ur : UnrIn C.le (PolarisedDeformation.pt Q0 P hP).v := by
      rw [e2]
      exact (TotallyRealFunctoriality.V4.unr_iff C _).1 (unramified_of_lch_eq_one r)
    have i := ((CMBaseChange.f1 Q0 E (gal_of C)).2.1 P hP).1 ur
    have sXZ := sph_add.1 g2
    have pk : und D.le (PolarisedDeformation.pt (K ⊔ E) P hP).v = (PolarisedDeformation.pt K P hP).v := placeBelow_primePoint D.le P hP
    refine ⟨fun y hy => ?_, sph_add.2 ⟨(pX _ (by rw [pk]; exact sXZ.1)).1, (pZ _ (by rw [pk]; exact sXZ.2)).1⟩⟩
    rw [show Gal (K ⊔ E) = Gal K ⊓ Gal E from IntermediateField.fixingSubgroup_sup]
    exact ⟨g1 hy, i ⟨hy.1, gal_anti (rationals_le F) hy.2⟩⟩
  refine ⟨LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm (rationals_le K) χ, A, ⟨TotallyRealFunctoriality.V4.eta_sq D, ?_⟩, fun w hw g => ?_, tv, p, fun m => hp (Finset.mem_image_of_mem _ m), hpu⟩
  · filter_upwards [LocalCoefficients.BaseChangeRankOne.unr_ae (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm (rationals_le K) χ), AutomorphicTensorProduct.sph_ev I X, AutomorphicTensorProduct.sph_ev I Z,
      (BaseChangeAndInduction.eventually_iff_forall_placesOver (h := D.le)).1 (eventually_goodPlace₂ I hF₁ (X₁ + Z₁))] with v u sX sZ G
    exact (core I D hF₁ pX pZ tT pA u sX sZ G).2
  · have sXZ := sph_add.1 (spherical_of_goodPlace h g)
    have e := tv w hw
    have u : (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm (rationals_le K) χ).Unr w := unramified_of_lch_eq_one e
    obtain ⟨a, b⟩ := core I D hF₁ pX pZ tT pA u sXZ.1 sXZ.2 (Gx w hw g)
    refine ⟨a, b.trans ?_⟩
    rw [e]; simp [TotallyRealFunctoriality.doubledMultiset]
end SolubleTowers.N.Pd
namespace SolubleTowers.N
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
theorem tensor_product_admissible (I : AutomorphicTensorProduct.In) (T : TPn) (Q : SplitImaginaryQuadraticExists₂) (Cm : Cmp) (TF : TwF) (AO : ComplexCyclicInductionAndBaseChange) (NU : NonUnitaryIsobaricCyclicTransfer) : TPa := by
  intro F K _ _ h tr sc X Z uX uZ
  obtain ⟨U, hU⟩ := TotallyRealFunctoriality.half I.glob (AutomorphicTensorProduct.strongMultiplicityOneNonunitary_holds I) K (fun w => tens (satI X w) (satI Z w)) (Tc.IsDoubledTensorAt h X Z)
    (fun B B' A s H w m => H w (s m)) (Pd.key I T Q Cm TF AO NU h tr sc uX uZ)
  refine ⟨U, fun w _ g => ?_⟩
  obtain ⟨χ, tv, -, pU⟩ := hU {w}
  obtain ⟨s, e⟩ := pU w (Finset.mem_singleton_self w) g
  have sU := (Tc.sph_add.1 s).1
  have sT := (Tc.sph_add.1 s).2
  have t : satI (twI χ U) w = satI U w := by
    have := Tc.satake_isobaric_map (fun π => cf (π.f.tw χ) π.2) (· * (χ.loc w (SymplecticTransfer.unif w) : ℂ)) U w fun π m =>
      BaseChangeAndInduction.SupportCharacterSeparation.sat_tw I.glob π.f π.2 χ (sU π m) (sT _ (Multiset.mem_map_of_mem _ m))
    refine this.trans ?_
    have e1 : χ.loc w = 1 := tv w (Finset.mem_singleton_self w)
    rw [e1]; simp
  rw [isobaricSatake_add₅, t] at e
  exact ⟨sU, Tc.half_cancel e⟩
end SolubleTowers.N
