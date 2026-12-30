import Gln.Functoriality.SmallRank.EllipticCurves.ModularityOverCMFields.LiftingWithBounds
import Gln.Functoriality.SmallRank.EllipticCurves.GaloisImage.Defs
import Gln.Functoriality.SmallRank.EllipticCurves.TateModule.Main
import Gln.Functoriality.SmallRank.EllipticCurves.TateModule.TorsionFields
import Gln.Functoriality.SmallRank.EllipticCurves.TateModule.WeierstrassScheme
import Gln.Functoriality.SmallRank.EllipticCurves.AuxiliaryCurves.NodalMonodromy
import Gln.Functoriality.SmallRank.EllipticCurves.GaloisImage.SplitPrimes
import Gln.Functoriality.SmallRank.EllipticCurves.GaloisImage.TeichmullerSection
import Gln.Functoriality.SmallRank.Curves.DiagonalCurves.PlacesAndInertia
import Gln.Functoriality.SmallRank.EllipticCurves.GaloisImage.AuxiliaryPlaces
import Gln.Functoriality.SmallRank.EllipticCurves.GaloisImage.ImaginaryQuadraticHeckeCharacter
import Gln.Functoriality.SmallRank.EllipticCurves.GaloisImage.InertTraceZeroPlace
import Gln.Functoriality.SmallRank.EllipticCurves.ModularityOverCMFields.FrobeniusEigenvalueRoots
import Gln.Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.ChebotarevDegreeOne
import Gln.Functoriality.SmallRank.EllipticCurves.GaloisImage.BigImage
import Gln.Functoriality.SmallRank.NumberFields.SUnits.Hermite
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PotentialDiagonalisability.Main02
import Gln.Functoriality.SmallRank.EllipticCurves.ModularityOverCMFields.Places
import Gln.Functoriality.SmallRank.EllipticCurves.ModularityOverCMFields.FrobeniusPolynomials
import Gln.Functoriality.SmallRank.GaloisRepresentations.ResidualHypotheses.ImageIrreducibility
import Gln.Functoriality.SmallRank.ClassFieldTheory.AlgebraicHeckeCharacters.GrowingPrimeSet
import Gln.Functoriality.SmallRank.ClassFieldTheory.AlgebraicHeckeCharacters.FiniteOrderTwist
import Gln.Functoriality.SmallRank.GaloisRepresentations.ResidualHypotheses.Statements
import Gln.Functoriality.SmallRank.ClassFieldTheory.AlgebraicHeckeCharacters.AbelianCase
import Gln.Functoriality.SmallRank.EllipticCurves.RealJInvariant.AutomorphicInduction
import Gln.Functoriality.SmallRank.EllipticCurves.ModularityOverCMFields.WeightZero
import Gln.Functoriality.SmallRank.EllipticCurves.ModularityOverCMFields.SphericalCriterion
import Gln.Functoriality.SmallRank.EllipticCurves.AuxiliaryCurves.JointGeometricMonodromy
import Gln.Functoriality.SmallRank.EllipticCurves.LocalGlobalCompatibility.Main
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurCM.FiniteLevelRankTwo
import Gln.Functoriality.SmallRank.EllipticCurves.HasseWeil.IntegralJInvariant
import Gln.Functoriality.SmallRank.EllipticCurves.LocalGlobalCompatibility.EigenvalueStatements
import Gln.Functoriality.SmallRank.EllipticCurves.LocalGlobalCompatibility.Congruence
import Gln.Functoriality.SmallRank.GaloisRepresentations.ModularityWeightTwo.PowerSums
import Gln.Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.AuxiliaryFields
import Gln.Functoriality.SmallRank.EllipticCurves.HasseWeilCM.Main
import Gln.Functoriality.SmallRank.EllipticCurves.HasseWeilCM.InertiaInvariants
import Gln.Functoriality.SmallRank.EllipticCurves.LocalGlobalCompatibility.LocalParameter
import Gln.Functoriality.SmallRank.EllipticCurves.OverCMFields.ConductorStatements
import Gln.Functoriality.SmallRank.EllipticCurves.ModularityOverCMFields.NonintegralJInvariant
import Gln.Functoriality.SmallRank.LFunctions.EllipticCurvesOverCMFields.MultiplicativeLocalFactor
import Gln.Functoriality.SmallRank.EllipticCurves.HasseWeil.ReductionType
import Gln.Functoriality.SmallRank.EllipticCurves.BadReduction.TateModuleLine
import Gln.Functoriality.SmallRank.LFunctions.EllipticCurvesOverCMFields.ComplexGammaFactor
import Gln.Functoriality.SmallRank.GaloisRepresentations.ModularityLiftingCM.QuasiUnipotence
import Gln.Functoriality.SmallRank.EllipticCurves.OverCMFields.LegendreCanonicalSubgroup
import Gln.Functoriality.SmallRank.GaloisRepresentations.ModularityLiftingCM.CongruentSumCuspidal
import Gln.Functoriality.SmallRank.GaloisRepresentations.ModularityLiftingCM.BaseChange
import Gln.Functoriality.SmallRank.GaloisRepresentations.WeightZeroFormsCM.Statements
import Gln.Functoriality.SmallRank.GaloisRepresentations.WeightZeroFormsCM.ResidualHypotheses
import Gln.Functoriality.SmallRank.GaloisRepresentations.WeightZeroFormsCM.IrreducibilityFromTraces
import Gln.Functoriality.SmallRank.GaloisRepresentations.WeightZeroFormsCM.IntegralHeckePolynomial
import Gln.Functoriality.SmallRank.GaloisRepresentations.HilbertModularForms.Patching
import Gln.Functoriality.SmallRank.AutomorphicForms.Temperedness.JacquetShalikaExponents
import Gln.Functoriality.SmallRank.EllipticCurves.OverCMFields.LocalGlobalCompatibility
import Gln.Functoriality.SmallRank.EllipticCurves.OverCMFields.ConductorExponents
section
open WeierstrassCurve CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain EllipticTateModule
open PolarisedDeformation (kp Spl)
open scoped Classical Matrix Pointwise
noncomputable section
namespace ModularityOverCMFields.M

theorem setupOf : SetupOf := by
  intro hCho hFin C K _ _ W _ Z hBig hZ
  choose! f hf using hFin
  have hbr := DihedralAuxiliaryChoice.goodAt_map_iff_good_place EllipticTateModule.br W
  obtain ⟨P₀, hP₀⟩ := Ideal.exists_maximal Zb
  have hO := (hbr P₀ hP₀).1
  have hZ₁ : ∀ P ∈ Z, P.IsMaximal ∧ ∀ g ∈ Gal (kp K), ∃ a, GoodAt K (W.map (algebraMap K Qb)) (g • P) a :=
    fun P hP => ⟨by simpa using (hZ P hP 1 (one_mem _)).1, fun g hg => by
      obtain ⟨h, hG⟩ := hZ P hP g hg
      exact ⟨_, (hbr _ h).2.2.1 hG⟩⟩
  obtain ⟨p₀, l, l', i, i', F₁, E₀, M, A, e, ρ, ρ', θ, S, hp₀, hl, hl', hK, hTe, hPre, hfit⟩ :=
    hCho (fun p => max C (f p)) K _ Z ⟨‹_›, ‹_›⟩ hO hBig hZ₁
  obtain ⟨F, U, hF, hch, hS⟩ := hf p₀ hp₀ C l l' F₁ E₀ M _ A ρ ρ' θ S (max_lt_iff.1 hl).2 (max_lt_iff.1 hl').2
    (max_lt_iff.1 hl).1 (max_lt_iff.1 hl').1 hPre
  refine ⟨l, l', i, i', F, U, du ρ, du ρ', hK.trans hF, DihedralAuxiliaryChoice.er L.existenceProperty EllipticTateModule.br L.tateModuleGoodReduction₂ du' W hO hTe, hch,
    fun P hP => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hfit P hP
  refine ⟨h1, h2, fun g hg => ?_⟩
  obtain ⟨h4, h5⟩ := h3 g hg
  obtain ⟨h6, h7, h8⟩ := hS _ h5
  exact ⟨(le_inf inf_le_left h4).trans h6, h7, h8⟩

end ModularityOverCMFields.M
end
end
section
open WeierstrassCurve CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain EllipticTateModule EllipticTateModule.NonDihedralAuxiliaryChoice ModularityOverCMFields.AuxiliaryPrimeChoices
open PolarisedDeformation (kp Spl)
open scoped Classical Matrix Pointwise
noncomputable section
namespace ModularityOverCMFields.M

theorem auxiliaryChoices_of_point_and_characters (hY : ModularityOverCMFields.MoretBaillyTwistedModularCM) (hP : CMTypeCharacterPowerValues) (hTh : TwistToPrescribedSplitValues) (hR : FrobeniusRootsAndCMFields) (hV : V2c) : AuxiliaryChoicesCM := by
  intro C K W Z cK oK hBK hZ
  have hX : T.TateModuleExistence := L.existenceProperty
  have hB : T.GoodReductionBasics := L.goodReductionBasics₂
  have hT : T.TateModuleGoodReduction := L.tateModuleGoodReduction₂
  have hD : T.TateDeterminantCyclotomic := L.tateDeterminantCyclotomic_holds
  have hI : T.AbelianInertiaImages := EllipticTateModule.ine
  have h1 : T.UnramifiedLocalIsomorphism := EllipticTateModule.li1 hI
  have h2 : T.CharactersAgreeInertiaFrobenius := EllipticTateModule.li2 hI
  have hS : T.SplitPrimesBoundedPPart := EllipticTateModule.sel L.cheb
  have hF : T.FullImagePersists := EllipticTateModule.fullImagePersists_of hX hD hI EllipticTateModule.dck EllipticTateModule.adequate₂
  have hE : T.E1S := EllipticTateModule.e1s L.pm L.n3 EllipticTateModule.ta hX hB hD L.ordinaryUnramifiedQuotient_holds L.fiveTorsionSplitOrdinary_holds hI
  have fK := oK.fd
  obtain ⟨CG, hBF⟩ := hF
  obtain ⟨CV, hV⟩ := hV
  obtain ⟨oE0, gE0, CE, NE, fNE, hE1⟩ := hE
  obtain ⟨B₀, hB₀⟩ : ∃ B₀ : Finset ℕ, ∀ P ∈ Z, ∃ p ∈ B₀, p.Prime ∧ (p : Zb) ∈ P := by
    have hz : ∀ P ∈ Z, ∃ p : ℕ, p.Prime ∧ (p : Zb) ∈ P := fun P h => exP (hZ P h).1
    choose! pz hpz using hz
    exact ⟨Z.image pz, fun P h => ⟨pz P, Finset.mem_image_of_mem _ h, hpz P h⟩⟩
  have hsup : ∀ p ∈ B₀, p ≤ B₀.sup id := fun p h => Finset.le_sup (f := id) h
  obtain ⟨BK, hBK'⟩ := (hB K W oK).1
  have hoff : ∀ q : ℕ, BK.sup id < q → q.Prime → ∀ P : Ideal Zb, P.IsMaximal → (q : Zb) ∈ P → Off BK P :=
    fun q hq qp P m h p hp pp hpP => by
      have e := prime_eq m pp qp hpP h
      have : p ≤ BK.sup id := Finset.le_sup (f := id) hp
      omega
  obtain ⟨c₀, hc₀⟩ := hS.1 K ∅ fK
  obtain ⟨p₀, pp₀, pb₀, sp₀, -⟩ := hc₀ (BK.sup id)
  obtain ⟨K₀, D, E₀, M₀, d, r, δ', f⟩ := fields hS hR cK fK (insert p₀ B₀) (p₀ + B₀.sup id)
  have hKK : K ≤ K₀ := by rw [f.eK]; exact le_sup_left
  have hDK : D ≤ K₀ := by rw [f.eK]; exact le_sup_right
  have hEK : E₀ ≤ K₀ := f.le.trans hDK
  have fF := f.fK
  have oF := isEllipticCurveOver_of_le oK hKK fF
  obtain ⟨-, -, -, nm, imk, -, -⟩ := hR.2.2.1 K₀ f.cm
  have eK₀ : kp K₀ ⊔ E₀ = K₀ := (imk E₀ f.imaginaryQuadratic₂).2 hEK
  have hkF : kp K₀ ≤ K₀ := inf_le_left
  have hkk : kp K ≤ kp K₀ := (hR.2.2.1 K cK).2.2.2.2.2.1 K₀ hKK
  have imM : ImaginaryQuadratic M₀ := ⟨r, δ', f.rp.pos, f.rδ, f.eM⟩
  obtain ⟨qb, cxM⟩ := qm hR imM
  have fM : FiniteDimensional ℚ (K₀ ⊔ M₀ : Fld) := NonDihedralAuxiliaryChoice.fd_sup fF f.fM
  obtain ⟨w, w0, hw⟩ := hR.2.1 _ fM
  obtain ⟨l, il, bl, sl, fl⟩ := pick hS hX oK hBK _ fM (C p₀ + CG + CV + CE + r + p₀ + BK.sup id + B₀.sup id + 5)
  have slF : SplC l K₀ := splitsCompletely_of_le₂ le_sup_left sl
  have slM : SplC l M₀ := splitsCompletely_of_le₂ le_sup_right sl
  obtain ⟨-, -, -, -, hbk⟩ := hX K W oK
  obtain ⟨e, ρ, t⟩ := (hbk l).1
  have tF := tate_mono t hKK
  have fullF := (hBF l K K₀ W e ρ (by omega) oK t (fl e ρ t) hKK fF slF).1
  obtain ⟨B₁, hB₁d⟩ : ∃ B₁, B₁ = insert l (insert p₀ B₀) := ⟨_, rfl⟩
  have hB₁ : ∀ p ∈ B₁, p.Prime → p ≤ l ∧ p ≠ r ∧ SplC p D ∧ SplC p M₀ := by
    intro p hp pp
    have rb := f.rb
    rw [hB₁d] at hp
    rcases Finset.mem_insert.1 hp with h | h
    · rw [h]; exact ⟨le_rfl, by omega, splitsCompletely_of_le₂ hDK slF, slM⟩
    · refine ⟨?_, ?_, f.spD p h pp, f.spM p h pp⟩ <;> rcases Finset.mem_insert.1 h with h | h
      · omega
      · have := hsup p h; omega
      · omega
      · have := hsup p h; omega
  obtain ⟨QS, hQS⟩ : ∃ QS : Ideal Zb → Prop, QS = fun P => (∃ Q ∈ Z, ∃ g ∈ Gal (kp K), P = g • Q) ∨
    (P.IsMaximal ∧ ((p₀ : Zb) ∈ P ∨ (l : Zb) ∈ P)) := ⟨_, rfl⟩
  have hq : ∀ P, QS P → P.IsMaximal ∧ (∃ a, GoodAt K₀ W P a) ∧ ∃ p ∈ B₁, p.Prime ∧ (p : Zb) ∈ P := by
    intro P h
    rw [hQS] at h
    have up : ∀ {P : Ideal Zb}, P.IsMaximal → (∃ a, GoodAt K W P a) → ∃ a, GoodAt K₀ W P a := fun m ⟨a, ga⟩ =>
      (((hB K W oK).2 _ a m ga).2.2.2 K₀ hKK fF).1
    rcases h with ⟨Q, hQ, g, hg, rfl⟩ | ⟨m, h⟩
    · obtain ⟨p, a, b, c⟩ := hB₀ Q hQ
      exact ⟨max_smul g (hZ Q hQ).1, up (max_smul g (hZ Q hQ).1) ((hZ Q hQ).2 g hg), p, by simp [hB₁d, a], b,
        (nat_smul g p).2 c⟩
    · rcases h with h | h
      · exact ⟨m, up m (hBK' P m (hoff p₀ pb₀ pp₀ P m h)), p₀, by simp [hB₁d], pp₀, h⟩
      · exact ⟨m, up m (hBK' P m (hoff l (by omega) Fact.out P m h)), l, by simp [hB₁d], Fact.out, h⟩
  have hQcj : ∀ P, QS P → ∀ s ∈ Gal (kp K₀), QS (s • P) := by
    intro P h s hs
    rw [hQS] at h ⊢
    rcases h with ⟨Q, hQ, g, hg, rfl⟩ | ⟨m, h⟩
    · exact Or.inl ⟨Q, hQ, s * g, mul_mem (Gal_anti hkk hs) hg, (mul_smul _ _ _).symm⟩
    · exact Or.inr ⟨max_smul s m, h.imp (nat_smul s _).2 (nat_smul s _).2⟩
  obtain ⟨S₀, s1, s2, s3⟩ := AutomorphyLiftingStatement.reps fF QS B₁ (fun P h => by
    obtain ⟨m, -, p, a, b, c⟩ := hq P h
    exact ⟨m, fun o => o p a b c⟩)
  have hs0 := fun P (h : P ∈ S₀) => hq P (s1 P h)
  have ga' : ∀ P, ∃ a, P ∈ S₀ → GoodAt K₀ W P a := fun P => by
    by_cases h : P ∈ S₀
    · obtain ⟨a, ga⟩ := (hs0 P h).2.1; exact ⟨a, fun _ => ga⟩
    · exact ⟨0, fun x => absurd x h⟩
  choose a ha using ga'
  choose Nq fNq hNq using fun P => hR.1 (a P) (normOfPlaceUnder K₀ P) w w0
  obtain ⟨Nψ, fNψ, hψ⟩ : ∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ (l : ℕ) [Fact l.Prime], SplC l N → l ≠ r → l ≠ 2 → l ∉ B₁ →
      ∃ ψ : G → ℤ_[l]ˣ, IsCMTypeCharacter ⊥ M₀ ψ ∧ (∀ s, s ∉ Gal M₀ → ψ (s * s) = -ez l s) ∧
      ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∉ P → (r : Zb) ∉ P → (∀ g ∈ Ine P ⊓ Gal M₀, ψ g = 1) ∧
        (¬ Off B₁ P → ∀ g ∈ AutomorphyLiftingStatement.loc M₀ P, ∃ y, um l (ψ g) = y ^ w) := by
    rw [f.eM]; exact hP r w δ' B₁ f.rp f.r3 f.r4 w0 f.rδ
  have oE := isEllipticCurveOver_of_le oE0 bot_le fF
  obtain ⟨-, -, -, ht1, hbF⟩ := hX K₀ W oF
  obtain ⟨-, -, -, ht2, -⟩ := hX K₀ E₁ oE
  have l0 : l ≠ 0 := by omega
  have fN₂ : FiniteDimensional ℚ (Nψ ⊔ S₀.sup Nq ⊔ tf K₀ W l ⊔ tf K₀ E₁ l ⊔ NE ⊔ (K₀ ⊔ M₀) : Fld) :=
    NonDihedralAuxiliaryChoice.fd_sup (NonDihedralAuxiliaryChoice.fd_sup (NonDihedralAuxiliaryChoice.fd_sup (NonDihedralAuxiliaryChoice.fd_sup (NonDihedralAuxiliaryChoice.fd_sup fNψ (finiteDimensional_finset_sup₂ _ _ fun P _ => fNq P)) (ht1 l l0).1) (ht2 l l0).1) fNE) fM
  obtain ⟨b₂, hb₂⟩ : ∃ b₂, ∀ P ∈ S₀, (a P ^ 2 - 4 * (normOfPlaceUnder K₀ P : ℤ)).natAbs ≤ b₂ :=
    ⟨_, fun P h => Finset.le_sup (f := fun P => (a P ^ 2 - 4 * (normOfPlaceUnder K₀ P : ℤ)).natAbs) h⟩
  obtain ⟨l', il', bl', sl', fl'⟩ := pick hS hX oK hBK _ fN₂ (l + C p₀ + CG + CV + CE + b₂)
  have sψ : SplC l' Nψ := splitsCompletely_of_le₂ (le_sup_of_le_left (le_sup_of_le_left (le_sup_of_le_left (le_sup_of_le_left le_sup_left)))) sl'
  have sQ : SplC l' (S₀.sup Nq) := splitsCompletely_of_le₂ (le_sup_of_le_left (le_sup_of_le_left (le_sup_of_le_left (le_sup_of_le_left le_sup_right)))) sl'
  have sW : SplC l' (tf K₀ W l) := splitsCompletely_of_le₂ (le_sup_of_le_left (le_sup_of_le_left (le_sup_of_le_left le_sup_right))) sl'
  have sE1 : SplC l' (tf K₀ E₁ l) := splitsCompletely_of_le₂ (le_sup_of_le_left (le_sup_of_le_left le_sup_right)) sl'
  have sNE : SplC l' NE := splitsCompletely_of_le₂ (le_sup_of_le_left le_sup_right) sl'
  have sF' : SplC l' K₀ := splitsCompletely_of_le₂ (le_sup_of_le_right le_sup_left) sl'
  have sM' : SplC l' M₀ := splitsCompletely_of_le₂ (le_sup_of_le_right le_sup_right) sl'
  have sE' : SplC l' E₀ := splitsCompletely_of_le₂ hEK sF'
  obtain ⟨e', ρ', t'K⟩ := (hbk l').1
  have t' := tate_mono t'K hKK
  have full' := (hBF l' K K₀ W e' ρ' (by omega) oK t'K (fl' e' ρ' t'K) hKK fF sF').1
  obtain ⟨ψ, cψ, hψs, hψ2⟩ := hψ l' sψ (by omega) (by omega) (fun h => by
    have := (hB₁ l' h Fact.out).1; omega)
  obtain ⟨g₀, hg₀, hg₀M⟩ := f.s
  obtain ⟨q, hq2⟩ := h2.2.2 l' ⊥ M₀ K₀ ψ qb bot_le fF ⟨g₀, hg₀, hg₀M⟩
  have cM := (hq2 cψ).1
  have nm' : ∀ s ∈ Gal (kp K₀), ∀ g ∈ Gal (K₀ ⊔ M₀), s * g * s⁻¹ ∈ Gal (K₀ ⊔ M₀) := fun s hs g hg => by
    rw [gal_sup] at hg ⊢
    exact ⟨nm s hs g hg.1, conj_mem_gal_of_quadratic qb s hg.2⟩
  obtain ⟨BW, hBW⟩ := (hB K₀ W oF).1
  obtain ⟨P₂, φ₂, m₂, off₂, dec₂, fr₂, tr₂⟩ := hV l' K₀ (K₀ ⊔ M₀) W e' ρ' (insert l' (insert r BW)) (by omega) f.cm oF t'
    full' q nm'
  obtain ⟨p₂, pp₂, pm₂⟩ := exP m₂
  obtain ⟨S₁, u1, u2, u3⟩ := AutomorphyLiftingStatement.reps fF (fun P => P.IsMaximal ∧ (l' : Zb) ∈ P) {l'}
    (fun P h => ⟨h.1, fun o => o l' (by simp) Fact.out h.2⟩)
  obtain ⟨S₂, v1, v3⟩ : ∃ T : Finset (Ideal Zb), (∀ P ∈ T, ∃ s ∈ Gal (kp K₀), P = s • P₂) ∧ P₂ ∈ T ∧
      ∀ s ∈ Gal (kp K₀), ∃ Q ∈ T, ∃ g ∈ Gal K₀, s • P₂ = g • Q := by
    obtain ⟨T, a1, -, a3⟩ := AutomorphyLiftingStatement.reps fF (fun P => ∃ s ∈ Gal (kp K₀), P = s • P₂) {p₂} (fun P h => by
      obtain ⟨s, hs, rfl⟩ := h
      exact ⟨max_smul s m₂, fun o => o p₂ (by simp) pp₂ ((nat_smul s p₂).2 pm₂)⟩)
    refine ⟨insert P₂ T, fun P hP => ?_, by simp, fun s hs => ?_⟩
    · rcases Finset.mem_insert.1 hP with h | h
      · exact ⟨1, one_mem _, by rw [h, one_smul]⟩
      · exact a1 P h
    · obtain ⟨Q, hQ, g, hg, e3⟩ := a3 _ ⟨s, hs, rfl⟩
      exact ⟨Q, by simp [hQ], g, hg, e3⟩
  have n0 : ∀ P ∈ S₀, (l' : Zb) ∉ P ∧ (r : Zb) ∉ P ∧ Dec P ≤ Gal M₀ ∧ ¬ Off B₁ P := by
    intro P hP
    obtain ⟨m, -, p, hp, pp, pm⟩ := hs0 P hP
    obtain ⟨a1, a2, -, a4⟩ := hB₁ p hp pp
    exact ⟨fun h => by have := prime_eq m pp Fact.out pm h; omega, fun h => a2 (prime_eq m pp f.rp pm h),
      a4 P m pm, fun o => o p hp pp pm⟩
  obtain ⟨B, hBd⟩ : ∃ B, B = insert l' (insert p₂ B₁) := ⟨_, rfl⟩
  have offm : ∀ P, ¬ Off B₁ P → ¬ Off B P := fun P h o => h fun p hp pp => o p (by
    rw [hBd]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hp)) pp
  have nB₁ : ∀ P : Ideal Zb, (l' : Zb) ∈ P → ¬ Off B P := fun P h o => o l' (by simp [hBd]) Fact.out h
  have nB₂ : ∀ s : G, ¬ Off B (s • P₂) := fun s o => o p₂ (by simp [hBd]) pp₂ ((nat_smul s p₂).2 pm₂)
  have hPM : ∀ P, Dec P ≤ Gal M₀ → AutomorphyLiftingStatement.loc K₀ P ≤ Gal (K₀ ⊔ M₀) := fun P h x hx => by
    rw [gal_sup]; exact ⟨hx.2, h hx.1⟩
  have same : ∀ P ∈ S₀ ∪ S₁, ∀ P' ∈ S₀ ∪ S₁, Same K₀ P P' → P = P' := by
    intro P hP P' hP' hs
    rcases Finset.mem_union.1 hP with h | h <;> rcases Finset.mem_union.1 hP' with h' | h'
    · exact s2 P h P' h' hs
    · obtain ⟨g, -, e⟩ := hs
      exact absurd ((nat_smul g l').1 (e ▸ (u1 P' h').2)) (n0 P h).1
    · obtain ⟨g, -, e⟩ := hs
      exact absurd ((nat_smul g l').2 (u1 P h).2) (e ▸ (n0 P' h').1)
    · exact u2 P h P' h' hs
  have c0' : ∀ P ∈ S₀, ∃ (φ : G) (α : (ZMod l')ˣ), IsFrob K₀ P φ ∧ (∃ y, α / um l' (ψ φ) = y ^ w) ∧
      ∀ θ r, Tw K₀ (K₀ ⊔ M₀) ψ B θ r → um l' (θ φ) = α → Cl l K₀ W W r P := fun P hP => by
    obtain ⟨n1, n2, n4, n5⟩ := n0 P hP
    have m := (hs0 P hP).1
    have := hb₂ P hP
    exact c0w h1 h2 hX hT hD hI (by omega) oF q l w w0 m (offm P n5) n1 (hPM P n4) (ha P hP)
      (by obtain ⟨x, hx⟩ := hNq P l' (splitsCompletely_of_le₂ (Finset.le_sup hP) sQ); exact ⟨x, by simpa using hx⟩)
      (disc (by omega)) (fun g hg => (hψ2 P m n1 n2).1 g ⟨hg.1, n4 (Ine_le_Dec P hg.1)⟩)
      (fun g hg => (hψ2 P m n1 n2).2 n5 g ⟨hg.1, n4 hg.1⟩)
  have c1' : ∀ P ∈ S₁, ∃ (φ : G) (α : (ZMod l')ˣ), IsFrob K₀ P φ ∧
      ∀ θ r, Tw K₀ (K₀ ⊔ M₀) ψ B θ r → um l' (θ φ) = α → Cl l K₀ W E₁ r P := fun P hP => by
    obtain ⟨m, hl⟩ := u1 P hP
    obtain ⟨χ, χ', r₀, z, z', hp, hc1, hr, ti⟩ := hE1 l' K₀ P (by omega) sNE sF' fF m hl
    have n2P : (2 : Zb) ∉ P := fun h => by
      have := prime_eq m Nat.prime_two Fact.out (by simpa using h) hl; omega
    obtain ⟨a0, ga0⟩ := gE0 P m n2P
    exact c1 h2 hI fF q l m (nB₁ P hl) (hPM P (sM' P m hl)) oE
      (((hB ⊥ E₁ oE0).2 P a0 m ga0).2.2.2 K₀ bot_le fF).1 (fun x hx => ⟨sW P m hl hx.1, sE1 P m hl hx.1⟩)
      (cM.ell P m hl) z z' hp hc1 hr ti
  obtain ⟨A, aT, aF, aG⟩ : ∃ A : Ideal Zb → WeierstrassCurve Qb, (∀ P : Ideal Zb, (l' : Zb) ∈ P → A P = E₁) ∧
      (∀ P : Ideal Zb, (l' : Zb) ∉ P → A P = W) ∧ ∀ (g : G) (P : Ideal Zb), A (g • P) = A P :=
    ⟨fun P => if (l' : Zb) ∈ P then E₁ else W, fun P h => if_pos h, fun P h => if_neg h, fun g P => by
      simp only [nat_smul]⟩
  obtain ⟨θ, r₁, tw₁, hQ⟩ := exists_twist_forall_mem (F := K₀) (M := K₀ ⊔ M₀) (w := w) (ψ := ψ) (B := B) (S := S₀ ∪ S₁)
    (Q := fun r P => Cl l K₀ W (A P) r P) hTh q (fun c hc h => cxM c hc (Gal_anti le_sup_right h))
    (fun z hz h => hw z hz (l' - 1) (by omega) h) (splitsCompletely_sup sF' sM') (by simp [hBd]) cM
    (fun s hs hsM => hψs s fun x => hsM (by rw [gal_sup]; exact ⟨hs, x⟩)) (fun P hP => by
      rcases Finset.mem_union.1 hP with h | h
      · obtain ⟨n1, -, n4, n5⟩ := n0 P h
        obtain ⟨φ, α, x, y, z⟩ := c0' P h
        exact ⟨(hs0 P h).1, offm P n5, hPM P n4, same P hP, φ, α, x, Or.inl y, fun θ r t e => by
          show Cl l K₀ W (A P) r P
          rw [aF P n1]; exact z θ r t e⟩
      · obtain ⟨m, hl⟩ := u1 P h
        obtain ⟨φ, α, x, z⟩ := c1' P h
        exact ⟨m, nB₁ P hl, hPM P (sM' P m hl), same P hP, φ, α, x, Or.inr hl, fun θ r t e => by
          show Cl l K₀ W (A P) r P
          rw [aT P hl]; exact z θ r t e⟩)
  obtain ⟨c, hθψ, hz, hdet, m⟩ := tw₁
  have c₂ : ∀ P ∈ S₂, Cl l K₀ W W r₁ P := by
    intro P hP
    obtain ⟨s, hs, rfl⟩ := v1 P hP
    have mP := max_smul s m₂
    have hl' : (l' : Zb) ∉ s • P₂ := fun h => off₂ l' (by simp) Fact.out ((nat_smul s l').1 h)
    have hr : (r : Zb) ∉ s • P₂ := fun h => off₂ r (by simp) f.rp ((nat_smul s r).1 h)
    obtain ⟨a₂, g₂⟩ := hBW _ mP fun p hp pp h => off₂ p (by simp [hp]) pp ((nat_smul s p).1 h)
    obtain ⟨hφM, htr⟩ := tr₂ s hs
    exact ⟨mP, oF, ⟨a₂, g₂⟩, Or.inl rfl, NonDihedralAuxiliaryChoice.l2 h1 hX hT hD (by omega) oF q c m hz hdet mP hl'
      (isFrob_smul_conj_of_mem_gal_realSubfield fF nm hs m₂ fr₂) hφM g₂ (fun g hg => by
        have hM₀ := f.inM _ mP hr hg.1
        have hM : g ∈ Gal (K₀ ⊔ M₀) := by rw [gal_sup]; exact ⟨hg.2, hM₀⟩
        exact ⟨hM, by rw [hθψ _ mP (nB₂ s) g ⟨hg.1, hM⟩]; exact (hψ2 _ mP hl' hr).1 g ⟨hg.1, hM₀⟩⟩) t' htr⟩
  have v0 : ∀ P ∈ S₂, (l' : Zb) ∉ P := fun P hP h => by
    obtain ⟨s, -, rfl⟩ := v1 P hP
    exact off₂ l' (by simp) Fact.out ((nat_smul s l').1 h)
  obtain ⟨Y, hYd⟩ : ∃ Y, Y = S₀ ∪ S₁ ∪ S₂ := ⟨_, rfl⟩
  have mY : ∀ {P}, P ∈ Y → P ∈ S₀ ∨ P ∈ S₁ ∨ P ∈ S₂ := fun h => by
    rw [hYd] at h; simpa [or_assoc] using h
  have y0 : ∀ {P}, P ∈ S₀ → P ∈ Y := fun h => by simp [hYd, h]
  have y1' : ∀ {P}, P ∈ S₁ → P ∈ Y := fun h => by simp [hYd, h]
  have y2 : ∀ {P}, P ∈ S₂ → P ∈ Y := fun h => by simp [hYd, h]
  have y1 : ∀ P ∈ Y, Cl l K₀ W (A P) r₁ P := fun P hP => by
    rcases mY hP with h | h | h
    · exact hQ P (by simp [h])
    · exact hQ P (by simp [h])
    · rw [aF P (v0 P h)]; exact c₂ P h
  have yd : ∀ P ∈ Y, ∀ g ∈ Gal (kp K₀), Dec (g • P) ≤ Gal E₀ := fun P hP g hg => by
    rcases mY hP with h | h | h
    · obtain ⟨mP, -, p, hp, pp, pm⟩ := hs0 P h
      exact splitsCompletely_of_le₂ f.le (hB₁ p hp pp).2.2.1 _ (max_smul g mP) ((nat_smul g p).2 pm)
    · exact sE' _ (max_smul g (u1 P h).1) ((nat_smul g l').2 (u1 P h).2)
    · obtain ⟨s, hs, rfl⟩ := v1 P h
      rw [smul_smul]
      exact (decompositionGroup_smul_le_gal_of_conj_mem dec₂ (nm _ (mul_mem hg hs))).trans (Gal_anti hEK)
  have yc : ∀ P ∈ Y, ∀ s ∈ Gal (kp K₀), ∃ P' ∈ Y, ∃ g ∈ Gal K₀, s • P = g • P' := fun P hP s hs => by
    rcases mY hP with h | h | h
    · obtain ⟨Q, hQ', g, hg, e3⟩ := s3 _ (hQcj P (s1 P h) s hs)
      exact ⟨Q, y0 hQ', g, hg, e3⟩
    · obtain ⟨Q, hQ', g, hg, e3⟩ := u3 (s • P) ⟨max_smul s (u1 P h).1, (nat_smul s l').2 (u1 P h).2⟩
      exact ⟨Q, y1' hQ', g, hg, e3⟩
    · obtain ⟨s', hs', rfl⟩ := v1 P h
      obtain ⟨Q, hQ', g, hg, e3⟩ := v3.2 _ (mul_mem hs hs')
      exact ⟨Q, y2 hQ', g, hg, by rw [smul_smul, e3]⟩
  have ysp : ∀ P ∈ Y, Spl K₀ P := fun P hP x hx => by
    have := yd P hP 1 (one_mem _)
    rw [one_smul] at this
    rw [← eK₀, gal_sup]
    exact ⟨hx.2, this hx.1⟩
  obtain ⟨F₁, A', hkF₁, hF₁, oA, hY', i1, i2⟩ := hY l l' K₀ W e ρ e' ρ' r₁ Y A f.cm oF (by omega) (by omega) (by omega) tF fullF
    t' full' hz hdet (fun P hP => by
      obtain ⟨mP, -, ga, h3, h4, h5⟩ := y1 P hP
      refine ⟨mP, ysp P hP, fun s hs => ?_, ?_, ga, h3, h4, h5⟩
      · obtain ⟨P', hP', g, hg, e3⟩ := yc P hP s hs
        exact ⟨P', hP', ⟨g, hg, e3⟩, by rw [← aG g P', ← e3, aG]⟩
      · by_cases h : (l' : Zb) ∈ P
        · exact Or.inr (aT P h)
        · exact Or.inl (aF P h))
  have eL : K₀ ⊔ F₁ = F₁ ⊔ E₀ := le_antisymm (sup_le (eK₀.ge.trans (sup_le_sup_right hkF₁ E₀)) le_sup_left)
    (sup_le le_sup_right (hEK.trans le_sup_left))
  rw [eL] at oA hY' i1 i2
  have hFL : K₀ ≤ F₁ ⊔ E₀ := le_sup_left.trans eL.le
  have fL : FiniteDimensional ℚ (F₁ ⊔ E₀ : Fld) := NonDihedralAuxiliaryChoice.fd_sup hF₁.1 f.fE
  obtain ⟨δ, e1, e2⟩ := f.im
  have sF₀ : SplC p₀ K₀ := by
    rw [f.eK]; exact splitsCompletely_sup sp₀ (f.spD p₀ (by simp) pp₀)
  have pu : ConjugationSwapsPlaces θ := pure_of_eq_on_inertia cψ cxM sM' (fun P mP hl g hg => hθψ P mP (nB₁ P hl) g
    ⟨hg, splitsCompletely_sup sF' sM' P mP hl (Ine_le_Dec P hg)⟩)
  have gd : ∀ P ∈ Y, P.IsMaximal ∧ ∃ a, GoodAt K₀ W P a := fun P hP => by
    rcases mY hP with h | h | h
    · exact ⟨(hs0 P h).1, (hs0 P h).2.1⟩
    · obtain ⟨mP, hl⟩ := u1 P h
      obtain ⟨a₁, ga⟩ := hBK' P mP (hoff l' (by omega) Fact.out P mP hl)
      exact ⟨mP, ((hB K W oK).2 _ a₁ mP ga).2.2.2 K₀ hKK fF |>.1⟩
    · exact ⟨(c₂ P h).1, (c₂ P h).2.2.1⟩
  obtain ⟨ρ₂, hPr⟩ := prec (p₀ := p₀) hX hB h2 (by omega) oF tF eL hkF₁ hkF hEK hF₁ f.real f.deg ⟨d, δ, f.d7, e1, e2⟩
    ⟨f.s2, f.s3⟩ imM f.fE q c pu m oA hY' i1 i2 gd
    (fun P hP g hg => yd P hP g (Gal_anti hkF hg))
    ⟨B, fun P hP => by
      rcases mY hP with h | h | h
      · exact offm P (n0 P h).2.2.2
      · exact nB₁ P (u1 P h).2
      · obtain ⟨s, -, rfl⟩ := v1 P h
        exact nB₂ s⟩
    (fun P a b => by
      obtain ⟨Q, hQ', g, hg, e3⟩ := s3 P (by rw [hQS]; exact Or.inr ⟨a, Or.inr b⟩)
      exact ⟨Q, y0 hQ', g, hg, e3⟩)
    (fun P a b => by
      obtain ⟨Q, hQ', g, hg, e3⟩ := u3 P ⟨a, b⟩
      exact ⟨Q, y1' hQ', g, hg, e3⟩)
    (fun P a b => by
      obtain ⟨Q, hQ', g, hg, e3⟩ := s3 P (by rw [hQS]; exact Or.inr ⟨a, Or.inl b⟩)
      exact ⟨Q, y0 hQ', g, hg, e3⟩)
    yc slF sF' sF₀ sM' (P₂ := P₂) (φ₂ := φ₂) (y2 v3.1) (hI.2.2.2 K₀ K₀ P₂ φ₂ fF fF m₂ fr₂).1
    (by simpa using (tr₂ 1 (one_mem _)).1)
    (fun sp => (hBF l K (F₁ ⊔ E₀) W e ρ (by omega) oK t (fl e ρ t) (hKK.trans hFL) fL sp).1)
  refine ⟨p₀, l, l', il, il', F₁, E₀, F₁ ⊔ E₀ ⊔ M₀, A', e, ρ, ρ₂, θ, _, pp₀, by omega, by omega, hKK.trans hFL, t, hPr,
    fun P hP => ?_⟩
  obtain ⟨p, hp, pp, pm⟩ := hB₀ P hP
  have := hsup p hp
  have mP := (hZ P hP).1
  refine ⟨fun h => by have := prime_eq mP pp Fact.out pm h; omega,
    fun h => by have := prime_eq mP pp Fact.out pm h; omega, fun g hg => ?_⟩
  obtain ⟨Q, hQ', h, hh, e3⟩ := s3 (g • P) (by rw [hQS]; exact Or.inl ⟨P, hP, g, hg, rfl⟩)
  refine ⟨fun x hx => ?_, Q, y0 hQ', h, hh, e3⟩
  have xD : x ∈ Gal D := f.spD p (by simp [hp]) pp _ (max_smul g mP) ((nat_smul g p).2 pm) hx.1
  have xK : x ∈ Gal K₀ := by
    rw [f.eK, gal_sup]; exact ⟨hx.2, xD⟩
  exact (hY' Q (y0 hQ') h hh).1 ⟨e3 ▸ hx.1, xK⟩

end ModularityOverCMFields.M

end
end
section
open scoped NumberField Classical Topology Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain WeilDeligneTheory WeilDeligneTheory.F WeilDeligneTheory.R WeilDeligneTheory.A Filter EllipticTateModule EllipticTateModule.ImaginaryQuadraticHeckeChar
set_option linter.unusedSectionVars false
noncomputable section
namespace ModularityOverCMFields.CMTypeCharacterPowers
variable {l : ℕ} [Fact l.Prime] {k : Fld} [NumberField k] {r : ℕ} [Fact r.Prime] {δ : k} {σ : k ≃ₐ[ℚ] k}
  {μ : IdeleGroup₄ k →* Qbˣ} {ρ : HeightOneSpectrum (𝓞 k)} {N : Fld} {j : Qb →+* Ql l} {P₀ : Ideal Zb}
  [IsCMField k] {θ : Gal k →* (Ql l)ˣ}
lemma unitReduction_eq_one_of_norm_sub_lt (u : ℤ_[l]ˣ) (h : ‖(u : ℤ_[l]) - 1‖ < 1) : um l u = 1 := by
  have m : (u : ℤ_[l]) - 1 ∈ RingHom.ker (PadicInt.toZMod (p := l)) := by
    rw [PadicInt.ker_toZMod]
    exact (IsLocalRing.mem_maximalIdeal _).2 (PadicInt.mem_nonunits.2 h)
  refine Units.ext ?_
  have := RingHom.mem_ker.1 m
  rw [map_sub, map_one, sub_eq_zero] at this
  simpa [um] using this
theorem exists_character_unramified_power_values (D : Dat r δ σ μ ρ N j P₀) {s₀ : G} (h₀ : s₀ ∉ Gal k) (B : Finset ℕ) {n : ℕ} (hn0 : n ≠ 0)
    (hsq : ∀ (P : Ideal Zb) (v : HeightOneSpectrum (𝓞 k)), P.IsMaximal → (l : Zb) ∉ P → (r : Zb) ∉ P → ¬ Off B P →
      P.under (𝓞 k) = v.asIdeal → ∀ b, ∃ y ∈ N, (μ (atF v b) : Qb) = y ^ n) :
    ∃ ψ : G → ℤ_[l]ˣ, IsCMTypeCharacter ⊥ k ψ ∧ ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∉ P → (r : Zb) ∉ P →
      (∀ g ∈ Ine P ⊓ Gal k, ψ g = 1) ∧ (¬ Off B P → ∀ g ∈ AutomorphyLiftingStatement.loc k P, ∃ y, um l (ψ g) = y ^ n) := by
  obtain ⟨θ, hc, hθ⟩ := gal_of_hecke ClassFieldsTheory.classFieldTheory_of_reciprocity (ml j μ) D.cont D.heckeCharacter_principal_eq_one D.inf
  choose u hu using D.val hc hθ
  let ψ : G → ℤ_[l]ˣ := fun g => if h : g ∈ Gal k then u ⟨g, h⟩ else 1
  have e : ∀ g (h : g ∈ Gal k), zq l (ψ g) = θ ⟨g, h⟩ := fun g h => by simp only [ψ, dif_pos h]; exact hu _
  have inj : ∀ a b : ℤ_[l]ˣ, zq l a = zq l b → a = b := fun a b h => Units.ext (zq_injective₂ h)
  have hom : IsHom (Gal k) ψ := fun a ha b hb => inj _ _ (by
    rw [Units.val_mul, map_mul, e _ (mul_mem ha hb), e _ ha, e _ hb, ← Units.val_mul, ← map_mul]; rfl)
  have one : ∀ g, g ∈ Gal k → ext1 θ g = 1 → ψ g = 1 := fun g h h1 => inj _ _ (by
    rw [e _ h, ← ext1_mem (⇑θ) h, h1]; simp)
  have nr : ∀ s, s ∉ Gal k → ∀ g ∈ Gal k, ψ g * ψ (s * g * s⁻¹) = ez l g := fun s hs g hg => inj _ _ (by
    rw [Units.val_mul, map_mul, e _ hg, e _ (D.nml s g hg)]
    exact D.nrm hc hθ hs ⟨g, hg⟩)
  have dk : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → ∀ g ∈ Ine P, g ∈ LocalInertiaGroup k P := fun P hP hl g hg =>
    ⟨hg, Gal_anti D.kN (D.spl P hP hl (Ine_le_Dec P hg))⟩
  have hrl : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → (r : Zb) ∉ P := fun P hP a b =>
    two_primes Fact.out Fact.out D.lr hP a b
  have fin1 : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∉ P → (r : Zb) ∉ P → ∀ g ∈ Ine P ⊓ Gal k, ψ g = 1 :=
    fun P hP hl hr g hg => by
      obtain ⟨v, ho⟩ : ∃ v : HeightOneSpectrum (𝓞 k), P.under (𝓞 k) = v.asIdeal := ⟨(ptP k inferInstance P hP).v, rfl⟩
      exact one g hg.2 (D.ine hc hθ hP ho hr (embeddingCharacter_localIdele_eq_one_of_not_mem _ (mt (mem_over ho).2 hl)) hg)
  refine ⟨ψ, ⟨⟨hom, fun n => ?_⟩, fun s _ hs g hg => nr s hs g hg, fun P hP hl => ?_, {l, r}, fun P hP hB => ?_⟩, fun P hP hl hr =>
    ⟨fin1 P hP hl hr, fun hB g hg => ?_⟩⟩
  · obtain ⟨N', f, h⟩ := small_th hc n
    refine ⟨N', f, fun g hg => Ideal.mem_span_singleton.1 ((PadicInt.norm_le_pow_iff_mem_span_pow _ n).1 ?_)⟩
    have := h ⟨g, hg.1⟩ hg.2
    rwa [← e g hg.1, ← map_one (zq l), ← map_sub, norm_zq_eq_norm] at this
  · obtain ⟨v, ho⟩ : ∃ v : HeightOneSpectrum (𝓞 k), P.under (𝓞 k) = v.asIdeal := ⟨(ptP k inferInstance P hP).v, rfl⟩
    by_cases hv : v = (exists_ellAdicCharacterLocal (sj j k)).choose
    · left
      intro g hg
      have hP' : (s₀ • P).IsMaximal := Ideal.map_isMaximal_of_equiv (MulSemiringAction.toRingEquiv G Zb s₀)
      obtain ⟨v', ho'⟩ : ∃ v' : HeightOneSpectrum (𝓞 k), (s₀ • P).under (𝓞 k) = v'.asIdeal :=
        ⟨(ptP k inferInstance _ hP').v, rfl⟩
      have hg' := dk P hP hl g hg
      have m : s₀ * g * s₀⁻¹ ∈ LocalInertiaGroup k (s₀ • P) := ⟨mem_Ine_smul.2 (by simpa [mul_assoc] using hg), D.nml _ _ hg'.2⟩
      have := one _ m.2 (D.ine hc hθ hP' ho' (mt nat_smul.1 (hrl P hP hl))
        (lAt_ne fun e => D.split h₀ hP hl ho (ho'.trans (by rw [e, hv]))) m)
      simpa [this] using nr s₀ h₀ g hg'.2
    · right
      exact fun g hg => one g (dk P hP hl g hg).2 (D.ine hc hθ hP ho (hrl P hP hl) (lAt_ne hv) (dk P hP hl g hg))
  · refine fin1 P hP (hB l (by simp) Fact.out) (hB r (by simp) Fact.out)
  · obtain ⟨v, ho⟩ : ∃ v : HeightOneSpectrum (𝓞 k), P.under (𝓞 k) = v.asIdeal := ⟨(ptP k inferInstance P hP).v, rfl⟩
    obtain ⟨N', f, hN'⟩ := small_th hc 1
    have := hP
    obtain ⟨x, hw, hn⟩ := weil.dense ⟨k, inferInstance, v, P, hP, ho⟩ N' f g hg
    have hwk : x ∈ Gal k := (weilGroup_le_loc hw).2
    have hh : x⁻¹ * g ∈ Gal k := mul_mem (inv_mem hwk) hg.2
    rw [show g = x * (x⁻¹ * g) by group, hom _ hwk _ hh, map_mul]
    have u1 : um l (ψ (x⁻¹ * g)) = 1 := unitReduction_eq_one_of_norm_sub_lt _ (by
      have := hN' ⟨_, hh⟩ hn
      rw [← e _ hh, ← map_one (zq l), ← map_sub, norm_zq_eq_norm] at this
      refine this.trans_lt ?_
      have p : (1 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).one_lt
      simpa using inv_lt_one_of_one_lt₀ p)
    obtain ⟨a1, -⟩ := recL_valued_eq_exp_deg hc hθ hP ho hw
    obtain ⟨y, hy, ey⟩ := hsq P v hP hl hr hB ho (weilReciprocityMap ⟨k, inferInstance, v, P, hP, ho⟩ ⟨x, hw⟩)
    obtain ⟨t, ht⟩ := D.rng hy
    have e1 : zq l (ψ x) = algebraMap ℚ_[l] (Ql l) t⁻¹ ^ n := by
      rw [e x hwk, ← ext1_mem (⇑θ) hwk, a1, coe_ml_atF_eq_inv_of_not_mem (mt (mem_over ho).2 hl), ey, map_pow, ← ht, map_inv₀, inv_pow]
    have e2 : ‖algebraMap ℚ_[l] (Ql l) t⁻¹‖ = 1 := by
      have := congrArg norm e1
      rw [norm_zq_eq_norm, PadicInt.isUnit_iff.1 (ψ x).isUnit, norm_pow] at this
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hn0).1 this.symm
    obtain ⟨u₀, e3⟩ := lift_Z ⟨_, rfl⟩ e2
    have e4 : ψ x = u₀ ^ n := inj _ _ (by rw [e1, ← e3, Units.val_pow_eq_pow_val, map_pow])
    exact ⟨um l u₀, by rw [u1, mul_one, e4, map_pow]⟩
lemma bot_mem (s : G) : s ∈ Gal (⊥ : Fld) := mem_Gal.2 fun x hx => by
  obtain ⟨q, rfl⟩ := IntermediateField.mem_bot.1 hx
  simp
lemma sq_cl {r : ℕ} {δ : Qb} (hr : 0 < r) (h : δ ^ 2 = -(r : Qb)) {ψ : G → ℤ_[l]ˣ} (C : IsCMTypeCharacter ⊥ (Mq δ) ψ) (s : G)
    (hs : s ∉ Gal (Mq δ)) : ψ (s * s) = -ez l s := by
  let φ : Qb →+* ℂ := (IsAlgClosed.lift : Qb →ₐ[ℚ] ℂ).toRingHom
  obtain ⟨c, hc⟩ := exists_conj φ
  have hcc : IsComplexConjugation₄ c := ⟨φ, hc⟩
  have c2 : c * c = 1 := AlgEquiv.ext fun z => φ.injective (by
    rw [AlgEquiv.mul_apply, hc, hc]; simp)
  have cn : c ∉ Gal (Mq δ) := fun m => no_real (z := φ δ) hr (by rw [← map_pow, h]; simp) (by
    rw [← hc, mem_Gal_adjoin.1 m])
  have hm : s * c ∈ Gal (Mq δ) := mem_Gal_adjoin.2 (by
    rw [AlgEquiv.mul_apply, s_neg h cn, map_neg, s_neg h hs, neg_neg])
  have nm : c * (s * c) * c⁻¹ ∈ Gal (Mq δ) := by simpa using (imaginaryQuadratic₂ hr h).conj c⁻¹ hm
  have e : s * s = (s * c) * (c * (s * c) * c⁻¹) := by
    rw [show (s * c) * (c * (s * c) * c⁻¹) = s * (c * c) * s by group, c2, mul_one]
  rw [e, C.cz.1 _ hm _ nm, C.nrm c (bot_mem c) cn _ hm, ComplexConjugationCMFields.padicCyclotomic_mul₂, ComplexConjugationCMFields.ez_eq_neg_one_of_Cc hcc, mul_neg, mul_one]
end ModularityOverCMFields.CMTypeCharacterPowers
end
end
section
open scoped NumberField Classical Topology Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain WeilDeligneTheory WeilDeligneTheory.F WeilDeligneTheory.R WeilDeligneTheory.A Filter EllipticTateModule EllipticTateModule.ImaginaryQuadraticHeckeChar ModularityOverCMFields.CMTypeCharacterPowers
set_option linter.unusedSectionVars false
noncomputable section
namespace ModularityOverCMFields.M
theorem exists_cmTypeCharacter_power_values : CMTypeCharacterPowerValues := by
  intro r w δ B hp h3 h4 hw h
  have : Fact r.Prime := ⟨hp⟩
  have hr := hp.pos
  have fd : FiniteDimensional ℚ (Mq δ) := fd_adjoin δ
  have : NumberField (Mq δ) := { to_finiteDimensional := fd }
  obtain ⟨s₀, h₀⟩ := exists_s hr h
  obtain ⟨σ, hσ⟩ := exists_conjugation_adjoinElementField hr h h₀
  let d : Mq δ := ⟨δ, IntermediateField.mem_adjoin_simple_self ℚ δ⟩
  have sd : σ d = -d := Subtype.ext ((hσ s₀ h₀ d).trans (s_neg h h₀))
  have cmf := cm hr h sd
  have q : Q r d σ := ⟨fr_le h, Subtype.ext (by simpa [d] using h), sd, h3, h4⟩
  obtain ⟨ρ, μ, hμ⟩ := q.mu (algebraMap (Mq δ) Qb)
  obtain ⟨X, hX⟩ := idele_fin (E := Mq δ)
  obtain ⟨S, hS⟩ := exists_places (Mq δ) (B.filter Nat.Prime) (fun p hp => (Finset.mem_filter.1 hp).2)
  choose π hπ using ex_pi (K := Mq δ)
  choose y hy using fun v => IsAlgClosed.exists_pow_nat_eq (μ (atF v (π v)) : Qb) (Nat.pos_of_ne_zero hw)
  let T : Finset Qb := insert δ (X.image (fun z => (μ (1, z) : Qb)) ∪ S.image y)
  let N : Fld := IntermediateField.adjoin ℚ (T : Set Qb)
  have fN : FiniteDimensional ℚ N :=
    IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  have tN : ∀ x ∈ T, x ∈ N := fun x hx => IntermediateField.subset_adjoin _ _ hx
  have kN : Mq δ ≤ N := IntermediateField.adjoin_simple_le_iff.2 (tN δ (by simp [T]))
  have hN : ∀ a, (μ a : Qb) ∈ N := fun a => by
    obtain ⟨z, hz, x, he⟩ := hX a.2
    have hu : a * (principalIdele₄ _ x * (1, z))⁻¹ ∈ IdelesUnitOutside₂ ∅ := mem_idelesUnitOutside₂.2 fun w _ => he w
    have e : (μ a : Qb) = μ (a * (principalIdele₄ _ x * (1, z))⁻¹) * (μ (principalIdele₄ _ x) * μ (1, z)) := by
      rw [← Units.val_mul, ← Units.val_mul, ← map_mul, ← map_mul, inv_mul_cancel_right]
    rw [e, hμ.pr]
    refine N.mul_mem ?_ (N.mul_mem (kN (x : Mq δ).2) (tN _ (by
      simp only [T, Finset.mem_insert, Finset.mem_union, Finset.mem_image]
      exact .inr (.inl ⟨z, hz, rfl⟩))))
    rcases (sq_eq_sq_iff_eq_or_eq_neg (b := (1 : Qb))).1 (by rw [hμ.pm _ hu, one_pow]) with e | e <;> rw [e]
    exacts [N.one_mem, N.neg_mem N.one_mem]
  have hsq : ∀ (P : Ideal Zb) (v : HeightOneSpectrum (𝓞 (Mq δ))), P.IsMaximal → (r : Zb) ∉ P → ¬ Off B P →
      P.under (𝓞 (Mq δ)) = v.asIdeal → ∀ b, ∃ y ∈ N, (μ (atF v b) : Qb) = y ^ w := fun P v hP hr' hB ho b => by
    unfold Off at hB
    simp only [not_forall, not_not] at hB
    obtain ⟨p, m1, m2, m3⟩ := hB
    have : Fact p.Prime := ⟨m2⟩
    have hv : v ∈ S := (hS v).2 ⟨p, Finset.mem_filter.2 ⟨m1, m2⟩, (mem_over ho).1 m3⟩
    have e : b = (b * π v ^ (-od b)) * π v ^ (od b) := by group
    have u1 := hμ.at (mt (mem_over ho).2 hr') (mem_completionUnits_iff_valued.1 (split (hπ v) b))
    refine ⟨y v ^ (od b), zpow_mem (tN _ ?_) _, ?_⟩
    · simp only [T, Finset.mem_insert, Finset.mem_union, Finset.mem_image]
      exact .inr (.inr ⟨v, hv, rfl⟩)
    · conv_lhs => rw [e, map_mul, map_mul, u1, one_mul, map_zpow, map_zpow, Units.val_zpow_eq_zpow_val, ← hy v]
      rw [← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, mul_comm]
  refine ⟨N, fN, fun l _ hs lr l2 _ => ?_⟩
  obtain ⟨j, P₀, m, hl, ind⟩ := PadicHodge.exists_place (p := l)
  have D : Dat r d σ μ ρ N j P₀ := ⟨q, hμ, hN, kN, ind, hl, hs P₀ m hl, hσ, lr, l2, fun s g hg => by
    simpa using (imaginaryQuadratic₂ hr h).conj s⁻¹ hg, hs⟩
  obtain ⟨ψ, c1, c2⟩ := exists_character_unramified_power_values D h₀ B hw fun P v hP _ hr' hB ho => hsq P v hP hr' hB ho
  exact ⟨ψ, c1, sq_cl hr h c1, c2⟩
end ModularityOverCMFields.M
end
end
section
open CharactersWithLocalConditions AutomorphyLiftingStatement EllipticTateModule
open scoped Matrix
noncomputable section
namespace ModularityOverCMFields.CommonTraceZeroElement
variable {l : ℕ} [Fact l.Prime]

abbrev GLTwoZMod (l : ℕ) := GL (Fin 2) (ZMod l)

def up (x : ZMod l) : GLTwoZMod l := Matrix.GeneralLinearGroup.mkOfDetNeZero !![1, x; 0, 1] (by simp [Matrix.det_fin_two_of])
def lo (x : ZMod l) : GLTwoZMod l := Matrix.GeneralLinearGroup.mkOfDetNeZero !![1, 0; x, 1] (by simp [Matrix.det_fin_two_of])

lemma up_val (x : ZMod l) : (up x).val = !![1, x; 0, 1] := rfl
lemma lo_val (x : ZMod l) : (lo x).val = !![1, 0; x, 1] := rfl
lemma up_det (x : ZMod l) : (up x).val.det = 1 := by simp [up_val, Matrix.det_fin_two_of]
lemma lo_det (x : ZMod l) : (lo x).val.det = 1 := by simp [lo_val, Matrix.det_fin_two_of]

lemma up_sq (two : (2 : ZMod l) ≠ 0) (x : ZMod l) : up (x / 2) * up (x / 2) = up x := by
  have hx : x / 2 + x / 2 = x := by rw [← add_div, ← two_mul, mul_div_cancel_left₀ _ two]
  refine Units.ext ?_
  rw [Units.val_mul, up_val, up_val]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, hx]

lemma lo_sq (two : (2 : ZMod l) ≠ 0) (x : ZMod l) : lo (x / 2) * lo (x / 2) = lo x := by
  have hx : x / 2 + x / 2 = x := by rw [← add_div, ← two_mul, mul_div_cancel_left₀ _ two]
  refine Units.ext ?_
  rw [Units.val_mul, lo_val, lo_val]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, hx]

lemma sc_center {m : GLTwoZMod l} (h : ∃ c : ZMod l, m.val = c • 1) : m ∈ Subgroup.center (GLTwoZMod l) := by
  obtain ⟨c, hc⟩ := h
  refine Subgroup.mem_center_iff.2 fun g => Units.ext ?_
  rw [Units.val_mul, Units.val_mul, hc]; simp

lemma comm_sc {X : GLTwoZMod l} (h1 : up 1 * X = X * up 1) (h2 : lo 1 * X = X * lo 1) : ∃ c : ZMod l, X.val = c • 1 := by
  have e1 := congrArg Units.val h1
  have e2 := congrArg Units.val h2
  rw [Units.val_mul, Units.val_mul, up_val] at e1
  rw [Units.val_mul, Units.val_mul, lo_val] at e2
  have a00 := congrFun (congrFun e1 0) 0
  have a01 := congrFun (congrFun e1 0) 1
  have b00 := congrFun (congrFun e2 0) 0
  simp [Matrix.mul_apply, Fin.sum_univ_two] at a00 a01 b00
  refine ⟨X.val 0 0, ?_⟩
  ext i j; fin_cases i <;> fin_cases j <;> simp [a00, b00] <;> linear_combination a01

lemma center_sc {m : GLTwoZMod l} (h : m ∈ Subgroup.center (GLTwoZMod l)) : ∃ c : ZMod l, m.val = c • 1 :=
  comm_sc (Subgroup.mem_center_iff.1 h _) (Subgroup.mem_center_iff.1 h _)

lemma not_center (two : (2 : ZMod l) ≠ 0) {m : GLTwoZMod l} (h : m.val.trace = 0) : m ∉ Subgroup.center (GLTwoZMod l) := fun hm => by
  obtain ⟨c, hc⟩ := center_sc hm
  have hd : m.val.det ≠ 0 := (m.isUnit.map Matrix.detMonoidHom).ne_zero
  rw [hc] at h hd
  simp at h
  have c0 : c = 0 := h.resolve_right two
  simp [c0] at hd

lemma sq_center {m : GLTwoZMod l} (h : m.val.trace = 0) : m * m ∈ Subgroup.center (GLTwoZMod l) := by
  refine sc_center ⟨-m.val.det, ?_⟩
  rw [Matrix.trace_fin_two] at h
  rw [Units.val_mul, Matrix.det_fin_two]
  have d : m.val 1 1 = - m.val 0 0 := by linear_combination h
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, d] <;> ring

lemma center_or {m : GLTwoZMod l} (h : m * m ∈ Subgroup.center (GLTwoZMod l)) :
    m ∈ Subgroup.center (GLTwoZMod l) ∨ m.val.trace = 0 := by
  by_contra hn
  push Not at hn
  obtain ⟨c, hc⟩ := center_sc h
  rw [Units.val_mul] at hc
  have t : m.val 0 0 + m.val 1 1 ≠ 0 := by rw [Matrix.trace_fin_two] at hn; exact hn.2
  have a01 := congrFun (congrFun hc 0) 1
  have a10 := congrFun (congrFun hc 1) 0
  have a00 := congrFun (congrFun hc 0) 0
  have a11 := congrFun (congrFun hc 1) 1
  simp [Matrix.mul_apply, Fin.sum_univ_two] at a01 a10 a00 a11
  have b : m.val 0 1 = 0 := (mul_eq_zero.1 (by linear_combination a01 : (m.val 0 0 + m.val 1 1) * m.val 0 1 = 0)).resolve_left t
  have d : m.val 1 0 = 0 := (mul_eq_zero.1 (by linear_combination a10 : (m.val 0 0 + m.val 1 1) * m.val 1 0 = 0)).resolve_left t
  have e : m.val 0 0 - m.val 1 1 = 0 := (mul_eq_zero.1 (by
    rw [b] at a00; rw [d] at a11
    linear_combination a00 - a11 : (m.val 0 0 + m.val 1 1) * (m.val 0 0 - m.val 1 1) = 0)).resolve_left t
  refine hn.1 (sc_center ⟨m.val 0 0, ?_⟩)
  ext i j; fin_cases i <;> fin_cases j <;> simp [b, d] <;> linear_combination -e

lemma tr_conj {Γ : Type*} [Group Γ] (R : Γ →* GLTwoZMod l) {g φ : Γ} (t : Γ) (h : R (φ⁻¹ * g) = 1) (h0 : (R g).val.trace = 0) :
    (R (t * φ * t⁻¹)).val.trace = 0 := by
  have e : R g = R φ := by
    rw [map_mul, map_inv, inv_mul_eq_one] at h; exact h.symm
  rw [map_mul, map_mul, map_inv, Units.val_mul, Units.val_mul, Matrix.trace_units_conj, ← e]; exact h0
end ModularityOverCMFields.CommonTraceZeroElement
end
end
section
open CharactersWithLocalConditions AutomorphyLiftingStatement EllipticTateModule
open scoped Matrix
noncomputable section
namespace ModularityOverCMFields.CommonTraceZeroElement
variable {l : ℕ} [Fact l.Prime] {Γ : Type} [Group Γ]

structure Two (D₀ D : Subgroup Γ) (A B : Γ →* GLTwoZMod l) : Prop where
  two : (2 : ZMod l) ≠ 0
  sq : ∀ h ∈ D₀, h * h ∈ D
  nor : ∀ x, ∀ h ∈ D, x * h * x⁻¹ ∈ D
  fa : ∀ s : GLTwoZMod l, s.val.det = 1 → ∃ h ∈ D₀, A h = s
  fb : ∀ s : GLTwoZMod l, s.val.det = 1 → ∃ h ∈ D₀, B h = s
  dck : ∀ H : Subgroup (GLTwoZMod l), (∀ s : GLTwoZMod l, s.val.det = 1 → ∀ h ∈ H, s * h * s⁻¹ ∈ H) →
    (∃ h ∈ H, ∀ c : ZMod l, h.val ≠ c • 1) → ∀ s : GLTwoZMod l, s.val.det = 1 → s ∈ H

variable {D₀ D : Subgroup Γ} {A B : Γ →* GLTwoZMod l}

lemma Two.swap (t : Two D₀ D A B) : Two D₀ D B A := ⟨t.two, t.sq, t.nor, t.fb, t.fa, t.dck⟩

lemma Two.zero (t : Two D₀ D A B) (g₀ : Γ) : ∃ h ∈ D, (A (g₀ * h)).val.trace = 0 := by
  obtain ⟨x, y, hxy⟩ := InertPlaceTraceZero.tz (A g₀).val ((A g₀).isUnit.map Matrix.detMonoidHom).ne_zero
  obtain ⟨d₁, m₁, e₁⟩ := t.fa (up (x / 2)) (up_det _)
  obtain ⟨d₂, m₂, e₂⟩ := t.fa (lo (y / 2)) (lo_det _)
  refine ⟨d₁ * d₁ * (d₂ * d₂), mul_mem (t.sq _ m₁) (t.sq _ m₂), ?_⟩
  rw [map_mul, map_mul, map_mul, map_mul, e₁, e₂, up_sq t.two, lo_sq t.two, ← mul_assoc,
    Units.val_mul, Units.val_mul, up_val, lo_val]
  exact hxy

lemma Two.unit (t : Two D₀ D A B) : ∃ h ∈ D, A h = up 1 := by
  obtain ⟨d, m, e⟩ := t.fa (up (1 / 2)) (up_det _)
  exact ⟨d * d, t.sq _ m, by rw [map_mul, e, up_sq t.two]⟩

lemma Two.unit' (t : Two D₀ D A B) : ∃ h ∈ D, A h = lo 1 := by
  obtain ⟨d, m, e⟩ := t.fa (lo (1 / 2)) (lo_det _)
  exact ⟨d * d, t.sq _ m, by rw [map_mul, e, lo_sq t.two]⟩

lemma Two.one_side (t : Two D₀ D A B) {h₀ : Γ} (m₀ : h₀ ∈ D) (hB : B h₀ ∈ Subgroup.center (GLTwoZMod l))
    (hA : A h₀ ∉ Subgroup.center (GLTwoZMod l)) (g₀ : Γ) :
    ∃ h ∈ D, (A (g₀ * h)).val.trace = 0 ∧ (B (g₀ * h)).val.trace = 0 := by
  let N : Subgroup Γ := D ⊓ (Subgroup.center (GLTwoZMod l)).comap B
  have all := t.dck (N.map A) (fun s hs h hh => by
    obtain ⟨d, -, rfl⟩ := t.fa s hs
    obtain ⟨n, ⟨n1, n2⟩, rfl⟩ := hh
    refine ⟨d * n * d⁻¹, ⟨t.nor _ _ n1, ?_⟩, by simp⟩
    have : B (d * n * d⁻¹) = B d * B n * (B d)⁻¹ := by simp
    change B (d * n * d⁻¹) ∈ Subgroup.center (GLTwoZMod l)
    rw [this]
    exact (inferInstance : (Subgroup.center (GLTwoZMod l)).Normal).conj_mem _ n2 _)
    ⟨A h₀, ⟨h₀, ⟨m₀, hB⟩, rfl⟩, fun c e => hA (sc_center ⟨c, e⟩)⟩
  obtain ⟨h, hD, hh⟩ := t.swap.zero g₀
  obtain ⟨x, y, hxy⟩ := InertPlaceTraceZero.tz (A (g₀ * h)).val ((A (g₀ * h)).isUnit.map Matrix.detMonoidHom).ne_zero
  obtain ⟨n, ⟨n1, n2⟩, e⟩ := all (up x * lo y) (by
    rw [Units.val_mul, Matrix.det_mul, up_det, lo_det, one_mul])
  refine ⟨h * n, mul_mem hD n1, ?_, ?_⟩
  · rw [← mul_assoc, map_mul, e, ← mul_assoc, Units.val_mul, Units.val_mul, up_val, lo_val]
    exact hxy
  · obtain ⟨c, hc⟩ := center_sc (show B n ∈ Subgroup.center (GLTwoZMod l) from n2)
    rw [← mul_assoc, map_mul, Units.val_mul, hc]
    simpa using Or.inr hh

lemma Two.lift (t : Two D₀ D A B) (hb : ∀ h ∈ D, A h ∈ Subgroup.center (GLTwoZMod l) → B h ∈ Subgroup.center (GLTwoZMod l))
    {x : Γ} (hx : A x ∈ Subgroup.center (GLTwoZMod l)) : B x ∈ Subgroup.center (GLTwoZMod l) := by
  have key : ∀ h ∈ D, (B h).val.trace = 2 → B h * B x = B x * B h := fun h hD htr => by
    have kD : x * h * x⁻¹ * h⁻¹ ∈ D := mul_mem (t.nor _ _ hD) (inv_mem hD)
    have kA : A (x * h * x⁻¹ * h⁻¹) ∈ Subgroup.center (GLTwoZMod l) := by
      have c := Subgroup.mem_center_iff.1 hx (A h)
      have : A (x * h * x⁻¹ * h⁻¹) = 1 := by
        simp only [map_mul, map_inv]
        rw [← c]; group
      rw [this]; exact one_mem _
    obtain ⟨c, hc⟩ := center_sc (hb _ kD kA)
    have e1 : B (x * h * x⁻¹ * h⁻¹) * B h = B x * B h * (B x)⁻¹ := by simp
    have e2 := congrArg (fun m : GLTwoZMod l => m.val.trace) e1
    simp only [Units.val_mul (B (x * h * x⁻¹ * h⁻¹)) (B h), hc] at e2
    rw [Units.val_mul, Units.val_mul, Matrix.trace_units_conj, htr] at e2
    simp only [Algebra.smul_mul_assoc, one_mul, Matrix.trace_smul, htr, smul_eq_mul] at e2
    have c1 : c = 1 := by
      have : 2 * (c - 1) = 0 := by linear_combination e2
      exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left t.two)
    have e3 : B (x * h * x⁻¹ * h⁻¹) = 1 := Units.ext (by rw [hc, c1]; simp)
    simp only [map_mul, map_inv] at e3
    have e4 := mul_inv_eq_one.1 e3
    have e5 := mul_inv_eq_iff_eq_mul.1 e4
    exact e5.symm
  obtain ⟨u, uD, ue⟩ := t.swap.unit
  obtain ⟨v, vD, ve⟩ := t.swap.unit'
  have two' : (1 : ZMod l) + 1 = 2 := by norm_num
  have k1 := key u uD (by rw [ue, up_val]; simp [Matrix.trace_fin_two, two'])
  have k2 := key v vD (by rw [ve, lo_val]; simp [Matrix.trace_fin_two, two'])
  rw [ue] at k1; rw [ve] at k2
  exact sc_center (comm_sc k1 k2)

theorem Two.key (t : Two D₀ D A B) (g₀ : Γ) :
    ∃ h ∈ D, (A (g₀ * h)).val.trace = 0 ∧ (B (g₀ * h)).val.trace = 0 := by
  by_cases c1 : ∃ h ∈ D, B h ∈ Subgroup.center (GLTwoZMod l) ∧ A h ∉ Subgroup.center (GLTwoZMod l)
  · obtain ⟨h, m, a, b⟩ := c1
    exact t.one_side m a b g₀
  by_cases c2 : ∃ h ∈ D, A h ∈ Subgroup.center (GLTwoZMod l) ∧ B h ∉ Subgroup.center (GLTwoZMod l)
  · obtain ⟨h, m, a, b⟩ := c2
    obtain ⟨h', m', x, y⟩ := t.swap.one_side m a b g₀
    exact ⟨h', m', y, x⟩
  push Not at c1 c2
  obtain ⟨h, hD, hh⟩ := t.zero g₀
  refine ⟨h, hD, hh, ?_⟩
  have s1 : B ((g₀ * h) * (g₀ * h)) ∈ Subgroup.center (GLTwoZMod l) := t.lift c2 (by rw [map_mul]; exact sq_center hh)
  rw [map_mul] at s1
  exact (center_or s1).resolve_left fun m => not_center t.two hh (t.swap.lift c1 m)
end ModularityOverCMFields.CommonTraceZeroElement
end
end
section
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField EllipticTateModule
open PolarisedDeformation (kp)
noncomputable section
namespace ModularityOverCMFields.CommonTraceZeroElement

lemma conj_mem_gal_cyclotomic₅ (n : ℕ) (g : G) {h : G} (hh : h ∈ Gal (cyc n)) : g * h * g⁻¹ ∈ Gal (cyc n) :=
  mem_Gal_cyc.2 fun z hz => by
    have e : h (g⁻¹ z) = g⁻¹ z := mem_Gal_cyc.1 hh _ (by rw [← map_pow, hz, map_one])
    simp only [AlgEquiv.mul_apply, e]
    exact AlgEquiv.apply_symm_apply g z

end ModularityOverCMFields.CommonTraceZeroElement
namespace ModularityOverCMFields.M
open ModularityOverCMFields.CommonTraceZeroElement

theorem v2c : V2c := by
  obtain ⟨C, hC⟩ := EllipticTateModule.dck
  refine ⟨max C 2, fun l _ F M W e ρ B hl hF hO hT hFu hQ hN => ?_⟩
  have hT' := ((EllipticTateModule.L.existenceProperty F W hO).2.2.2.2 l).2 e ρ hT
  obtain ⟨-, Q, -, nF, -⟩ := (ModularityOverCMFields.M.frobenius_eigenvalue_roots).2.2.1 F hF
  have hF' := hO.fd
  have lp : l.Prime := Fact.out
  have l2 : 2 < l := lt_of_le_of_lt (le_max_right _ _) hl
  have two : (2 : ZMod l) ≠ 0 := fun h => (by omega : l ≠ 2) ((Nat.prime_dvd_prime_iff_eq lp
    Nat.prime_two).1 ((ZMod.natCast_eq_zero_iff 2 l).1 (by exact_mod_cast h)))
  obtain ⟨s₀, hs₀, hs₀F⟩ := Q.ne
  have mm : ∀ a ∈ Gal F, ∀ b ∈ Gal F, md ρ (a * b) = md ρ a * md ρ b := fun a ha b hb => by
    simp only [md]; rw [hT'.1 a ha b hb, map_mul]
  have md1 : ∀ x ∈ Gal F, x ∈ Gal (tf F W l) → md ρ x = 1 := fun x hx hx' =>
    InertPlaceTraceZero.md_eq_one_of_dvd_sub_one ((hT'.2.2.1 1 _ hx).1 (by rw [pow_one]; exact hx'))
  let A : Gal F →* GLTwoZMod l := MonoidHom.mk' (fun g => md ρ g) fun a b => mm _ a.2 _ b.2
  let B' : Gal F →* GLTwoZMod l := MonoidHom.mk' (fun g => md ρ (s₀ * g * s₀⁻¹)) fun a b => by
    have := mm _ (nF s₀ hs₀ _ a.2) _ (nF s₀ hs₀ _ b.2)
    rw [← this]; congr 1; simp only [Subgroup.coe_mul]; group
  let D₀ : Subgroup (Gal F) := (Gal (cyc l)).subgroupOf (Gal F)
  let D : Subgroup (Gal F) := D₀ ⊓ (Gal M).subgroupOf (Gal F)
  have t : Two D₀ D A B' :=
    { two := two
      sq := fun h hh => ⟨mul_mem hh hh, Subgroup.mem_subgroupOf.2 (InertPlaceTraceZero.sq_M hQ h.2)⟩
      nor := fun x h hh => ⟨Subgroup.mem_subgroupOf.2 (conj_mem_gal_cyclotomic₅ l x.1 (Subgroup.mem_subgroupOf.1 hh.1)),
        Subgroup.mem_subgroupOf.2 (InertPlaceTraceZero.conj_mem_gal_of_quadraticExtension hQ x.2 (Subgroup.mem_subgroupOf.1 hh.2))⟩
      fa := fun s hs => by
        obtain ⟨g, ⟨g1, g2⟩, e⟩ := hFu s hs
        exact ⟨⟨g, g1⟩, Subgroup.mem_subgroupOf.2 g2, e⟩
      fb := fun s hs => by
        obtain ⟨g, ⟨g1, g2⟩, e⟩ := hFu s hs
        have h1 : s₀⁻¹ * g * s₀ ∈ Gal F := by simpa using nF s₀⁻¹ (inv_mem hs₀) _ g1
        have h2 : s₀⁻¹ * g * s₀ ∈ Gal (cyc l) := by simpa using conj_mem_gal_cyclotomic₅ l s₀⁻¹ g2
        refine ⟨⟨_, h1⟩, Subgroup.mem_subgroupOf.2 h2, ?_⟩
        change md ρ (s₀ * (s₀⁻¹ * g * s₀) * s₀⁻¹) = s
        rw [show s₀ * (s₀⁻¹ * g * s₀) * s₀⁻¹ = g by group, e]
      dck := fun H h1 h2 => (hC l H (lt_of_le_of_lt (le_max_left _ _) hl)).2 h1 h2 }
  obtain ⟨g₀, g₀F, g₀M⟩ := hQ.ne
  obtain ⟨h, hD, tA, tB⟩ := t.key ⟨g₀, g₀F⟩
  have hM : (h : G) ∈ Gal M := Subgroup.mem_subgroupOf.1 hD.2
  set g : Gal F := ⟨g₀, g₀F⟩ * h with hg
  have gM : (g : G) ∉ Gal M := fun m => g₀M (by
    have := mul_mem m (inv_mem hM)
    simpa [hg] using this)
  have ht := (EllipticTateModule.L.existenceProperty F W hO).2.2.2.1 l lp.ne_zero
  have := ht.1
  have := hQ.fd
  obtain ⟨N, hNle, fN, gN⟩ := (ModularityOverCMFields.M.frobenius_eigenvalue_roots).2.2.2.2 ⊥ (tf F W l ⊔ M) inferInstance bot_le
  have nN : ∀ x n : G, n ∈ Gal N → x * n * x⁻¹ ∈ Gal N := fun x n hn => gN.2 x (AutomorphicTensorProduct.mem_Gal_bot x) n hn
  have tfN : ∀ x ∈ Gal N, x ∈ Gal (tf F W l) := fun x hx => (mem_Gal_sup.1 (Gal_anti hNle hx)).1
  have MN : ∀ x ∈ Gal N, x ∈ Gal M := fun x hx => (mem_Gal_sup.1 (Gal_anti hNle hx)).2
  have F1 : F ≤ tf F W l := le_sup_left
  have FN : F ≤ N := (F1.trans le_sup_left).trans hNle
  obtain ⟨P, hPm, hoff, hDec, -, φ, hφ, hφN⟩ := TotallyRealModularity.chebotarevDegreeOne_holds F N FN fN g g.2 B
  refine ⟨P, φ, hPm, hoff, hDec, hφ, fun s hs => ?_⟩
  have φM : φ ∉ Gal M := fun m => gM (by simpa using mul_mem m (MN _ hφN))
  have key1 : s * φ * s⁻¹ ∉ Gal M := fun m => φM (by simpa [mul_assoc] using hN s⁻¹ (inv_mem hs) _ m)
  refine ⟨key1, ?_⟩
  let φ' : Gal F := ⟨φ, hφ.1⟩
  have nF' : (φ'⁻¹ * g : Gal F).1 ∈ Gal N := hφN
  by_cases sF : s ∈ Gal F
  · have e := tr_conj A (φ := φ') (g := g) ⟨s, sF⟩ (md1 _ (φ'⁻¹ * g).2 (tfN _ nF')) tA
    exact e
  · have ts : s₀⁻¹ * s ∈ Gal F := Q.two _ (inv_mem hs₀) _ hs (fun m => hs₀F (by simpa using inv_mem m)) sF
    have e := tr_conj B' (φ := φ') (g := g) ⟨_, ts⟩
      (md1 _ (nF s₀ hs₀ _ (φ'⁻¹ * g).2) (tfN _ (nN s₀ _ nF'))) tB
    change (md ρ (s₀ * (s₀⁻¹ * s * φ * (s₀⁻¹ * s)⁻¹) * s₀⁻¹)).val.trace = 0 at e
    rwa [show s₀ * (s₀⁻¹ * s * φ * (s₀⁻¹ * s)⁻¹) * s₀⁻¹ = s * φ * s⁻¹ by group] at e
end ModularityOverCMFields.M
end
end
section
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField Matrix EllipticTateModule EllipticTateModule.ComplexConjugationCMFields
open scoped Pointwise Classical
noncomputable section
namespace ModularityOverCMFields
namespace CMCharacterWeights
variable {l : ℕ} [Fact l.Prime] {K M : Fld} {ρ : Rep 2 ℤ_[l]} {θ : G → ℤ_[l]ˣ}

section conj
variable {s : G} (hq : IsQuadraticExtensionFld K M) (sK : s ∈ Gal K) (sM : s ∉ Gal M)

include sK in
lemma invK : s⁻¹ ∈ Gal K := (Gal K).inv_mem sK

include sM in
lemma invM : s⁻¹ ∉ Gal M := fun h => sM (by simpa using (Gal M).inv_mem h)

include sM in
lemma mul_right_notMem_gal {g : G} (hg : g ∈ Gal M) : g * s ∉ Gal M := fun h =>
  sM (by simpa using (Gal M).mul_mem ((Gal M).inv_mem hg) h)

include sM in
lemma inv_mul_notMem_gal {g : G} (hg : g ∈ Gal M) : s⁻¹ * g ∉ Gal M := fun h =>
  invM sM (by simpa using (Gal M).mul_mem h ((Gal M).inv_mem hg))

include hq sK sM

lemma inv_mul_mul_mem_gal {g : G} (hg : g ∈ Gal M) : s⁻¹ * g * s ∈ Gal M :=
  hq.two _ ((Gal K).mul_mem (invK sK) (gal_le hq hg)) _ sK (inv_mul_notMem_gal sM hg) sM

lemma cosets : (∀ j, ![1, s] j ∈ Gal K) ∧ ∀ g ∈ Gal K, ∃! j, (![1, s] j)⁻¹ * g ∈ Gal M := by
  refine ⟨fun j => by fin_cases j <;> simp [sK, one_mem], fun g hg => ?_⟩
  by_cases h : g ∈ Gal M
  · refine ⟨0, by simpa using h, fun j hj => ?_⟩
    fin_cases j
    · rfl
    · exact (inv_mul_notMem_gal sM h (by simpa using hj)).elim
  · have h1 : s⁻¹ * g ∈ Gal M := hq.two _ (invK sK) _ hg (invM sM) h
    refine ⟨1, by simpa using h1, fun j hj => ?_⟩
    fin_cases j
    · exact (h (by simpa using hj)).elim
    · rfl

variable {W : Rep 2 (Ol l)} {t : G → (Ol l)ˣ} (hW : TensorProductLifting.IsInd K M ![1, s] t W)
include hW

lemma val_eq_diagonal_of_mem_gal {g : G} (hg : g ∈ Gal M) : (W g).val = !![(t g : Ol l), 0; 0, t (s⁻¹ * g * s)] := by
  have k := gal_le hq hg
  have a := mul_right_notMem_gal sM hg
  have b := inv_mul_notMem_gal sM hg
  ext i j
  rw [hW g k]
  fin_cases i <;> fin_cases j <;> simp [hg, a, b, inv_mul_mul_mem_gal hq sK sM hg]

lemma inducedRep_val_of_not_mem {g : G} (hg : g ∈ Gal K) (hM : g ∉ Gal M) :
    (W g).val = !![0, (t (g * s) : Ol l); (t (s⁻¹ * g) : Ol l), 0] := by
  have a : g * s ∈ Gal M := hq.two _ hg _ sK hM sM
  have b : s⁻¹ * g ∈ Gal M := hq.two _ (invK sK) _ hg (invM sM) hM
  have d : s⁻¹ * g * s ∉ Gal M := mul_right_notMem_gal sM b
  ext i j
  rw [hW g hg]
  fin_cases i <;> fin_cases j <;> simp [hM, a, b, d]

end conj

lemma md_map_mul (hρ : IsHom (Gal K) ρ) {a b : G} (ha : a ∈ Gal K) (hb : b ∈ Gal K) :
    md ρ (a * b) = md ρ a * md ρ b := by
  simp only [md, hρ a ha b hb, map_mul]

lemma reduction_det (g : G) (hd : (ρ g).val.det = ez l g) : (md ρ g).val.det = (um l (ez l g) : (ZMod l)ˣ) := by
  show ((ρ g).val.map PadicInt.toZMod).det = _
  rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, hd]
  rfl

lemma zmod_two_ne_zero (hl : l ≠ 2) : (2 : ZMod l) ≠ 0 := fun h => by
  have pr : l.Prime := Fact.out
  have : l ∣ 2 := (ZMod.natCast_eq_zero_iff 2 l).1 (by exact_mod_cast h)
  exact hl ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).1 this)

theorem sgn (hl : l ≠ 2) (hq : IsQuadraticExtensionFld K M) (hc : IsCMTypeCharacter K M θ) (hρ : IsHom (Gal K) ρ)
    (hd : ∀ g ∈ Gal K, (ρ g).val.det = ez l g) (hm : Mon K M (fun g => um l (θ g)) (md ρ))
    {s : G} (sK : s ∈ Gal K) (sM : s ∉ Gal M) : θ (s * s) = -ez l s := by
  have ssM : s * s ∈ Gal M := hq.two _ sK _ sK sM sM
  have ssK := gal_le hq ssM
  have n := hc.nrm s sK sM _ ssM
  rw [show s * (s * s) * s⁻¹ = s * s by group, padicCyclotomic_mul₂] at n
  have n' : (θ (s * s) : ℤ_[l]) ^ 2 = (ez l s : ℤ_[l]) ^ 2 := by
    have := congrArg Units.val n
    simpa [sq] using this
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 n' with e | e
  swap
  · exact Units.ext (by simpa using e)
  exfalso
  have e' : θ (s * s) = ez l s := Units.ext e
  obtain ⟨X, s₀, -, -, h⟩ := hm
  have h0 := (h s sK).2 sM
  have hh := (h _ ssK).1 ssM
  have A : X * md ρ (s * s) * X⁻¹ = (X * md ρ s * X⁻¹) * (X * md ρ s * X⁻¹) := by
    rw [md_map_mul hρ sK sK]; group
  rw [A, Units.val_mul] at hh
  have c0 := congrFun (congrFun hh 0) 0
  rw [Matrix.mul_apply, Fin.sum_univ_two, h0.1, zero_mul, zero_add] at c0
  have dt : (X * md ρ s * X⁻¹).val.det = (um l (ez l s) : (ZMod l)ˣ) := by
    rw [← reduction_det s (hd s sK), Units.val_mul, Units.val_mul, det_mul, det_mul, mul_comm, ← mul_assoc,
      ← det_mul, Units.inv_mul, det_one, one_mul]
  rw [det_fin_two, h0.1, h0.2, zero_mul, zero_sub] at dt
  simp only [e'] at c0
  have c1 : (X * md ρ s * X⁻¹).val 0 1 * (X * md ρ s * X⁻¹).val 1 0 = (um l (ez l s) : (ZMod l)ˣ) := by
    simpa using c0
  rw [c1] at dt
  have u : (2 : ZMod l) * ((um l (ez l s) : (ZMod l)ˣ) : ZMod l) = 0 := by linear_combination -dt
  exact zmod_two_ne_zero hl ((Units.mul_left_eq_zero _).1 u)

end CMCharacterWeights
end ModularityOverCMFields
end
end
section
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField Matrix EllipticTateModule EllipticTateModule.ComplexConjugationCMFields
open scoped Pointwise Classical
noncomputable section
namespace ModularityOverCMFields
namespace CMCharacterWeights
variable {l : ℕ} [Fact l.Prime] {K M : Fld} {ρ : Rep 2 ℤ_[l]} {θ : G → ℤ_[l]ˣ}

lemma thMul (a b : G) : th (ez l) (a * b) = th (ez l) a * th (ez l) b := by
  simp only [th, padicCyclotomic_mul₂, mul_inv, map_mul]

section det
variable {s : G} (hq : IsQuadraticExtensionFld K M) (sK : s ∈ Gal K) (sM : s ∉ Gal M) (hc : IsCMTypeCharacter K M θ)
include sK sM hc

lemma character_mul_conj_eq_cyclotomic {g : G} (hg : g ∈ Gal M) : th θ g * th θ (s⁻¹ * g * s) = th (ez l) g := by
  have e := hc.nrm s⁻¹ (invK sK) (invM sM) g hg
  rw [inv_inv] at e
  simp only [th, ← map_mul, ← mul_inv, e]

include hq

lemma character_mul_eq_neg_cyclotomic (hs : θ (s * s) = -ez l s) {g : G} (hg : g ∈ Gal K) (hM : g ∉ Gal M) :
    th θ (g * s) * th θ (s⁻¹ * g) = -th (ez l) g := by
  have a : g * s ∈ Gal M := hq.two _ hg _ sK hM sM
  have b : s⁻¹ * g ∈ Gal M := hq.two _ (invK sK) _ hg (invM sM) hM
  have ss : s * s ∈ Gal M := hq.two _ sK _ sK sM sM
  have n := character_mul_conj_eq_cyclotomic sK sM hc a
  rw [show s⁻¹ * (g * s) * s = s⁻¹ * g * (s * s) by group, th_hom hc.cz.1 _ b _ ss, thMul] at n
  have t : th θ (s * s) = -th (ez l) s := by
    simp only [th, hs]
    ext1
    simp
  rw [t] at n
  refine mul_right_cancel (b := th (ez l) s) ?_
  rw [neg_mul, ← n, mul_neg, mul_neg, neg_neg, mul_assoc]

variable {W : Rep 2 (Ol l)} (hW : TensorProductLifting.IsInd K M ![1, s] (th θ) W)
include hW

theorem inducedRep_det (hs : θ (s * s) = -ez l s) {g : G} (hg : g ∈ Gal K) : (W g).val.det = (th (ez l) g : Ol l) := by
  by_cases h : g ∈ Gal M
  · rw [val_eq_diagonal_of_mem_gal hq sK sM hW h, det_fin_two_of, mul_zero, sub_zero, ← Units.val_mul, character_mul_conj_eq_cyclotomic sK sM hc h]
  · rw [inducedRep_val_of_not_mem hq sK sM hW hg h, det_fin_two_of, zero_mul, zero_sub, ← Units.val_mul, character_mul_eq_neg_cyclotomic hq sK sM hc hs hg h]
    simp

theorem charpoly_red_induced_eq_charpoly_red_dual (hs : θ (s * s) = -ez l s) (hd : ∀ g ∈ Gal K, (ρ g).val.det = ez l g)
    (hm : Mon K M (fun g => um l (θ g)) (md ρ)) {g : G} (hg : g ∈ Gal K) :
    (AutomorphyLiftingStatement.red W g).val.charpoly = (AutomorphyLiftingStatement.red (du ρ) g).val.charpoly := by
  have d : (AutomorphyLiftingStatement.red W g).val.det = (AutomorphyLiftingStatement.red (du ρ) g).val.det := by
    show ((W g).val.map _).det = (((du ρ g).val).map _).det
    rw [← RingHom.mapMatrix_apply, ← RingHom.mapMatrix_apply, ← RingHom.map_det, ← RingHom.map_det,
      inducedRep_det hq sK sM hc hW hs hg, det_dual_eq_th_ez hd hg]
  have t : (AutomorphyLiftingStatement.red W g).val.trace = (AutomorphyLiftingStatement.red (du ρ) g).val.trace := by
    obtain ⟨X, s₀, sK₀, sM₀, h⟩ := hm
    have e : (md ρ g)⁻¹.val.trace = (X * md ρ g * X⁻¹)⁻¹.val.trace := by
      rw [show (X * md ρ g * X⁻¹)⁻¹ = X * (md ρ g)⁻¹ * X⁻¹ by group, Units.val_mul, Units.val_mul]
      exact (trace_units_conj X _).symm
    rw [red_tr, e]
    show ((W g).val.map _).trace = _
    by_cases hM : g ∈ Gal M
    · have e1 := hc.nrm s₀ sK₀ sM₀ g hM
      have e2 := hc.nrm s⁻¹ (invK sK) (invM sM) g hM
      rw [inv_inv, ← e1] at e2
      have hh := (h g hg).1 hM
      beta_reduce at hh
      rw [← mul_left_cancel e2] at hh
      rw [tr_in _ hh, val_eq_diagonal_of_mem_gal hq sK sM hW hM, map_add, ← res_th, ← res_th]
      simp [trace_fin_two]
    · rw [tr_out _ ((h g hg).2 hM).1 ((h g hg).2 hM).2, inducedRep_val_of_not_mem hq sK sM hW hg hM]
      simp [trace_fin_two]
  rw [charpoly_fin_two, charpoly_fin_two, d, t]

end det

lemma urS (hs : SplC l M) (hm : Mon K M (fun g => um l (θ g)) (md ρ))
    (hu : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∉ P → Unram K P (md ρ))
    (P : Ideal Zb) (hP : P.IsMaximal) : Ine P ⊓ Gal K ≤ Gal M := fun g hg => by
  by_cases hl : (l : Zb) ∈ P
  · exact hs P hP hl (Ine_le_Dec P hg.1)
  · by_contra hM
    obtain ⟨X, s, -, -, h⟩ := hm
    have := ((h g hg.2).2 hM).1
    rw [hu P hP hl g hg] at this
    simp at this

lemma psum (hI : T.AbelianInertiaImages) (hc : IsCMTypeCharacter K M θ) (hp : ModularityOverCMFields.M.ConjugationSwapsPlaces θ) {c : G} (hcx : IsComplexConjugation₄ c) (cc : c * c = 1)
    {P : Ideal Zb} (hP : P.IsMaximal) (hl : (l : Zb) ∈ P) : nP θ P + nP θ (c⁻¹ • P) = 1 := by
  rw [inv_eq_of_mul_eq_one_left cc]
  have hQ : (c • P).IsMaximal := WeilDeligneTheory.max_smul _ hP
  have lQ : (l : Zb) ∈ c • P := by
    rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, sl]
    exact hl
  have h := hp P c hP hl hcx
  obtain ⟨g, gI, ge⟩ := hI.2.1 l _ hQ lQ (-1)
  unfold nP
  by_cases A : ∀ g ∈ Ine P, θ g = ez l g
  · rw [if_pos A, if_neg, add_zero]
    intro B
    have := B g gI
    rw [h.1 A g gI, ge] at this
    exact two_ne this.symm
  · rw [if_neg A, if_pos, zero_add]
    exact (hc.ell _ hQ lQ).resolve_right fun B => A (h.2 B)

theorem htS (hI : T.AbelianInertiaImages) (hq : IsQuadraticExtensionFld K M) (hs : SplC l M) (hc : IsCMTypeCharacter K M θ) (hp : ModularityOverCMFields.M.ConjugationSwapsPlaces θ) :
    ∃ w : (Qb →+* Ql l) → ℤ, (∀ j, w j = 0 ∨ w j = 1) ∧
      (∀ j c, PolarisedDeformation.GreenbergWilesCohomology.Conj c → w j + w (j.comp (c : Qb →+* Qb)) = 1) ∧
      (∀ j, ∀ s ∈ Gal K, s ∉ Gal M → w j + w (j.comp (s : Qb →+* Qb)) = 1) ∧
      ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → PadicHodge.D.cris 1 l M P (PolarisedDeformation.c1 (th θ)) ∧
        PadicHodge.D.dR 1 l M P (PolarisedDeformation.c1 (th θ)) fun j => {w j} := by
  refine ⟨wj θ, fun j => ?_, fun j c h => ?_, fun j s sK sM => ?_, fun P hP hl => ?_⟩
  · unfold wj
    split_ifs <;> simp
  · obtain ⟨P, hP, hl, hj⟩ := exI j
    rw [wj_eq_nP hj, wj_eq_nP (PolarisedDeformation.hs.ind_conj hj c)]
    exact psum hI hc hp h (PolarisedDeformation.df3.conj_sq h) hP hl
  · obtain ⟨P, hP, hl, hj⟩ := exI j
    rw [wj_eq_nP hj, wj_eq_nP (PolarisedDeformation.hs.ind_conj hj s)]
    exact cmType_add_conj_eq_one hI hs hc sK sM hP hl
  · have key : PadicHodge.D.cris 1 l M P (PolarisedDeformation.c1 (th θ)) ∧ PadicHodge.D.dR 1 l M P (PolarisedDeformation.c1 (th θ)) fun _ => {nP θ P} := by
      by_cases A : ∀ g ∈ Ine P, θ g = ez l g
      · rw [nP, if_pos A]
        exact character_crystalline_and_deRham hq.fd hP hl (rep hc) (b := th (ez l)) (fun g => by simpa using eps_th g)
          fun g hg => by simp only [th, A g hg.1]
      · rw [nP, if_neg A]
        exact character_crystalline_and_deRham hq.fd hP hl (rep hc) (b := 1) (fun g => by simp)
          fun g hg => by simp [th, (hc.ell P hP hl).resolve_left A g hg.1]
    exact ⟨key.1, PolarisedDeformation.hf.deRham_congr_weights₂ key.2 fun j hj => by rw [wj_eq_nP hj]⟩

end CMCharacterWeights
end ModularityOverCMFields
end
end
section
open CharactersWithLocalConditions AutomorphyLiftingStatement EllipticTateModule
noncomputable section
namespace ModularityOverCMFields
namespace M

theorem exists_dihedral_induced_lift : DihedralInducedLift := by
  intro l _ K M ρ θ hl2 hK hMf hq hs hc hp hρ hd hm hu
  have hI := EllipticTateModule.ine
  obtain ⟨s, sK, sM⟩ := hq.ne
  obtain ⟨cs1, cs2⟩ := CMCharacterWeights.cosets hq sK sM
  have := hq.fd
  have sg := CMCharacterWeights.sgn hl2 hq hc hρ hd hm sK sM
  obtain ⟨W, hW, -⟩ := PolarisedDeformation.hi.ind_ex (K := K) (M := M) cs1 cs2 (ComplexConjugationCMFields.rep hc)
  refine ⟨ComplexConjugationCMFields.th θ, ![1, s], W, ⟨hq, ⟨hK, hMf⟩, CMCharacterWeights.urS hs hm hu, ComplexConjugationCMFields.rep hc,
    fun P hP hl g hg => ?_, CMCharacterWeights.htS hI hq hs hc hp, ⟨cs1, cs2⟩, hW, fun g hg => ?_⟩,
    fun g hg => CMCharacterWeights.charpoly_red_induced_eq_charpoly_red_dual hq sK sM hc hW sg hd hm hg⟩
  · simp [ComplexConjugationCMFields.th, ComplexConjugationCMFields.unr hI hl2 hq.fd hc.cz hP hl hg (ComplexConjugationCMFields.um_eq_one_of_mem_inertia hq hm (hu P hP hl) hg)]
  · show eps l g * ((W g).val.map (algebraMap _ _)).det = 1
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, CMCharacterWeights.inducedRep_det hq sK sM hc hW sg hg]
    exact ComplexConjugationCMFields.eps_th g

end M
end ModularityOverCMFields

end
end
section
open WeierstrassCurve CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain EllipticTateModule EllipticTateModule.ResidualFullImage
open scoped Classical Matrix Pointwise
noncomputable section
namespace ModularityOverCMFields.FullOrBorelImage

theorem step (hH : AutomorphyLiftingStatement.Hermite) (hX : EllipticTateModule.T.TateModuleExistence) (hT : EllipticTateModule.T.TateModuleGoodReduction) (hD : EllipticTateModule.T.TateDeterminantCyclotomic) (hO : EllipticTateModule.T.OrdinaryUnramifiedQuotient)
    (h5 : EllipticTateModule.T.FiveTorsionSplitOrdinary) (hI : EllipticTateModule.T.AbelianInertiaImages) (hK : EllipticTateModule.T.HalfCartanSubgroups) {k : Fld} {W : WeierstrassCurve Qb} {B : Finset ℕ}
    (hfd : FiniteDimensional ℚ k) (ov : IsEllipticCurveOver k W) (hnD : ¬ EllipticTateModule.IsDihedralCurve k W)
    (hgood : ∀ P : Ideal Zb, P.IsMaximal → Off B P → ∃ a, GoodAt k W P a) :
    ∃ b : ℕ, ∀ (l : ℕ) [Fact l.Prime], b < l → SplC l (tf k W 5) →
      (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → ∃ a, GoodAt k W P a ∧ ¬ (l : ℤ) ∣ a) ∧
      ∀ e (ρ : Rep 2 ℤ_[l]), Tate k W e ρ → Full k ρ ∨ ModularityOverCMFields.M.HasBorelStableTorsionLine k W l := by
  obtain ⟨C, hC⟩ := hK
  obtain ⟨NK, hNK, hher⟩ := hH k B 2 hfd
  have hb : ∀ K : Fld, ∃ b' : ℕ, K ≤ NK → k ≤ K → k.relfinrank K = 2 →
      ∀ (l : ℕ) [Fact l.Prime] (r : G → GL (Fin 2) (ZMod l)), b' < l → ResidualRepBasisProperties k W r →
      (∀ P : Ideal Zb, P.IsMaximal → Off B P → Ine P ⊓ Gal k ≤ Gal K) →
      (∀ g ∈ Gal k, g ∉ Gal K → ad (r g).val) → False := fun K => by
    by_cases h : K ≤ NK ∧ k ≤ K ∧ k.relfinrank K = 2
    · have fK : FiniteDimensional ℚ K := Module.Finite.of_injective
        (IntermediateField.inclusion h.1).toLinearMap (IntermediateField.inclusion h.1).injective
      obtain ⟨b', hb'⟩ := dihedral_quadratic_field_false_of_lt hI hfd hnD hgood fK h.2.1 h.2.2
      exact ⟨b', fun _ _ _ => hb'⟩
    · exact ⟨0, fun a1 a2 a3 => (h ⟨a1, a2, a3⟩).elim⟩
  choose bK hbK using hb
  obtain ⟨bm, hbm⟩ := ((fin_fld NK hNK).image bK).bddAbove
  refine ⟨5 + B.sup id + C + bm, fun l _ hlb hsp5 => ?_⟩
  have hl : l.Prime := Fact.out
  have hspk : SplC l k := fun P a b => (hsp5 P a b).trans (Gal_anti le_sup_left)
  have hord : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → ∃ a, GoodAt k W P a ∧ ¬ (l : ℤ) ∣ a := by
    intro P hP hlP
    obtain ⟨a, ha⟩ := hgood P hP (off_big hP hl hlP (by omega))
    exact ⟨a, ha, (h5 k W l P a ov hl (by omega) hsp5 hP hlP ha).2.1⟩
  refine ⟨hord, fun e ρ ht => ?_⟩
  obtain ⟨P, hP, hlP⟩ := exists_over hl
  obtain ⟨a1, ha1, hna1⟩ := hord P hP hlP
  obtain ⟨X, x1, x2, -⟩ := hO l k W e ρ P a1 ov ht hP ha1 hlP hna1
  let Z := Matrix.GeneralLinearGroup.map (PadicInt.toZMod (p := l)) X
  have pk := residualRepBasisProperties_of_ordinary hX hT hD hO ov ht hord Z
  have hv : ∀ g, (Z * md ρ g * Z⁻¹).val = (X * ρ g * X⁻¹).val.map PadicInt.toZMod := fun g => by
    have : Z * md ρ g * Z⁻¹ = Matrix.GeneralLinearGroup.map (PadicInt.toZMod (p := l)) (X * ρ g * X⁻¹) := by
      rw [map_mul, map_mul, map_inv]; rfl
    rw [this]; rfl
  have hcy : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → ∀ d : (ZMod l)ˣ, ∃ g ∈ Ine P, um l (ez l g) = d := by
    intro P hP hlP d
    obtain ⟨u, hu⟩ := um_surjective d
    obtain ⟨g, hg, e⟩ := hI.2.1 l P hP hlP u
    exact ⟨g, hg, by rw [show ez l g = u from e]; exact hu⟩
  have half : ∀ d : (ZMod l)ˣ, ∃ h ∈ img pk.hom, h.val 1 0 = 0 ∧ h.val 1 1 = 1 ∧ h.val 0 0 = d := by
    intro d
    obtain ⟨g, hg, e⟩ := hcy P hP hlP d
    have hk : g ∈ Gal k := (Ine_le_Dec P).trans (hspk P hP hlP) hg
    have v10 : (Z * md ρ g * Z⁻¹).val 1 0 = 0 := by
      rw [hv, Matrix.map_apply, x1 g ⟨Ine_le_Dec P hg, hk⟩, map_zero]
    have v11 : (Z * md ρ g * Z⁻¹).val 1 1 = 1 := by
      rw [hv, Matrix.map_apply, x2 g ⟨hg, hk⟩, map_one]
    have dd := pk.det g hk
    rw [e, Matrix.det_fin_two, v10, v11] at dd
    exact ⟨_, ⟨g, hk, rfl⟩, v10, v11, by simpa using dd⟩
  rcases (hC l (img pk.hom) (by omega)).1 half with hi | ⟨X', hX'⟩
  · exact Or.inl (full_of hD ov ht (Z := Z) fun s hs => by
      obtain ⟨g, hg, e⟩ := hi s hs
      exact ⟨g, hg, e⟩)
  have pk' := residualRepBasisProperties_of_ordinary hX hT hD hO ov ht hord (X' * Z)
  let r' : G → GL (Fin 2) (ZMod l) := fun g => X' * Z * md ρ g * (X' * Z)⁻¹
  have hr' : ∀ g, r' g = X' * (Z * md ρ g * Z⁻¹) * X'⁻¹ := fun g => by
    simp only [r', mul_inv_rev, mul_assoc]
  by_cases nB : ∀ g ∈ Gal k, (r' g).val 1 0 = 0
  · exact Or.inr ⟨e, ρ, ht, X' * Z, nB⟩
  exfalso
  rcases hX' with st | dd
  · exact nB fun g hg => by
      rw [hr']; exact st _ ⟨g, hg, rfl⟩
  · have hda : ∀ g ∈ Gal k, dg (r' g).val ∨ ad (r' g).val := fun g hg => by
      rw [hr']; exact (dd _ ⟨g, hg, rfl⟩).imp And.symm id
    have hne : ∃ g ∈ Gal k, ¬ dg (r' g).val := by
      by_contra hn
      simp only [not_exists, not_and, not_not] at hn
      exact nB fun g hg => (hn g hg).2
    obtain ⟨K, fK, hkK, h2, hun, had⟩ := exK pk' hfd hspk (by omega) hgood hcy hda hne
    have hKN : K ≤ NK := hher K fK hkK h2.le hun
    have := hbm (Set.mem_image_of_mem bK hKN)
    exact hbK K hKN hkK h2 l r' (by omega) pk' hun had

end ModularityOverCMFields.FullOrBorelImage
namespace ModularityOverCMFields.M

theorem bigCOf : BigCOf := by
  intro hMu hAb k _ _ W ov hnD hnA
  obtain ⟨⟨B, hgood⟩, -⟩ := EllipticTateModule.L.goodReductionBasics₂ k W ov
  obtain ⟨b0, hb0⟩ := ModularityOverCMFields.FullOrBorelImage.step WeilDeligneTheory.hermite EllipticTateModule.L.existenceProperty EllipticTateModule.L.tateModuleGoodReduction₂ EllipticTateModule.L.tateDeterminantCyclotomic_holds EllipticTateModule.L.ordinaryUnramifiedQuotient_holds EllipticTateModule.L.fiveTorsionSplitOrdinary_holds EllipticTateModule.ine EllipticTateModule.dck
    (NumberField.to_finiteDimensional) ov hnD hgood
  refine ⟨B, fun c => ?_⟩
  by_contra hn
  have hinf : ∀ b : ℕ, ∃ (l : ℕ) (_ : Fact l.Prime), b < l ∧ SplC l (tf k W 5) ∧
      (∀ p ∈ B, p.Prime → ¬ p ^ c ∣ l - 1) ∧ HasBorelStableTorsionLine k W l := fun b => by
    by_contra hb
    refine hn ⟨b + b0, fun l _ hl hs hc => ?_⟩
    obtain ⟨h1, h2⟩ := hb0 l (by omega) hs
    refine ⟨h1, fun e ρ ht => ?_⟩
    rcases h2 e ρ ht with h | h
    · exact h
    · exact (hb ⟨l, ‹_›, by omega, hs, hc, h⟩).elim
  obtain ⟨Φ, μ, hμ⟩ := hMu k W B c ov hgood hinf
  exact hnA (hAb k W Φ μ ov hμ)

end ModularityOverCMFields.M
end
end
section
open WeierstrassCurve CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain EllipticTateModule EllipticTateModule.ResidualFullImage ModularityOverCMFields.ModLCharacterType
open scoped Classical Matrix Pointwise
noncomputable section
namespace ModularityOverCMFields.M

theorem muTyp : CommonTypeInfinitelyManyPrimes := by
  intro k _ _ W B c ov hgood hinf
  have hfd : FiniteDimensional ℚ k := inferInstance
  obtain ⟨M, M0, hMB⟩ := bound k hfd B c
  obtain ⟨Φ, hΦ⟩ := exists_forall_of_finite_of_antitone (fun b Φ => ∃ (l : ℕ) (_ : Fact l.Prime) (j : Qb →+* Ql l) (χ : G → (ZMod l)ˣ),
      b < l ∧ SplC l k ∧ HasModLCharacterType k W Φ M l j χ)
    (fun Φ b b' hb ⟨l, i, j, χ, h1, h2⟩ => ⟨l, i, j, χ, by omega, h2⟩) fun b => by
      obtain ⟨l, hl, hlb, hsp5, hcl, e, ρ, ht, X, hX⟩ := hinf (b + 5 + B.sup id)
      have hspk : SplC l k := fun P a b => (hsp5 P a b).trans (Gal_anti le_sup_left)
      have hord : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → ∃ a, GoodAt k W P a ∧ ¬ (l : ℤ) ∣ a := by
        intro P hP hlP
        obtain ⟨a, ha⟩ := hgood P hP (off_big hP hl.out hlP (by omega))
        exact ⟨a, ha, (L.fiveTorsionSplitOrdinary_holds k W l P a ov hl.out (by omega) hsp5 hP hlP ha).2.1⟩
      have pk := residualRepBasisProperties_of_ordinary L.existenceProperty L.tateModuleGoodReduction₂ L.tateDeterminantCyclotomic_holds L.ordinaryUnramifiedQuotient_holds ov ht hord X
      obtain ⟨j, -⟩ := PadicHodge.exists_place (p := l)
      obtain ⟨Φ, χ, h⟩ := exists_hasModLCharacterType_of_triangular pk ine hfd hspk hgood hMB hcl hX j
      exact ⟨Φ, l, hl, j, χ, by omega, hspk, h⟩
  exact ⟨Φ, M, M0, hΦ⟩

end ModularityOverCMFields.M
end
end
section
namespace ModularityOverCMFields
theorem setup (hc : UnitarySimilitudeShimura.HasCoh) (hY : MoretBaillyTwistedModularCM) : Setup :=
  M.setupOf (M.auxiliaryChoices_of_point_and_characters hY M.exists_cmTypeCharacter_power_values (M.twistToPrescribedSplitValues_of_grunwaldWang M.liftingAuxiliaryStatement_holds) M.frobenius_eigenvalue_roots M.v2c) (M.finOf hc genericTorsionForLargePrimes_holds imOf imIrr M.exists_dihedral_induced_lift M.frobenius_eigenvalue_roots)
theorem bigImageTrichotomyCM_holds : BigImageTrichotomyCM :=
  M.bigCOf (M.muExOf' M.muTyp M.muUnit M.muChar' (M.muTwOf M.omegaL M.clFin M.eqZeroOfSmallAtInfinitelyManyPrimes_holds)) (M.muAb EllipticTateModule.UnitaryHeckeCharacterCM.inducedSumInfinitesimalChar_holds)
end ModularityOverCMFields
end
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp Hecke)
open PolarisedDeformation (pt Sph HasIwahoriFixedVector UnramifiedWithFrobeniusCharpoly Lrg kp Spl c1)
open TotallyRealModularity (hp2 pl)
noncomputable section
namespace ModularityOverCMFields
namespace HasseBoundAtOnePlace₂
theorem hasseBoundAtOnePlace_of_hasseBound {l : ℕ} [Fact l.Prime] (ι : Ql l ≃+* ℂ) (F : Fld) [NumberField F] (B : Finset ℕ)
    (U : Set (Ideal Zb)) (R : Rep 2 (Ol l)) (hU : IsAuxiliaryLevelPlaceSet l F U) (hH : Has F R) : HasseBoundAtOnePlace ι F B U R := by
  obtain ⟨B₀, hB₀⟩ := hH
  obtain ⟨B₁, hB₁⟩ := hU.fin
  obtain ⟨P, hP, hoff, hdec, -, -⟩ := TotallyRealModularity.chebotarevDegreeOne_holds F F le_rfl inferInstance 1 (one_mem _)
    (B ∪ B₀ ∪ B₁ ∪ {l})
  have hl : (l : Zb) ∉ P := hoff l (by simp) (Fact.out)
  have hnU : P ∉ U := fun h => hB₁ P h fun p hp hpp => hoff p (by simp [hp]) hpp
  have hS : Spl F P := fun g hg => hdec hg.1
  refine ⟨P, hP, ⟨fun p hp hpp => hoff p (by simp [hp]) hpp, hnU, hl, hS⟩, fun φ hφ => ?_⟩
  obtain ⟨a, ha, hb⟩ := hB₀ P hP (fun p hp hpp => hoff p (by simp [hp]) hpp) φ hφ
  refine ⟨(a : ℝ), by rw [ha, map_intCast]; push_cast; rfl, by exact_mod_cast hb⟩
end HasseBoundAtOnePlace₂
theorem lift1Of : Lift1Of := by
  rintro ⟨C, h⟩
  exact ⟨C, fun l _ F _ ι B U π' R hB hL hU hT hV hC hM hH =>
    h l F ι B U π' R hB hL hU hT hV hC hM (HasseBoundAtOnePlace₂.hasseBoundAtOnePlace_of_hasseBound ι F B U R hU hH)⟩
end ModularityOverCMFields
end
end
section
namespace ModularityOverCMFields
open CyclicBaseChange.T (op)
namespace ModularityAssembly
theorem ex : SphericalBaseChangeExactCM := exC op.core.gl op.op4.op3.supercuspidalCorrespondenceExists_holds op.op4.op3.recT op.op4.op3.X2'
theorem tmp : WeightZeroTempered := weightZeroTempered_of_supercuspidalCorrespondence op.core.gl op.op4.op3.supercuspidalCorrespondenceExists_holds LocalLanglandsCorrespondence.Top.theoremC
theorem setup' : Setup := setup LocalLanglandsCorrespondence.Top.coh moret_bailly_twisted_modular_cm
theorem loc4 : Loc4Of := loc4Of LocalLanglandsCorrespondence.Top.coh op.core.gl op.op4.op3.supercuspidalCorrespondenceExists_holds LocalLanglandsCorrespondence.Top.theoremC op.bcW op.op4.op3.X2' TotallyRealModularity.baseChangeInductionTraces_holds w0 wt ex
  TotallyRealModularity.totallyRealFieldWithFrobeniusPower_holds
theorem own (b : BigImageTrichotomyCM) : WeightZeroAssemblyHypotheses := ⟨setup', b, imIrr, loc4, ex, tmp⟩
end ModularityAssembly
end ModularityOverCMFields
end
section
namespace ModularityOverCMFields
theorem final (c : Core) : Main := final_of (ModularityAssembly.own bigImageTrichotomyCM_holds) c
theorem final1 (h : ModularityLiftingOnePlaceBound) (g : LGp) : Main := final ⟨lift1Of h, g⟩
theorem finalB (h : ModularityLiftingOnePlaceBound) (g : LGp) : EllipticModularityCMField.Main := ellipticModularityCMField_of_main TotallyRealModularity.dn TotallyRealModularity.gm (final1 h g)
theorem modularity_of_liftingOnePlaceBound (h : ModularityLiftingOnePlaceBound) (g : LGp) : IsobaricModularityOverCMFields :=
  modFOf ModularityAssembly.cmCriterionAlgClosure_holds EllipticTateModule.UnitaryHeckeCharacterCM.asm' bigImageTrichotomyCM_holds (ModularityAssembly.mod2 (lift1Of h) (ModularityAssembly.own bigImageTrichotomyCM_holds)) (ModularityAssembly.loc4 g)
theorem finalEnd (c : TwoCharactersForceCM) (h : ModularityLiftingOnePlaceBound) (g : LGp) : ModularityOverCMViaEndomorphismRing := finalEnd_of (ModularityAssembly.own bigImageTrichotomyCM_holds) c ⟨lift1Of h, g⟩
end ModularityOverCMFields
end
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open TotallyRealModularity (pl IsEllipticCurveGaloisRep)
noncomputable section
namespace ModularityOverCMFields.ReducedPolynomialRoot
open ModularityOverCMFields.Z
variable {l : ℕ} [Fact l.Prime]

theorem charpoly_reduction_eq (gm : TotallyRealModularity.GoodModelsExist) {K : Fld} [NumberField K] (W : WeierstrassCurve K) [W.IsElliptic] {R R' : Rep 2 (Ol l)}
    (h : IsEllipticCurveGaloisRep W R) (h' : IsEllipticCurveGaloisRep W R') {x : G} (hx : x ∈ Gal K) :
    (red R x).val.charpoly = (red R' x).val.charpoly := by
  obtain ⟨Y, fY, gY, kY⟩ := TotallyRealModularity.PotentialModularityFields₂.exY h.1
  obtain ⟨Y', fY', gY', kY'⟩ := TotallyRealModularity.PotentialModularityFields₂.exY h'.1
  obtain ⟨B, hB⟩ := TotallyRealModularity.ModularityQuadraticParameters.off_good gm W
  have fN : FiniteDimensional ℚ (Y ⊔ Y' : Fld) := EllipticTateModule.NonDihedralAuxiliaryChoice.fd_sup fY fY'
  have gN : GalOver K (Y ⊔ Y') := ⟨gY.1.trans le_sup_left, fun g hg m hm => by
    have a := Gal_anti (le_sup_left : Y ≤ Y ⊔ Y') hm
    have b := Gal_anti (le_sup_right : Y' ≤ Y ⊔ Y') hm
    exact mem_Gal_sup.2 ⟨gY.2 g hg m a, gY'.2 g hg m b⟩⟩
  obtain ⟨P, hP, off, -, φ, hφ, e⟩ := EllipticTateModule.L.cheb K _ fN gN x⁻¹ (inv_mem hx) ((insert l B).filter Nat.Prime)
    fun p m => (Finset.mem_filter.1 m).2
  have o : Off (insert l B) P := fun p m pp => off p (Finset.mem_filter.2 ⟨m, pp⟩)
  obtain ⟨lP, oB⟩ := TotallyRealModularity.ModularityQuadraticParameters.not_mem_and_off_of_off_insert Fact.out o
  have good := hB P hP oB
  have ym := inv_mem e
  have yK : (φ⁻¹ * x⁻¹)⁻¹ ∈ Gal K := Gal_anti gN.1 ym
  have key : ∀ {S : Rep 2 (Ol l)}, IsEllipticCurveGaloisRep W S → (∀ g ∈ Gal (Y ⊔ Y'), red S g = 1) →
      (red S x).val.charpoly = (TotallyRealModularity.HeckePolynomialOfCurve W P hP).map ((residue (Ol l)).comp (Int.castRingHom _)) := fun {S} hS kS => by
    have e1 : red S x = red S φ⁻¹ := by
      have := hS.1.1.red _ yK _ (inv_mem hφ.1)
      rwa [show (φ⁻¹ * x⁻¹)⁻¹ * φ⁻¹ = x by group, kS _ ym, one_mul] at this
    have e2 : (red S φ⁻¹).val = (S φ⁻¹).val.map (residue (Ol l)) := rfl
    rw [e1, e2, Matrix.charpoly_map, ((hS.2 P hP lP good).2 φ hφ), Polynomial.map_map]
  rw [key h fun g hg => kY g (Gal_anti le_sup_left hg), key h' fun g hg => kY' g (Gal_anti le_sup_right hg)]

def rr (l : ℕ) [Fact l.Prime] : ℤ_[l] →+* kl l := (residue (Ol l)).comp (EllipticTateModule.zO l)

theorem charpoly_of_upperTriangular_fin_two {k : Type} [Field k] {B : Matrix (Fin 2) (Fin 2) k} (h : B 1 0 = 0) :
    B.charpoly = (X - C (B 0 0)) * (X - C (B 1 1)) := by
  rw [Matrix.charpoly_fin_two, Matrix.trace_fin_two, Matrix.det_fin_two, h, C_sub, C_mul, C_add, C_mul]
  simp only [mul_zero, sub_zero, map_zero]
  ring

theorem charpoly_reduction_dual_pow {K : Fld} {ρ : Rep 2 ℤ_[l]} (hom : IsHom (Gal K) ρ) {g : G} (hg : g ∈ Gal K) (f : ℕ)
    (Y : GL (Fin 2) ℤ_[l]) :
    (red (EllipticTateModule.du ρ) (g ^ f)⁻¹).val.charpoly = (((Y * ρ g * Y⁻¹).val.map (rr l)) ^ f).charpoly := by
  let ψ : Gal K →* GL (Fin 2) ℤ_[l] := MonoidHom.mk' (fun h => ρ h) fun a b => hom a a.2 b b.2
  have inv : (ρ (g ^ f)⁻¹)⁻¹ = ρ g ^ f := by
    have a1 : ρ (g ^ f)⁻¹ = ψ ((⟨g, hg⟩ : Gal K) ^ f)⁻¹ := rfl
    have a2 : ρ g = ψ ⟨g, hg⟩ := rfl
    rw [a1, a2, map_inv, map_pow, inv_inv]
  have v : (red (EllipticTateModule.du ρ) (g ^ f)⁻¹).val = ((ρ g ^ f).valᵀ).map (rr l) := by
    have a : (EllipticTateModule.du ρ (g ^ f)⁻¹).val = ((ρ (g ^ f)⁻¹)⁻¹.val)ᵀ.map (EllipticTateModule.zO l) := rfl
    have b : (red (EllipticTateModule.du ρ) (g ^ f)⁻¹).val = (EllipticTateModule.du ρ (g ^ f)⁻¹).val.map (residue (Ol l)) := rfl
    rw [b, a, inv, Matrix.map_map]
    rfl
  have w : ((Y * ρ g * Y⁻¹).val.map (rr l)) ^ f = (Y * ρ g ^ f * Y⁻¹).val.map (rr l) := by
    have := map_pow (rr l).mapMatrix (Y * ρ g * Y⁻¹).val f
    simp only [RingHom.mapMatrix_apply] at this
    rw [← this, ← Units.val_pow_eq_pow_val, conj_pow]
  have c : (Y * ρ g ^ f * Y⁻¹).val.charpoly = (ρ g ^ f).val.charpoly := by
    rw [Units.val_mul, Units.val_mul, Matrix.charpoly_fin_two, Matrix.charpoly_fin_two, Matrix.trace_units_conj,
      Matrix.det_units_conj]
  rw [v, w, Matrix.charpoly_map, Matrix.charpoly_map, Matrix.charpoly_transpose, c]

theorem cyclotomicCharacter_pow (g : G) (n : ℕ) : EllipticTateModule.ez l (g ^ n) = EllipticTateModule.ez l g ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero]; exact map_one (cyclotomicCharacter Qb l)
  | succ n ih =>
    rw [pow_succ, pow_succ, ← ih]
    exact map_mul (cyclotomicCharacter Qb l) _ _

theorem mem_local_group_of_degree {K : Fld} [NumberField K] {P : Ideal Zb} (hP : P.IsMaximal) {g : G} {d : ℕ} (dg : ActsAsFrobeniusPow₂ K P g d) : g ∈ loc K P := by
  have := hP
  obtain ⟨φ, hφ⟩ := exists_frob K P
  obtain ⟨i, hi, e⟩ := EigenvaluePowerCongruence.frob_deg hP dg hφ
  refine ⟨?_, dg.1⟩
  rw [e]
  exact mul_mem (pow_mem (frob_Dec hφ) d) (Ine_le_Dec P hi.1)

theorem tail (gm : TotallyRealModularity.GoodModelsExist) {K F : Fld} [NumberField K] [NumberField F] (W : WeierstrassCurve K) [W.IsElliptic]
    {R : Rep 2 (Ol l)} (er : IsEllipticCurveGaloisRep W R) {P : Ideal Zb} (hP : P.IsMaximal) (lP : (l : Zb) ∉ P) {g : G} {d f : ℕ}
    (dg : ActsAsFrobeniusPow₂ K P g d) {δ : G → ℤˣ} (tri : Zz.Tri K (W.map (algebraMap K Qb)) P δ) (fr : IsFrob F P (g ^ f))
    (qF : GaloisComparison.qq F P = (GaloisComparison.qq K P ^ d) ^ f) {c₀ : Ol l}
    (rt : (red R (g ^ f)⁻¹).val.charpoly.IsRoot (residue (Ol l) c₀)) :
    ‖(c₀ : Ql l) - (((δ g : ℤ) : Ql l) * (GaloisComparison.qq K P : Ql l) ^ d) ^ f‖ < 1 ∨
      ‖(c₀ : Ql l) - ((δ g : ℤ) : Ql l) ^ f‖ < 1 := by
  have o : EllipticTateModule.IsEllipticCurveOver K (W.map (algebraMap K Qb)) := ⟨inferInstance, (W.a₁).2, (W.a₂).2, (W.a₃).2, (W.a₄).2, (W.a₆).2, by
    rw [WeierstrassCurve.map_Δ]
    exact (_root_.map_ne_zero _).2 W.isUnit_Δ.ne_zero⟩
  obtain ⟨⟨e, ρ, t⟩, hh⟩ := (EllipticTateModule.L.existenceProperty K _ o).2.2.2.2 l
  have hom := (hh e ρ t).1
  have erd : IsEllipticCurveGaloisRep W (EllipticTateModule.du ρ) := EllipticTateModule.DihedralAuxiliaryChoice.er EllipticTateModule.L.existenceProperty EllipticTateModule.br EllipticTateModule.L.tateModuleGoodReduction₂ EllipticTateModule.du' W o t
  obtain ⟨Y, hY⟩ := tri l e ρ lP t
  obtain ⟨h10, h00, h11⟩ := hY g (mem_local_group_of_degree hP dg)
  rw [charpoly_reduction_eq gm W er erd (inv_mem (pow_mem dg.1 f)), charpoly_reduction_dual_pow hom dg.1 f Y] at rt
  have cp := charpoly_of_upperTriangular_fin_two (B := (Y * ρ g * Y⁻¹).val.map (rr l)) (by
    show rr l _ = 0
    rw [h10, map_zero])
  have hez : ((EllipticTateModule.ez l g : ℤ_[l])) ^ f = (((GaloisComparison.qq K P ^ d) ^ f : ℕ) : ℤ_[l]) := by
    rw [← Units.val_pow_eq_pow_val, ← cyclotomicCharacter_pow, TotallyRealModularity.ResidualImagePowerSums.ez_eq_qP_of_isFrob inferInstance hP lP fr, ← qF]
    rfl
  rcases EigenvaluePowerCongruence.root_pow f cp rt with e1 | e1
  · left
    have e2 : residue (Ol l) c₀ = residue (Ol l) ((((δ g : ℤ) : Ol l) * (GaloisComparison.qq K P : Ol l) ^ d) ^ f) := by
      rw [e1]
      show (rr l _) ^ f = _
      rw [h00, ← map_pow, mul_pow, hez]
      simp only [rr, map_mul, map_pow, map_intCast, map_natCast, Nat.cast_pow, mul_pow]
    simpa using (TameTaylorWilesSystems.ReducedTraces.res_eq_iff c₀ _).1 e2
  · right
    have e2 : residue (Ol l) c₀ = residue (Ol l) (((δ g : ℤ) : Ol l) ^ f) := by
      rw [e1]
      show (rr l _) ^ f = _
      rw [h11]
      simp only [rr, map_pow, map_intCast]
    simpa using (TameTaylorWilesSystems.ReducedTraces.res_eq_iff c₀ _).1 e2

end ModularityOverCMFields.ReducedPolynomialRoot
end
end
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp Hecke)
open PolarisedDeformation (Lrg)
open TotallyRealModularity (pl IsEllipticCurveGaloisRep)
noncomputable section
namespace ModularityOverCMFields.Zz
open ModularityOverCMFields.Z

theorem zCmOf_holds : ZCmOf := by
  rintro ⟨C, hC⟩ gm hI hA hB hF hBc K _ _ W _ big π w0 mt P hP δ -  tri g d a dg d0 eg
  obtain ⟨-, N₀, fN, gN, kl⟩ := hA K π w0.2.2
  obtain ⟨T, hT⟩ := EigenvaluePowerCongruence.ex_off gm W
  refine EigenvaluePowerCongruence.many_mono ?_ (hF K W big (max C 5) P g d N₀ T hP dg d0 fN gN hT)
  intro n l _ hyp
  beta_reduce at hyp ⊢
  obtain ⟨lP, f0, F, U, R, KF, cm, er, bs, lrg, lv, tg, PU, TU, iU, fr, qF⟩ := hyp
  obtain ⟨_, _⟩ := cm
  have lp : l.Prime := Fact.out
  have irr : Irr (Gal F) (red R) := LiftingChainCMField.irreducible_reduction_of_isLiftingTarget hI (lt_of_le_of_lt (le_max_right _ _) lrg.1) tg
  have lrg' : Lrg C l F := ⟨lt_of_le_of_lt (le_max_left _ _) lrg.1, lrg.2⟩
  refine ⟨EigenvaluePowerCongruence.not_dvd hP lp lP, f0, ?_⟩
  generalize od K P d n l = f at f0 fr qF ⊢
  have main : ∀ ι : Ql l ≃+* ℂ, (‖a‖ = 1 ∨ (a ^ 2) ^ f = (GaloisComparison.qq K P ^ d) ^ f ∨ (a⁻¹ ^ 2) ^ f = (GaloisComparison.qq K P ^ d) ^ f) ∧
      ∃ c₀ : Ol l, (ι (c₀ : Ql l) = ((√(GaloisComparison.qq K P) : ℝ) ^ d * a) ^ f ∨
        ι (c₀ : Ql l) = ((√(GaloisComparison.qq K P) : ℝ) ^ d * a⁻¹) ^ f) ∧
      (‖(c₀ : Ql l) - (((δ g : ℤ) : Ql l) * (GaloisComparison.qq K P : Ql l) ^ d) ^ f‖ < 1 ∨
        ‖(c₀ : Ql l) - ((δ g : ℤ) : Ql l) ^ f‖ < 1) := by
    intro ι
    obtain ⟨π', B, lev, cg, bc⟩ := hBc l K F ι W π R U N₀ KF w0 mt kl er irr
      (fun P' m nU => hT P' m (by_contra fun o => nU (TU P' m o))) (fun P' h => ⟨lv.max P' h, iU P' h⟩) lv.fin
    have frW : g ^ f ∈ WeilDeligneTheory.WW F P := Subgroup.subset_closure fr
    have inW := ((hA F π' lev.1.2.2).1 P hP).2.2.2
    have unr : ∀ τ ∈ Ine P ⊓ Gal F, tr π' P hP τ = 2 := fun τ hτ => by
      rw [(bc P hP τ (inW hτ)).2]
      exact kl P hP τ (Subgroup.mem_inf.2 ⟨hτ.1, Gal_anti KF hτ.2⟩) (iU P PU hτ)
    obtain ⟨-, lc⟩ := hB F π' lev.1 P hP unr
    obtain ⟨ue, dich⟩ := lc (g ^ f) (a ^ f) fr
      (EigenvaluePowerCongruence.eig_pow f (fun x hx => (bc P hP x hx).2) frW eg)
    have sq : (((√(GaloisComparison.qq F P) : ℝ)) : ℂ) = ((√(GaloisComparison.qq K P) : ℝ) : ℂ) ^ (d * f) := by
      rw [qF, EigenvaluePowerCongruence.sq_pow]; push_cast; rfl
    have tail := fun (c₀ : Ol l) (rt : ∀ φ, IsFrob F P φ → (red R φ⁻¹).val.charpoly.IsRoot (residue (Ol l) c₀)) =>
      ReducedPolynomialRoot.tail gm W er hP lP dg tri fr qF (rt _ fr)
    refine ⟨?_, ?_⟩
    · rcases dich with ⟨h, -⟩ | h | h
      · left
        rw [norm_pow] at h
        exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) f0.ne').1 h
      · right; left
        rw [qF] at h; push_cast at h ⊢; rw [← h]; ring
      · right; right
        rw [qF] at h; push_cast at h ⊢; rw [← h]; simp only [inv_pow]; ring
    · rcases ue with u | u
      · obtain ⟨c₀, e, rt⟩ := hC l F ι B U π' R bs lrg' lv tg lev cg P PU hP _ u
        refine ⟨c₀, Or.inl (e.trans ?_), tail c₀ rt⟩
        rw [sq, mul_pow, ← pow_mul]
      · obtain ⟨c₀, e, rt⟩ := hC l F ι B U π' R bs lrg' lv tg lev cg P PU hP _ u
        refine ⟨c₀, Or.inr (e.trans ?_), tail c₀ rt⟩
        rw [sq, mul_pow, ← pow_mul, inv_pow]
  obtain ⟨ι⟩ := CellEstimates.HeckeCongruences.exists_iota l
  exact ⟨(main ι).1, fun ι' => (main ι').2⟩

end ModularityOverCMFields.Zz
end
end
section
namespace ModularityOverCMFields
open Z Zz in
theorem mainZOf' (fe : FEc) (pu : RamanujanSelberg.UnramifiedParameterSatakeMatch) (hc : UnitarySimilitudeShimura.HasCoh) (I : AutomorphicTensorProduct.In) (S : AutomorphicRepresentationsGL.SupercuspidalCorrespondenceExists) (C : TotallyRealAndCMFunctoriality.FunctorialityTheorems)
    (bw : TotallyRealFunctoriality.WeakBaseChangeRealOrCM) (x2 : TotallyRealFunctoriality.X2) (tb : TotallyRealModularity.BaseChangeInductionTraces) (w0 : WeightZeroOrTowerImplication) (wt : WtC) (ex : SphericalBaseChangeExactCM) (fa : TotallyRealModularity.TotallyRealFieldWithFrobeniusPower) (T : LocalLanglandsCorrespondence.ReciprocityTransport)
    (hs : TotallyRealFunctoriality.SmallExponentRigidity) (pg : TotallyRealModularity.PotentiallyGoodReduction) (no : TotallyRealModularity.NeronOggShafarevichPotentiallyGood) : IsobaricModularityOverCMFields → LGp → BigImageTrichotomyCM → HasseWeilCMField := fun mf lg bc =>
  have hA : LocalParameterDetOne₂ := localParameterDetOne_of S
  have hB : InertiaTrivialSphericalOrSteinberg := inertiaTrivialSphericalOrSteinberg_of S C psU
  have hK : KummerSupportProblemTwoElements := kummer_reduction kg (kHOf_holds kg ki) kummerTwoPowerRootMoved_holds ra rb rc chb
  have hF : FrobeniusPowerFieldExists := fldZOf hc fa genericTorsionForLargePrimes_holds imOf
  have hBc : BcZ := baseChangeCMReduction_of_In I bw x2 tb (TotallyRealModularity.cuspCMOf TotallyRealModularity.chebotarevDegreeOne_holds) TotallyRealModularity.cc w0 wt ex hA hB
  have hZ : ZCm := zCmOf_holds lg TotallyRealModularity.gm imIrr hA hB hF hBc
  hasseWeilAssembly_of_parameters pu mf fe (locZcOf I S T x2 mf fa pg no)
    (locMcOf mf bc TotallyRealModularity.mulZ (notAbZ w0) (eigenvalues_nonintegral_j hK chb iota TotallyRealModularity.oddOrderPrimesChebotarev_holds (unitaryGenericParameterEigenvalue_of S hs) hZ) (finMOf S hs hA TotallyRealModularity.mulZ))
end ModularityOverCMFields
end
section
namespace ModularityOverCMFields
theorem mainZOf (hab : RankTwoIsobaricFunctionalEquation.FunctionalEquationHeckePair) (pu : RamanujanSelberg.UnramifiedParameterSatakeMatch) (hc : UnitarySimilitudeShimura.HasCoh) (I : AutomorphicTensorProduct.In) (S : AutomorphicRepresentationsGL.SupercuspidalCorrespondenceExists) (C : TotallyRealAndCMFunctoriality.FunctorialityTheorems)
    (bw : TotallyRealFunctoriality.WeakBaseChangeRealOrCM) (x2 : TotallyRealFunctoriality.X2) (tb : TotallyRealModularity.BaseChangeInductionTraces) (w0 : WeightZeroOrTowerImplication) (wt : WtC) (ex : SphericalBaseChangeExactCM) (fa : TotallyRealModularity.TotallyRealFieldWithFrobeniusPower) (T : LocalLanglandsCorrespondence.ReciprocityTransport)
    (hs : TotallyRealFunctoriality.SmallExponentRigidity) (pg : TotallyRealModularity.PotentiallyGoodReduction) (no : TotallyRealModularity.NeronOggShafarevichPotentiallyGood) : IsobaricModularityOverCMFields → LGp → BigImageTrichotomyCM → HasseWeilCMField :=
  mainZOf' (Zz.feC hab) pu hc I S C bw x2 tb w0 wt ex fa T hs pg no
end ModularityOverCMFields
end
section
namespace ModularityOverCMFields
theorem mainZOf₂ (pu : RamanujanSelberg.UnramifiedParameterSatakeMatch) (hc : UnitarySimilitudeShimura.HasCoh) (I : AutomorphicTensorProduct.In) (S : AutomorphicRepresentationsGL.SupercuspidalCorrespondenceExists) (C : TotallyRealAndCMFunctoriality.FunctorialityTheorems)
    (bw : TotallyRealFunctoriality.WeakBaseChangeRealOrCM) (x2 : TotallyRealFunctoriality.X2) (tb : TotallyRealModularity.BaseChangeInductionTraces) (w0 : WeightZeroOrTowerImplication) (wt : WtC) (ex : SphericalBaseChangeExactCM) (fa : TotallyRealModularity.TotallyRealFieldWithFrobeniusPower) (T : LocalLanglandsCorrespondence.ReciprocityTransport)
    (hs : TotallyRealFunctoriality.SmallExponentRigidity) (pg : TotallyRealModularity.PotentiallyGoodReduction) (no : TotallyRealModularity.NeronOggShafarevichPotentiallyGood) : IsobaricModularityOverCMFields → LGp → BigImageTrichotomyCM → HasseWeilCMField :=
  mainZOf Zz.functionalEquation_abelian pu hc I S C bw x2 tb w0 wt ex fa T hs pg no
end ModularityOverCMFields
end
section
namespace ModularityOverCMFields
open CyclicBaseChange.T (op)
theorem finalZ (h : ModularityLiftingOnePlaceBound) (g : LGp) : HasseWeilCMField :=
  mainZOf₂ RamanujanSelberg.parU LocalLanglandsCorrespondence.Top.coh op.core.gl op.op4.op3.supercuspidalCorrespondenceExists_holds LocalLanglandsCorrespondence.Top.theoremC op.bcW op.op4.op3.X2' TotallyRealModularity.baseChangeInductionTraces_holds ModularityAssembly.w0 ModularityAssembly.wt ModularityAssembly.ex
    TotallyRealModularity.totallyRealFieldWithFrobeniusPower_holds op.op4.op3.recT op.op4.op3.op2.smF TotallyRealModularity.potentiallyGoodReduction_holds TotallyRealModularity.neronOggShafarevichPotentiallyGood_holds (modularity_of_liftingOnePlaceBound h g) g bigImageTrichotomyCM_holds
end ModularityOverCMFields
end
section
namespace ModularityOverCMFields
theorem finalE (h : ModularityLiftingOnePlaceBound) (g : LGp) : ModularityOverCMViaEndomorphismRing := finalEnd (crit2 TotallyRealModularity.dn) h g
theorem finalAll (c : ModularityLiftingOnePlaceBound ∧ LGp) : Main ∧ ModularityOverCMViaEndomorphismRing ∧ EllipticModularityCMField.Main ∧ HasseWeilCMField ∧ ModLift :=
  ⟨final1 c.1 c.2, finalE c.1 c.2, finalB c.1 c.2, finalZ c.1 c.2, modLiftOf c.1⟩
end ModularityOverCMFields
end
section
open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField Polynomial Filter
open AutomorphicRepresentationsGL (Cusp Hecke)
open AutomorphicTensorProduct (cf satI und fd)
open TotallyRealModularity (pl hs sI)
set_option linter.unusedSectionVars false
noncomputable section
namespace ModularityOverCMFields
theorem Q.baseChange_via_residual_lift (I : AutomorphicTensorProduct.In) (hB : TotallyRealFunctoriality.WeakBaseChangeRealOrCM) (hX : TotallyRealFunctoriality.X2) (hCC : TotallyRealModularity.CentralCharacterFromSatake) (h0 : WeightZeroOrTowerImplication) (hW : WtC) (hE : SphericalBaseChangeExactCM)
    (hA : Z.LocalParameterDetOne₂) (hL : Z.InertiaTrivialSphericalOrSteinberg) : Q.BcB := by
  intro l _ K F N₀ _ _ _ _ ι ρb π S T₁ hKF hF hKl hRb hIrr hS hSN hT₁
  obtain ⟨N, fN, hN⟩ := hRb.fin
  obtain ⟨R, rfl, hcR⟩ := BaseChangeCuspidality.exists_lift hRb.hom fN hN
  obtain ⟨w0, -, B₀, hB₀⟩ := hF
  have u₀ : AutomorphicTensorProduct.Unit {cf π two_pos} := fun c hc => by rw [Multiset.mem_singleton.1 hc]; exact w0.1
  obtain ⟨A, uA, wb⟩ := hB K F hKF (.inr ‹_›) (.inr ‹_›) _ u₀
  have r₀ : AutomorphicTensorProduct.rank {cf π two_pos} = 2 := by
    rw [AutomorphicTensorProduct.rank, Multiset.map_singleton, Multiset.sum_singleton]
  have sU : ∀ᶠ v in cofinite, (π.loc (AutomorphicTensorProduct.und hKF v)).Sph := BaseChangeAndInduction.eventually_placeUnder (BaseChangeAndInduction.CuspFormLocalComponents₂.sph_ae π)
  have : Infinite (AutomorphicTensorProduct.Pl F) := WeilDeligneTheory.A.infinite_heightOneSpectrum₂
  obtain ⟨v, e, s, s₀⟩ := (wb.and ((PolarisedDeformation.mm2.sph_ae' A).and sU)).exists
  have rA : AutomorphicTensorProduct.rank A = 2 := by
    have a := AutomorphicTensorProduct.card_isobaricSatake_of_spherical I s
    have b := AutomorphicTensorProduct.card_isobaricSatake_of_spherical I (A := {cf π two_pos}) (v := AutomorphicTensorProduct.und hKF v) (AutomorphicTensorProduct.isobaric_spherical_singleton_iff.2 s₀)
    rw [e, Multiset.card_map, b, r₀] at a
    exact a.symm
  have pr : ∀ᶠ v in cofinite, (satI A v).prod = 1 := (wb.and sU).mono fun v ⟨e, s⟩ => by
    have p : (AutomorphicTensorProduct.sat (π.loc (AutomorphicTensorProduct.und hKF v))).prod = 1 := TotallyRealModularity.IwahoriLevelLocal.sat_prod π w0.2.2 _ s
    rw [e, TotallyRealModularity.Bx.satI_singleton₂, Multiset.prod_map_pow, Multiset.map_id', p, one_pow]
  have c₀ : ∀ w', TotallyRealFunctoriality.coI {cf π two_pos} w' = {(1, 0), (-1, 0)} := fun w' => by simpa [TotallyRealFunctoriality.coI] using w0.2.1 w'
  have cA := h0 F A uA rA pr ((hW K F hKF _ A u₀ uA).1 wb fun w' x hx => by
    rw [c₀] at hx
    simpa using hx)
  obtain ⟨Bw, hBw⟩ := LocalLanglandsCorrespondence.pg.off_of_ev wb
  obtain ⟨B₃, hB₃⟩ := DworkFamily.CharacterTwistImage.ram_B fN
  set B : Finset ℕ := B₀ ∪ Bw ∪ B₃ with hBdef
  have loc1 : ∀ P hP, Off B P → ∀ φ, IsFrob F P φ → CuspidalCongruenceTransfer.ReducesToResidualCharpoly ι R (hs (GaloisComparison.qq F P) (sI A P hP)) φ :=
    fun P hP o φ hφ => by
      have o₀ : Off B₀ P := fun p hp => o p (by simp [B, hp])
      have ow : Off Bw P := fun p hp => o p (by simp [B, hp])
      have o₃ : Off B₃ P := fun p hp => o p (by simp [B, hp])
      obtain ⟨sp, hc⟩ := hB₀ P hP o₀
      exact CuspidalCongruenceTransfer.frob_cg I hKF ι R π A P hP sp hRb.hom
        (fun g hg => hN g ⟨hg.2, hB₃ P hP o₃ hg.1⟩) (hBw P hP ow) hc φ hφ
  obtain ⟨π', rfl⟩ := BaseChangeCuspidality.cuspidal_of_congruent_irreducible ι A R rA cA (hcR.mono (Gal_anti hKF))
    (fun a ha b hb => hRb.hom a (Gal_anti hKF ha) b (Gal_anti hKF hb)) hIrr ⟨B, fun P hP o _ => loc1 P hP o⟩
  have uπ : π'.Unitary := uA _ (Multiset.mem_singleton_self _)
  have parC : ∀ w, π'.parC w = {(1, 0), (-1, 0)} := fun w => by simpa [TotallyRealFunctoriality.coI] using cA w
  have prπ : ∀ᶠ v in cofinite, (RamanujanSelberg.satR π' v).prod = 1 := pr.mono fun v h => by rwa [TotallyRealModularity.Bx.satI_singleton₂] at h
  have cc : π'.IsCC (Hecke.one F) := hCC F 2 π' two_pos uπ prπ
  have w0' : W0 π' := ⟨uπ, parC, cc⟩
  have rw' := (hX K F hKF (.inr ‹_›) (.inr ‹_›) _ _ u₀ uA).1 wb
  have last : ∀ P hP, ∀ g ∈ WeilDeligneTheory.WW F P, Z.tr π' P hP g = Z.tr π P hP g := fun P hP g hg => by
    have := congrFun (rw' P hP) g
    have e2 : WeilDeligneTheory.restrictConjCharacter (PolarisedDeformation.pt F P hP).W 1 (LocalLanglandsCorrespondence.wI (PolarisedDeformation.pt K P hP) {cf π two_pos}) g =
        LocalLanglandsCorrespondence.wI (PolarisedDeformation.pt K P hP) {cf π two_pos} g := by
      have hg' : g ∈ (PolarisedDeformation.pt F P hP).W := hg
      simp [WeilDeligneTheory.restrictConjCharacter, WeilDeligneTheory.subgroupExtendByZero₃, hg']
    exact this.trans e2
  have sph : ∀ P : Ideal Zb, P.IsMaximal → Off S P → PolarisedDeformation.Sph π' P := fun P hP o => by
    obtain ⟨hP', s⟩ := hS P hP o
    have x := (hE K F hKF _ _ u₀ uA r₀ wb P hP).1 (AutomorphicTensorProduct.isobaric_spherical_singleton_iff.2 s)
    exact ⟨hP, AutomorphicTensorProduct.isobaric_spherical_singleton_iff.1 x⟩
  have iw : ∀ P ∈ {P : Ideal Zb | P.IsMaximal ∧ ¬ Off S P}, PolarisedDeformation.HasIwahoriFixedVector π' P := fun P hPU => by
    obtain ⟨hP, hO⟩ := hPU
    exact (hL F π' w0' P hP fun τ hτ => by
      have hτW : τ ∈ WeilDeligneTheory.WW F P := ((hA F π' cc).1 P hP).2.2.2 hτ
      rw [last P hP τ hτW]
      exact hKl P hP τ ⟨hτ.1, Gal_anti hKF hτ.2⟩ (hSN P hP hO hτ)).1
  have same : ∀ P hP, Off S P → AutomorphyLiftingStatement.loc K P ≤ Gal F → TotallyRealModularity.hp2 π' P hP = TotallyRealModularity.hp2 π P hP := fun P hP oS hloc => by
    have := hP
    have q : GaloisComparison.qq F P = GaloisComparison.qq K P := PolarisedDeformation.hi.qq_eq_of_loc_le_gal hKF hloc
    obtain ⟨hP', s⟩ := hS P hP oS
    have e := ((hE K F hKF _ _ u₀ uA r₀ wb P hP).2 hloc).2 (AutomorphicTensorProduct.isobaric_spherical_singleton_iff.2 s)
    rw [← BaseChangeFrobenius.hp2_eq π', ← BaseChangeFrobenius.hp2_eq π, q, e]
  refine ⟨π', B.filter (· ∉ T₁), fun p hp => (Finset.mem_filter.1 hp).2,
    ⟨w0', fun P hP nU => sph P hP (by_contra fun h => nU ⟨hP, h⟩), iw⟩, fun P hP c φ hφ => ?_, same⟩
  by_cases o : Off T₁ P
  · have oB : Off B P := fun p hp pp => by
      by_cases m : p ∈ T₁
      · exact o p m pp
      · exact c.1 p (Finset.mem_filter.2 ⟨hp, m⟩) pp
    have h := loc1 P hP oB φ hφ
    rwa [BaseChangeFrobenius.hp2_eq] at h
  · obtain ⟨oS, hloc, hc⟩ := hT₁ P hP o
    have := hP
    have q : GaloisComparison.qq F P = GaloisComparison.qq K P := PolarisedDeformation.hi.qq_eq_of_loc_le_gal hKF hloc
    have hK : IsFrob K P φ := ⟨Gal_anti hKF hφ.1, fun x => by
      change φ • x - x ^ GaloisComparison.qq K P ∈ P
      rw [← q]
      exact hφ.2 x⟩
    obtain ⟨H, h1, h2⟩ := hc φ hK
    exact ⟨H, by rw [h1, same P hP oS hloc], h2⟩
theorem Q.bcB (I : AutomorphicTensorProduct.In) (S : AutomorphicRepresentationsGL.SupercuspidalCorrespondenceExists) (C : TotallyRealAndCMFunctoriality.FunctorialityTheorems) (bw : TotallyRealFunctoriality.WeakBaseChangeRealOrCM) (x2 : TotallyRealFunctoriality.X2) (_tb : TotallyRealModularity.BaseChangeInductionTraces) (w0 : WeightZeroOrTowerImplication)
    (wt : WtC) (ex : SphericalBaseChangeExactCM) : Q.BcB :=
  Q.baseChange_via_residual_lift I bw x2 TotallyRealModularity.cc w0 wt ex (Z.localParameterDetOne_of S) (Z.inertiaTrivialSphericalOrSteinberg_of S C Z.psU)
end ModularityOverCMFields
end
end
section
namespace ModularityOverCMFields
open CyclicBaseChange.T (op)
theorem Q.galK (h : Q.GaloisRepOverBaseField) : Q.GalK := Q.galKOf h
  (Q.bcB op.core.gl op.op4.op3.supercuspidalCorrespondenceExists_holds LocalLanglandsCorrespondence.Top.theoremC op.bcW op.op4.op3.X2' TotallyRealModularity.baseChangeInductionTraces_holds ModularityAssembly.w0 ModularityAssembly.wt ModularityAssembly.ex)
  L.fldL L.genOf L.decomposedGenericPrimeAvoidsFinite_holds imIrr (Z.localParameterDetOne_of op.op4.op3.supercuspidalCorrespondenceExists_holds) HilbertGaloisRepresentation.patchG TotallyRealModularity.chebotarevDegreeOne_holds
theorem galCMOf (h : Q.GaloisRepOverBaseField) : GaloisRepWeightZeroCMField := Q.trQ TotallyRealModularity.dn RamanujanSelberg.tr RamanujanSelberg.halfIntegralExponentsVanish_holds TotallyRealModularity.cc TotallyRealModularity.FontaineLaffaille.localCrystallineLiftSplit_holds TotallyRealModularity.mdlEx (Q.galK h)
theorem Q.resB' : Q.ResidualHypothesesHold := Q.residualHypotheses_of_imageIrreducible imIrr
end ModularityOverCMFields
end
section
namespace ModularityOverCMFields
open CyclicBaseChange.T (op)
open Z Zz in
theorem fieldExtensionStatement_of_localGlobalPower (g : LGp) : ZEm :=
  have S := op.op4.op3.supercuspidalCorrespondenceExists_holds
  have hA : LocalParameterDetOne₂ := localParameterDetOne_of S
  have hB : InertiaTrivialSphericalOrSteinberg := inertiaTrivialSphericalOrSteinberg_of S LocalLanglandsCorrespondence.Top.theoremC psU
  eigenvalues_nonintegral_j (kummer_reduction kg (kHOf_holds kg ki) kummerTwoPowerRootMoved_holds ra rb rc chb) chb iota TotallyRealModularity.oddOrderPrimesChebotarev_holds (unitaryGenericParameterEigenvalue_of S op.op4.op3.op2.smF)
    (zCmOf_holds g TotallyRealModularity.gm imIrr hA hB (fldZOf LocalLanglandsCorrespondence.Top.coh TotallyRealModularity.totallyRealFieldWithFrobeniusPower_holds genericTorsionForLargePrimes_holds imOf)
      (baseChangeCMReduction_of_In op.core.gl op.bcW op.op4.op3.X2' TotallyRealModularity.baseChangeInductionTraces_holds ModularityAssembly.cusp TotallyRealModularity.cc ModularityAssembly.w0 ModularityAssembly.wt ModularityAssembly.ex hA hB))
theorem finalL (h : ModularityLiftingOnePlaceBound) (g : LGp) : EllipticLocalGlobalCompatibility :=
  localGlobalCompatibilityOfInputs_holds₃ op.core.gl op.op4.op3.supercuspidalCorrespondenceExists_holds op.op4.op3.recT op.op4.op3.X2' (modularity_of_liftingOnePlaceBound h g) bigImageTrichotomyCM_holds TotallyRealModularity.mulZ (Zz.notAbZ ModularityAssembly.w0) (fieldExtensionStatement_of_localGlobalPower g)
    TotallyRealModularity.totallyRealFieldWithFrobeniusPower_holds TotallyRealModularity.potentiallyGoodReduction_holds
open Z Zz in
theorem finalC (h : ModularityLiftingOnePlaceBound) (g : LGp) : FunctionalEquationWithConductor₂ :=
  have S := op.op4.op3.supercuspidalCorrespondenceExists_holds
  conductor_away_two_three_cm_field RamanujanSelberg.parU S op.core.gl op.op4.op3.recT op.op4.op3.X2' (modularity_of_liftingOnePlaceBound h g)
    (locZcOf op.core.gl S op.op4.op3.recT op.op4.op3.X2' (modularity_of_liftingOnePlaceBound h g) TotallyRealModularity.totallyRealFieldWithFrobeniusPower_holds TotallyRealModularity.potentiallyGoodReduction_holds TotallyRealModularity.neronOggShafarevichPotentiallyGood_holds)
    (locMcOf (modularity_of_liftingOnePlaceBound h g) bigImageTrichotomyCM_holds TotallyRealModularity.mulZ (notAbZ ModularityAssembly.w0) (fieldExtensionStatement_of_localGlobalPower g) (finMOf S op.op4.op3.op2.smF (localParameterDetOne_of S) TotallyRealModularity.mulZ))
    (notAbZ ModularityAssembly.w0) (fieldExtensionStatement_of_localGlobalPower g) bigImageTrichotomyCM_holds TotallyRealModularity.mulZ TotallyRealModularity.totallyRealFieldWithFrobeniusPower_holds TotallyRealModularity.potentiallyGoodReduction_holds TotallyRealModularity.neronOggShafarevichPotentiallyGood_holds
end ModularityOverCMFields
end
