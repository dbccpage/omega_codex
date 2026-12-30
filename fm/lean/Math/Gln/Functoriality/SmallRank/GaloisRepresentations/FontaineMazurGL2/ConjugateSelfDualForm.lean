import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurGL2.PrimeFieldRepresentation
import Gln.Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.GoodModels
import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingEveryRank.FrobeniusData
import Gln.Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.SmoothingAverages
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial Filter
open AutomorphicRepresentationsGL (Cusp)
open PolarisedDeformation (pt Sph UnramifiedWithFrobeniusCharpoly IsUnitaryConjSelfDual)
open EllipticTateModule (IsEllipticCurveOver GoodAt Tate du md)
open AutomorphicTensorProduct (Isob cf WBC)
set_option linter.unusedSectionVars false
noncomputable section
namespace TotallyRealModularity.PrimeFieldRepresentation
variable {l : ℕ} [Fact l.Prime]

theorem hp_hp2 {K : Fld} [NumberField K] (π : Cusp K (Fin 2)) (P : Ideal Zb) (hP : P.IsMaximal) :
    AutomorphyLifting.E.hp π (AutomorphyLifting.E.hf 2) P hP = hp2 π P hP := by
  have e : ((GaloisComparison.qq K P : ℂ)) ^ (((AutomorphyLifting.E.hf 2 : ℤ) : ℂ) / 2) = ((√(GaloisComparison.qq K P) : ℝ) : ℂ) := by
    rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow (by positivity)]
    simp [AutomorphyLifting.E.hf]
  simp only [AutomorphyLifting.E.hp, hp2, e]

theorem tr_inv2 {A : Type} [CommRing A] (M : GL (Fin 2) A) {e : A} (h : e * M.val.det = 1) :
    (M⁻¹).val.trace = e * M.val.trace := by
  have a : M.val.adjugate * M.val = M.val.det • 1 := Matrix.adjugate_mul _
  have b : M.val * (M⁻¹).val = 1 := by rw [← Units.val_mul]; simp
  have c : (M⁻¹).val = e • M.val.adjugate := by
    calc (M⁻¹).val = (e * M.val.det) • (M⁻¹).val := by rw [h, one_smul]
      _ = e • ((M.val.adjugate * M.val) * (M⁻¹).val) := by rw [a]; simp [smul_smul]
      _ = e • M.val.adjugate := by rw [Matrix.mul_assoc, b, Matrix.mul_one]
  rw [c, Matrix.trace_smul, Matrix.adjugate_fin_two, Matrix.trace_fin_two, Matrix.trace_fin_two]
  simp [add_comm]

theorem pol_gen {K L : Fld} (hle : K ≤ L) (kp : PolarisedDeformation.kp L = K) {R : Rep 2 (Ol l)} (hR : IsHom (Gal K) R)
    (hd : ∀ g ∈ Gal K, eps l g * (gen R g).val.det = 1) : PolarisedDeformation.Pol (PolarisedDeformation.kp L) L (eps l) (gen R) := by
  intro s hs _ g hg
  rw [kp] at hs
  have gK := Gal_anti hle hg
  have hT : IsHom (Gal K) (gen R) := PolarisedDeformation.hu.hom_gen hR
  have e1 : (gen R (s * g * s⁻¹)).val.trace = (gen R g).val.trace := by
    rw [hT _ (mul_mem hs gK) _ (inv_mem hs), hT _ hs _ gK, SmoothingRotationAverages.hom_inv hT hs, Units.val_mul, Units.val_mul,
      Matrix.trace_units_conj]
  rw [e1, SmoothingRotationAverages.hom_inv hT gK, tr_inv2 _ (hd g gK)]
  simp

theorem aut (mf : ModularityTotallyRealSubfields) (bx : BcX) (cu : CuspCM) (hS : BaseChangeAndInduction.UnitaryIsobaricStrongMultiplicityOne) (gl : BaseChangeAndInduction.Glob) {K L : Fld} [NumberField K]
    [IsTotallyReal K] [NumberField L] [IsCMField L] (h : K ≤ L) (cm : PolarisedDeformation.CM (PolarisedDeformation.kp L) L) (kp : PolarisedDeformation.kp L = K)
    {A : WeierstrassCurve Qb} (oA : IsEllipticCurveOver K A) {e} {ρ : Rep 2 ℤ_[l]} (T : Tate K A e ρ) (ι : Ql l ≃+* ℂ)
    (irr : Irr (Gal L) (red (du ρ))) : ∃ π : Cusp L (Fin 2), IsUnitaryConjSelfDual π ∧ π.IsRegularAlgebraic ∧ AutomorphyLifting.E.IsAttachedHalfExponent π ι (AutomorphyLifting.E.hf 2) (du ρ) := by
  obtain ⟨π₀, w₀, h₀⟩ := SolubleFieldChebotarev.form (l := l) mf gm oA
  obtain ⟨B₂, hB₂⟩ := (EllipticTateModule.L.goodReductionBasics₂ K A oA).1
  have hR := (((EllipticTateModule.L.existenceProperty K A oA).2.2.2.2 l).2 e ρ T).2.1
  have lp : l.Prime := Fact.out
  have fr : ∀ P hP, Off (insert l B₂) P → Sph π₀ P ∧ UnramifiedWithFrobeniusCharpoly ι K P (du ρ) (hp2 π₀ P hP) := fun P hP o => by
    obtain ⟨o1, o2⟩ := ModularityQuadraticParameters.not_mem_and_off_of_off_insert lp o
    obtain ⟨a, b⟩ := h₀ P hP (hB₂ P hP o2)
    exact ⟨a, b e ρ ι T o1⟩
  have rep : IsRep (Gal L) (du ρ) := ⟨fun a ha b hb => hR.1 a (Gal_anti h ha) b (Gal_anti h hb),
    hR.2.mono (Gal_anti h)⟩
  obtain ⟨A', uA, rA, tA, wA, cA, sA⟩ := bx K L h π₀ w₀.1
  obtain ⟨π, rfl⟩ := cu l L ι A' (du ρ) uA rA cA rep irr ⟨insert l B₂, fun P hP o d => by
    obtain ⟨a, u, f⟩ := fr P hP o
    have e1 := (sA P hP a (inf_le_left.trans d)).2
    have q : GaloisComparison.qq L P = GaloisComparison.qq K P := PolarisedDeformation.mh1.residueCard_eq_of_split₂ h hP (inf_le_left.trans d)
    refine ⟨fun g hg => u g ⟨hg.1, Gal_anti h hg.2⟩, fun φ hφ => ?_⟩
    rw [e1, q]
    exact f φ ⟨Gal_anti h hφ.1, fun x => by
      have := hφ.2 x
      rwa [show Nat.card (𝓞 ↥L ⧸ Ideal.under (𝓞 ↥L) P) = GaloisComparison.qq K P from q] at this⟩⟩
  have uπ : π.Unitary := uA _ (Multiset.mem_singleton_self _)
  obtain ⟨B₄, hB₄⟩ := SolubleFieldChebotarev.up h wA ι hR
  obtain ⟨B₅, hB₅⟩ := UnitarySimilitudeShimura.FromSplitPrimes.off_of_finite (k := L) (Filter.eventually_cofinite.1 (BaseChangeAndInduction.SupportCharacterSeparation.sph_ae gl π two_pos))
  have att : AutomorphyLifting.E.IsAttachedHalfExponent π ι (AutomorphyLifting.E.hf 2) (du ρ) := ⟨rep, insert l B₂ ∪ (B₄ ∪ B₅), fun P hP o => by
    obtain ⟨o1, o2⟩ := ModularityQuadraticParameters.off_union o
    obtain ⟨o2, o3⟩ := ModularityQuadraticParameters.off_union o2
    obtain ⟨a, u, f⟩ := fr P hP o1
    rw [hp_hp2]
    exact ⟨⟨hP, not_not.1 (hB₅ P hP o3)⟩, fun g hg => u g ⟨hg.1, Gal_anti h hg.2⟩, hB₄ P hP o2 ⟨u, f⟩⟩⟩
  have dt : ∀ g ∈ Gal K, eps l g * (gen (du ρ) g).val.det = 1 := fun g hg => by
    have h1 : eps l g = EllipticTateModule.SolubleExtensionBadPlaces.cO l (EllipticTateModule.ez l g : ℤ_[l]) := rfl
    have h2 := EllipticTateModule.L.tateDeterminantCyclotomic_holds l K A e ρ oA T g hg
    rw [EllipticTateModule.SolubleExtensionBadPlaces.det_gen_dual, h1, ← map_mul]
    show EllipticTateModule.SolubleExtensionBadPlaces.cO l ((cyclotomicCharacter Qb l g.toRingEquiv : ℤ_[l]ˣ) * _) = 1
    rw [← h2, ← Matrix.det_mul, ← Units.val_mul, mul_inv_cancel]; simp
  refine ⟨π, AutomorphyLifting.E.HalfExponentFrobenius.conjSelfDual_of_isAttachedHalfExponent hS gl cm two_pos uπ rep (pol_gen h kp hR.1 dt) att, ⟨0, fun τ => ⟨fun _ _ _ => le_rfl, ?_⟩⟩, att⟩
  have := WeierstrassTwists.inf_A _ cA τ
  simp only [Multiset.singleton_bind] at this
  have u : (Finset.univ : Finset (Fin 2)).val = {0, 1} := rfl
  show π.inf τ = _
  rw [show π.inf τ = {1 / 2, -1 / 2} from this, u]
  simp [AutomorphicRepresentationsGL.rhoB]
  norm_num
  exact Multiset.pair_comm _ _
end TotallyRealModularity.PrimeFieldRepresentation
end
end
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial Filter
open AutomorphicRepresentationsGL (Cusp)
open PolarisedDeformation (pt Sph UnramifiedWithFrobeniusCharpoly IsUnitaryConjSelfDual)
open EllipticTateModule (IsOpenKernelHom IsEllipticCurveOver GoodAt Tate du md E₁ IsComplexConjugation₄ tf TorIso SplC)
open TotallyRealModularity.G (HasLargeImage₂ LargeResidualData entriesInPrimeField ek ResidualPotentialAutomorphy PotAutomorphyPrimeFieldImplication LgK IntersectionSolubleTotallyReal)
set_option linter.unusedSectionVars false
noncomputable section
open TotallyRealModularity.PrimeFieldRepresentation
namespace TotallyRealModularity.G
theorem residual_potential_automorphy_primeField_implication (hS : BaseChangeAndInduction.UnitaryIsobaricStrongMultiplicityOne) (gl : BaseChangeAndInduction.Glob) : PotAutomorphyPrimeFieldImplication := by
  intro ym mf kp sk se ch bx cu l _ F X ι ρb k₀ Y hl tF fX gX rs dt
  have lp : l.Prime := Fact.out
  have l2 : l ≠ 2 := by omega
  have fF := tF.1
  obtain ⟨r, fz, dr, hρ⟩ := ex_r rs dt
  have sT := (se l F l2 tF).1
  obtain ⟨hr, Nr, fNr, kr⟩ := id fz
  obtain ⟨V, fV, le, nV, -⟩ := exists_normal' (fd_sup (fd_sup fX fF) (fd_sup sT.2.1 fNr))
  have FV : F ≤ V := (le_sup_right.trans le_sup_left).trans le
  have XV : X ≤ V := (le_sup_left.trans le_sup_left).trans le
  have TV : tf F E₁ l ≤ V := (le_sup_left.trans le_sup_right).trans le
  have kV : ∀ g ∈ Gal V, r g = 1 := fun g hg =>
    kr g ⟨Gal_anti FV hg, Gal_anti ((le_sup_right.trans le_sup_right).trans le) hg⟩
  obtain ⟨S, aS, cS⟩ := SolubleFieldChebotarev.exT ch (insert l (insert 2 ∅)) hr le_rfl FV TV fV kV
  obtain ⟨l₀, hl₀, h5, hne⟩ : ∃ l₀ : ℕ, Fact l₀.Prime ∧ 5 < l₀ ∧ l₀ ≠ l := by
    by_cases h : l = 7
    · exact ⟨11, ⟨by norm_num⟩, by norm_num, by omega⟩
    · exact ⟨7, ⟨by norm_num⟩, by norm_num, fun e => h e.symm⟩
  have oF := EllipticTateModule.TeichmullerQuadraticTwisting.ovr F
  obtain ⟨e₀, ρ₀, T₀⟩ := ((EllipticTateModule.L.existenceProperty F E₁ oF).2.2.2.2 l₀).1
  obtain ⟨F', A, hF', tF', oA, hP', -, iA⟩ := ym l₀ l F E₁ e₀ ρ₀ r S (fun _ => E₁) tF oF h5 (by omega) hne T₀ fz dr
    fun P hP => by
      have a := aS P hP
      obtain ⟨φ, f, c, hc, c1, c2⟩ := a.fr
      obtain ⟨o1, o2⟩ := ModularityQuadraticParameters.not_mem_and_off_of_off_insert lp a.off
      have o3 : (2 : Zb) ∉ P := by simpa using (ModularityQuadraticParameters.not_mem_and_off_of_off_insert Nat.prime_two o2).1
      exact ⟨a.max, oF, EllipticTateModule.TeichmullerQuadraticTwisting.good F a.max o3, .inl rfl, (se l F l2 tF).2 r P φ c fz dr a.max o1 o3
        (fun g hg => kV g (a.ine hg.1)) f hc c1 c2⟩
  obtain ⟨K', gK', lK', tK', -, dK'⟩ := SolubleFieldChebotarev.core (l := l) hF' tF'
  have gFF : GalOver F F := ⟨le_rfl, fun g hg h hh => mul_mem (mul_mem hg hh) (inv_mem hg)⟩
  obtain ⟨K, E₀, gK, lK, bs, dL⟩ := exists_galois_field_split_quadratic_compositum (S := S) tK' gK' fun P hP => ⟨(aS P hP).max, dK' P fun x hx y hy =>
    (hP' P hP x hx).1 ⟨hy, SolubleFieldChebotarev.dec_smul gFF hx (aS P hP).dec hy⟩⟩
  have iq : ImaginaryQuadratic E₀ := by
    obtain ⟨d, δ, a, b, c⟩ := bs.2.1
    exact ⟨d, δ, by omega, b, c⟩
  have tK := bs.1
  have nK : NumberField K := { to_finiteDimensional := tK.1 }
  have := tK.2
  have fL : FiniteDimensional ℚ ↥(K ⊔ E₀) := fd_sup tK.1 iq.fd
  have nL : NumberField (K ⊔ E₀ : Fld) := { to_finiteDimensional := fL }
  have cL : IsCMField (K ⊔ E₀ : Fld) := (AutomorphicRepresentationsGL.La.plus_sup tK iq).2
  have gL : GalOver F (K ⊔ E₀) := ⟨gK.1.trans le_sup_left, fun g hg h hh => mem_Gal_sup.2
    ⟨gK.2 g hg h (mem_Gal_sup.1 hh).1, by simpa using iq.conj g⁻¹ (mem_Gal_sup.1 hh).2⟩⟩
  have FL := gL.1
  have cl : ∀ g ∈ Gal F, SolubleFieldChebotarev.ActsOnTorsionAsOneOrComplexConj (tf F E₁ l) r g → ∃ h ∈ Gal (K ⊔ E₀), h⁻¹ * g ∈ Gal X := fun g a b => by
    obtain ⟨P, hP, φ, d, m⟩ := cS g a b
    exact ⟨φ, dL P hP d, Gal_anti XV m⟩
  obtain ⟨c₀, hc₀⟩ : ∃ c, IsComplexConjugation₄ c := by
    obtain ⟨c, φ, hc⟩ := AutomorphicRepresentationsGL.La.exists_complexConjugation₂
    exact ⟨c, φ, hc⟩
  have cF : c₀ ∈ Gal F := PolarisedDeformation.hf.tr_conj tF hc₀
  obtain ⟨φ₀, φL, φr⟩ : ∃ φ ∈ Gal (K ⊔ E₀), φ ∈ Gal F ∧ ρb φ = ρb c₀ := by
    obtain ⟨P, hP, φ, d, m⟩ := cS c₀ cF ⟨c₀, .inr hc₀, by simp, rfl⟩
    have φF := (aS P hP).dec d
    have e : r c₀ = r φ := by
      have := hr φ φF _ (Gal_anti FV m)
      rw [mul_inv_cancel_left, kV _ m, mul_one] at this
      exact this
    exact ⟨φ, dL P hP d, φF, by rw [hρ φ φF, hρ c₀ cF, e]⟩
  have lgL : HasLargeImage₂ (Gal (K ⊔ E₀)) ρb k₀ Y := (kp l F ρb k₀ Y (by omega) fF rs.fz rs.lg).2.2.1 _ gL
    ⟨φ₀, φL, fun z => by rw [φr.2]; exact not_scalar l2 rs.fz.1 hc₀ cF (dt c₀ cF) z⟩
  have fzL : IsOpenKernelHom (Gal (K ⊔ E₀)) ρb := ⟨fun a ha b hb => rs.fz.1 a (Gal_anti FL ha) b (Gal_anti FL hb),
    let ⟨N, fN, hN⟩ := rs.fz.2; ⟨N, fN, fun g hg => hN g ⟨Gal_anti FL hg.1, hg.2⟩⟩⟩
  have irL := (kp l _ ρb k₀ Y (by omega) fL fzL lgL).1.1
  obtain ⟨B, b1, b2, b3, b4, b5⟩ := sk l F (tf F E₁ l) (K ⊔ E₀) X ρb k₀ Y (by omega) tF sT fL fX gL gX rs.fz rs.lg lgL
    (fun g hg e => cl g (Gal_anti sT.1 hg) ⟨1, .inl rfl, by simpa using hg, by
      have a : mp l (it (r g)) = mp l (it 1) := by
        have := hρ g (Gal_anti sT.1 hg)
        rw [e] at this
        rw [invTranspose_one, map_one]
        have h2 : Y⁻¹ * 1 * Y = mp l (it (r g)) := by rw [this]; group
        rw [← h2]; group
      rw [eq_of_invTranspose_eq (mp_inj a), SmoothingRotationAverages.hom_one hr]⟩)
    fun c hc => cl c (PolarisedDeformation.hf.tr_conj tF hc) ⟨c, .inr hc, by simp, rfl⟩
  have FK : F' ≤ K := lK'.trans lK
  have oK : IsEllipticCurveOver K A := EllipticTateModule.SolubleExtensionBadPlaces.isEllipticCurveOver_mono FK tK.1 oA
  obtain ⟨e, ρ, hT⟩ := ((EllipticTateModule.L.existenceProperty F' A oA).2.2.2.2 l).1
  have iso : Iso (Gal (K ⊔ E₀)) ρb (red (du ρ)) := iso_red (fun g hg => hρ g (Gal_anti FL hg))
    ((iA e ρ hT).mono (Gal_anti (FK.trans le_sup_left)))
  obtain ⟨π, c, ra, at'⟩ := aut mf bx cu hS gl (le_sup_left : K ≤ K ⊔ E₀) bs.2.2.1.1 bs.2.2.2 oK
    (⟨hT.1, fun g hg => hT.2 g (Gal_anti FK hg)⟩ : Tate K A e ρ) ι (AutomorphicRepresentationsGL.PotentialAutomorphySpecializations.irr_iso iso irL)
  exact ⟨K, E₀, _, nL, cL, rfl, gK, tK, iq, lgL, ⟨π, du ρ, c, ra, at', iso⟩, B, b1, b2,
    bs.2.2.2 ▸ PolarisedDeformation.hf.totallyReal_le_maximalRealSubfield b2 b3, b4, b5⟩
end TotallyRealModularity.G
end
end
