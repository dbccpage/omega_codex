import Gln.Functoriality.SmallRank.Statements.GaloisRepresentations.Polarisable
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspFormVectors.UnitaryHeckeCharacter
import Gln.Functoriality.SmallRank.Assembly.CuspForms.FunctionsAndRepresentations
import Gln.Functoriality.SmallRank.Statements.CuspForms.Converses
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspidalBasics.CentralCharacter
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.RealStandardModules
import Gln.Functoriality.SmallRank.GaloisRepresentations.Patching.Statement
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspFormVectors.LocalHeckeOperators
import Gln.Functoriality.SmallRank.GaloisRepresentations.Patching.RamifiedCharacter
import Gln.Functoriality.SmallRank.GaloisRepresentations.ConjugateSelfDual.ModelOverSubfield
import Gln.Functoriality.SmallRank.AutomorphicForms.QuadraticInduction.BiquadraticEulerPolynomials
import Gln.Functoriality.SmallRank.ClassFieldTheory.CMHeckeCharacters.NormOneCorrection
import Gln.Functoriality.SmallRank.AutomorphicForms.IsobaricTwists.Ramanujan
import Gln.Functoriality.SmallRank.ClassFieldTheory.CyclicExtensions.GrunwaldPrimeDegree
section
open NumberField IsDedekindDomain Filter Matrix
open NumberField.InfinitePlace.Completion
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace UnitaryTraceFormula
namespace GaloisRepBaseChangeInduction
open AutomorphicRepresentationsGL (Hecke IdeleGroup₃ RP adelicDet scA localIdeleEmbedding₂ jR finitePlaceEmbeddingGL)
open RamanujanSelberg (G blockScalarDiagonal KO finitePlaceEmbedding)
variable {K : Type} [Field K] [NumberField K]
theorem scalar_det_eq_self_rank_one (g : G K 1) : blockScalarDiagonal 1 (GeneralLinearGroup.det g) = g := by
  apply Units.ext
  ext i j
  obtain rfl : i = 0 := Subsingleton.elim _ _
  obtain rfl : j = 0 := Subsingleton.elim _ _
  simp [RamanujanSelberg.blockScalarDiagonal, GeneralLinearGroup.val_det_apply]
theorem mul_rel {χ : G K 1 → ℂ} (h : RamanujanSelberg.IsCuspForm χ) : χ 1 ≠ 0 ∧ ∀ g g', χ (g * g') * χ 1 = χ g * χ g' := by
  have key : ∀ g, ∃ c : ℂ, ∀ g', χ (g * g') = c * χ g' := fun g => by
    obtain ⟨c, hc⟩ := h.cen (GeneralLinearGroup.det g)
    exact ⟨c, fun g' => by rw [← hc, scalar_det_eq_self_rank_one]⟩
  obtain ⟨a, ha⟩ : ∃ a, χ a ≠ 0 := by
    by_contra hn
    exact h.ne (funext fun a => not_not.1 (fun e => hn ⟨a, e⟩))
  have h1 : χ 1 ≠ 0 := fun e => by
    obtain ⟨c, hc⟩ := key a
    exact ha (by simpa [e] using hc 1)
  refine ⟨h1, fun g g' => ?_⟩
  obtain ⟨c, hc⟩ := key g
  have := hc 1
  rw [mul_one] at this
  rw [hc, this]; ring
theorem hecke_of {χ : G K 1 → ℂ} (h : RamanujanSelberg.IsCuspForm χ) : ∃ ω : Hecke K, (∀ x, ‖(ω.χ x : ℂ)‖ = 1) ∧
    (∀ (w : RP K) (s : ℂ), (∀ g, χ (g * RamanujanSelberg.infinitePlaceEmbedding w.1 (ringEquivRealOfIsReal w.2) (-1)) = s * χ g) → ((ω.re w (-1) : ℂˣ) : ℂ) = s) ∧
    ∀ (v : RamanujanSelberg.Pl K) (c : ℂ), RamanujanSelberg.Sat v χ {c} → ω.Unr v ∧ ((ω.loc v (SymplecticTransfer.unif v) : ℂˣ) : ℂ) = c := by
  obtain ⟨e, he⟩ := RamanujanSelberg.exists_adelicModelComparison K 1
  obtain ⟨h1, hm⟩ := mul_rel h
  let c : IdeleGroup₃ K → ℂ := fun x => χ (e.symm (scA x)) / χ 1
  have cc : Continuous c := ((h.cont.comp (e.symm.continuous.comp AutomorphicRepresentationsGL.continuous_adelicScalar))).div_const _
  have cm : ∀ x y, c (x * y) = c x * c y := fun x y => by
    simp only [c, AutomorphicRepresentationsGL.adelicScalar_mul, map_mul]
    field_simp
    rw [hm]
  have cr : ∀ a, c (AutomorphicRepresentationsGL.principalIdele₂ K a) = 1 := fun a => by
    have e1 : e.symm (scA (AutomorphicRepresentationsGL.principalIdele₂ K a)) = GeneralLinearGroup.map (algebraMap K (RamanujanSelberg.Ad K)) (GeneralLinearGroup.scalar (Fin 1) a) := by
      rw [AutomorphicRepresentationsGL.adelicScalar_principalIdele, ← RamanujanSelberg.AdelicModelIsomorphism.e_rat he, e.symm_apply_apply]
    have e2 := h.inv (GeneralLinearGroup.scalar (Fin 1) a) 1
    rw [mul_one] at e2
    simp only [c, e1, e2]
    exact div_self h1
  let ω : Hecke K := Hecke.mk' c cc cm cr
  have hv : ∀ g, ((ω.χ (adelicDet (e g)) : ℂˣ) : ℂ) = χ g / χ 1 := fun g => by
    show c _ = _
    simp only [c, AutomorphicRepresentationsGL.adelicScalar_adelicDet, e.symm_apply_apply]
  refine ⟨ω, ?_, fun w s hs => ?_, fun v c hS => ?_⟩
  · intro x
    obtain ⟨g, rfl⟩ : ∃ g, x = adelicDet (e g) := ⟨e.symm (scA x), by simp [AutomorphicRepresentationsGL.adelicDet_adelicScalar_fin_one]⟩
    rw [hv]
    obtain ⟨c', hc⟩ := h.cen (GeneralLinearGroup.det g)
    have n := RamanujanSelberg.FiniteInfinitePlaceEmbedding.cen_norm h _ c' hc
    have e1 := hc 1
    rw [scalar_det_eq_self_rank_one, mul_one] at e1
    rw [e1, mul_div_assoc, div_self h1, mul_one]
    exact n
  · have e1 : ω.re w (-1) = ω.χ (adelicDet (e (RamanujanSelberg.infinitePlaceEmbedding w.1 (ringEquivRealOfIsReal w.2) (-1)))) := by
      rw [RamanujanSelberg.AdelicModelIsomorphism.e_re he]
      show ω.χ (((Pi.mulSingle w (-1) : RP K → ℝˣ), 1), 1) = _
      refine congrArg _ (Prod.ext (Prod.ext (funext fun w' => ?_) (by simp [adelicDet, jR]; rfl)) (by simp [adelicDet, jR]))
      by_cases c : w' = w
      · subst c
        simp [adelicDet, jR]
        exact Units.ext (by simp [GeneralLinearGroup.val_det_apply, Matrix.det_fin_one])
      · simp [adelicDet, jR, c]
    have e2 := hs 1
    rw [one_mul] at e2
    rw [e1, hv, e2, mul_div_assoc, div_self h1, mul_one]
  · obtain ⟨-, hK, hk⟩ := hS
    have hw : ∀ y : (AdelicSymplecticBasics.Fv K v)ˣ, ((ω.χ (localIdeleEmbedding₂ v y) : ℂˣ) : ℂ) = χ (finitePlaceEmbedding v (blockScalarDiagonal 1 y)) / χ 1 := fun y => by
      rw [← hv, RamanujanSelberg.AdelicModelIsomorphism.e_fin he, AutomorphicRepresentationsGL.Loc.adelicDet_finiteEmbedding, RamanujanSelberg.CuspFormWellDefinedness.det_blockScalarDiagonal_rankOne]
    refine ⟨fun u hu => Units.ext ?_, ?_⟩
    · rw [Hecke.loc_apply, hw]
      have hmem : blockScalarDiagonal 1 u ∈ KO v 1 := by
        rw [RamanujanSelberg.HeckeCosetSatake.integralGeneralLinearAt_eq_integralGL]
        refine SymplecticTransfer.mem_integralGL_iff_norm_det.2 ⟨fun a b => ?_, ?_⟩
        · obtain rfl : a = 0 := Subsingleton.elim _ _
          obtain rfl : b = 0 := Subsingleton.elim _ _
          simpa [RamanujanSelberg.blockScalarDiagonal] using hu.le
        · simpa [RamanujanSelberg.blockScalarDiagonal] using hu
      have e3 := hK _ hmem 1
      rw [one_mul] at e3
      rw [e3, div_self h1]; rfl
    · have hU : RamanujanSelberg.Unif v (SymplecticTransfer.unif v) := UnitarySimilitudeShimura.HeckePolynomialTransfer.val_unif
      rw [Hecke.loc_apply, hw]
      have e3 := hk _ hU 1 le_rfl 1
      rw [RamanujanSelberg.CuspFormWellDefinedness.hecke1 v _ χ hK 1, one_mul] at e3
      rw [e3]
      simp [h1, Multiset.esymm, Multiset.powersetCard_one]
end GaloisRepBaseChangeInduction
end UnitaryTraceFormula
end
end
section
open scoped NumberField Matrix Classical
open NumberField Polynomial Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicRepresentationsGL (Cusp CycExt Hecke iC CP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryTraceFormula
namespace GaloisRepBaseChangeInduction
section
variable {k : Fld} [NumberField k] [IsCMField k]
def ShiftedHeckePolynomial (e : ℤ) (N : ℕ) (w : Pl k) (s : Multiset ℂ) : ℂ[X] :=
  (s.map fun α => X - C ((SymplecticTransfer.qv w : ℂ) ^ (((N : ℂ) - 1 - e) / 2) * α)).prod
def Hh (e : ℤ) (N : ℕ) (Pi : Cusp k (Fin N)) (Q : Ideal Zb) : ℂ[X] :=
  if h : ∃ (w : Pl k), ∃ v : UnitarySimilitudeShimura.Over k w, v.P = Q then ShiftedHeckePolynomial e N h.choose (AutomorphicTensorProduct.sat (Pi.loc h.choose)) else 0
theorem twistedPolynomialUnderPrime_eq (hL : PlaceSplittingProperties) (e : ℤ) (N : ℕ) (Pi : Cusp k (Fin N)) {w : Pl k}
    (v : UnitarySimilitudeShimura.Over k w) : Hh e N Pi v.P = ShiftedHeckePolynomial e N w (AutomorphicTensorProduct.sat (Pi.loc w)) := by
  have h : ∃ (w : Pl k), ∃ v' : UnitarySimilitudeShimura.Over k w, v'.P = v.P := ⟨w, v, rfl⟩
  obtain ⟨v', hv'⟩ := h.choose_spec
  have e' : h.choose = w := (hL.2.2.1 k).2.1 _ _ v' v hv'
  rw [Hh, dif_pos h, e']
end
theorem frobenius_baseChange_of_spherical (hL : PlaceSplittingProperties) {k k' : Fld} [NumberField k] [NumberField k'] [IsCMField k] [IsCMField k'] {p : ℕ} [Fact p.Prime]
    {ι : Ql p ≃+* ℂ} {N : ℕ} (hN : 0 < N) (e : ℤ) {Pi : Cusp k (Fin N)} {P' : Cusp k' (Fin N)} (le : k ≤ k')
    (bc : ∀ w', (Pi.loc (AutomorphicTensorProduct.und le w')).Sph → (P'.loc w').Sph ∧
      AutomorphicTensorProduct.sat (P'.loc w') = (AutomorphicTensorProduct.sat (Pi.loc (AutomorphicTensorProduct.und le w'))).map (· ^ AutomorphicTensorProduct.fd le w'))
    (θ : Hecke k') {r₁ : Rep N (Ol p)} {a : Rep 1 (Ol p)}
    (rep : ∀ (w : Pl k') (v : UnitarySimilitudeShimura.Over k' w), w ∉ ovP k' p → ((P'.tw θ).loc w).Sph →
      UnitarySimilitudeShimura.HasFrobeniusCharpoly ι k' v.P r₁ (NormalizedHeckePolynomial N w (AutomorphicTensorProduct.sat ((P'.tw θ).loc w))))
    (av : ∀ (w : Pl k') (v : UnitarySimilitudeShimura.Over k' w), w ∉ ovP k' p → θ.Unr w →
      UnitarySimilitudeShimura.HasFrobeniusCharpoly ι k' v.P a (X - C (((θ.loc w (SymplecticTransfer.unif w) : ℂˣ) : ℂ)⁻¹ * (SymplecticTransfer.qv w : ℂ) ^ (-(e : ℂ) / 2))))
    {w' : Pl k'} (v' : UnitarySimilitudeShimura.Over k' w') (hsp : (Pi.loc (AutomorphicTensorProduct.und le w')).Sph) (hp : (p : Zb) ∉ v'.P)
    (hsa : SplitAt v'.P k k') (hθ : θ.Unr w') : UnitarySimilitudeShimura.HasFrobeniusCharpoly ι k' v'.P (TensorProductLifting.tw r₁ (rankOneCharacter₂ a)) (Hh e N Pi v'.P) := by
  obtain ⟨⟨u, hu⟩, h2, -⟩ := hL.2.2.2 k k' le w' v'
  obtain ⟨hf, hq⟩ := h2 hsa
  obtain ⟨s1, s2⟩ := bc w' hsp
  have hnp : w' ∉ ovP k' p := fun h => hp (((hL.2.2.1 k').2.2.2.1 w' v' p).1 h)
  have s3 : ((P'.tw θ).loc w').Sph := TotallyRealModularity.QuadraticExtensionCharacter.sph_tw hθ s1
  have h3 := rep w' v' hnp s3
  have h4 := av w' v' hnp hθ
  have e5 := BaseChangeAndInduction.SupportCharacterSeparation.sat_tw BaseChangeAndInduction.Main.glob P' hN θ s1 s3
  have h3' : UnitarySimilitudeShimura.HasFrobeniusCharpoly ι k' v'.P r₁ (AutomorphicRepresentationsGL.GaloisRepresentationBasics.pol ((AutomorphicTensorProduct.sat ((P'.tw θ).loc w')).map fun α => (SymplecticTransfer.qv w' : ℂ) ^ (((N : ℂ) - 1) / 2) * α)) := by
    simpa [NormalizedHeckePolynomial, AutomorphicRepresentationsGL.GaloisRepresentationBasics.pol, Multiset.map_map, Function.comp_def] using h3
  have h5 := frob_tw h3' h4
  rw [← hu, twistedPolynomialUnderPrime_eq hL e N Pi u, hu]
  convert h5 using 1
  rw [ShiftedHeckePolynomial, AutomorphicRepresentationsGL.GaloisRepresentationBasics.pol, e5, s2, hf, hq]
  simp only [Multiset.map_map, Function.comp_def, pow_one]
  congr 1
  refine Multiset.map_congr rfl fun α _ => ?_
  have hq0 : (SymplecticTransfer.qv w' : ℂ) ≠ 0 := by
    have := SymplecticTransfer.one_lt_residueCard₇ w'
    exact_mod_cast (by linarith : (SymplecticTransfer.qv w' : ℝ) ≠ 0)
  have ht : ((θ.loc w' (SymplecticTransfer.unif w') : ℂˣ) : ℂ) ≠ 0 := Units.ne_zero _
  have e6 : ((N : ℂ) - 1 - e) / 2 = ((N : ℂ) - 1) / 2 + (-(e : ℂ) / 2) := by ring
  have hq1 : (SymplecticTransfer.qv (AutomorphicTensorProduct.und le w') : ℂ) ≠ 0 := hq ▸ hq0
  rw [e6, Complex.cpow_add _ _ hq1]
  congr 2
  field_simp
theorem pull {k k' : Fld} [NumberField k] [NumberField k'] (h : k ≤ k') {p : AutomorphicTensorProduct.Pl k → Prop} (H : ∀ᶠ v in cofinite, p v) :
    ∀ᶠ w in cofinite, p (AutomorphicTensorProduct.und h w) := by
  rw [Filter.eventually_cofinite] at *
  have : {w | ¬ p (AutomorphicTensorProduct.und h w)} ⊆ ⋃ v ∈ {v | ¬ p v}, (BaseChangeAndInduction.ov h v : Set _) := fun w hw =>
    Set.mem_biUnion (show AutomorphicTensorProduct.und h w ∈ _ from hw) (AutomorphicTensorProduct.mem_placesOver₅.2 rfl)
  exact (H.biUnion fun v _ => Finset.finite_toSet _).subset this
theorem eq_tw {k k' : Fld} [NumberField k] [NumberField k'] {s σ η} (C : CycExt k k' 2 s σ η) {N : ℕ} (hN : 0 < N)
    {P : Cusp k (Fin N)} {θ : Hecke k} {P' Q' : Cusp k' (Fin N)} (uQ' : Q'.Unitary) (uT : (P'.tw (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm C.le θ)).Unitary)
    (bcP : ∀ w, (P.loc (AutomorphicTensorProduct.und C.le w)).Sph → (P'.loc w).Sph ∧
      AutomorphicTensorProduct.sat (P'.loc w) = (AutomorphicTensorProduct.sat (P.loc (AutomorphicTensorProduct.und C.le w))).map (· ^ AutomorphicTensorProduct.fd C.le w))
    (bcQ : ∀ w, ((P.tw θ).loc (AutomorphicTensorProduct.und C.le w)).Sph → (Q'.loc w).Sph ∧
      AutomorphicTensorProduct.sat (Q'.loc w) = (AutomorphicTensorProduct.sat ((P.tw θ).loc (AutomorphicTensorProduct.und C.le w))).map (· ^ AutomorphicTensorProduct.fd C.le w)) :
    Q' = P'.tw (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm C.le θ) := by
  have gP := BaseChangeAndInduction.UnitarityOfLifts.glob_sph BaseChangeAndInduction.Main.glob (AutomorphicTensorProduct.cf P hN)
  have gQ := BaseChangeAndInduction.UnitarityOfLifts.glob_sph BaseChangeAndInduction.Main.glob (AutomorphicTensorProduct.cf (P.tw θ) hN)
  have gU := LocalCoefficients.BaseChangeRankOne.unr_ae θ
  refine PolarisedDeformation.kb2.cusp_injective_isobaric_singleton (BaseChangeAndInduction.Main.isobaricStrongMultiplicityOne_holds₂ k' _ _ (PolarisedDeformation.kb2.unitary_isobaric_singleton₂ hN uQ') (PolarisedDeformation.kb2.unitary_isobaric_singleton₂ hN uT) ?_)
  filter_upwards [pull C.le (gP.and (gQ.and gU))] with w hw
  obtain ⟨s1, s2, s3⟩ := hw
  obtain ⟨n1, n2⟩ := TotallyRealFunctoriality.heckeCharCompNorm_unramified_and_value C θ rfl s3
  obtain ⟨p1, p2⟩ := bcP w s1
  obtain ⟨q1, q2⟩ := bcQ w s2
  have t1 := BaseChangeAndInduction.SupportCharacterSeparation.sat_tw BaseChangeAndInduction.Main.glob P hN θ s1 s2
  have t2 := BaseChangeAndInduction.SupportCharacterSeparation.sat_tw BaseChangeAndInduction.Main.glob P' hN (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm C.le θ) p1 (TotallyRealModularity.QuadraticExtensionCharacter.sph_tw n1 p1)
  simp only [AutomorphicTensorProduct.satI, Multiset.singleton_bind]
  show AutomorphicTensorProduct.sat (Q'.loc w) = AutomorphicTensorProduct.sat ((P'.tw (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm C.le θ)).loc w)
  rw [q2, t2, t1, p2, Multiset.map_map, Multiset.map_map]
  refine Multiset.map_congr rfl fun t _ => ?_
  simp only [Function.comp_def, mul_pow]
  exact congrArg _ n2.symm
end GaloisRepBaseChangeInduction
end UnitaryTraceFormula
end
end
section
open scoped NumberField Matrix Classical
open NumberField Polynomial Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicRepresentationsGL (Cusp CycExt Hecke iC CP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryTraceFormula
namespace GaloisRepBaseChangeInduction
theorem twU {K : Fld} [NumberField K] {N : ℕ} (hN : 0 < N) {π : Cusp K (Fin N)} (u : π.Unitary) {χ : Hecke K}
    (h : ∀ x, ‖(χ.χ x : ℂ)‖ = 1) : (π.tw χ).Unitary := by
  obtain ⟨v⟩ : Nonempty (Pl K) := inferInstance
  exact ((BaseChangeAndInduction.Main.glob K N π v hN).2.2.2.2.2.2.2.1 χ).2 h u
theorem regularAlgebraic_conjSelfDual_cuspidal_twist {E : Fld} [NumberField E] [IsCMField E] {N : ℕ} {Q : Cusp E (Fin N)} (h : Q.IsRegularAlgebraicConjSelfDual) (ξ : Hecke E)
    (h0 : ∀ (i : CP E) (z : ℂˣ), ξ.χ (iC i z) = 1) (h1 : ∀ x, ξ.χ x * ξ.χ (UnramifiedReciprocity.cI E x) = 1) : (Q.tw ξ).IsRegularAlgebraicConjSelfDual := by
  obtain ⟨⟨a, ha⟩, hc⟩ := h
  have hco : ∀ (w : CP E) (y : ℂˣ), ((ξ.co w y : ℂˣ) : ℂ) = AutomorphicRepresentationsGL.chC 0 0 y := fun w y => by
    have : ξ.co w y = 1 := h0 w y
    simp [AutomorphicRepresentationsGL.chC, this]
  refine ⟨⟨a, fun τ => ⟨(ha τ).1, ?_⟩⟩, ?_⟩
  · obtain ⟨i, rfl | rfl⟩ := TwistInfinitesimalCharacter.emb_cases' τ
    · rw [(TwistInfinitesimalCharacter.inf_tw Q ξ 0 hco i).1, (ha _).2.symm]; simp
    · rw [(TwistInfinitesimalCharacter.inf_tw Q ξ 0 hco i).2, (ha _).2.symm]; simp
  · rw [AutomorphicRepresentationsGL.PotentialAutomorphyCyclicTowers.cusp_conj_twist, hc, AutomorphicRepresentationsGL.dual_tw]
    congr 1
    refine Hecke.ext' fun x => ?_
    show ((ξ.χ (AutomorphicRepresentationsGL.cjI _ x) : ℂˣ) : ℂ) = (((ξ.χ x) ^ (-1 : ℤ) : ℂˣ) : ℂ)
    rw [← CMHeckeCharacter.ideleConj_eq_transport, zpow_neg_one, eq_inv_of_mul_eq_one_right (h1 x)]
theorem unr_conj {E : Fld} [NumberField E] [IsCMField E] {N : ℕ} (hN : 0 < N) {π : Cusp E (Fin N)} (u : π.Unitary) (Θ : Hecke E)
    (h : (π.tw Θ).cj (IsCMField.complexConj E).toRingEquiv = (π.tw Θ).dual) {w : Pl E} (s1 : (π.loc w).Sph) (s2 : (π.loc (cP w)).Sph)
    (y : (Fv E w)ˣ) (hy : ‖y.val‖ = 1) : Θ.χ (AutomorphicRepresentationsGL.localIdeleEmbedding₂ w y) * Θ.χ (UnramifiedReciprocity.cI E (AutomorphicRepresentationsGL.localIdeleEmbedding₂ w y)) = 1 := by
  set c := (IsCMField.complexConj E).toRingEquiv with hc
  have e1 : (π.cj c).tw (AutomorphicRepresentationsGL.PotentialAutomorphyCyclicTowers.hcj Θ c) = π.dual.tw (Θ.pow (-1)) := by rw [← AutomorphicRepresentationsGL.PotentialAutomorphyCyclicTowers.cusp_conj_twist, h, AutomorphicRepresentationsGL.dual_tw]
  let μ : Hecke E := (Θ.pow (-1)).mul ((AutomorphicRepresentationsGL.PotentialAutomorphyCyclicTowers.hcj Θ c).pow (-1))
  have e2 : π.cj c = π.dual.tw μ := by
    rw [← AutomorphicRepresentationsGL.PotentialAutomorphyCyclicTowers.tw_tw, ← e1, AutomorphicRepresentationsGL.PotentialAutomorphyCyclicTowers.tw_tw, AutomorphicRepresentationsGL.PotentialAutomorphyCyclicTowers.tw_one _ (fun x => ?_)]
    show (AutomorphicRepresentationsGL.PotentialAutomorphyCyclicTowers.hcj Θ c).χ x * ((AutomorphicRepresentationsGL.PotentialAutomorphyCyclicTowers.hcj Θ c).χ x) ^ (-1 : ℤ) = 1
    simp
  have sd := (BaseChangeAndInduction.UnitarityOfLifts.sat_dual BaseChangeAndInduction.Main.glob BaseChangeAndInduction.Main.exponentBounds_holds π hN u w s1).1
  have sc := (BaseChangeAndInduction.UnitarityOfLifts.spherical_and_satake_conj_below BaseChangeAndInduction.Main.glob BaseChangeAndInduction.Main.exponentBounds_holds π hN u c (cP w) s2).1
  have eb : AutomorphicTensorProduct.below c.toRingHom (cP w) = w := (UnitarySimilitudeShimura.ImaginaryQuadraticFields₂.cv_eq_cPl_apply (cP w)).trans (UnitaryLift.conjPlace_conjPlace₆ w)
  rw [eb, e2] at sc
  have h3 := unr_of_tw BaseChangeAndInduction.Main.glob hN sd sc y hy
  rw [Hecke.loc_eq] at h3
  have h4 : (Θ.χ (AutomorphicRepresentationsGL.localIdeleEmbedding₂ w y)) ^ (-1 : ℤ) * (Θ.χ (AutomorphicRepresentationsGL.cjI c (AutomorphicRepresentationsGL.localIdeleEmbedding₂ w y))) ^ (-1 : ℤ) = 1 := h3
  rw [CMHeckeCharacter.ideleConj_eq_transport]
  rw [zpow_neg_one, zpow_neg_one, ← mul_inv, inv_eq_one] at h4
  exact h4
theorem iE_coE_eq_iC {K : Type} [Field K] [NumberField K] (i : CP K) (z : ℂˣ) : AutomorphicRepresentationsGL.iE (AutomorphicRepresentationsGL.coE i) z = iC i z :=
  AutomorphicRepresentationsGL.embeddingCases_complex (fun w => AutomorphicRepresentationsGL.iR w (Units.map Complex.normSq.toMonoidHom z)) (fun w => iC w z) (fun w => iC w (AutomorphicRepresentationsGL.uC z)) i
theorem embeddingIdele_conjugate {K : Type} [Field K] [NumberField K] (i : CP K) (z : ℂˣ) :
    AutomorphicRepresentationsGL.iE (ComplexEmbedding.conjugate (AutomorphicRepresentationsGL.coE i)) z = iC i (AutomorphicRepresentationsGL.uC z) :=
  AutomorphicRepresentationsGL.embeddingCases_conj (fun w => AutomorphicRepresentationsGL.iR w (Units.map Complex.normSq.toMonoidHom z)) (fun w => iC w z) (fun w => iC w (AutomorphicRepresentationsGL.uC z)) i
theorem exists_heckeCharCompNorm_complexIdele_eq_zpow {k k' : Fld} [NumberField k] [NumberField k'] [IsCMField k] [IsCMField k'] (h : k ≤ k') (θ : Hecke k) (e : ℤ)
    (hco : ∀ (i : CP k) (z : ℂˣ), θ.χ (iC i z) = UnramifiedReciprocity.sI z ^ e) (i : CP k') :
    ∃ m : ℤ, Even (m + e) ∧ ∀ z : ℂˣ, (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm h θ).χ (iC i z) = UnramifiedReciprocity.sI z ^ m := by
  let _ := (AutomorphicRepresentationsGL.incl h).toAlgebra
  have e0 : ∀ z : ℂˣ, (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm h θ).χ (iC i z) = θ.χ (AutomorphicRepresentationsGL.iE ((AutomorphicRepresentationsGL.coE i).comp (algebraMap k k')) z) := fun z => by
    show θ.χ (AutomorphicRepresentationsGL.nmI k (iC i z)) = _
    rw [← AutomorphicRepresentationsGL.relativeIdeleNorm_embeddingInclusion, iE_coE_eq_iC]
  obtain ⟨i₀, hi | hi⟩ := TwistInfinitesimalCharacter.emb_cases' ((AutomorphicRepresentationsGL.coE i).comp (algebraMap k k'))
  · refine ⟨e, ⟨e, rfl⟩, fun z => ?_⟩
    rw [e0, hi, ← hco i₀ z, iE_coE_eq_iC]
  · refine ⟨-e, ⟨0, by simp⟩, fun z => ?_⟩
    have : θ.χ (iC i₀ (AutomorphicRepresentationsGL.uC z)) = UnramifiedReciprocity.sI z ^ (-e) := by
      rw [hco, zpow_neg, ← inv_zpow]
      congr 1
      refine Units.ext ?_
      simp only [UnramifiedReciprocity.val_normDivSelf, Units.val_inv_eq_inv_val]
      have hz : (z : ℂ) ≠ 0 := z.ne_zero
      have hc : (starRingEnd ℂ) (z : ℂ) ≠ 0 := by simpa using hz
      have n0 : (‖(z : ℂ)‖ : ℂ) ≠ 0 := by simpa using hz
      simp only [AutomorphicRepresentationsGL.uC, inv_div]
      show (‖(starRingEnd ℂ) (z : ℂ)‖ : ℂ) / (starRingEnd ℂ) (z : ℂ) = _
      rw [Complex.norm_conj, div_eq_div_iff hc n0, mul_comm (z : ℂ), Complex.conj_mul', pow_two]
    rw [e0, hi, ← this, embeddingIdele_conjugate]
end GaloisRepBaseChangeInduction
end UnitaryTraceFormula
end
end
section
open scoped NumberField Matrix Classical
open NumberField Polynomial Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicRepresentationsGL (Cusp CycExt Hecke iC CP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryTraceFormula
namespace GaloisRepBaseChangeInduction
theorem exists_prime_mem_of_isMaximal (k : Fld) [NumberField k] : ∃ f : Ideal Zb → ℕ, ∀ Q : Ideal Zb, Q.IsMaximal → (f Q).Prime ∧ ((f Q : ℕ) : Zb) ∈ Q := by
  have hC := pLC.2.2.1 k
  have hpr : ∀ Q : Ideal Zb, ∃ l : ℕ, Q.IsMaximal → l.Prime ∧ (l : Zb) ∈ Q := by
    intro Q
    by_cases hQ : Q.IsMaximal
    · obtain ⟨w, v, rfl⟩ := hC.1 Q hQ
      obtain ⟨T, h1, h2, -⟩ := hC.2.2.2.2 {w} (Set.finite_singleton w)
      obtain ⟨l, hl, hlw⟩ := h2 w rfl
      exact ⟨l, fun _ => ⟨h1 l hl, (hC.2.2.2.1 w v l).1 hlw⟩⟩
    · exact ⟨0, fun h => absurd h hQ⟩
  choose f hf using hpr
  exact ⟨f, hf⟩
theorem exists_semisimple_rep_of_imaginary_quadraticStep (g : WeakGaloisRepresentationsOfCuspForms) {k : Fld} [NumberField k] [IsCMField k] {p : ℕ} [Fact p.Prime] (ι : Ql p ≃+* ℂ) {N : ℕ} (hN : 0 < N)
    (P : Cusp k (Fin N)) (hU : P.Unitary) (θ₀ : Hecke k) (hθ : ∀ x, ‖(θ₀.χ x : ℂ)‖ = 1) (e : ℤ)
    (hco : ∀ (i : CP k) (z : ℂˣ), θ₀.χ (iC i z) = UnramifiedReciprocity.sI z ^ e) (hQ : (P.tw θ₀).IsRegularAlgebraicConjSelfDual)
    {T₀ : Finset ℕ} (hT1 : ∀ l ∈ T₀, l.Prime) (c1 : ∀ w : Pl k, ¬ (P.loc w).Sph → ∃ l ∈ T₀, (l : 𝓞 k) ∈ w.asIdeal)
    (c2 : ∀ w : Pl k, ¬ ((P.tw θ₀).loc w).Sph → ∃ l ∈ T₀, (l : 𝓞 k) ∈ w.asIdeal)
    (c3 : ∀ (w : Pl k) (v : UnitarySimilitudeShimura.Over k w), Off T₀ v.P → (P.loc w).Sph)
    (f : Ideal Zb → ℕ) (hf : ∀ Q : Ideal Zb, Q.IsMaximal → (f Q).Prime ∧ ((f Q : ℕ) : Zb) ∈ Q)
    {B : Finset (Ideal Zb)} {R : Finset ℕ} (hBR : B.image f ⊆ R) {X k' : Fld} [NumberField k'] [IsCMField k'] {m : ℕ} {δ : Qb} {η : Hecke k}
    (q : IsQuadraticStep k R T₀ X (-1) k' m δ η) :
    ∃ (r' : Rep N (Ol p)) (T : Finset ℕ), IsRep (Gal k') r' ∧ AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal k') (gen r') ∧
      (∀ Q : Ideal Zb, Q.IsMaximal → Off T Q → Dec Q ≤ Gal k' → UnitarySimilitudeShimura.HasFrobeniusCharpoly ι k' Q r' (Hh e N P Q)) ∧
      ∀ Q ∈ B, Q ∈ GaloisPatchingTotallyReal.SphericalPrimesAway P p → Q.IsMaximal → SplitAt Q k k' ∧ UnitarySimilitudeShimura.HasFrobeniusCharpoly ι k' Q r' (Hh e N P Q) := by
  have hL := pLC
  have hC' := hL.2.2.1 k'
  obtain ⟨s, σ, C⟩ := q.cyc
  obtain ⟨v, hmv, x, hx, hne⟩ := q.ram
  have spP : (P.loc v).Sph := GaloisPatchingTotallyReal.sph_m q.pr hT1 c1 hmv
  have spQ : ((P.tw θ₀).loc v).Sph := GaloisPatchingTotallyReal.sph_m q.pr hT1 c2 hmv
  obtain ⟨P', uP', bcP⟩ := bcU C P hN hU ⟨v, spP, x, hx, hne⟩
  obtain ⟨Q', rcQ, bcQ⟩ := bCQ k k' s σ η C N (P.tw θ₀) hN hQ ⟨v, spQ, x, hx, hne⟩
  have uΘ : ∀ y, ‖((LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm C.le θ₀).χ y : ℂ)‖ = 1 := fun y => hθ _
  have uT := twU hN uP' uΘ
  have eQ := eq_tw C hN (AutomorphicRepresentationsGL.PotentialAutomorphyCyclicTowers.unitary_of_RACSDC rcQ) uT bcP bcQ
  have hm0 : 0 < m := q.pr.1.pos
  have hsq : δ ^ 2 = -(m : Qb) := by
    have := q.sq
    simpa using this
  have hE0 : IntermediateField.adjoin ℚ {δ} ≤ k' := IntermediateField.adjoin_le_iff.2 (by
    intro y hy
    rw [Set.mem_singleton_iff.1 hy]
    exact q.mem)
  have iq : ImaginaryQuadratic (IntermediateField.adjoin ℚ {δ}) := ⟨m, δ, hm0, hsq, rfl⟩
  have hdec : ∀ Q ∈ B, Q.IsMaximal → Dec Q ≤ Gal (IntermediateField.adjoin ℚ {δ}) := fun Q hQB hQm =>
    q.spl _ (hBR (Finset.mem_image_of_mem f hQB)) (hf Q hQm).1 Q hQm (hf Q hQm).2
  obtain ⟨w₀⟩ : Nonempty (Pl k') := inferInstance
  have hex : ∀ Q : Ideal Zb, ∃ w : Pl k', Q.IsMaximal → ∃ v : UnitarySimilitudeShimura.Over k' w, v.P = Q := fun Q => by
    by_cases hQ' : Q.IsMaximal
    · obtain ⟨w, v, h⟩ := hC'.1 Q hQ'
      exact ⟨w, fun _ => ⟨v, h⟩⟩
    · exact ⟨w₀, fun h => absurd h hQ'⟩
  choose gw hgw using hex
  let T : Finset (Pl k') := (B.filter fun Q => Q.IsMaximal ∧ Q ∈ GaloisPatchingTotallyReal.SphericalPrimesAway P p).image gw
  have hTs : ∀ w ∈ T, (P'.loc w).Sph ∧ cP w ≠ w := fun w hw => by
    obtain ⟨Q, hQf, rfl⟩ := Finset.mem_image.1 hw
    obtain ⟨hQB, hQm, hQG⟩ := Finset.mem_filter.1 hQf
    obtain ⟨v', hv'⟩ := hgw Q hQm
    obtain ⟨⟨u, hu⟩, -, -⟩ := hL.2.2.2 k k' C.le _ v'
    have h4 := GaloisPatchingTotallyReal.spherical_of_mem_sphericalPrimesAway hL hQG _ u (hu.trans hv')
    have h9 := hL.2.1 k' _ _ v' iq hE0
    exact ⟨(bcP _ h4.1).1, h9.2 (h9.1 (by rw [hv']; exact hdec Q hQB hQm))⟩
  have hcs : (P'.tw (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm C.le θ₀)).cj (IsCMField.complexConj k').toRingEquiv = (P'.tw (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm C.le θ₀)).dual := by
    rw [← eQ]; exact rcQ.2
  obtain ⟨ξ, ξu, ξ0, ξ1, ξT⟩ := thetaFix (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm C.le θ₀) uΘ T fun w hw =>
    ⟨(hTs w hw).2, fun h2 y hy => unr_conj hN uP' _ hcs (hTs w hw).1 (hTs _ h2).1 y hy⟩
  let θ₁ : Hecke k' := (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm C.le θ₀).hmul ξ
  have eR : Q'.tw ξ = P'.tw θ₁ := by rw [eQ, AutomorphicRepresentationsGL.PotentialAutomorphyCyclicTowers.tw_tw]; rfl
  have rcR : (P'.tw θ₁).IsRegularAlgebraicConjSelfDual := eR ▸ regularAlgebraic_conjSelfDual_cuspidal_twist rcQ ξ ξ0 ξ1
  obtain ⟨r₁, g1, g2, -, g3⟩ := g k' p ι N (P'.tw θ₁) hN rcR
  obtain ⟨a, a1, a2⟩ := exists_padic_avatar (p := p) ι θ₁ e fun i => by
    obtain ⟨m', h1, h2⟩ := exists_heckeCharCompNorm_complexIdele_eq_zpow C.le θ₀ e hco i
    refine ⟨m', h1, fun z => ?_⟩
    show (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm C.le θ₀).χ (iC i z) * ξ.χ (iC i z) = _
    rw [h2, ξ0, mul_one]
  have hfin : {w : Pl k' | ¬ θ₁.Unr w}.Finite := Filter.eventually_cofinite.1 (LocalCoefficients.BaseChangeRankOne.unr_ae θ₁)
  obtain ⟨T₁, t1, t2, t3⟩ := hC'.2.2.2.2 _ hfin
  refine ⟨TensorProductLifting.tw r₁ (rankOneCharacter₂ a), insert p (T₀ ∪ T₁), AutomorphicRepresentationsGL.rep_tw g1 (isCharacter_rankOneCharacter a1), semi_tw _ g2, ?_, ?_⟩
  · intro Q hQ' hOff hDec
    obtain ⟨w', v', rfl⟩ := hC'.1 Q hQ'
    obtain ⟨⟨u, hu⟩, -, -⟩ := hL.2.2.2 k k' C.le w' v'
    have hsp : (P.loc (AutomorphicTensorProduct.und C.le w')).Sph := c3 _ u (by
      rw [hu]
      exact fun l hl hlp => hOff l (by simp [hl]) hlp)
    have hθ₁ : θ₁.Unr w' := by
      by_contra hn
      exact t3 w' v' (fun l hl hlp => hOff l (by simp [hl]) hlp) hn
    exact frobenius_baseChange_of_spherical hL hN e C.le bcP θ₁ g3 a2 v' hsp (hOff p (by simp) Fact.out) (inf_le_left.trans hDec) hθ₁
  · intro Q hB' hG' hQ'
    obtain ⟨v', hv'⟩ := hgw Q hQ'
    have hwT : gw Q ∈ T := Finset.mem_image_of_mem gw (Finset.mem_filter.2 ⟨hB', hQ', hG'⟩)
    obtain ⟨⟨u, hu⟩, -, -⟩ := hL.2.2.2 k k' C.le _ v'
    have h4 := GaloisPatchingTotallyReal.spherical_of_mem_sphericalPrimesAway hL hG' _ u (hu.trans hv')
    have hsa : SplitAt v'.P k k' := q.at' _ (by rw [hv']; exact hdec _ hB' hQ')
    rw [← hv']
    exact ⟨hsa, frobenius_baseChange_of_spherical hL hN e C.le bcP θ₁ g3 a2 v' h4.1 (by rw [hv']; exact h4.2) hsa (ξT _ hwT)⟩
theorem core (g : WeakGaloisRepresentationsOfCuspForms) {k : Fld} [NumberField k] [IsCMField k] {p : ℕ} [Fact p.Prime] (ι : Ql p ≃+* ℂ) {N : ℕ} (hN : 0 < N)
    (P : Cusp k (Fin N)) (hU : P.Unitary) (θ₀ : Hecke k) (hθ : ∀ x, ‖(θ₀.χ x : ℂ)‖ = 1) (e : ℤ)
    (hco : ∀ (i : CP k) (z : ℂˣ), θ₀.χ (iC i z) = UnramifiedReciprocity.sI z ^ e) (hQ : (P.tw θ₀).IsRegularAlgebraicConjSelfDual) :
    ∃ r : Rep N (Ol p), IsRep (Gal k) r ∧ AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal k) (gen r) ∧ ∀ (w : Pl k) (v : UnitarySimilitudeShimura.Over k w), w ∉ ovP k p →
      (P.loc w).Sph → UnitarySimilitudeShimura.HasFrobeniusCharpoly ι k v.P r (ShiftedHeckePolynomial e N w (AutomorphicTensorProduct.sat (P.loc w))) := by
  have hL := pLC
  have hC := hL.2.2.1 k
  have gP := BaseChangeAndInduction.UnitarityOfLifts.glob_sph BaseChangeAndInduction.Main.glob (AutomorphicTensorProduct.cf P hN)
  have gQ := BaseChangeAndInduction.UnitarityOfLifts.glob_sph BaseChangeAndInduction.Main.glob (AutomorphicTensorProduct.cf (P.tw θ₀) hN)
  have hfin : ({w : Pl k | ¬ (P.loc w).Sph} ∪ {w : Pl k | ¬ ((P.tw θ₀).loc w).Sph}).Finite :=
    (Filter.eventually_cofinite.1 gP).union (Filter.eventually_cofinite.1 gQ)
  obtain ⟨T₀, hT1, hT2, hT3⟩ := hC.2.2.2.2 _ hfin
  obtain ⟨f, hf⟩ := exists_prime_mem_of_isMaximal k
  obtain ⟨R₀, hR₀⟩ := (qF k).2
  obtain ⟨r, h1, h2, h3⟩ := patching_holds k p ι N (Hh e N P) (GaloisPatchingTotallyReal.SphericalPrimesAway P p) (by
    intro B X hX hGX
    obtain ⟨k', i1, i2, m, δ, η, q, -, -⟩ := hR₀ (R₀ ∪ B.image f) T₀ X Finset.subset_union_left hX hGX
    obtain ⟨s, σ, C⟩ := q.cyc
    obtain ⟨r', T, a1, a2, a3, a4⟩ := exists_semisimple_rep_of_imaginary_quadraticStep g ι hN P hU θ₀ hθ e hco hQ hT1 (fun w h => hT2 w (.inl h)) (fun w h => hT2 w (.inr h))
      (fun w v ho => by
        by_contra hn
        exact hT3 w v ho (.inl hn)) f hf Finset.subset_union_right q
    exact ⟨k', i1, r', T, C.le, q.idx, q.dis, a1, a2, a3, a4⟩)
  refine ⟨r, h1, h2, fun w v hw hsp => ?_⟩
  have := h3 _ ⟨w, v, rfl, hsp, hw⟩ v.max
  rwa [twistedPolynomialUnderPrime_eq hL e N P v] at this
end GaloisRepBaseChangeInduction
end UnitaryTraceFormula
end
end
section
open NumberField IsDedekindDomain Filter
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace UnitaryTraceFormula
namespace GaloisRepBaseChangeInduction
open AutomorphicRepresentationsGL (Hecke IdeleGroup₃ RP CP localIdeleEmbedding₂ iC iR)
open AdelicSymplecticBasics (Pl Fv)
section
variable {F K' : Type} [Field F] [NumberField F] [Field K'] [NumberField K'] (σ : F ≃+* K')
def tr (ω : Hecke K') : Hecke F :=
  ⟨ω.χ.comp (AutomorphicRepresentationsGL.ideleConjHom σ), ω.cont.comp (AutomorphicRepresentationsGL.continuous_ideleConj σ), fun a => (congrArg ω.χ (AutomorphicRepresentationsGL.ideleConj_principal σ a)).trans (ω.triv _)⟩
theorem tr_val (ω : Hecke K') (x) : (tr σ ω).χ x = ω.χ (AutomorphicRepresentationsGL.cjI σ x) := rfl
theorem transport_localIdele (u : Pl K') (y : (Fv F (AutomorphicRepresentationsGL.plE σ u))ˣ) :
    AutomorphicRepresentationsGL.cjI σ (localIdeleEmbedding₂ (AutomorphicRepresentationsGL.plE σ u) y) = localIdeleEmbedding₂ u (Units.map (AutomorphicRepresentationsGL.completionTransportEquiv σ u).toMonoidHom y) := by
  refine Prod.ext (Prod.ext rfl (funext fun w => ?_)) (Units.ext (AutomorphicRepresentationsGL.ext_ev fun w => ?_))
  · exact map_one _
  · show AutomorphicRepresentationsGL.ev w (AutomorphicRepresentationsGL.afH σ (localIdeleEmbedding₂ (AutomorphicRepresentationsGL.plE σ u) y).2.val) = AutomorphicRepresentationsGL.ev w (localIdeleEmbedding₂ u _).2.val
    rw [AutomorphicRepresentationsGL.ev_finiteAdeleTransport]
    by_cases c : w = u
    · subst c
      show AutomorphicRepresentationsGL.completionTransportEquiv σ w (AutomorphicRepresentationsGL.ev _ (AutomorphicRepresentationsGL.upd _ 1 y.val)) = AutomorphicRepresentationsGL.ev w (AutomorphicRepresentationsGL.upd _ 1 _)
      rw [AutomorphicRepresentationsGL.ev_update_self, AutomorphicRepresentationsGL.ev_update_self]; rfl
    · show AutomorphicRepresentationsGL.completionTransportEquiv σ w (AutomorphicRepresentationsGL.ev _ (AutomorphicRepresentationsGL.upd _ 1 y.val)) = AutomorphicRepresentationsGL.ev w (AutomorphicRepresentationsGL.upd _ 1 _)
      rw [AutomorphicRepresentationsGL.ev_update_ne c, AutomorphicRepresentationsGL.ev_update_ne (fun e => c ((AutomorphicRepresentationsGL.plE σ).injective e))]
      simp
theorem transport_realIdele (w : RP F) (y : ℝˣ) : AutomorphicRepresentationsGL.cjI σ (iR w y) = iR ((AutomorphicRepresentationsGL.rpE σ).symm w) y := by
  refine Prod.ext (Prod.ext (funext fun w' => ?_) (funext fun w' => map_one _)) (map_one _)
  show (Pi.mulSingle w y : RP F → ℝˣ) (AutomorphicRepresentationsGL.rpE σ w') = (Pi.mulSingle ((AutomorphicRepresentationsGL.rpE σ).symm w) y : RP K' → ℝˣ) w'
  by_cases c : w' = (AutomorphicRepresentationsGL.rpE σ).symm w
  · subst c; simp
  · have : AutomorphicRepresentationsGL.rpE σ w' ≠ w := fun e => c (by rw [← e]; simp)
    simp [Pi.mulSingle_apply, c, this]
theorem tr_re (ω : Hecke K') (w : RP F) (y : ℝˣ) : (tr σ ω).re w y = ω.re ((AutomorphicRepresentationsGL.rpE σ).symm w) y :=
  congrArg ω.χ (transport_realIdele σ w y)
theorem tr_unr {ω : Hecke K'} {u : Pl K'} (h : ω.Unr u) : (tr σ ω).Unr (AutomorphicRepresentationsGL.plE σ u) ∧
    ((tr σ ω).loc (AutomorphicRepresentationsGL.plE σ u) (SymplecticTransfer.unif _) : ℂˣ) = ω.loc u (SymplecticTransfer.unif u) := by
  have e : ∀ y, (tr σ ω).loc (AutomorphicRepresentationsGL.plE σ u) y = ω.loc u (Units.map (AutomorphicRepresentationsGL.completionTransportEquiv σ u).toMonoidHom y) := fun y => by
    rw [Hecke.loc_apply, Hecke.loc_apply, tr_val, transport_localIdele]
  refine ⟨fun y hy => ?_, ?_⟩
  · rw [e]
    exact h _ (by simpa [AutomorphicRepresentationsGL.norm_completionTransportEquiv] using hy)
  · rw [e]
    have hq : SymplecticTransfer.qv u = SymplecticTransfer.qv (AutomorphicRepresentationsGL.plE σ u) := AutomorphicRepresentationsGL.Over.residue_card_eq_of_over (AutomorphicRepresentationsGL.over_placeTransport σ u)
    have := LocalCoefficients.BaseChangeRankOne.IsUnramifiedLocalChar.val (c := ω.loc u) h (x := Units.map (AutomorphicRepresentationsGL.completionTransportEquiv σ u).toMonoidHom (SymplecticTransfer.unif _)) (k := 1) (by
      show ‖AutomorphicRepresentationsGL.completionTransportEquiv σ u (SymplecticTransfer.unif _).val‖ = _
      rw [AutomorphicRepresentationsGL.norm_completionTransportEquiv, SymplecticTransfer.norm_unif, hq]; simp)
    simpa using this
end
section
variable {K : Type} [Field K] [NumberField K] [IsCMField K] {L : CharactersWithLocalConditions.Fld} [NumberField L] [IsCMField L] (e : K ≃+* L)
def gm : maximalRealSubfield K →+* AutomorphicTensorProduct.GrunwaldSplitAuxiliaryPlaces.kp L :=
  (((L.val : L →ₐ[ℚ] CharactersWithLocalConditions.Qb).toRingHom.comp (e : K →+* L)).comp (maximalRealSubfield K).subtype).codRestrict (AutomorphicTensorProduct.GrunwaldSplitAuxiliaryPlaces.kp L).toSubfield
    fun x => AutomorphicTensorProduct.GrunwaldSplitAuxiliaryPlaces.coe_maximalRealSubfield_mem L ⟨e x, (IsCMField.complexConj_eq_self_iff L _).1 (by
      rw [← WeakGaloisSubfieldModel.conj_tr, (IsCMField.complexConj_eq_self_iff K _).2 x.2])⟩
theorem gm_val (x) : ((gm e x : AutomorphicTensorProduct.GrunwaldSplitAuxiliaryPlaces.kp L) : CharactersWithLocalConditions.Qb) = ((e x : L) : CharactersWithLocalConditions.Qb) := rfl
theorem gm_bij : Function.Bijective (gm e) := by
  refine ⟨(gm e).injective, fun y => ?_⟩
  obtain ⟨x, hx, hy⟩ := y.2
  have hm : e.symm x ∈ maximalRealSubfield K := (IsCMField.complexConj_eq_self_iff K _).1 (e.injective (by
    rw [WeakGaloisSubfieldModel.conj_tr, e.apply_symm_apply]
    exact (IsCMField.complexConj_eq_self_iff L _).2 hx))
  refine ⟨⟨_, hm⟩, Subtype.ext ?_⟩
  rw [gm_val]
  simpa using hy
def sg : AutomorphicTensorProduct.GrunwaldSplitAuxiliaryPlaces.kp L ≃+* maximalRealSubfield K := (RingEquiv.ofBijective (gm e) (gm_bij e)).symm
theorem map_coe_maximalRealSubfield_eq_incl (a : AutomorphicTensorProduct.GrunwaldSplitAuxiliaryPlaces.kp L) : e ((sg e a : maximalRealSubfield K) : K) = AutomorphicRepresentationsGL.incl (AutomorphicTensorProduct.GrunwaldSplitAuxiliaryPlaces.maximalRealSubfield_le₃ L) a := by
  have h1 : gm e (sg e a) = a := (RingEquiv.ofBijective (gm e) (gm_bij e)).apply_symm_apply a
  have h2 : ((gm e (sg e a) : AutomorphicTensorProduct.GrunwaldSplitAuxiliaryPlaces.kp L) : CharactersWithLocalConditions.Qb) = (a : CharactersWithLocalConditions.Qb) := congrArg Subtype.val h1
  exact Subtype.ext h2
end
end GaloisRepBaseChangeInduction
end UnitaryTraceFormula
end
end
section
open NumberField IsDedekindDomain Filter
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace UnitaryTraceFormula
namespace GaloisRepBaseChangeInduction
open AutomorphicRepresentationsGL (Hecke IdeleGroup₃ RP CP localIdeleEmbedding₂ iC iR Cusp)
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
section
variable {K : Type} [Field K] [NumberField K] [IsCMField K] {L : CharactersWithLocalConditions.Fld} [NumberField L] [IsCMField L] (e : K ≃+* L)
theorem under_eq (v : RamanujanSelberg.Pl K) : AutomorphicRepresentationsGL.plE (sg e) (v.under (𝓞 (maximalRealSubfield K))) = AutomorphicTensorProduct.und (AutomorphicTensorProduct.GrunwaldSplitAuxiliaryPlaces.maximalRealSubfield_le₃ L) (AutomorphicRepresentationsGL.plE e.symm v) := by
  symm
  refine (AutomorphicTensorProduct.below_eq_iff _ _ _).2 (Ideal.ext fun a => ?_)
  rw [Ideal.mem_comap, AutomorphicRepresentationsGL.over_placeTransport e.symm v, AutomorphicRepresentationsGL.over_placeTransport (sg e) _ a]
  show _ ↔ algebraMap _ (𝓞 K) _ ∈ v.asIdeal
  have : RingOfIntegers.mapRingHom e.symm.toRingHom (RingOfIntegers.mapRingHom (AutomorphicRepresentationsGL.incl (AutomorphicTensorProduct.GrunwaldSplitAuxiliaryPlaces.maximalRealSubfield_le₃ L)) a) =
      algebraMap (𝓞 (maximalRealSubfield K)) (𝓞 K) (RingOfIntegers.mapRingHom (sg e).toRingHom a) := by
    apply RingOfIntegers.ext
    show e.symm (AutomorphicRepresentationsGL.incl (AutomorphicTensorProduct.GrunwaldSplitAuxiliaryPlaces.maximalRealSubfield_le₃ L) (a : AutomorphicTensorProduct.GrunwaldSplitAuxiliaryPlaces.kp L)) = ((sg e (a : AutomorphicTensorProduct.GrunwaldSplitAuxiliaryPlaces.kp L) : maximalRealSubfield K) : K)
    rw [← map_coe_maximalRealSubfield_eq_incl e, e.symm_apply_apply]
  rw [this]
theorem fd_eq' (v : RamanujanSelberg.Pl K) : AutomorphicTensorProduct.fd (AutomorphicTensorProduct.GrunwaldSplitAuxiliaryPlaces.maximalRealSubfield_le₃ L) (AutomorphicRepresentationsGL.plE e.symm v) = v.asIdeal.inertiaDeg (𝓞 (maximalRealSubfield K)) := by
  unfold AutomorphicTensorProduct.fd
  rw [← under_eq]
  have q1 : Ideal.absNorm (AutomorphicRepresentationsGL.plE (sg e) (v.under (𝓞 (maximalRealSubfield K)))).asIdeal = Ideal.absNorm (v.under (𝓞 (maximalRealSubfield K))).asIdeal := by
    have := AutomorphicRepresentationsGL.Over.residue_card_eq_of_over (AutomorphicRepresentationsGL.over_placeTransport (sg e) (v.under (𝓞 (maximalRealSubfield K))))
    exact Nat.cast_injective (R := ℝ) this.symm
  have q2 : Ideal.absNorm (AutomorphicRepresentationsGL.plE e.symm v).asIdeal = Ideal.absNorm v.asIdeal := by
    have := AutomorphicRepresentationsGL.Over.residue_card_eq_of_over (AutomorphicRepresentationsGL.over_placeTransport e.symm v)
    exact Nat.cast_injective (R := ℝ) this.symm
  rw [q1, q2]
  have : v.asIdeal.LiesOver (v.under (𝓞 (maximalRealSubfield K))).asIdeal := ⟨rfl⟩
  have h0 := (Ideal.absNorm_eq_zero_iff (I := (v.under (𝓞 (maximalRealSubfield K))).asIdeal)).not.2 (v.under _).ne_bot
  have h1 := (Ideal.absNorm_eq_one_iff (I := (v.under (𝓞 (maximalRealSubfield K))).asIdeal)).not.2 (v.under _).isPrime.ne_top
  rw [← Ideal.absNorm_pow_inertiaDeg (v.under (𝓞 (maximalRealSubfield K))).asIdeal v.asIdeal]
  exact Nat.log_pow (by omega) _
end
section
variable {L : CharactersWithLocalConditions.Fld} [NumberField L] [IsCMField L] {N : ℕ}
theorem rel_tw (hN : 0 < N) {P : Cusp L (Fin N)} (hU : P.Unitary) {ψ : Hecke L} (uψ : ∀ x, ‖(ψ.χ x : ℂ)‖ = 1)
    (H : ∀ᶠ w in cofinite, ∃ (a : Multiset ℂ) (c : ℂ), (P.loc w).Sph ∧ AutomorphicTensorProduct.sat (P.loc w) = a ∧ (P.loc (cP w)).Sph ∧
      AutomorphicTensorProduct.sat (P.loc (cP w)) = a.map (fun z => c * z⁻¹) ∧ ψ.Unr w ∧ ((ψ.loc w (SymplecticTransfer.unif w) : ℂˣ) : ℂ) = c) :
    P.cj (IsCMField.complexConj L).toRingEquiv = P.dual.tw ψ := by
  refine PolarisedDeformation.kb2.cusp_injective_isobaric_singleton (BaseChangeAndInduction.Main.isobaricStrongMultiplicityOne_holds₂ L _ _ (PolarisedDeformation.kb2.unitary_isobaric_singleton₂ hN (AutomorphicRepresentationsGL.ArthurClozelStrongLifting.unitary_cj_of_unitary hU _)) (PolarisedDeformation.kb2.unitary_isobaric_singleton₂ hN (twU hN hU.dual uψ)) ?_)
  filter_upwards [H] with w hw
  obtain ⟨a, c, s1, e1, s2, e2, s3, e3⟩ := hw
  have b := (BaseChangeAndInduction.UnitarityOfLifts.spherical_and_satake_conj_below BaseChangeAndInduction.Main.glob BaseChangeAndInduction.Main.exponentBounds_holds P hN hU (IsCMField.complexConj L).toRingEquiv (cP w) s2).2
  have eb : AutomorphicTensorProduct.below (IsCMField.complexConj L).toRingEquiv.toRingHom (cP w) = w :=
    (UnitarySimilitudeShimura.ImaginaryQuadraticFields₂.cv_eq_cPl_apply (cP w)).trans (UnitaryLift.conjPlace_conjPlace₆ w)
  rw [eb] at b
  have sd := BaseChangeAndInduction.UnitarityOfLifts.sat_dual BaseChangeAndInduction.Main.glob BaseChangeAndInduction.Main.exponentBounds_holds P hN hU w s1
  have t := BaseChangeAndInduction.SupportCharacterSeparation.sat_tw BaseChangeAndInduction.Main.glob P.dual hN ψ sd.1 (TotallyRealModularity.QuadraticExtensionCharacter.sph_tw s3 sd.1)
  simp only [AutomorphicTensorProduct.satI, Multiset.singleton_bind]
  show AutomorphicTensorProduct.sat ((P.cj (IsCMField.complexConj L).toRingEquiv).loc w) = AutomorphicTensorProduct.sat ((P.dual.tw ψ).loc w)
  rw [b, t, sd.2, e2, e1, e3, Multiset.map_map]
  refine Multiset.map_congr rfl fun z _ => ?_
  simp [mul_comm]
theorem ofReal_sq_cpow (r : ℝ) (hr : 0 < r) (s : ℂ) : ((r ^ 2 : ℝ) : ℂ) ^ s = (r : ℂ) ^ (2 * s) := by
  have h1 : ((r ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (pow_pos hr 2).ne'
  have h2 : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  rw [Complex.cpow_def_of_ne_zero h1, Complex.cpow_def_of_ne_zero h2, ← Complex.ofReal_log (pow_pos hr 2).le,
    ← Complex.ofReal_log hr.le, Real.log_pow]
  push_cast; ring
theorem inf_twist_eq_map_add₂ (π : Cusp L (Fin N)) (χ : Hecke L) (u : ℂ) (i : CP L) (h : ∀ y : ℂˣ, (χ.co i y : ℂ) = AutomorphicRepresentationsGL.chC 0 u y) :
    (π.tw χ).inf (AutomorphicRepresentationsGL.coE i) = (π.inf (AutomorphicRepresentationsGL.coE i)).map (· + u) := by
  show (π.tw χ).inf i.1.embedding = (π.inf i.1.embedding).map _
  rw [RankinSelbergTheory.UnitaryExponents.inf_emb, RankinSelbergTheory.UnitaryExponents.inf_emb, ArchimedeanWhittakerTheory.TemperednessPoleOrders.complexParameter_twist π χ i 0 u h]
  simp only [AutomorphicRepresentationsGL.pz, Multiset.map_map, Function.comp]
  refine Multiset.map_congr rfl fun a _ => ?_
  push_cast; ring
theorem pos_of {F : CharactersWithLocalConditions.Fld} [NumberField F] [IsTotallyReal F] (h : F ≤ L) (hN : 0 < N) {P : Cusp L (Fin N)} {ω : Hecke F}
    (uω : ∀ x, ‖(ω.χ x : ℂ)‖ = 1) (rel : P.cj (IsCMField.complexConj L).toRingEquiv = P.dual.tw (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm h ω))
    (hre : ∀ τ, ∀ z ∈ P.inf τ, z.im = 0) (hne : ∀ τ, P.inf τ ≠ 0) (w : RP F) (y : ℝˣ) (hy : 0 < (y : ℝ)) : ω.re w y = 1 := by
  let _ := (AutomorphicRepresentationsGL.incl h).toAlgebra
  obtain ⟨b, t, x, hc⟩ := AutomorphicRepresentationsGL.real_char (ω.re w) (ω.re_cont w)
  have hpos : ∀ r : ℝˣ, 0 < (r : ℝ) → ((ω.re w r : ℂˣ) : ℂ) = ((r : ℝ) : ℂ) ^ ((x : ℂ) + t * Complex.I) := fun r hr => by
    rw [hc r, AutomorphicRepresentationsGL.chR, sign_pos hr, abs_of_pos hr]
    simp
  have x0 : x = 0 := by
    have r2 : (0 : ℝ) < ((Units.mk0 (2 : ℝ) two_ne_zero : ℝˣ) : ℝ) := by simp
    have e1 := hpos _ r2
    have e2 : ‖((ω.re w (Units.mk0 (2 : ℝ) two_ne_zero) : ℂˣ) : ℂ)‖ = 1 := uω _
    rw [e1, Complex.norm_cpow_eq_rpow_re_of_pos (by simp)] at e2
    have e3 : (2 : ℝ) ^ x = 1 := by simpa using e2
    have e4 := congrArg Real.log e3
    rw [Real.log_rpow (by norm_num), Real.log_one] at e4
    exact (mul_eq_zero.1 e4).resolve_right (Real.log_ne_zero_of_pos_of_ne_one (by norm_num) (by norm_num))
  subst x0
  obtain ⟨i, hi⟩ : ∃ i : CP L, (AutomorphicRepresentationsGL.coE i).comp (algebraMap F L) = w.1.embedding := by
    obtain ⟨j, hj⟩ := CharactersWithLocalConditions.exists_ext F w.1.embedding
    have hr : ComplexEmbedding.conjugate w.1.embedding = w.1.embedding := ComplexEmbedding.isReal_iff.1 (InfinitePlace.isReal_iff.1 w.2)
    have e0 : (j.comp (algebraMap L CharactersWithLocalConditions.Qb)).comp (algebraMap F L) = w.1.embedding :=
      RingHom.ext fun x => hj x
    obtain ⟨i, hi | hi⟩ := TwistInfinitesimalCharacter.emb_cases' (j.comp (algebraMap L CharactersWithLocalConditions.Qb))
    · exact ⟨i, by rw [← hi]; exact e0⟩
    · refine ⟨i, ?_⟩
      have e1 : ComplexEmbedding.conjugate ((AutomorphicRepresentationsGL.coE i).comp (algebraMap F L)) = w.1.embedding := by rw [← e0, hi]; rfl
      calc (AutomorphicRepresentationsGL.coE i).comp (algebraMap F L) = ComplexEmbedding.conjugate (ComplexEmbedding.conjugate ((AutomorphicRepresentationsGL.coE i).comp (algebraMap F L))) := (star_star _).symm
        _ = ComplexEmbedding.conjugate w.1.embedding := congrArg _ e1
        _ = w.1.embedding := hr
  have hψ : ∀ z : ℂˣ, (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm h ω).χ (iC i z) = ω.re w (Units.map Complex.normSq.toMonoidHom z) := fun z => by
    show ω.χ (AutomorphicRepresentationsGL.nmI F (iC i z)) = _
    rw [← iE_coE_eq_iC, AutomorphicRepresentationsGL.relativeIdeleNorm_embeddingInclusion, hi]
    exact congrArg ω.χ (AutomorphicRepresentationsGL.embeddingCases_real _ _ _ w)
  let ν : Hecke L := (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm h ω).pow (-1)
  have hν : ∀ z : ℂˣ, (ν.co i z : ℂ) = AutomorphicRepresentationsGL.chC 0 (-(t * Complex.I)) z := fun z => by
    have e0 : ν.co i z = ((LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm h ω).χ (iC i z)) ^ (-1 : ℤ) := rfl
    have n0 : 0 < ‖(z : ℂ)‖ := norm_pos_iff.2 z.ne_zero
    have e1 : 0 < ((Units.map Complex.normSq.toMonoidHom z : ℝˣ) : ℝ) := by
      show 0 < Complex.normSq z
      exact Complex.normSq_pos.2 z.ne_zero
    have e2 : ((Units.map Complex.normSq.toMonoidHom z : ℝˣ) : ℝ) = ‖(z : ℂ)‖ ^ 2 := Complex.normSq_eq_norm_sq _
    rw [e0, hψ, zpow_neg_one, Units.val_inv_eq_inv_val, hpos _ e1, e2, ofReal_sq_cpow _ n0, AutomorphicRepresentationsGL.chC]
    simp only [zpow_zero, one_mul, Complex.ofReal_zero, zero_add]
    rw [mul_neg, Complex.cpow_neg]
  have dual : (P.cj (IsCMField.complexConj L).toRingEquiv).dual = P.tw ν := by
    rw [rel, AutomorphicRepresentationsGL.dual_tw, Cusp.dual_dual]
  have e3 : (P.tw ν).inf (AutomorphicRepresentationsGL.coE i) = (P.inf (ComplexEmbedding.conjugate (AutomorphicRepresentationsGL.coE i))).map (- ·) := by
    rw [← dual]
    exact TwistInfinitesimalCharacter.infinitesimalCharacter_conjugateDual (AutomorphicTensorProduct.cf P hN) _
  rw [inf_twist_eq_map_add₂ P ν _ i hν] at e3
  obtain ⟨z, hz⟩ := Multiset.exists_mem_of_ne_zero (hne (AutomorphicRepresentationsGL.coE i))
  have hm : z + -(t * Complex.I) ∈ (P.inf (ComplexEmbedding.conjugate (AutomorphicRepresentationsGL.coE i))).map (- ·) := by
    rw [← e3]; exact Multiset.mem_map_of_mem _ hz
  obtain ⟨z', hz', e4⟩ := Multiset.mem_map.1 hm
  have t0 : t = 0 := by
    have i1 := hre _ _ hz
    have i2 := hre _ _ hz'
    have := congrArg Complex.im e4
    simp [i1, i2] at this
    linarith
  subst t0
  refine Units.ext ?_
  rw [hpos y hy]
  simp
end
end GaloisRepBaseChangeInduction
end UnitaryTraceFormula
end
end
