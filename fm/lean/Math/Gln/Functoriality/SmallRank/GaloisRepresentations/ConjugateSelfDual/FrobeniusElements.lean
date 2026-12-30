import Gln.Functoriality.SmallRank.GaloisRepresentations.ConjugateSelfDual.NonSplitPlaces
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.AutomorphicForms.WeightCongruences.FrobeniusDensity
import Gln.Functoriality.SmallRank.ClassFieldTheory.Reciprocity.Chebotarev
import Gln.Functoriality.SmallRank.ModuliSpaces.IntegralModels.SplitPlaces
import Gln.Functoriality.SmallRank.GaloisRepresentations.RankOne.LocalGlobalCompatibility
import Gln.Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.ChebotarevDegreeOne
import Gln.Functoriality.SmallRank.GaloisRepresentations.AttachedRepresentations.HeckeCharacters
import Gln.Functoriality.SmallRank.GaloisRepresentations.RankOne.LiftingTheorems
import Gln.Functoriality.SmallRank.TraceFormula.UnitaryComparison.SplitPlaceSequence
import Gln.Functoriality.SmallRank.GaloisRepresentations.PotentialAutomorphy.TwistingAndInduction
import Gln.Functoriality.SmallRank.GaloisRepresentations.ConjugateSelfDual.ArchimedeanParameters
import Gln.Functoriality.SmallRank.PadicGroups.Characters.GeneralLinearGroup
import Gln.Functoriality.SmallRank.HeckeAlgebras.SphericalOperators.SphericalVectors
import Gln.Functoriality.SmallRank.HeckeAlgebras.TaylorWilesSystems.JointEigenvaluesModuloPrimes
import Gln.Functoriality.SmallRank.GaloisRepresentations.AttachedRepresentations.ClozelConjugation
section
open scoped NumberField TensorProduct Matrix Topology Classical Matrix.Norms.Operator
open NumberField MeasureTheory Polynomial Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL (Cusp)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open UnitaryBaseChange LocalHarmonicAnalysis SimpleTraceFormula TR
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceFormula.AttachedGaloisRepresentation

open AutomorphicRepresentationsGL (Hecke)
variable {k : Fld} [NumberField k] [IsCMField k] {p : ℕ} [Fact p.Prime] {ι : Ql p ≃+* ℂ} {N n : ℕ} {E₀ : Fld}

theorem tr_dense {X : Type} [TopologicalSpace X] [T2Space X] {f f' : G → X} (h : ContinuousOn f (Gal k))
    (h' : ContinuousOn f' (Gal k)) (B : Finset ℕ)
    (e : ∀ (P : Ideal Zb) (_ : P.IsMaximal), Off B P → Dec P ≤ Gal k → ∀ φ, IsFrob k P φ → f φ⁻¹ = f' φ⁻¹) :
    ∀ g ∈ Gal k, f g = f' g := by
  have hc : Chebotarev := WeilDeligneTheory.chebotarev ClassFieldsTheory.chebotarev_holds₂
  have sub : {g : G | ∃ P : Ideal Zb, ∃ _ : P.IsMaximal, Off B P ∧ Dec P ≤ Gal k ∧ ∃ φ, IsFrob k P φ ∧ g = φ⁻¹} ⊆
      (Gal k : Set G) := by
    rintro _ ⟨P, _, _, _, φ, hφ, rfl⟩
    exact inv_mem hφ.1
  intro g hg
  exact Set.EqOn.of_subset_closure (by rintro _ ⟨P, a, b, c, φ, d, rfl⟩; exact e P a b c φ d) h h' sub
    (UnitarySimilitudeShimura.Cg.dense_set hc B) hg

theorem ex_B {T : Set (Pl k)} (hT : T.Finite) : ∃ B : Finset ℕ, ∀ (P : Ideal Zb) [P.IsMaximal], Off B P → CharactersWithLocalConditions.placeUnderMaximalIdeal₃ k P ∉ T := by
  have hpv : ∀ v : Pl k, ∃ q : ℕ, q.Prime ∧ (q : 𝓞 k) ∈ v.asIdeal := fun v => by
    obtain ⟨P, hP, e⟩ := WeilDeligneTheory.exists_over k v
    have := hP
    obtain ⟨q, hq, hqP⟩ := exists_prime_under P
    exact ⟨q, hq, e ▸ (nat_mem_under k P q).2 hqP⟩
  choose f f1 f2 using hpv
  refine ⟨hT.toFinset.image f, fun P _ o m => ?_⟩
  refine o (f _) (Finset.mem_image.2 ⟨_, hT.mem_toFinset.2 m, rfl⟩) (f1 _) ?_
  exact (CharactersWithLocalConditions.nat_mem_under k P _).1 (f2 (CharactersWithLocalConditions.placeUnderMaximalIdeal₃ k P))

theorem charpoly_frobenius_inv_eq {r r' : Rep N (Ol p)} {P : Ideal Zb} {H : ℂ[X]} (h : UnitarySimilitudeShimura.HasFrobeniusCharpoly ι k P r H) (h' : UnitarySimilitudeShimura.HasFrobeniusCharpoly ι k P r' H)
    {φ : G} (hφ : IsFrob k P φ) : (gen r φ⁻¹).val.charpoly = (gen r' φ⁻¹).val.charpoly :=
  Polynomial.map_injective _ ι.toRingHom.injective ((h.2 φ hφ).trans (h'.2 φ hφ).symm)

theorem cont_tr {r : Rep N (Ol p)} (h : IsRep (Gal k) r) :
    ContinuousOn (fun g => (gen r g).val.trace) (Gal k : Set G) :=
  continuous_id.matrix_trace.comp_continuousOn h.2

theorem tr1 {r : Rep 1 (Ol p)} {P : Ideal Zb} {a : ℂ} (h : UnitarySimilitudeShimura.HasFrobeniusCharpoly ι k P r (X - C a)) {φ : G} (hφ : IsFrob k P φ) :
    ι (gen r φ⁻¹).val.trace = a := by
  have e := congrArg Polynomial.nextCoeff (h.2 φ hφ)
  rw [show ι.toRingHom = (ι : Ql p →+* ℂ) from rfl, Polynomial.nextCoeff_map ι.injective, Polynomial.nextCoeff_X_sub_C] at e
  rw [Matrix.trace_eq_neg_charpoly_nextCoeff, map_neg]
  exact neg_eq_iff_eq_neg.2 e

theorem frobenius_eigenvalue_eq_of_eventually_split (hb : UnitarySimilitudeShimura.Base k E₀) {c c' : Rep 1 (Ol p)} (hc : IsRep (Gal k) c) (hc' : IsRep (Gal k) c')
    {F : Set (Pl k)} (hF : F.Finite) {z z' : Pl k → ℂ} (f : ∀ w (v : UnitarySimilitudeShimura.Over k w), w ∉ F → UnitarySimilitudeShimura.HasFrobeniusCharpoly ι k v.P c (X - C (z w)))
    (f' : ∀ w (v : UnitarySimilitudeShimura.Over k w), w ∉ F → UnitarySimilitudeShimura.HasFrobeniusCharpoly ι k v.P c' (X - C (z' w)))
    (e : ∀ᶠ w in cofinite, UnitarySimilitudeShimura.SplitE E₀ w → z w = z' w) : ∀ w ∉ F, z w = z' w := by
  have fe := eventually_cofinite.1 e
  obtain ⟨B, hB⟩ := ex_B (hF.union fe)
  have tr := tr_dense (cont_tr hc) (cont_tr hc') B fun P hP o hD φ hφ => by
    have hm := hB P o
    have hw : CharactersWithLocalConditions.placeUnderMaximalIdeal₃ k P ∉ F := fun q => hm (.inl q)
    have he : z (CharactersWithLocalConditions.placeUnderMaximalIdeal₃ k P) = z' (CharactersWithLocalConditions.placeUnderMaximalIdeal₃ k P) := by
      by_contra ne
      exact hm (.inr fun q => ne (q (UnitaryShimuraModels.GenericFibreUniqueness.split_of_dec hb P hD)))
    have a := f _ ⟨P, hP, rfl⟩ hw
    have b := f' _ ⟨P, hP, rfl⟩ hw
    rw [← he] at b
    have := charpoly_frobenius_inv_eq a b hφ
    simp only [Matrix.trace_eq_neg_charpoly_nextCoeff, this]
  intro w hw
  obtain ⟨P, hP, ev⟩ := WeilDeligneTheory.exists_over k w
  have := hP
  let v : UnitarySimilitudeShimura.Over k w := ⟨P, hP, ev.symm⟩
  obtain ⟨φ, hφ⟩ := exists_frob k P
  rw [← tr1 (f w v hw) hφ, ← tr1 (f' w v hw) hφ, tr _ (inv_mem hφ.1)]
end UnitaryTraceFormula.AttachedGaloisRepresentation
end
end
section
open scoped NumberField TensorProduct Matrix Topology Classical Matrix.Norms.Operator
open NumberField MeasureTheory Polynomial Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL (Cusp)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open UnitaryBaseChange LocalHarmonicAnalysis SimpleTraceFormula TR
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceFormula.AttachedGaloisRepresentation

open AutomorphicRepresentationsGL (Hecke)
variable {k : Fld} [NumberField k] [IsCMField k] {p : ℕ} [Fact p.Prime] {ι : Ql p ≃+* ℂ} {N n : ℕ} {E₀ : Fld}

def HasInfinityType₂ (χ : Hecke k) (m m' : AutomorphicRepresentationsGL.CP k → ℤ) : Prop := ∀ (i : AutomorphicRepresentationsGL.CP k) (z : ℂˣ),
  (χ.χ ((1, Pi.mulSingle i z), 1) : ℂ) = z.val ^ m i * star z.val ^ m' i

theorem hasInfinityType_mul {χ η : Hecke k} {m m' a a' : AutomorphicRepresentationsGL.CP k → ℤ} (h : HasInfinityType₂ χ m m') (h' : HasInfinityType₂ η a a') :
    HasInfinityType₂ (χ.mul η) (m + a) (m' + a') := fun i z => by
  have hz : star z.val ≠ 0 := star_ne_zero.2 z.ne_zero
  show ((χ.χ _ * η.χ _ : ℂˣ) : ℂ) = _
  rw [Units.val_mul, h, h', Pi.add_apply, Pi.add_apply, zpow_add₀ z.ne_zero, zpow_add₀ hz]
  ring

theorem hasInfinityType_pow {χ : Hecke k} {m m' : AutomorphicRepresentationsGL.CP k → ℤ} (h : HasInfinityType₂ χ m m') (e : ℤ) :
    HasInfinityType₂ (χ.pow e) (fun i => e * m i) (fun i => e * m' i) := fun i z => by
  show ((χ.χ _ ^ e : ℂˣ) : ℂ) = _
  rw [Units.val_zpow_eq_zpow_val, h, mul_zpow, ← zpow_mul, ← zpow_mul, mul_comm (m i), mul_comm (m' i)]

theorem hasInfinityType_of_weight {χ : Hecke k} {a : (k →+* ℂ) → Fin 1 → ℤ} (h : χ.cusp.Wt a) :
    HasInfinityType₂ χ (fun i => -a (AutomorphicRepresentationsGL.coE i) 0) (fun i => -a (ComplexEmbedding.conjugate (AutomorphicRepresentationsGL.coE i)) 0) := fun i z =>
  LocalCoefficients.Gal.wt_co h i z

def kap (μ : Hecke k) : Hecke k := (μ.pow (-1)).mul (Hecke.abs k (-1 / 2))

theorem kap_unif (μ : Hecke k) (v : Pl k) :
    (((kap μ).loc v (SymplecticTransfer.unif v) : ℂˣ) : ℂ) = ((√(SymplecticTransfer.qv v : ℝ) : ℝ) : ℂ) * ((μ.loc v (SymplecticTransfer.unif v) : ℂˣ) : ℂ)⁻¹ := by
  rw [kap, TotallyRealModularity.ChebotarevDegreeOne₃.mul_unif, LocalCoefficients.Lift.pow_loc]
  simp

theorem kap_unr {μ : Hecke k} {v : Pl k} (u : LocalCoefficients.BaseChangeRankOne.IsUnramifiedLocalChar (μ.loc v)) : LocalCoefficients.BaseChangeRankOne.IsUnramifiedLocalChar ((kap μ).loc v) := by
  refine TotallyRealModularity.ChebotarevDegreeOne₃.mul_unr (χ := μ.pow (-1)) fun x hx => ?_
  rw [LocalCoefficients.Lift.pow_loc, u x hx, one_zpow]

theorem idelicNorm_mulSingle_complex (i : AutomorphicRepresentationsGL.CP k) (z : ℂˣ) : AutomorphicRepresentationsGL.abI (((1, Pi.mulSingle i z), 1) : AutomorphicRepresentationsGL.IdeleGroup₃ k) = ‖z.val‖ ^ 2 := by
  have e : ∏ w : AutomorphicRepresentationsGL.CP k, ‖(((Pi.mulSingle i z : AutomorphicRepresentationsGL.CP k → ℂˣ) w : ℂˣ) : ℂ)‖ ^ 2 = ‖z.val‖ ^ 2 := by
    rw [Finset.prod_eq_single i (fun b _ hb => by simp [Pi.mulSingle_eq_of_ne hb]) (by simp)]
    simp
  simp [AutomorphicRepresentationsGL.abI, e]

theorem hasInfinityType_kappa {μ : Hecke k} (hμ : IsSplittingCharacter μ) : HasInfinityType₂ (kap μ) 0 (-1) := fun i z => by
  have z0 : z.val ≠ 0 := z.ne_zero
  have r0 : ‖z.val‖ ≠ 0 := norm_ne_zero_iff.2 z0
  have r0' : (‖z.val‖ : ℂ) ≠ 0 := by exact_mod_cast r0
  show (((μ.χ _ ^ (-1 : ℤ)) * (Hecke.abs k (-1 / 2)).χ _ : ℂˣ) : ℂ) = _
  have e : (((Hecke.abs k (-1 / 2)).χ (((1, Pi.mulSingle i z), 1) : AutomorphicRepresentationsGL.IdeleGroup₃ k) : ℂˣ) : ℂ) = (‖z.val‖ : ℂ)⁻¹ := by
    show ((AutomorphicRepresentationsGL.abI _ : ℝ) : ℂ) ^ (-1 / 2 : ℂ) = _
    rw [idelicNorm_mulSingle_complex, show (-1 / 2 : ℂ) = ((-1 / 2 : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_cpow (by positivity),
      ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
    norm_num [Real.rpow_neg_one]
  rw [Units.val_mul, Units.val_zpow_eq_zpow_val, hμ.inf, e]
  have c : star z.val = (‖z.val‖ : ℂ) ^ 2 / z.val := by
    rw [eq_div_iff z0, ← Complex.mul_conj' z.val, mul_comm]; rfl
  simp only [Pi.zero_apply, Pi.neg_apply, Pi.one_apply, zpow_zero, one_mul, zpow_neg, zpow_one, c]
  field_simp

theorem hasInfinityType_splittingCharacter_sq {μ : Hecke k} (hμ : IsSplittingCharacter μ) : HasInfinityType₂ (μ.pow 2) (fun _ => -1) (fun _ => 1) := fun i z => by
  have z0 : z.val ≠ 0 := z.ne_zero
  show ((μ.χ _ ^ (2 : ℤ) : ℂˣ) : ℂ) = _
  have c : star z.val = (‖z.val‖ : ℂ) ^ 2 / z.val := by
    rw [eq_div_iff z0, ← Complex.mul_conj' z.val, mul_comm]; rfl
  rw [Units.val_zpow_eq_zpow_val, hμ.inf]
  simp only [zpow_neg, zpow_one, c]
  field_simp

theorem char_rep (h1 : GaloisAlgebraicCharacter) (ι : Ql p ≃+* ℂ) {χ : Hecke k} {m m' : AutomorphicRepresentationsGL.CP k → ℤ} (h : HasInfinityType₂ χ m m') :
    ∃ c : Rep 1 (Ol p), IsRep (Gal k) c ∧ ∀ w (v : UnitarySimilitudeShimura.Over k w), w ∉ ovP k p → LocalCoefficients.BaseChangeRankOne.IsUnramifiedLocalChar (χ.loc w) →
      UnitarySimilitudeShimura.HasFrobeniusCharpoly ι k v.P c (X - C (χ.loc w (SymplecticTransfer.unif w) : ℂ)) := h1 k p ι χ m m' h

theorem semisimple_of_rank_one₂ (r : Rep 1 (Ql p)) (H : Subgroup G) : AutomorphicRepresentationsGL.IsSemisimpleOn₂ H r := fun V hV => by
  have : IsSimpleOrder (Submodule (Ql p) (Fin 1 → Ql p)) :=
    is_simple_module_of_finrank_eq_one (K := Ql p) (V := Fin 1 → Ql p) (by simp)
  rcases IsSimpleOrder.eq_bot_or_eq_top V with h | h
  · exact ⟨⊤, fun g _ v _ => trivial, h ▸ isCompl_bot_top⟩
  · exact ⟨⊥, fun g _ v hv => by rw [(Submodule.mem_bot _).1 hv]; simp, h ▸ isCompl_top_bot⟩

theorem hp1 (w : Pl k) (z : ℂ) : NormalizedHeckePolynomial 1 w {z} = X - C z := by simp [NormalizedHeckePolynomial]

theorem attached_character {c : Rep 1 (Ol p)} {χ : Hecke k} (hc : IsRep (Gal k) c)
    (f : ∀ w (v : UnitarySimilitudeShimura.Over k w), w ∉ ovP k p → LocalCoefficients.BaseChangeRankOne.IsUnramifiedLocalChar (χ.loc w) → UnitarySimilitudeShimura.HasFrobeniusCharpoly ι k v.P c (X - C (χ.loc w (SymplecticTransfer.unif w) : ℂ)))
    {S : Set (Pl k)} {lam : Pl k → Multiset ℂ} (hs : ovP k p ⊆ S)
    (h : ∀ w ∉ S, UnitarySimilitudeShimura.SplitE E₀ w → LocalCoefficients.BaseChangeRankOne.IsUnramifiedLocalChar (χ.loc w) ∧ lam w = {(χ.loc w (SymplecticTransfer.unif w) : ℂ)}) : AtS ι E₀ S lam c :=
  ⟨hc, semisimple_of_rank_one₂ _ _, fun w v hw hsp => by
    obtain ⟨a, b⟩ := h w hw hsp
    rw [b, hp1]
    exact f w v (fun q => hw (hs q)) a⟩

theorem ex_char (P : Cusp k (Fin 1)) : ∃ χ : Hecke k, P = χ.cusp := by
  obtain ⟨ω, h⟩ := P.exists_cc
  exact ⟨ω, Subtype.ext h.isChar⟩

theorem sph_iff (χ : Hecke k) (v : Pl k) : (χ.cusp.loc v).Sph ↔ LocalCoefficients.BaseChangeRankOne.IsUnramifiedLocalChar (χ.loc v) := (LocalCoefficients.BaseChangeRankOne.one_loc χ v).sph

theorem satake_character_eq_singleton {χ : Hecke k} {v : Pl k} (s : (χ.cusp.loc v).Sph) :
    AutomorphicTensorProduct.sat (χ.cusp.loc v) = {((χ.loc v (SymplecticTransfer.unif v) : ℂˣ) : ℂ)} := PolarisedDeformation.quotientKrullDim.satake_heckeChar_eq_singleton χ ((sph_iff χ v).1 s)

theorem exists_galoisRep_rank_one (h1 : GaloisAlgebraicCharacter) {χ : Hecke k} {a : (k →+* ℂ) → Fin 1 → ℤ} (hW : χ.cusp.Wt a) {S : Set (Pl k)}
    {lam : Pl k → Multiset ℂ} (hs : ovP k p ⊆ S)
    (h : ∀ w ∉ S, UnitarySimilitudeShimura.SplitE E₀ w → (χ.cusp.loc w).Sph ∧ lam w = AutomorphicTensorProduct.sat (χ.cusp.loc w)) :
    ∃ r : Rep 1 (Ol p), AtS ι E₀ S lam r := by
  obtain ⟨c, hc, f⟩ := char_rep h1 ι (hasInfinityType_of_weight hW)
  exact ⟨c, attached_character hc f hs fun w hw hp => by
    obtain ⟨a, b⟩ := h w hw hp
    exact ⟨(sph_iff χ w).1 a, b.trans (satake_character_eq_singleton a)⟩⟩
end UnitaryTraceFormula.AttachedGaloisRepresentation
end
end
section
open scoped NumberField TensorProduct Matrix Topology Classical Matrix.Norms.Operator
open NumberField MeasureTheory Polynomial Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL (Cusp)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open UnitaryBaseChange LocalHarmonicAnalysis SimpleTraceFormula TR
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceFormula.AttachedGaloisRepresentation

open AutomorphicRepresentationsGL (Hecke)
variable {k : Fld} [NumberField k] [IsCMField k] {p : ℕ} [Fact p.Prime] {ι : Ql p ≃+* ℂ} {N n : ℕ} {E₀ : Fld}

theorem exists_mem_placesOver : ∃ w : Pl k, w ∈ ovP k p := by
  have hp : p.Prime := Fact.out
  have hm : (Ideal.span {(p : ℤ)}).IsMaximal := Int.ideal_span_isMaximal_of_prime p
  obtain ⟨Q, hQ, e⟩ := CompatibilityTheory.Ideal.exists_ideal_over_maximal_of_isIntegral (S := 𝓞 k) (Ideal.span {(p : ℤ)}) (by
    rw [(RingHom.injective_iff_ker_eq_bot (algebraMap ℤ (𝓞 k))).1 (FaithfulSMul.algebraMap_injective _ _)]
    exact bot_le)
  refine ⟨⟨Q, hQ.isPrime, Ring.ne_bot_of_isMaximal_of_not_isField hQ (RingOfIntegers.not_isField k)⟩, ?_⟩
  have : (p : ℤ) ∈ Q.comap (algebraMap ℤ (𝓞 k)) := e ▸ Ideal.mem_span_singleton_self _
  show (p : 𝓞 k) ∈ Q
  simpa using this

theorem a_eq {a b : (k →+* ℂ) → Fin N → ℤ} (ha : ∀ τ i, a (ComplexEmbedding.conjugate τ) i = -a τ i.rev)
    (hb : ∀ τ i, b (ComplexEmbedding.conjugate τ) i = -b τ i.rev) (h : ∀ i : AutomorphicRepresentationsGL.CP k, a (AutomorphicRepresentationsGL.coE i) = b (AutomorphicRepresentationsGL.coE i)) :
    a = b := by
  funext τ
  have c : (InfinitePlace.mk τ).IsComplex := IsTotallyComplex.isComplex _
  have e := h ⟨_, c⟩
  rcases InfinitePlace.embedding_mk_eq τ with q | q
  · have e' : AutomorphicRepresentationsGL.coE (⟨_, c⟩ : AutomorphicRepresentationsGL.CP k) = τ := q
    rwa [e'] at e
  · have e' : AutomorphicRepresentationsGL.coE (⟨_, c⟩ : AutomorphicRepresentationsGL.CP k) = ComplexEmbedding.conjugate τ := q
    rw [e'] at e
    funext j
    have := ha (ComplexEmbedding.conjugate τ) j
    have t := hb (ComplexEmbedding.conjugate τ) j
    rw [show ComplexEmbedding.conjugate (ComplexEmbedding.conjugate τ) = τ from star_star τ] at this t
    rw [this, t, e]

theorem spherical_and_eq_satake_of_split (I : SpectralInputs) {l : AlgebraicWeight₂ (A0 k n)} (D : DefiniteUnitaryForms₂ l) {Y : Submodule ℂ D.M.Y} (irr : IsIrreducibleSubrepresentation D.M Y)
    {Pi : Cusp k (Fin (n + 1))} (bc : D.IsUnitaryBaseChange₃ Y Pi) {S : Set (Pl k)} {lam : Pl k → Multiset ℂ} (of : D.Off Y S lam)
    {w : Pl k} (hw : w ∉ S) (hs : cP w ≠ w) : (Pi.loc w).Sph ∧ lam w = AutomorphicTensorProduct.sat (Pi.loc w) := by
  obtain ⟨ρ, a, b, c⟩ := of w hw hs
  obtain ⟨d, e⟩ := sat_eq I a.1 (uniq I D irr hs a (bc.2.2 w hs)) b
  exact ⟨d, c.symm.trans e.symm⟩

theorem lim_core (I : SpectralInputs) (hU : Up) (hF : SupercuspidalCongruences) (hM : GaloisLimitsAndTwists) {l l' : AlgebraicWeight₂ (A0 k n)} (D : DefiniteUnitaryForms₂ l) (D' : DefiniteUnitaryForms₂ l')
    {Y : Submodule ℂ D.M.Y} (S : Finset (Pl k)) {lam : Pl k → Multiset ℂ} (hb : UnitarySimilitudeShimura.Base k E₀) (hB : IsLargeCMField k (n + 1))
    (hsp : ∀ w ∈ ovP k p, cP w ≠ w) (hS : ∀ w ∈ ovP k p, w ∈ S) (sym : ∀ w ∈ S, cP w ∈ S)
    (irr : IsIrreducibleSubrepresentation D.M Y) (sph : IsSphericalAtInertPlaces D.q D.M Y) (off : D.Off Y S lam)
    (H : ∀ w₀ ∈ ovP k p, ∀ (Y' : Submodule ℂ D'.M.Y) lam' Pi ρ, IsIrreducibleSubrepresentation D'.M Y' → IsSphericalAtInertPlaces D'.q D'.M Y' →
      IsSplitLocalComponent D'.q D'.M Y' w₀ ρ → AutomorphicRepresentationsGL.SC ρ → D'.IsUnitaryBaseChange₃ Y' Pi → D'.Off Y' S lam' → ∃ r : Rep (n + 1) (Ol p), AtS ι E₀ S lam' r) :
    ∃ r : Rep (n + 1) (Ol p), AtS ι E₀ S lam r := by
  obtain ⟨w₀, h₀⟩ := exists_mem_placesOver (k := k) (p := p)
  obtain ⟨a, ha, hE, hm⟩ := hF k p ι n l l' D D' Y S lam w₀ hB.1.1 (fun w hw => ⟨hsp w hw, hS w hw⟩) h₀ sym irr sph off
  refine (hM k p ι E₀ (n + 1) hb).1 S lam a hS ha hE fun m => ?_
  obtain ⟨J, fJ, Y', lam', b, h1, h2⟩ := hm m
  refine ⟨J, fJ, lam', b, fun j => ?_, h2⟩
  obtain ⟨i, s, ⟨ρ, lc, sc⟩, of, ev⟩ := h1 j
  obtain ⟨Pi, hPi⟩ := (hU k n hB l' D' (Y' j) i s).2 ⟨w₀, ρ, hsp w₀ h₀, lc, sc⟩
  exact ⟨ev, H w₀ h₀ (Y' j) (lam' j) Pi ρ i s lc sc hPi of⟩

theorem sc_tr {w : Pl k} {ρ ρ' : Rp (GLv (Fin N) w)} (h : AutomorphicRepresentationsGL.SC ρ) (e : AutomorphicRepresentationsGL.IsIsomorphicRep ρ ρ') (g : ρ'.Good) : AutomorphicRepresentationsGL.SC ρ' :=
  ⟨h.1, g, RamanujanSelberg.CompletionIsometryTransport.sc_iso e h.2.2⟩

theorem odd_core (I : SpectralInputs) (hU : Up) (hF : SupercuspidalCongruences) (hM : GaloisLimitsAndTwists) (hA : GaloisOddRankSupercuspidal) {l : AlgebraicWeight₂ (A0 k n)} (D : DefiniteUnitaryForms₂ l)
    {Y : Submodule ℂ D.M.Y} (S : Finset (Pl k)) {lam : Pl k → Multiset ℂ} (hb : UnitarySimilitudeShimura.Base k E₀) (hB : IsLargeCMField k (n + 1))
    (hsp : ∀ w ∈ ovP k p, cP w ≠ w) (hS : ∀ w ∈ ovP k p, w ∈ S) (sym : ∀ w ∈ S, cP w ∈ S) (ho : Odd (n + 1)) (h1 : 1 < n + 1)
    (irr : IsIrreducibleSubrepresentation D.M Y) (sph : IsSphericalAtInertPlaces D.q D.M Y) (off : D.Off Y S lam) : ∃ r : Rep (n + 1) (Ol p), AtS ι E₀ S lam r := by
  obtain ⟨l', hl'⟩ := exists_algebraicWeight_of_antitone I (k := k) (n := n) 0 fun i a b _ => le_rfl
  obtain ⟨D'⟩ := ex_df I l'
  refine lim_core I hU hF hM D D' S hb hB hsp hS sym irr sph off fun w₀ h₀ Y' lam' Pi ρ i s lc sc bc of => ?_
  have e0 : l'.a = 0 := a_eq l'.cj (fun _ _ => by simp) fun i => congrFun hl' i
  have c0 : Coh 0 Pi := e0 ▸ bc.1
  have hs0 := hsp w₀ h₀
  have hsc : AutomorphicRepresentationsGL.SC (Pi.loc w₀) := sc_tr sc (uniq I D' i hs0 lc (bc.2.2 w₀ hs0)) (bc.2.2 w₀ hs0).1
  obtain ⟨r, hr⟩ := hA k p ι E₀ (n + 1) Pi w₀ hb hB.1.1 ho h1 c0 bc.2.1 hs0 hsc h₀
  refine ⟨r, attached_of_split_congr hr fun w hw hp => ?_⟩
  obtain ⟨a, b⟩ := spherical_and_eq_satake_of_split I D' i bc of hw (split_ne hp)
  exact ⟨fun q => q.elim (fun q => hw (hS w q)) (fun q => q a), b⟩

theorem card_le (B : AutomorphicTensorProduct.Isob k) : B.card ≤ AutomorphicTensorProduct.rank B := by
  induction B using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have : 0 < a.rk := a.2
    simp only [AutomorphicTensorProduct.rank, Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons] at ih ⊢
    omega

theorem one_core (I : SpectralInputs) (hU : Up) (h1 : GaloisAlgebraicCharacter) {l : AlgebraicWeight₂ (A0 k 0)} (D : DefiniteUnitaryForms₂ l) {Y : Submodule ℂ D.M.Y} {S : Set (Pl k)}
    {lam : Pl k → Multiset ℂ} (hB : IsLargeCMField k (0 + 1)) (hS : ovP k p ⊆ S)
    (irr : IsIrreducibleSubrepresentation D.M Y) (sph : IsSphericalAtInertPlaces D.q D.M Y) (off : D.Off Y S lam) : ∃ r : Rep (0 + 1) (Ol p), AtS ι E₀ S lam r := by
  obtain ⟨W⟩ := UnitaryTraceComparison.Loc.half_ex (E := k)
  rcases (hU k 0 hB l D Y irr sph).1 W with ⟨Pi, bc⟩ | ⟨lam', -, B, hc, hi⟩
  · obtain ⟨χ, rfl⟩ := ex_char Pi
    exact exists_galoisRep_rank_one h1 bc.1.2.2 hS fun w hw hp => by
      obtain ⟨a, b⟩ := spherical_and_eq_satake_of_split I D irr bc off hw (split_ne hp)
      exact ⟨a, b⟩
  · have := card_le B
    rw [hi.1] at this
    omega

theorem drop (hM : GaloisLimitsAndTwists) (hb : UnitarySimilitudeShimura.Base k E₀) {S₀ : Set (Pl k)} (hS : S₀.Finite) {lam : Pl k → Multiset ℂ}
    (H : ∀ x ∉ S₀, ∃ A : Set (Pl k), A.Finite ∧ x ∉ A ∧ ∃ r : Rep N (Ol p), AtS ι E₀ A lam r) :
    ∃ r : Rep N (Ol p), AtS ι E₀ S₀ lam r := by
  have key : ∀ F : Finset (Pl k), (∃ r : Rep N (Ol p), AtS ι E₀ (S₀ ∪ F) lam r) → ∃ r : Rep N (Ol p), AtS ι E₀ S₀ lam r := by
    intro F
    induction F using Finset.induction_on with
    | empty => simp
    | insert x F hx ih =>
      rintro ⟨r, hr⟩
      by_cases hx' : x ∈ S₀
      · refine ih ⟨r, attached_of_split_congr hr fun w hw _ => ⟨fun q => hw ?_, rfl⟩⟩
        rcases q with q | q
        · exact .inl q
        · rcases Finset.mem_insert.1 (by simpa using q) with q | q
          · exact .inl (q ▸ hx')
          · exact .inr q
      · obtain ⟨A, fA, xA, r', hr'⟩ := H x hx'
        have f1 : (S₀ ∪ (insert x F : Finset (Pl k))).Finite := hS.union (Finset.finite_toSet _)
        have f2 : (A ∪ (S₀ ∪ F)).Finite := fA.union (hS.union (Finset.finite_toSet _))
        have h2 : AtS ι E₀ (A ∪ (S₀ ∪ F)) lam r' := attached_of_split_congr hr' fun w hw _ => ⟨fun q => hw (.inl q), rfl⟩
        have h3 := (hM k p ι E₀ N hb).2.1 _ _ lam r r' f1 f2 hr h2
        refine ih ⟨r, attached_of_split_congr h3 fun w hw _ => ⟨fun q => hw ?_, rfl⟩⟩
        obtain ⟨q1, q2⟩ := q
        rcases q2 with q2 | q2
        · rcases q1 with q1 | q1
          · exact .inl q1
          · rcases Finset.mem_insert.1 (by simpa using q1) with e | e
            · exact absurd (e ▸ q2) xA
            · exact .inr e
        · exact q2
  obtain ⟨x, hx⟩ := ((UnitaryTraceComparison.Gl.split_inf k).sdiff hS).nonempty
  obtain ⟨A, fA, -, r, hr⟩ := H x hx.2
  refine key fA.toFinset ⟨r, attached_of_split_congr hr fun w hw _ => ⟨fun q => hw (.inr (by simpa using q)), rfl⟩⟩
end UnitaryTraceFormula.AttachedGaloisRepresentation
end
end
section
open scoped NumberField TensorProduct Matrix Topology Classical Matrix.Norms.Operator
open NumberField MeasureTheory Polynomial Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL (Cusp)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open UnitaryBaseChange LocalHarmonicAnalysis SimpleTraceFormula TR
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceFormula.AttachedGaloisRepresentation

open AutomorphicRepresentationsGL (Hecke)
variable {k : Fld} [NumberField k] [IsCMField k] {p : ℕ} [Fact p.Prime] {ι : Ql p ≃+* ℂ} {N n : ℕ} {E₀ : Fld}

theorem sq_pow {q : ℝ} (hq : 0 < q) (m : ℕ) : ((√q : ℝ) : ℂ) ^ m = (q : ℂ) ^ ((m : ℂ) / 2) := by
  have e : (√q) ^ m = q ^ ((m : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hq.le]
    congr 1; ring
  rw [← Complex.ofReal_pow, e, Complex.ofReal_cpow hq.le]
  push_cast
  rfl

def tw (μ χ : Hecke k) (m : ℕ) : Hecke k := χ.mul ((kap μ).pow m)

theorem tw_unif (μ χ : Hecke k) (m : ℕ) (w : Pl k) : (((tw μ χ m).loc w (SymplecticTransfer.unif w) : ℂˣ) : ℂ) =
    (SymplecticTransfer.qv w : ℂ) ^ ((m : ℂ) / 2) * (((χ.loc w (SymplecticTransfer.unif w) : ℂˣ) : ℂ) * (((μ.loc w (SymplecticTransfer.unif w) : ℂˣ) : ℂ) ^ m)⁻¹) := by
  have hq : (0 : ℝ) < SymplecticTransfer.qv w := SymplecticTransfer.residueCard_pos₃ w
  rw [tw, LocalCoefficients.Lift.mul_loc, LocalCoefficients.Lift.pow_loc, Units.val_mul, Units.val_zpow_eq_zpow_val, kap_unif, zpow_natCast, mul_pow, sq_pow hq,
    inv_pow]
  ring

theorem tw_unr {μ χ : Hecke k} {m : ℕ} {w : Pl k} (a : LocalCoefficients.BaseChangeRankOne.IsUnramifiedLocalChar (μ.loc w)) (b : LocalCoefficients.BaseChangeRankOne.IsUnramifiedLocalChar (χ.loc w)) :
    LocalCoefficients.BaseChangeRankOne.IsUnramifiedLocalChar ((tw μ χ m).loc w) := fun x hx => by
  rw [tw, LocalCoefficients.Lift.mul_loc, LocalCoefficients.Lift.pow_loc, b x hx, kap_unr a x hx]
  simp

theorem exists_hasInfinityType_twist {μ χ : Hecke k} (hμ : IsSplittingCharacter μ) {a a'} (h : HasInfinityType₂ χ a a') (m : ℕ) : ∃ b b', HasInfinityType₂ (tw μ χ m) b b' :=
  ⟨_, _, hasInfinityType_mul h (hasInfinityType_pow (hasInfinityType_kappa hμ) m)⟩

theorem cmb_eq_map_add_singleton (μ χ : Hecke k) (w : Pl k) (α : Multiset ℂ) (s : AutomorphicTensorProduct.sat (χ.cusp.loc w) = {((χ.loc w (SymplecticTransfer.unif w) : ℂˣ) : ℂ)}) :
    twistedParameterSum μ (n + 1) 1 w α (AutomorphicTensorProduct.sat (χ.cusp.loc w)) = α.map (· * (((μ.loc w (SymplecticTransfer.unif w) : ℂˣ) : ℂ) ^ 1)⁻¹) +
      {((χ.loc w (SymplecticTransfer.unif w) : ℂˣ) : ℂ) * (((μ.loc w (SymplecticTransfer.unif w) : ℂˣ) : ℂ) ^ (n + 1))⁻¹} := by
  rw [twistedParameterSum, s]
  simp

theorem ne_split (I : SpectralInputs) (hb : UnitarySimilitudeShimura.Base k E₀) {χ χ' μ : Hecke k} {c c' : Rep 1 (Ol p)} {a : (k →+* ℂ) → Fin 1 → ℤ}
    (hcj : ∀ τ i, a (ComplexEmbedding.conjugate τ) i = -a τ i.rev) (h1 : Coh a χ.cusp) (h1' : Coh a χ'.cusp)
    (hne : χ.cusp ≠ χ'.cusp) {m : ℕ} (hc : IsRep (Gal k) c) (hc' : IsRep (Gal k) c') {F : Set (Pl k)} (hF : F.Finite)
    (f : ∀ w (v : UnitarySimilitudeShimura.Over k w), w ∉ F → UnitarySimilitudeShimura.HasFrobeniusCharpoly ι k v.P c (X - C ((tw μ χ m).loc w (SymplecticTransfer.unif w) : ℂ)))
    (f' : ∀ w (v : UnitarySimilitudeShimura.Over k w), w ∉ F → UnitarySimilitudeShimura.HasFrobeniusCharpoly ι k v.P c' (X - C ((tw μ χ' m).loc w (SymplecticTransfer.unif w) : ℂ)))
    (s : ∀ w ∉ F, (χ.cusp.loc w).Sph ∧ (χ'.cusp.loc w).Sph) :
    ¬ ∀ᶠ w in cofinite, UnitarySimilitudeShimura.SplitE E₀ w → ((χ.loc w (SymplecticTransfer.unif w) : ℂˣ) : ℂ) * (((μ.loc w (SymplecticTransfer.unif w) : ℂˣ) : ℂ) ^ m)⁻¹ =
      ((χ'.loc w (SymplecticTransfer.unif w) : ℂˣ) : ℂ) * (((μ.loc w (SymplecticTransfer.unif w) : ℂˣ) : ℂ) ^ m)⁻¹ := by
  intro e
  have hz := frobenius_eigenvalue_eq_of_eventually_split (ι := ι) hb hc hc' hF f f' (e.mono fun w h hp => by rw [tw_unif, tw_unif, h hp])
  have hq : ∀ w : Pl k, (SymplecticTransfer.qv w : ℂ) ^ ((m : ℂ) / 2) ≠ 0 := fun w => by
    have : (SymplecticTransfer.qv w : ℂ) ≠ 0 := by exact_mod_cast (SymplecticTransfer.residueCard_pos₃ w).ne'
    simp [Complex.cpow_eq_zero_iff, this]
  have hv : ∀ w ∉ F, ((χ.loc w (SymplecticTransfer.unif w) : ℂˣ) : ℂ) = ((χ'.loc w (SymplecticTransfer.unif w) : ℂˣ) : ℂ) := fun w hw => by
    have := hz w hw
    rw [tw_unif, tw_unif] at this
    exact mul_right_cancel₀ (inv_ne_zero (pow_ne_zero _ (Units.ne_zero _))) (mul_left_cancel₀ (hq w) this)
  obtain ⟨W⟩ := UnitaryTraceComparison.Loc.half_ex (E := k)
  have cg : ∀ (ψ : Hecke k), Coh a ψ.cusp → ∃ φ, CyclicBaseChange.Cong 1 (CyclicBaseChange.exI φ (AutomorphicTensorProduct.cf ψ.cusp one_pos)) := fun ψ h =>
    ((i_tw I k W).1 1 one_pos (fun i => a (AutomorphicRepresentationsGL.coE i)) a ψ.cusp (fun _ => rfl) hcj h).2.1
  have := strongMultiplicityOneSplit_holds I k {AutomorphicTensorProduct.cf χ.cusp one_pos} {AutomorphicTensorProduct.cf χ'.cusp one_pos} (fun π hπ => by
      rw [Multiset.mem_singleton.1 hπ]
      exact ⟨h1.1, cg χ h1⟩) (by
    refine (hF.eventually_cofinite_notMem).mono fun w hw _ => ?_
    simp only [AutomorphicTensorProduct.satI, Multiset.singleton_bind]
    rw [satake_character_eq_singleton (s w hw).1, satake_character_eq_singleton (s w hw).2, hv w hw])
  have e := Multiset.singleton_inj.1 this
  exact hne (eq_of_heq (Sigma.mk.inj (congrArg Subtype.val e)).2)
end UnitaryTraceFormula.AttachedGaloisRepresentation
end
end
section
open scoped NumberField TensorProduct Matrix Topology Classical Matrix.Norms.Operator
open NumberField MeasureTheory Polynomial Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL (Cusp)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open UnitaryBaseChange LocalHarmonicAnalysis SimpleTraceFormula TR
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceFormula.AttachedGaloisRepresentation

open AutomorphicRepresentationsGL (Hecke)
variable {k : Fld} [NumberField k] [IsCMField k] {p : ℕ} [Fact p.Prime] {ι : Ql p ≃+* ℂ} {N n : ℕ} {E₀ : Fld}

theorem box_rep {L : AlgebraicWeight₂ (A0 k (n + 1))} (D : DefiniteUnitaryForms₂ L) {l' : AlgebraicWeight₂ (A0 k n)} {P : Cusp k (Fin (n + 1))} {χ μ : Hecke k}
    {R : Finset (Pl k)} {u : Pl k} {Y : Submodule ℂ D.M.Y} {A : Finset (Pl k)}
    (hY : ∀ w, cP w ≠ w → w ∉ R → cP w ∉ R → w ≠ u → w ≠ cP u → (P.loc w).Sph → (χ.cusp.loc w).Sph →
      ∃ ρ, IsSplitLocalComponent D.q D.M Y w ρ ∧ ρ.Sph ∧ AutomorphicTensorProduct.sat ρ = twistedParameterSum μ (n + 1) 1 w (AutomorphicTensorProduct.sat (P.loc w)) (AutomorphicTensorProduct.sat (χ.cusp.loc w)))
    (h : ∀ w ∉ A, cP w ≠ w → w ∉ R ∧ cP w ∉ R ∧ w ≠ u ∧ w ≠ cP u ∧ (P.loc w).Sph ∧ (χ.cusp.loc w).Sph) :
    D.Off Y A (fun w => twistedParameterSum μ (n + 1) 1 w (AutomorphicTensorProduct.sat (P.loc w)) (AutomorphicTensorProduct.sat (χ.cusp.loc w))) := fun w hw hs => by
  obtain ⟨a, b, c, d, e, f⟩ := h w hw hs
  exact hY w hs a b c d e f

theorem even_one (I : SpectralInputs) (hM : GaloisLimitsAndTwists) (h1 : GaloisAlgebraicCharacter) (m2 : CharactersUnramifiedAtPlaces) (ex : ExistsHeckeCharacter) (hb : UnitarySimilitudeShimura.Base k E₀) (hU : UnitaryLift.Unr k)
    {L : AlgebraicWeight₂ (A0 k (n + 1))} (D : DefiniteUnitaryForms₂ L) (l : AlgebraicWeight₂ (A0 k n)) (l₁ : AlgebraicWeight₂ (A0 k 0))
    (he : ∀ (P : Cusp k (Fin (n + 1))) (P₁ : Cusp k (Fin (0 + 1))),
      Coh l.a P → SphIn P → Coh l₁.a P₁ → SphIn P₁ → ∀ μ R, IsSplittingCharacter μ → UnrOff μ R → ∀ u, cP u ≠ u → u ∉ R → cP u ∉ R → (P.loc u).Sph →
      (P₁.loc u).Sph → ∃ Y, IsIrreducibleSubrepresentation D.M Y ∧ IsSphericalAtInertPlaces D.q D.M Y ∧ ∀ w, cP w ≠ w → w ∉ R → cP w ∉ R → w ≠ u → w ≠ cP u →
        (P.loc w).Sph → (P₁.loc w).Sph → ∃ ρ, IsSplitLocalComponent D.q D.M Y w ρ ∧ ρ.Sph ∧
          AutomorphicTensorProduct.sat ρ = twistedParameterSum μ (n + 1) 1 w (AutomorphicTensorProduct.sat (P.loc w)) (AutomorphicTensorProduct.sat (P₁.loc w)))
    (ho : ∀ (Y : Submodule ℂ D.M.Y) (S : Finset (Pl k)) lam, (∀ w ∈ ovP k p, w ∈ S) → (∀ w ∈ S, cP w ∈ S) → IsIrreducibleSubrepresentation D.M Y →
      IsSphericalAtInertPlaces D.q D.M Y → D.Off Y S lam → ∃ r : Rep (n + 1 + 1) (Ol p), AtS ι E₀ S lam r)
    {P : Cusp k (Fin (n + 1))} (hP : Coh l.a P) (hS : SphIn P) {S₀ : Set (Pl k)} (ov : ovP k p ⊆ S₀) (sym : ∀ w ∈ S₀, cP w ∈ S₀)
    (ns : ∀ w ∉ S₀, (P.loc w).Sph) {x : Pl k} (hx : x ∉ S₀) (fS : S₀.Finite) :
    ∃ A : Set (Pl k), A.Finite ∧ x ∉ A ∧ ∃ r : Rep (n + 1) (Ol p), AtS ι E₀ A (fun w => AutomorphicTensorProduct.sat (P.loc w)) r := by
  have cc : ∀ w : Pl k, cP (cP w) = w := AutomorphyLiftingStatement.cPl_cPl
  have hcx : cP x ∉ S₀ := fun q => hx (cc x ▸ sym _ q)
  obtain ⟨u, ⟨hu, hu'⟩⟩ := ((UnitaryTraceComparison.Gl.split_inf k).sdiff (fS.union (Set.toFinite {x, cP x}))).nonempty
  have hu1 : u ∉ S₀ := fun q => hu' (.inl q)
  have hu2 : u ≠ x := fun q => hu' (.inr (by simp [q]))
  have hu3 : u ≠ cP x := fun q => hu' (.inr (by simp [q]))
  obtain ⟨μ, R, hμ, hR, hd⟩ := m2 k hU ({x, cP x, u, cP u} : Finset (Pl k))
  have nR : ∀ w, w = x ∨ w = cP x ∨ w = u ∨ w = cP u → w ∉ R := fun w h q =>
    Finset.disjoint_left.1 hd q (by simpa using h)
  obtain ⟨P₁, P₁', ne, c1, c1', s1, s1', hT⟩ := ex k hU ({x, cP x, u, cP u} : Finset (Pl k)) l₁.a fun τ i => by
    rw [l₁.cj, Subsingleton.elim i.rev i]
  have hT' : ∀ w, w = x ∨ w = cP x ∨ w = u ∨ w = cP u → (P₁.loc w).Sph ∧ (P₁'.loc w).Sph := fun w h => hT w (by simpa using h)
  have uR := nR u (by simp)
  have cuR := nR (cP u) (by simp)
  obtain ⟨Y, y1, y2, y3⟩ := he P P₁ hP hS c1 s1 μ R hμ hR u hu uR cuR (ns u hu1) (hT' u (by simp)).1
  obtain ⟨Y', y1', y2', y3'⟩ := he P P₁' hP hS c1' s1' μ R hμ hR u hu uR cuR (ns u hu1) (hT' u (by simp)).2
  obtain ⟨χ, rfl⟩ := ex_char P₁
  obtain ⟨χ', rfl⟩ := ex_char P₁'
  set B₀ : Set (Pl k) := S₀ ∪ R ∪ {u} ∪ {w | ¬ (χ.cusp.loc w).Sph} ∪ {w | ¬ (χ'.cusp.loc w).Sph} with hB₀
  have fB : B₀.Finite := (((fS.union R.finite_toSet).union (Set.finite_singleton u)).union
    (eventually_cofinite.1 (BaseChangeAndInduction.CuspFormLocalComponents₂.sph_ae χ.cusp))).union (eventually_cofinite.1 (BaseChangeAndInduction.CuspFormLocalComponents₂.sph_ae χ'.cusp))
  have fA := fB.union (fB.image (conjPlace k))
  set A : Set (Pl k) := B₀ ∪ conjPlace k '' B₀ with hA
  have mem : ∀ {w}, w ∉ A → w ∉ S₀ ∧ w ∉ R ∧ cP w ∉ R ∧ w ≠ u ∧ w ≠ cP u ∧ (χ.cusp.loc w).Sph ∧ (χ'.cusp.loc w).Sph := fun {w} h => by
    have a : w ∉ B₀ := fun q => h (.inl q)
    have b : cP w ∉ B₀ := fun q => h (.inr ⟨_, q, cc w⟩)
    simp only [hB₀, Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred_eq, not_or, not_not] at a b
    refine ⟨a.1.1.1.1, ?_, b.1.1.1.2, ?_, ?_, a.1.2, a.2⟩
    · exact a.1.1.1.2
    · exact a.1.1.2
    · intro e
      exact b.1.1.2 (e ▸ cc u)
  have symA : ∀ w ∈ fA.toFinset, cP w ∈ fA.toFinset := fun w q => by
    rw [Set.Finite.mem_toFinset] at q ⊢
    rcases q with q | ⟨y, q, rfl⟩
    · exact .inr ⟨w, q, rfl⟩
    · exact .inl ((cc y).symm ▸ q)
  have ovA : ∀ w ∈ ovP k p, w ∈ fA.toFinset := fun w q => by
    rw [Set.Finite.mem_toFinset]
    exact .inl (.inl (.inl (.inl (.inl (ov q)))))
  have coe : (fA.toFinset : Set (Pl k)) = A := Set.Finite.coe_toFinset fA
  have off1 := box_rep (l' := l) (A := fA.toFinset) D y3 fun w hw hs => by
    have h := mem (show w ∉ A by rwa [← coe])
    exact ⟨h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, ns w h.1, h.2.2.2.2.2.1⟩
  have off2 := box_rep (l' := l) (A := fA.toFinset) D y3' fun w hw hs => by
    have h := mem (show w ∉ A by rwa [← coe])
    exact ⟨h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, ns w h.1, h.2.2.2.2.2.2⟩
  obtain ⟨R₁, hR₁⟩ := ho Y fA.toFinset _ ovA symA y1 y2 off1
  obtain ⟨R₂, hR₂⟩ := ho Y' fA.toFinset _ ovA symA y1' y2' off2
  rw [coe] at hR₁ hR₂
  obtain ⟨b, b', t1⟩ := exists_hasInfinityType_twist hμ (hasInfinityType_of_weight c1.2.2) (n + 1)
  obtain ⟨e, e', t2⟩ := exists_hasInfinityType_twist hμ (hasInfinityType_of_weight c1'.2.2) (n + 1)
  obtain ⟨c, hc, fc⟩ := char_rep h1 ι t1
  obtain ⟨c', hc', fc'⟩ := char_rep h1 ι t2
  obtain ⟨d, hd', fd⟩ := char_rep h1 ι (hasInfinityType_kappa hμ)
  have muR : ∀ w ∉ A, LocalCoefficients.BaseChangeRankOne.IsUnramifiedLocalChar (μ.loc w) := fun w hw => hR w (mem hw).2.1
  have ovA' : ovP k p ⊆ A := fun w q => .inl (.inl (.inl (.inl (.inl (ov q)))))
  have xA : x ∉ A := by
    rintro (q | ⟨y, q, e⟩)
    · simp only [hB₀, Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred_eq] at q
      rcases q with (((q | q) | q) | q) | q
      · exact hx q
      · exact nR x (by simp) q
      · exact hu2 q.symm
      · exact q (hT x (by simp)).1
      · exact q (hT x (by simp)).2
    · obtain rfl : y = cP x := by rw [← e, cc]
      simp only [hB₀, Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred_eq] at q
      rcases q with (((q | q) | q) | q) | q
      · exact hcx q
      · exact nR (cP x) (by simp) q
      · exact hu3 q.symm
      · exact q (hT _ (by simp)).1
      · exact q (hT _ (by simp)).2
  refine ⟨A, fA, xA, ?_⟩
  refine (hM k p ι E₀ (n + 1) hb).2.2.2 A (fun w => AutomorphicTensorProduct.sat (P.loc w))
    (fun w => ((χ.loc w (SymplecticTransfer.unif w) : ℂˣ) : ℂ) * (((μ.loc w (SymplecticTransfer.unif w) : ℂˣ) : ℂ) ^ (n + 1))⁻¹)
    (fun w => ((χ'.loc w (SymplecticTransfer.unif w) : ℂˣ) : ℂ) * (((μ.loc w (SymplecticTransfer.unif w) : ℂˣ) : ℂ) ^ (n + 1))⁻¹)
    (fun w => (((μ.loc w (SymplecticTransfer.unif w) : ℂˣ) : ℂ) ^ 1)⁻¹) R₁ R₂ c c' d fA ?_ ?_ ?_ ?_ ?_ ?_
  · exact attached_of_split_congr hR₁ fun w hw hs => ⟨hw, (cmb_eq_map_add_singleton μ χ w _ (satake_character_eq_singleton (mem hw).2.2.2.2.2.1)).symm⟩
  · exact attached_of_split_congr hR₂ fun w hw hs => ⟨hw, (cmb_eq_map_add_singleton μ χ' w _ (satake_character_eq_singleton (mem hw).2.2.2.2.2.2)).symm⟩
  · exact attached_character hc fc ovA' fun w hw hs =>
      ⟨tw_unr (muR w hw) ((sph_iff _ _).1 (mem hw).2.2.2.2.2.1), by rw [tw_unif]⟩
  · exact attached_character hc' fc' ovA' fun w hw hs =>
      ⟨tw_unr (muR w hw) ((sph_iff _ _).1 (mem hw).2.2.2.2.2.2), by rw [tw_unif]⟩
  · refine attached_character hd' fd ovA' fun w hw hs => ⟨kap_unr (muR w hw), ?_⟩
    have hq : (0 : ℝ) < SymplecticTransfer.qv w := SymplecticTransfer.residueCard_pos₃ w
    have := sq_pow hq 1
    rw [kap_unif, pow_one] at *
    rw [this]
    simp
  · exact ne_split I hb (a := l₁.a) l₁.cj c1 c1' ne hc hc' fA
      (fun w v hw => fc w v (fun q => hw (ovA' q)) (tw_unr (muR w hw) ((sph_iff _ _).1 (mem hw).2.2.2.2.2.1)))
      (fun w v hw => fc' w v (fun q => hw (ovA' q)) (tw_unr (muR w hw) ((sph_iff _ _).1 (mem hw).2.2.2.2.2.2)))
      fun w hw => ⟨(mem hw).2.2.2.2.2.1, (mem hw).2.2.2.2.2.2⟩
end UnitaryTraceFormula.AttachedGaloisRepresentation
end
end
section
open scoped NumberField TensorProduct Matrix Topology Classical Matrix.Norms.Operator
open NumberField MeasureTheory Polynomial Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL (Cusp)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open UnitaryBaseChange LocalHarmonicAnalysis SimpleTraceFormula TR
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceFormula.AttachedGaloisRepresentation

open AutomorphicRepresentationsGL (Hecke)
variable {k : Fld} [NumberField k] [IsCMField k] {p : ℕ} [Fact p.Prime] {ι : Ql p ≃+* ℂ} {N n : ℕ} {E₀ : Fld}

theorem even_core (I : SpectralInputs) (hU : Up) (hF : SupercuspidalCongruences) (hM : GaloisLimitsAndTwists) (hA : GaloisOddRankSupercuspidal) (hE : EvenRankOccurrence) (h1 : GaloisAlgebraicCharacter) (m2 : CharactersUnramifiedAtPlaces) (ex : ExistsHeckeCharacter)
    {l : AlgebraicWeight₂ (A0 k n)} (D : DefiniteUnitaryForms₂ l) {Y : Submodule ℂ D.M.Y} (S : Finset (Pl k)) {lam : Pl k → Multiset ℂ} (hb : UnitarySimilitudeShimura.Base k E₀)
    (hB2 : IsLargeCMField k (n + 1 + 1)) (hsp : ∀ w ∈ ovP k p, cP w ≠ w) (hS : ∀ w ∈ ovP k p, w ∈ S) (sym : ∀ w ∈ S, cP w ∈ S)
    (hev : Even (n + 1)) (irr : IsIrreducibleSubrepresentation D.M Y) (sph : IsSphericalAtInertPlaces D.q D.M Y) (off : D.Off Y S lam) :
    ∃ r : Rep (n + 1) (Ol p), AtS ι E₀ S lam r := by
  obtain ⟨k₀, hk₀, hE'⟩ := hE n hev
  have hB : IsLargeCMField k (n + 1) := baseFieldCondition_pred hB2
  have hk : (0 : ℤ) ≤ (k₀ : ℤ) - 1 := by omega
  obtain ⟨L, hL⟩ := exists_algebraicWeight_of_antitone I (k := k) (n := n + 1) (fun _ j => 0 - ((k₀ : ℤ) - 1) * (j : ℕ)) fun i a b h => by
    have : (a : ℤ) ≤ (b : ℕ) := by exact_mod_cast h
    nlinarith
  have ant : ∀ i, Antitone (wt L i) := fun i a b h => by
    rw [hL]
    have : (a : ℤ) ≤ (b : ℕ) := by exact_mod_cast h
    nlinarith
  obtain ⟨l', hl'⟩ := exists_algebraicWeight_of_antitone I (k := k) (n := n) (fun i j => wt L i j.succ) fun i a b h => ant i (Fin.succ_le_succ_iff.2 h)
  obtain ⟨l₁, hl₁⟩ := exists_algebraicWeight_of_antitone I (k := k) (n := 0) (fun i _ => wt L i 0 + (n + 1 : ℕ)) fun i a b _ => le_rfl
  obtain ⟨DL⟩ := ex_df I L
  obtain ⟨D'⟩ := ex_df I l'
  have ap : IsArithmeticProgressionWeight k₀ (wt L) := fun i => ⟨0, k₀, le_rfl, fun j => by rw [hL]⟩
  refine lim_core I hU hF hM D D' S hb hB hsp hS sym irr sph off fun w₀ h₀ Y' lam' Pi ρ i s lc sc bc of => ?_
  have ns : ∀ w ∉ (S : Set (Pl k)), (Pi.loc w).Sph := fun w hw => by
    by_cases h : cP w = w
    · exact bc.2.1 w h
    · exact (spherical_and_eq_satake_of_split I D' i bc of hw h).1
  obtain ⟨r, hr⟩ := drop (ι := ι) (N := n + 1) hM hb S.finite_toSet (lam := fun w => AutomorphicTensorProduct.sat (Pi.loc w)) fun x hx =>
    even_one I hM h1 m2 ex hb hB.1.1 DL l' l₁
      (fun P P₁ c s c1 s1 μ R hμ hR u hu a b e f => hE' k hB2 l' l₁ L DL ap
        (fun i j => by rw [hl']) (fun i => by rw [hl₁]; push_cast; rfl) P P₁ c s c1 s1 μ R hμ hR u hu a b e f)
      (fun Y S lam a b c d e => odd_core I hU hF hM hA DL S hb hB2 hsp a b
        (by simpa using hev.add_one) (by omega) c d e)
      bc.1 bc.2.1 (fun w q => hS w q) (fun w q => sym w q) ns hx S.finite_toSet
  exact ⟨r, attached_of_split_congr hr fun w hw hp => ⟨hw, (spherical_and_eq_satake_of_split I D' i bc of hw (split_ne hp)).2⟩⟩

theorem core (I : SpectralInputs) (hU : Up) (hF : SupercuspidalCongruences) (hM : GaloisLimitsAndTwists) (hA : GaloisOddRankSupercuspidal) (hE : EvenRankOccurrence) (h1 : GaloisAlgebraicCharacter) (m2 : CharactersUnramifiedAtPlaces) (ex : ExistsHeckeCharacter)
    {l : AlgebraicWeight₂ (A0 k n)} (D : DefiniteUnitaryForms₂ l) {Y : Submodule ℂ D.M.Y} (S : Finset (Pl k)) {lam : Pl k → Multiset ℂ}
    (hBl : IsLargeBaseField k E₀ (n + 1) p) (hS : ∀ w ∈ ovP k p, w ∈ S) (sym : ∀ w ∈ S, cP w ∈ S)
    (irr : IsIrreducibleSubrepresentation D.M Y) (sph : IsSphericalAtInertPlaces D.q D.M Y) (off : D.Off Y S lam) : ∃ r : Rep (n + 1) (Ol p), AtS ι E₀ S lam r := by
  obtain ⟨hb, hB2, hsp⟩ := hBl
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact one_core I hU h1 D (baseFieldCondition_pred hB2) (fun w q => hS w q) irr sph off
  · rcases Nat.even_or_odd (n + 1) with h | h
    · exact even_core I hU hF hM hA hE h1 m2 ex D S hb hB2 hsp hS sym h irr sph off
    · exact odd_core I hU hF hM hA D S hb (baseFieldCondition_pred hB2) hsp hS sym h (by omega) irr sph off

theorem galD (hL : ConjugatePlaceComponent) (I : SpectralInputs) (hU : Up) (hE : EvenRankOccurrence) (hF : SupercuspidalCongruences) (hM : GaloisLimitsAndTwists) (hA : GaloisOddRankSupercuspidal) (h1 : GaloisAlgebraicCharacter) (m2 : CharactersUnramifiedAtPlaces) (ex : ExistsHeckeCharacter) : GaloisRepresentationsOfDefiniteForms := by
  intro k _ _ p _ ι E₀ n l D Y S lam hBl irr sph off
  have bad := bad_fin I hL D irr sph
  have fF := (finite_placesOver₄ (k := k) (p := p)).union bad
  have symB : ∀ w, cP w ≠ w ∧ (¬ ∃ ρ, IsSplitLocalComponent D.q D.M Y w ρ ∧ ρ.Sph) → cP (cP w) ≠ cP w ∧ ¬ ∃ ρ, IsSplitLocalComponent D.q D.M Y (cP w) ρ ∧ ρ.Sph := by
    rintro w ⟨a, b⟩
    have a' : cP (cP w) ≠ cP w := by
      rw [show cP (cP w) = w from AutomorphyLiftingStatement.cPl_cPl w]; exact a.symm
    refine ⟨a', ?_⟩
    rintro ⟨ρ, c, d⟩
    obtain ⟨ρ', e, -, f, -⟩ := loc_conj hL D (AutomorphyLiftingStatement.cPl_cPl w) a' c
    exact b ⟨ρ', e, f.2 d⟩
  let lam₁ : Pl k → Multiset ℂ := fun w => if h : ∃ ρ, IsSplitLocalComponent D.q D.M Y w ρ ∧ ρ.Sph then AutomorphicTensorProduct.sat h.choose else 0
  have off₁ : D.Off Y fF.toFinset lam₁ := fun w hw hs => by
    have hw' : w ∉ ovP k p ∪ {w | cP w ≠ w ∧ ¬ ∃ ρ, IsSplitLocalComponent D.q D.M Y w ρ ∧ ρ.Sph} := by simpa using hw
    have h : ∃ ρ, IsSplitLocalComponent D.q D.M Y w ρ ∧ ρ.Sph := by
      by_contra q
      exact hw' (.inr ⟨hs, q⟩)
    exact ⟨h.choose, h.choose_spec.1, h.choose_spec.2, by simp only [lam₁]; rw [dif_pos h]⟩
  obtain ⟨r, hr⟩ := core (ι := ι) I hU hF hM hA hE h1 m2 ex D fF.toFinset hBl
    (fun w q => fF.mem_toFinset.2 (.inl q))
    (fun w q => fF.mem_toFinset.2 (by
      rcases fF.mem_toFinset.1 q with q | q
      · exact .inl (conjPlace_mem_placesOver₆ q)
      · exact .inr (symB w q))) irr sph off₁
  rw [Set.Finite.coe_toFinset] at hr
  have at1 : AtS ι E₀ (ovP k p ∪ S) lam r := attached_of_split_congr hr fun w hw hp => by
    have hs := split_ne hp
    have hw1 : w ∉ ovP k p := fun q => hw (.inl q)
    have hw2 : w ∉ S := fun q => hw (.inr q)
    obtain ⟨ρ, a, b, c⟩ := off w hw2 hs
    have h : ∃ ρ, IsSplitLocalComponent D.q D.M Y w ρ ∧ ρ.Sph := ⟨ρ, a, b⟩
    refine ⟨fun q => q.elim hw1 fun q => q.2 h, ?_⟩
    simp only [lam₁]
    rw [dif_pos h, ← c]
    exact (sat_eq I a.1 (uniq I D irr hs a h.choose_spec.1) b).2.symm
  refine ⟨r, at1, fun fS => ?_⟩
  refine (hM k p ι E₀ (n + 1) hBl.1).2.2.1 _ lam r (finite_placesOver₄.union fS) at1 ?_
  have fT := fS.union (fS.image (conjPlace k))
  refine fT.eventually_cofinite_notMem.mono fun w hw hs => ?_
  have h1 : w ∉ S := fun q => hw (.inl q)
  have h2 : cP w ∉ S := fun q => hw (.inr ⟨_, q, AutomorphyLiftingStatement.cPl_cPl w⟩)
  obtain ⟨ρ, a, b, c⟩ := off w h1 hs
  have hs' : cP (cP w) ≠ cP w := by
    rw [show cP (cP w) = w from AutomorphyLiftingStatement.cPl_cPl w]; exact hs.symm
  obtain ⟨ρ', a', b', c'⟩ := off (cP w) h2 hs'
  obtain ⟨ρ₂, d, -, f, e⟩ := loc_conj hL D rfl hs a
  have z := (i_lr I (localOrbitalIntegralBasics_holds I) (heckePreservesSpherical_holds I) k (n + 1) w (Nat.succ_pos n) ρ a.1).2.2.2.2.2.2.2 b
  refine ⟨c ▸ z.2.1, ?_⟩
  have e1 := (sat_eq I d.1 (uniq I D irr hs' d a') (f.2 b)).2
  rw [← c, ← c', e1, e b]

theorem galC (I : SpectralInputs) (hD : Down) (hG : GaloisRepresentationsOfDefiniteForms) : GaloisRepresentationsOfCuspForms := by
  intro k _ _ p _ ι E₀ N P hN hBl hrc hsph
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
  obtain ⟨⟨a, ha⟩, hc⟩ := id hrc
  have un : P.Unitary := AutomorphicRepresentationsGL.PotentialAutomorphyCyclicTowers.unitary_of_RACSDC hrc
  have cj := UnitarySimilitudeShimura.HeckePolynomialTransfer.weight_conjugate_eq_neg_rev hc ha
  obtain ⟨l, hl⟩ := exists_algebraicWeight_of_antitone I (k := k) (n := n) (fun i => a (AutomorphicRepresentationsGL.coE i)) fun i => (ha _).1
  have e : l.a = a := a_eq l.cj cj fun i => congrFun hl i
  obtain ⟨D⟩ := ex_df I l
  have coh : Coh l.a P := e.symm ▸ ⟨un, hc, ha⟩
  have hBl' := hBl
  obtain ⟨Y, irr, sph, bc⟩ := hD k n (baseFieldCondition_pred hBl.2.1) l D P coh hsph
  obtain ⟨r, h, hcs⟩ := hG k p ι E₀ n l D Y {w | ¬ (P.loc w).Sph} (fun w => AutomorphicTensorProduct.sat (P.loc w)) hBl' irr sph
    fun w hw hs => ⟨P.loc w, bc.2.2 w hs, not_not.1 hw, rfl⟩
  exact ⟨r, h, hcs (eventually_cofinite.1 (BaseChangeAndInduction.CuspFormLocalComponents₂.sph_ae P))⟩
end UnitaryTraceFormula.AttachedGaloisRepresentation
end
end
section
open scoped NumberField TensorProduct Matrix Topology Classical Matrix.Norms.Operator
open NumberField MeasureTheory Polynomial Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL (Cusp)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open UnitaryBaseChange LocalHarmonicAnalysis SimpleTraceFormula TR
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceFormula.AttachedGaloisRepresentation

open UnitaryTraceComparison (dc)
section cnt
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G] (μ : Measure G) [IsTwoSidedHaarMeasure μ]
  {K : Subgroup G}

theorem measure_doubleCoset₂ (hK : IsOpen (K : Set G)) {t : G} (f : (dc K t).Finite) :
    μ {x | (x : G ⧸ K) ∈ dc K t} = (dc K t).ncard * μ K := by
  have e : {x : G | (x : G ⧸ K) ∈ dc K t} = ⋃ c ∈ f.toFinset, {x : G | (x : G ⧸ K) = c} := by
    ext x; simp
  have hc : ∀ c : G ⧸ K, {x : G | (x : G ⧸ K) = c} = (fun y => c.out⁻¹ * y) ⁻¹' (K : Set G) := fun c => by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, SetLike.mem_coe]
    rw [← QuotientGroup.eq, QuotientGroup.out_eq']
    exact eq_comm
  have hm : ∀ c : G ⧸ K, MeasurableSet {x : G | (x : G ⧸ K) = c} := fun c => by
    rw [hc]
    exact ((hK.preimage (by fun_prop))).measurableSet
  have hv : ∀ c : G ⧸ K, μ {x : G | (x : G ⧸ K) = c} = μ K := fun c => by
    rw [hc]
    exact measure_preimage_mul μ _ _
  have hd : Set.PairwiseDisjoint (↑f.toFinset) (fun c : G ⧸ K => ({x : G | (x : G ⧸ K) = c} : Set G)) :=
    fun a _ b _ h => Set.disjoint_left.2 fun x (p : (x : G ⧸ K) = a) (q : (x : G ⧸ K) = b) => h (p.symm.trans q)
  rw [e, measure_biUnion_finset hd fun c _ => hm c]
  simp only [hv, Finset.sum_const, nsmul_eq_mul]
  rw [Set.ncard_eq_toFinset_card _ f]

include μ in
theorem ncard_doubleCoset_eq_inv (hK : IsOpen (K : Set G)) (hc : IsCompact (K : Set G)) {t : G} (f : (dc K t).Finite) (f' : (dc K t⁻¹).Finite) :
    (dc K t).ncard = (dc K t⁻¹).ncard := by
  have e : {x : G | (x : G ⧸ K) ∈ dc K t⁻¹} = {x : G | (x : G ⧸ K) ∈ dc K t}⁻¹ := by
    have key : ∀ {s x : G}, (x : G ⧸ K) ∈ dc K s ↔ ∃ u ∈ K, ∃ v ∈ K, x = u * s * v := fun {s x} => by
      constructor
      · rintro ⟨u, hu, q⟩
        have h := QuotientGroup.eq.1 q
        exact ⟨u, hu, _, inv_mem h, by group⟩
      · rintro ⟨u, hu, v, hv, rfl⟩
        exact ⟨u, hu, QuotientGroup.eq.2 (by simpa [mul_assoc] using inv_mem hv)⟩
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_inv, key]
    constructor
    · rintro ⟨u, hu, v, hv, rfl⟩
      exact ⟨v⁻¹, inv_mem hv, u⁻¹, inv_mem hu, by group⟩
    · rintro ⟨u, hu, v, hv, e⟩
      exact ⟨v⁻¹, inv_mem hv, u⁻¹, inv_mem hu, by rw [← inv_inv x, e]; group⟩
  have h0 : μ K ≠ 0 := (hK.measure_pos μ ⟨1, one_mem _⟩).ne'
  have h1 : μ K ≠ ⊤ := hc.measure_lt_top.ne
  have := measure_doubleCoset₂ μ hK f'
  rw [e, Measure.measure_inv, measure_doubleCoset₂ μ hK f] at this
  have := (ENNReal.mul_left_inj h0 h1).1 this
  exact_mod_cast this
end cnt

variable {k : Fld} [NumberField k] [IsCMField k] {N : ℕ}
theorem ncard_dc_eq_ncard_dc_inv {w : Pl k} (t : GLv (Fin N) w) (f : (dc (Kw w N) t).Finite) (f' : (dc (Kw w N) t⁻¹).Finite) :
    (dc (Kw w N) t).ncard = (dc (Kw w N) t⁻¹).ncard :=
  by
  have : SimpleTraceFormula.LG (GLv (Fin N) w) := SimpleTraceFormula.gl_borel
  have : (SymplecticTransfer.normalizedHaar (GLv (Fin N) w) (Kw w N)).IsHaarMeasure :=
    (SymplecticTransfer.normalizedHaar_spec_of_isCompact_isOpen SymplecticTransfer.integralGLSubgroup_compact SymplecticTransfer.integralGLSubgroup_open ⟨1, one_mem _⟩).1
  have : IsTwoSidedHaarMeasure (SymplecticTransfer.normalizedHaar (GLv (Fin N) w) (Kw w N)) := SimpleTraceFormula.isTwoSidedHaarMeasure_generalLinear _
  exact ncard_doubleCoset_eq_inv (SymplecticTransfer.normalizedHaar _ (Kw w N)) SymplecticTransfer.integralGLSubgroup_open SymplecticTransfer.integralGLSubgroup_compact f f'

theorem adj {w : Pl k} {ρ : Rp (GLv (Fin N) w)} {y : ρ.Y} (hy : ∀ u ∈ Kw w N, ρ.π u y = y) (y0 : y ≠ 0) (hu : IsUnitarizableSmooth ρ.π)
    {t : GLv (Fin N) w} (f : (dc (Kw w N) t).Finite) (f' : (dc (Kw w N) t⁻¹).Finite) {c c' : ℂ}
    (h : UnitaryBaseChange.hk ρ (Kw w N) t y = c • y) (h' : UnitaryBaseChange.hk ρ (Kw w N) t⁻¹ y = c' • y) : c' = (starRingEnd ℂ) c := by
  obtain ⟨ip, pos, herm, inv⟩ := hu
  have yy : ip y y ≠ 0 := fun e => by
    have := pos y y0
    simp [e] at this
  have bi : ∀ a ∈ Kw w N, ∀ b ∈ Kw w N, ∀ g, ip (ρ.π (a * g * b) y) y = ip (ρ.π g y) y := fun a ha b hb g => by
    have := inv a (ρ.π g y) y
    rw [hy a ha] at this
    rw [map_mul, map_mul]
    simp only [Module.End.mul_apply]
    rw [hy b hb, this]
  have s1 : ip (UnitaryBaseChange.hk ρ (Kw w N) t y) y = (dc (Kw w N) t).ncard * ip (ρ.π t y) y := by
    rw [UnitaryBaseChange.hk, finsum_mem_eq_finite_toFinset_sum _ f, map_sum, LinearMap.sum_apply, Finset.sum_congr rfl fun c hc => ?_,
      Finset.sum_const, nsmul_eq_mul, Set.ncard_eq_toFinset_card _ f]
    obtain ⟨u, hu, v, hv, e⟩ := UnitaryTraceComparison.Gl.exists_out_eq_of_mem_doubleCoset (f.mem_toFinset.1 hc)
    rw [e, bi u hu v hv]
  have s2 : ip y (UnitaryBaseChange.hk ρ (Kw w N) t⁻¹ y) = (dc (Kw w N) t⁻¹).ncard * ip (ρ.π t y) y := by
    rw [UnitaryBaseChange.hk, finsum_mem_eq_finite_toFinset_sum _ f', map_sum, Finset.sum_congr rfl fun c hc => ?_,
      Finset.sum_const, nsmul_eq_mul, Set.ncard_eq_toFinset_card _ f']
    obtain ⟨u, hu, v, hv, e⟩ := UnitaryTraceComparison.Gl.exists_out_eq_of_mem_doubleCoset (f'.mem_toFinset.1 hc)
    have q := inv c.out⁻¹ y (ρ.π c.out y)
    rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply] at q
    rw [← q, e, show (u * t⁻¹ * v)⁻¹ = v⁻¹ * t * u⁻¹ by group, bi _ (inv_mem hv) _ (inv_mem hu)]
  rw [h, map_smulₛₗ, LinearMap.smul_apply] at s1
  rw [h', map_smul] at s2
  rw [ncard_dc_eq_ncard_dc_inv t f f', ← s2] at s1
  simp only [smul_eq_mul] at s1
  exact (mul_right_cancel₀ yy s1).symm

theorem sat_unit (hl : HeckePreservesSpherical) (os : LocalOrbitalIntegralBasics) (lr : LocalTraceProperties) {w : Pl k} (hN : 0 < N) {ρ : Rp (GLv (Fin N) w)} (hg : ρ.Good) (hs : ρ.Sph)
    (hu : IsUnitarizableSmooth ρ.π) : (AutomorphicTensorProduct.sat ρ).map (starRingEnd ℂ) = (AutomorphicTensorProduct.sat ρ).map (·⁻¹) := by
  obtain ⟨y, y0, hy⟩ := id hs
  have hy' : ∀ u ∈ Kw w N, ρ.π u y = y := hy
  refine PolarisedDeformation.kc.eq_of_esymm (by simp) fun j => ?_
  have hc : (AutomorphicTensorProduct.sat ρ).card = N := ((lr os hl k N w hN ρ hg).2.2.2.2.2.2.2 hs).1
  by_cases hj : j ≤ N
  · have fin := fun t => (hl os k w N t).1
    have e := adj hy' y0 hu (fin (tk w N j)) (fin (tk w N j)⁻¹) (LocalRepresentationTraces.hk_tk_eq_ev_sat_smul hg hs hj hy') (LocalRepresentationTraces.heckeOperator_inv_eq_smul_of_spherical hg hs hj hy')
    simp only [ev] at e
    have hq : (0 : ℝ) < SymplecticTransfer.qv w := SymplecticTransfer.residueCard_pos₃ w
    have c0 : (SymplecticTransfer.qv w : ℂ) ^ (((j * (N - j) : ℕ) : ℂ) / 2) ≠ 0 := by
      have : (SymplecticTransfer.qv w : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
      simp [Complex.cpow_eq_zero_iff, this]
    have cq : (starRingEnd ℂ) ((SymplecticTransfer.qv w : ℂ) ^ (((j * (N - j) : ℕ) : ℂ) / 2)) = (SymplecticTransfer.qv w : ℂ) ^ (((j * (N - j) : ℕ) : ℂ) / 2) := by
      have : (((j * (N - j) : ℕ) : ℂ) / 2) = (((((j * (N - j) : ℕ) : ℝ) / 2 : ℝ)) : ℂ) := by push_cast; ring
      rw [this, ← Complex.ofReal_cpow hq.le, Complex.conj_ofReal]
    rw [map_mul, cq] at e
    rw [TameTaylorWilesSystems.ParahoricHeckeTheory.esymm_map', mul_left_cancel₀ c0 e]
  · rw [TameTaylorWilesSystems.ParahoricHeckeTheory.esymm_big _ (by simp; omega), TameTaylorWilesSystems.ParahoricHeckeTheory.esymm_big _ (by simp; omega)]
end UnitaryTraceFormula.AttachedGaloisRepresentation
end
end
section
open scoped NumberField TensorProduct Matrix Topology Classical Matrix.Norms.Operator
open NumberField MeasureTheory Polynomial Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL (Cusp)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open UnitaryBaseChange LocalHarmonicAnalysis SimpleTraceFormula TR
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceFormula.AttachedGaloisRepresentation

open AutomorphicRepresentationsGL (Hecke)
variable {k : Fld} [NumberField k] [IsCMField k] {p : ℕ} [Fact p.Prime] {ι : Ql p ≃+* ℂ} {N n : ℕ} {E₀ : Fld}

theorem irr_split {H E : Type} [Group H] [Field E] [CharZero E] {ρ : H →* Mat n E} (h : Irred ρ) (B : Multiset (H → E))
    (hB : ∀ a ∈ B, ∃ m, 0 < m ∧ ∃ σ : H →* Mat m E, a = trc σ) (e : trc ρ = B.sum) (c : 2 ≤ B.card) : False := by
  have key : ∀ B : Multiset (H → E), (∀ a ∈ B, ∃ m, 0 < m ∧ ∃ σ : H →* Mat m E, a = trc σ) →
      ∃ M : Multiset (H → E), (∀ a ∈ M, a ∈ IrreducibleCharacters E H) ∧ M.sum = B.sum ∧ B.card ≤ M.card := by
    intro B
    induction B using Multiset.induction_on with
    | empty => exact fun _ => ⟨0, by simp, by simp, by simp⟩
    | cons a s ih =>
      intro hs
      obtain ⟨M, m1, m2, m3⟩ := ih fun b hb => hs b (Multiset.mem_cons_of_mem hb)
      obtain ⟨m, hm, σ, rfl⟩ := hs a (Multiset.mem_cons_self _ _)
      obtain ⟨M', a1, a2, a3⟩ := IsCharacterWithCoeffsIn.dec (A := ⊤) m _ ⟨σ, fun _ _ => trivial, rfl⟩
      have := Multiset.card_pos.2 (a3 hm)
      refine ⟨M' + M, fun x hx => (Multiset.mem_add.1 hx).elim (fun q => (a1 x q).mem_irreducibleCharacters) (m1 x), by simp [m2, a2], ?_⟩
      simp only [Multiset.card_cons, Multiset.card_add]
      omega
  obtain ⟨M, m1, m2, m3⟩ := key B hB
  have := congrArg Multiset.card (multiset_eq_of_sum_irreducible_eq (M := M) (M' := {trc ρ}) m1 (by simpa using ⟨_, ρ, h, rfl⟩) (by simp [m2, e]))
  simp only [Multiset.card_singleton] at this
  omega

theorem tr_hp (hN : 0 < N) {r : Rep N (Ol p)} {P : Ideal Zb} {w : Pl k} {s : Multiset ℂ} (h : UnitarySimilitudeShimura.HasFrobeniusCharpoly ι k P r (NormalizedHeckePolynomial N w s))
    {φ : G} (hφ : IsFrob k P φ) : ι (gen r φ⁻¹).val.trace = (SymplecticTransfer.qv w : ℂ) ^ (((N : ℂ) - 1) / 2) * s.sum := by
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  have e := congrArg Polynomial.nextCoeff (h.2 φ hφ)
  rw [show ι.toRingHom = (ι : Ql p →+* ℂ) from rfl, Polynomial.nextCoeff_map ι.injective, NormalizedHeckePolynomial] at e
  have e2 : (s.map fun α => X - C ((SymplecticTransfer.qv w : ℂ) ^ (((N : ℂ) - 1) / 2) * α)).prod =
      ((s.map fun α => (SymplecticTransfer.qv w : ℂ) ^ (((N : ℂ) - 1) / 2) * α).map fun x => X - C x).prod := by
    rw [Multiset.map_map]; rfl
  rw [e2, Polynomial.multiset_prod_X_sub_C_nextCoeff, Multiset.sum_map_mul_left, Multiset.map_id'] at e
  rw [Matrix.trace_eq_neg_charpoly_nextCoeff, map_neg]
  exact neg_eq_iff_eq_neg.2 e

theorem sq_zpow {q : ℝ} (hq : 0 < q) (m : ℤ) : ((√q : ℝ) : ℂ) ^ m = (q : ℂ) ^ ((m : ℂ) / 2) := by
  have e : (√q) ^ m = q ^ ((m : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_intCast, ← Real.rpow_mul hq.le]
    congr 1; ring
  rw [← Complex.ofReal_zpow, e, Complex.ofReal_cpow hq.le]
  push_cast
  rfl

def twistHeckeCharacter (μ : Hecke k) (m t : ℤ) : Hecke k := ((kap μ).pow m).mul ((μ.pow 2).pow t)

theorem twistHeckeCharacter_loc_uniformizer (μ : Hecke k) {m t : ℤ} (h : m + m % 2 = 2 * t) (w : Pl k) : (((twistHeckeCharacter μ m t).loc w (SymplecticTransfer.unif w) : ℂˣ) : ℂ) =
    (SymplecticTransfer.qv w : ℂ) ^ ((m : ℂ) / 2) * ((μ.loc w (SymplecticTransfer.unif w) : ℂˣ) : ℂ) ^ (m % 2) := by
  have hq : (0 : ℝ) < SymplecticTransfer.qv w := SymplecticTransfer.residueCard_pos₃ w
  have u0 : ((μ.loc w (SymplecticTransfer.unif w) : ℂˣ) : ℂ) ≠ 0 := Units.ne_zero _
  rw [twistHeckeCharacter, LocalCoefficients.Lift.mul_loc, LocalCoefficients.Lift.pow_loc, LocalCoefficients.Lift.pow_loc, LocalCoefficients.Lift.pow_loc, Units.val_mul, Units.val_zpow_eq_zpow_val,
    Units.val_zpow_eq_zpow_val, Units.val_zpow_eq_zpow_val, kap_unif, mul_zpow, sq_zpow hq, inv_zpow, mul_assoc]
  congr 1
  rw [← zpow_mul, ← zpow_neg, ← zpow_add₀ u0]
  congr 1
  omega

theorem twistHeckeCharacter_unramified {μ : Hecke k} {m t : ℤ} {w : Pl k} (a : LocalCoefficients.BaseChangeRankOne.IsUnramifiedLocalChar (μ.loc w)) : LocalCoefficients.BaseChangeRankOne.IsUnramifiedLocalChar ((twistHeckeCharacter μ m t).loc w) := fun x hx => by
  rw [twistHeckeCharacter, LocalCoefficients.Lift.mul_loc, LocalCoefficients.Lift.pow_loc, LocalCoefficients.Lift.pow_loc, LocalCoefficients.Lift.pow_loc, kap_unr a x hx, a x hx]
  simp

theorem exists_hasInfinityType_twistHeckeCharacter {μ : Hecke k} (hμ : IsSplittingCharacter μ) (m t : ℤ) : ∃ b b', HasInfinityType₂ (twistHeckeCharacter μ m t) b b' :=
  ⟨_, _, hasInfinityType_mul (hasInfinityType_pow (hasInfinityType_kappa hμ) m) (hasInfinityType_pow (hasInfinityType_splittingCharacter_sq hμ) t)⟩

def ch1 {H : Subgroup G} {c : Rep 1 (Ql p)} (h : IsHom H c) : H →* Ql p where
  toFun g := (c g).val 0 0
  map_one' := by simp [h.one]
  map_mul' a b := by simp [h a a.2 b b.2, Matrix.mul_apply]

theorem twist_data (h1 : GaloisAlgebraicCharacter) (hW : WeakGaloisRepresentationsOfCuspForms) (ι : Ql p ≃+* ℂ) (π : AutomorphicTensorProduct.CF k) {μ : Hecke k} (hμ : IsSplittingCharacter μ) {Pi : Cusp k (Fin π.rk)} {a : (k →+* ℂ) → Fin π.rk → ℤ}
    {e : ℤ} (coh : Coh a Pi) (he : ∀ᶠ w in cofinite, AutomorphicTensorProduct.sat (π.f.loc w) =
      (AutomorphicTensorProduct.sat (Pi.loc w)).map fun z => z * (μ.loc w (SymplecticTransfer.unif w) : ℂ) ^ (((N : ℤ) - π.rk + e) % 2) * (SymplecticTransfer.qv w : ℂ) ^ ((e : ℂ) / 2)) :
    ∃ f : G → Ql p, ContinuousOn f (Gal k : Set G) ∧ (∃ σ : Gal k →* Mat π.rk (Ql p), ∀ g : Gal k, f g = trc σ g) ∧
      ∀ᶠ w in cofinite, ∀ (v : UnitarySimilitudeShimura.Over k w) (φ : G), IsFrob k v.P φ →
        ι (f φ⁻¹) = (SymplecticTransfer.qv w : ℂ) ^ (((N : ℂ) - 1) / 2) * (AutomorphicTensorProduct.sat (π.f.loc w)).sum := by
  obtain ⟨R, hR, -, -, fR⟩ := hW k p ι π.rk Pi π.2 ⟨⟨a, coh.2.2⟩, coh.2.1⟩
  set m : ℤ := (N : ℤ) - π.rk + e with hm
  obtain ⟨t, ht⟩ : ∃ t : ℤ, m + m % 2 = 2 * t := ⟨(m + m % 2) / 2, by omega⟩
  obtain ⟨b, b', ty⟩ := exists_hasInfinityType_twistHeckeCharacter hμ m t
  obtain ⟨c, hc, fc⟩ := char_rep h1 ι ty
  refine ⟨fun g => (gen c g).val.trace * (gen R g).val.trace, (cont_tr hc).mul (cont_tr hR), ?_, ?_⟩
  · exact ⟨twR (ch1 hc.1.gen) (AutomorphicRepresentationsGL.GaloisRepresentationBasics.toH hR.1.gen), fun g => by
      simp [trc, twistRep_apply₅, ch1, AutomorphicRepresentationsGL.GaloisRepresentationBasics.toH, Matrix.trace_fin_one]⟩
  · filter_upwards [he, LocalCoefficients.BaseChangeRankOne.unr_ae μ, BaseChangeAndInduction.CuspFormLocalComponents₂.sph_ae Pi, (finite_placesOver₄ (k := k) (p := p)).eventually_cofinite_notMem] with w e1 e2 e3 e4 v φ hφ
    have q1 := tr1 (fc w v e4 (twistHeckeCharacter_unramified e2)) hφ
    have q2 := tr_hp π.2 (fR w v e4 e3) hφ
    rw [map_mul, q1, q2, twistHeckeCharacter_loc_uniformizer μ ht, e1]
    have hq : (SymplecticTransfer.qv w : ℂ) ≠ 0 := by exact_mod_cast (SymplecticTransfer.residueCard_pos₃ w).ne'
    rw [Multiset.sum_map_mul_right, Multiset.sum_map_mul_right, Multiset.map_id']
    have ex : (SymplecticTransfer.qv w : ℂ) ^ ((m : ℂ) / 2) * (SymplecticTransfer.qv w : ℂ) ^ (((π.rk : ℂ) - 1) / 2) =
        (SymplecticTransfer.qv w : ℂ) ^ (((N : ℂ) - 1) / 2) * (SymplecticTransfer.qv w : ℂ) ^ ((e : ℂ) / 2) := by
      rw [← Complex.cpow_add _ _ hq, ← Complex.cpow_add _ _ hq, hm]
      congr 1
      push_cast
      ring
    linear_combination ((μ.loc w (SymplecticTransfer.unif w) : ℂ) ^ (m % 2) * (AutomorphicTensorProduct.sat (Pi.loc w)).sum) * ex
end UnitaryTraceFormula.AttachedGaloisRepresentation
end
end
section
open scoped NumberField TensorProduct Matrix Topology Classical Matrix.Norms.Operator
open NumberField MeasureTheory Polynomial Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL (Cusp)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open UnitaryBaseChange LocalHarmonicAnalysis SimpleTraceFormula TR
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceFormula.AttachedGaloisRepresentation

open AutomorphicRepresentationsGL (Hecke)

theorem continuousOn_multiset_map_sum {p : ℕ} [Fact p.Prime] {J X : Type} [TopologicalSpace X] {s : Set X} (F : J → X → Ql p) (B : Multiset J)
    (h : ∀ π ∈ B, ContinuousOn (F π) s) : ContinuousOn (fun g => (B.map fun π => F π g).sum) s := by
  induction B using Multiset.induction_on with
  | empty => simpa using continuousOn_const
  | cons a t ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons]
    exact (h a (Multiset.mem_cons_self _ _)).add (ih fun π q => h π (Multiset.mem_cons_of_mem q))

theorem upIrr (hL : ConjugatePlaceComponent) (I : SpectralInputs) (hU : Up) (hMem : Mem) (hW : WeakGaloisRepresentationsOfCuspForms) (h1 : GaloisAlgebraicCharacter) : UpIrr := by
  intro k _ _ p _ ι E₀ n l D Y S lam r hBl irr sph fS off hat hirr
  obtain ⟨W⟩ := UnitaryTraceComparison.Loc.half_ex (E := k)
  have hBs : IsLargeCMField k (n + 1) := baseFieldCondition_pred hBl.2.1
  rcases (hU k n hBs l D Y irr sph).1 W with h | ⟨lam', hsat, B, hc, hi⟩
  · exact h
  exfalso
  have cc : ∀ w : Pl k, cP (cP w) = w := AutomorphyLiftingStatement.cPl_cPl
  obtain ⟨μ, hμ⟩ := i_mu I k hBs.1.1
  obtain ⟨ι', c, Ys, σ, g⟩ := gx I D W
  obtain ⟨i, hiY⟩ := g.all Y irr sph
  have herm : ∀ᶠ w in cofinite, w ∈ W.W → (lam' w).map (starRingEnd ℂ) = (lam' w).map (·⁻¹) := hsat.mono fun w h hw => by
    obtain ⟨ρ, a, b, e⟩ := h hw
    have hs : cP w ≠ w := (W.spec w).2 (.inl hw)
    have a' := hiY w hw
    have z := sat_eq I a.1 (uniq I D irr hs a a') b
    rw [← e, ← z.2]
    exact sat_unit (heckePreservesSpherical_holds I) (localOrbitalIntegralBasics_holds I) (i_lr I) (Nat.succ_pos n) a'.1 z.1 ((g.irr i).2.2 w hw).2.2
  have hm := hMem k W (n + 1) (wt l) lam' B μ hμ (fun i => l.anti _) hi herm
  have ex : ∀ π : AutomorphicTensorProduct.CF k, ∃ f : G → Ql p, π ∈ B → (ContinuousOn f (Gal k : Set G) ∧
      (∃ σ : Gal k →* Mat π.rk (Ql p), ∀ g : Gal k, f g = trc σ g) ∧
      ∀ᶠ w in cofinite, ∀ (v : UnitarySimilitudeShimura.Over k w) (φ : G), IsFrob k v.P φ →
        ι (f φ⁻¹) = (SymplecticTransfer.qv w : ℂ) ^ ((((n + 1 : ℕ) : ℂ) - 1) / 2) * (AutomorphicTensorProduct.sat (π.f.loc w)).sum) := fun π => by
    by_cases q : π ∈ B
    · obtain ⟨Pi, a, e, coh, -, he⟩ := hm π q
      obtain ⟨f, h⟩ := twist_data (N := n + 1) h1 hW ι π hμ coh he
      exact ⟨f, fun _ => h⟩
    · exact ⟨0, fun h => absurd h q⟩
  choose F hF using ex
  have lamB : ∀ᶠ w in cofinite, cP w ≠ w → lam w = AutomorphicTensorProduct.satI B w := by
    have e1 := hsat.and hi.2.2
    have fin := eventually_cofinite.1 e1
    have fT := (fS.union (fin.union (fin.image (conjPlace k))))
    refine fT.eventually_cofinite_notMem.mono fun w hw hs => ?_
    have w1 : w ∉ S := fun q => hw (.inl q)
    have w2 : w ∉ {u | ¬ ((u ∈ W.W → ∃ ρ, IsSplitLocalComponent D.q D.M Y u ρ ∧ ρ.Sph ∧ AutomorphicTensorProduct.sat ρ = lam' u) ∧
        (u ∈ W.W → AutomorphicTensorProduct.satI B u = lam' u ∧ AutomorphicTensorProduct.satI B (cP u) = (lam' u).map (·⁻¹)))} := fun q => hw (.inr (.inl q))
    have w3 : cP w ∉ {u | ¬ ((u ∈ W.W → ∃ ρ, IsSplitLocalComponent D.q D.M Y u ρ ∧ ρ.Sph ∧ AutomorphicTensorProduct.sat ρ = lam' u) ∧
        (u ∈ W.W → AutomorphicTensorProduct.satI B u = lam' u ∧ AutomorphicTensorProduct.satI B (cP u) = (lam' u).map (·⁻¹)))} := fun q => hw (.inr (.inr ⟨_, q, cc w⟩))
    obtain ⟨ρ₁, a₁, b₁, c₁⟩ := off w w1 hs
    rcases (W.spec w).1 hs with h | h
    · obtain ⟨q1, q2⟩ := not_not.1 w2
      obtain ⟨ρ, a, b, e⟩ := q1 h
      rw [(q2 h).1, ← e, ← c₁]
      exact (sat_eq I a₁.1 (uniq I D irr hs a₁ a) b₁).2.symm
    · obtain ⟨q1, q2⟩ := not_not.1 w3
      obtain ⟨ρ, a, b, e⟩ := q1 h
      have hu : cP (cP w) ≠ cP w := by rw [cc]; exact hs.symm
      obtain ⟨ρ', a', -, f, e'⟩ := loc_conj hL D (cc w) hu a
      have t := (q2 h).2
      rw [cc] at t
      rw [t, ← e, ← e' b, ← c₁]
      exact (sat_eq I a₁.1 (uniq I D irr hs a₁ a') b₁).2.symm
  have allF : ∀ᶠ w in cofinite, ∀ π ∈ B, ∀ (v : UnitarySimilitudeShimura.Over k w) (φ : G), IsFrob k v.P φ →
      ι (F π φ⁻¹) = (SymplecticTransfer.qv w : ℂ) ^ ((((n + 1 : ℕ) : ℂ) - 1) / 2) * (AutomorphicTensorProduct.sat (π.f.loc w)).sum := by
    have := (Filter.eventually_all_finset B.toFinset).2 fun π q => (hF π (Multiset.mem_toFinset.1 q)).2.2
    exact this.mono fun w h π q => h π (Multiset.mem_toFinset.2 q)
  have good := (fS.eventually_cofinite_notMem).and (lamB.and allF)
  obtain ⟨Bd, hBd⟩ := ex_B (eventually_cofinite.1 good)
  have tr := tr_dense (cont_tr hat.1) (continuousOn_multiset_map_sum F B fun π q => (hF π q).1) Bd fun P hP o hD φ hφ => by
    have := hP
    obtain ⟨g1, g2, g3⟩ := not_not.1 (hBd P o)
    have sE := UnitaryShimuraModels.GenericFibreUniqueness.split_of_dec hBl.1 P hD
    let v : UnitarySimilitudeShimura.Over k (CharactersWithLocalConditions.placeUnderMaximalIdeal₃ k P) := ⟨P, hP, rfl⟩
    have a := tr_hp (Nat.succ_pos n) (hat.2.2 _ v g1 sE) hφ
    apply ι.injective
    rw [a, g2 (split_ne sE), map_multiset_sum, Multiset.map_map, AutomorphicTensorProduct.satI, Multiset.sum_bind, ← Multiset.sum_map_mul_left]
    exact congrArg _ (Multiset.map_congr rfl fun π q => (g3 π q v φ hφ).symm)
  refine irr_split (ρ := AutomorphicRepresentationsGL.GaloisRepresentationBasics.toH hat.1.1.gen) ⟨Nat.succ_pos n, fun V hV => hirr V fun g hg y hy => hV ⟨g, hg⟩ y hy⟩
    (B.map fun π => fun g : Gal k => F π g) ?_ ?_ (by simpa using hc)
  · intro a ha
    obtain ⟨π, q, rfl⟩ := Multiset.mem_map.1 ha
    obtain ⟨s, hs⟩ := (hF π q).2.1
    exact ⟨π.rk, π.2, s, funext hs⟩
  · funext g
    have := tr g g.2
    have e := map_multiset_sum (Pi.evalAddMonoidHom (fun _ : Gal k => Ql p) g) (B.map fun π => fun g : Gal k => F π g)
    simp only [Pi.evalAddMonoidHom_apply, Multiset.map_map, Function.comp_def] at e
    rw [e]
    exact this
end UnitaryTraceFormula.AttachedGaloisRepresentation
end
end
section
noncomputable section
namespace UnitaryTraceFormula
theorem galoisDefiniteReduction_of_conjugatePlaceComponent (h : ConjugatePlaceComponent) : GaloisDefiniteReduction := fun I hU hD hE hF hM hA h1 m2 ex =>
  have g := AttachedGaloisRepresentation.galD h I hU hE hF hM hA h1 m2 ex
  ⟨g, AttachedGaloisRepresentation.galC I hD g⟩
theorem ascentIrreducibleReduction_of_conjugatePlaceComponent (h : ConjugatePlaceComponent) : AscentIrreducibleReduction := fun I hU hMem hW h1 _ => AttachedGaloisRepresentation.upIrr h I hU hMem hW h1
end UnitaryTraceFormula
end
end
