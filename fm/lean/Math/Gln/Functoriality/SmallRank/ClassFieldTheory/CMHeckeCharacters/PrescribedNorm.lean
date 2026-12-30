import Gln.Functoriality.SmallRank.ClassFieldTheory.CMHeckeCharacters.NormOneCorrection
import Gln.Functoriality.SmallRank.AutomorphicForms.Ramanujan.NoLocalPole
import Gln.Functoriality.SmallRank.AutomorphicForms.NonSolubleDescent.GeometricSideVanishing
import Gln.Functoriality.SmallRank.ClassFieldTheory.CyclicExtensions.PrimeDegreePlaces
import Gln.Functoriality.SmallRank.AutomorphicForms.QuadraticInduction.BiquadraticEulerPolynomials
import Gln.Functoriality.SmallRank.AutomorphicForms.SolubleTransfers.UnramifiedCharacterCounts
import Gln.Functoriality.SmallRank.AutomorphicForms.QuadraticInduction.CentralCharacter
open scoped NumberField Classical ComplexConjugate
open NumberField IsDedekindDomain Filter Topology
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (IdeleGroup₃ FiniteAdeles₄ CP RP principalIdele₂ localIdeleEmbedding₂ IntegralFiniteAdeleUnits uC uR Hecke)
open CharactersWithLocalConditions
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace UnitaryTraceFormula.PolarisableRepresentation
open UnitaryTraceFormula.UnramifiedReciprocity
theorem sI_uR_eq_one_of_pos (r : ℝˣ) (h : 0 < (r : ℝ)) : sI (uR r) = 1 := Units.ext (by
  have : (r : ℂ) ≠ 0 := by exact_mod_cast r.ne_zero
  rw [val_normDivSelf]
  show (‖((r : ℝ) : ℂ)‖ : ℂ) / ((r : ℝ) : ℂ) = 1
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos h]
  simp)
theorem sI_uR_eq_neg_one_of_neg (r : ℝˣ) (h : (r : ℝ) < 0) : sI (uR r) = -1 := Units.ext (by
  have : (r : ℂ) ≠ 0 := by exact_mod_cast r.ne_zero
  rw [val_normDivSelf]
  show (‖((r : ℝ) : ℂ)‖ : ℂ) / ((r : ℝ) : ℂ) = _
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_neg h]
  push_cast
  rw [neg_div, div_self this])
theorem re_sign (c : ℝˣ →* ℂˣ) (e : ℤ) (h1 : c (-1) = (-1) ^ e) (h2 : ∀ y : ℝˣ, 0 < (y : ℝ) → c y = 1) (r : ℝˣ) :
    c r = sI (uR r) ^ e := by
  rcases lt_or_gt_of_ne r.ne_zero with h | h
  · have e1 : r = (-1) * (-r) := by simp
    rw [sI_uR_eq_neg_one_of_neg r h, e1, map_mul, h1, h2 (-r) (by simpa using h), mul_one]
  · rw [h2 r h, sI_uR_eq_one_of_pos r h, one_zpow]
section
variable {F k : Fld} [NumberField F] [NumberField k] [IsCMField k]
theorem conj_fix' [IsTotallyReal F] (h : F ≤ k) (x : F) :
    IsCMField.complexConj k (AutomorphicRepresentationsGL.incl h x) = AutomorphicRepresentationsGL.incl h x := by
  let ψ : k →+* ℂ := Classical.choice inferInstance
  apply ψ.injective
  rw [IsCMField.complexEmbedding_complexConj]
  have r := IsTotallyReal.isReal (K := F) (InfinitePlace.mk (ψ.comp (AutomorphicRepresentationsGL.incl h)))
  have c := ComplexEmbedding.isReal_iff.1 (InfinitePlace.isReal_mk_iff.1 r)
  exact congrArg (fun f : F →+* ℂ => f x) c
theorem eta (h : F ≤ k) (h2 : (Gal k).relIndex (Gal F) = 2) : (letI := (AutomorphicRepresentationsGL.incl h).toAlgebra; Module.finrank F k = 2 ∧ IsGalois F k) ∧
    ∃ η : Hecke F, (∀ x, ‖(η.χ x : ℂ)‖ = 1) ∧ (∀ x, (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm h η).χ x = 1) ∧ (∀ w : RP F, η.re w (-1) = -1) ∧
      ∀ (w : RP F) (y : ℝˣ), 0 < (y : ℝ) → η.re w y = 1 := by
  obtain ⟨s, σ, η, C⟩ := AutomorphicRepresentationsGL.CM.cyc_two (AutomorphicRepresentationsGL.cycOf ClassFieldsTheory.classFieldTheory_of_reciprocity) h h2
  obtain ⟨χ, kχ, a⟩ := C.eta
  have hc : Continuous χ := AutomorphicRepresentationsGL.cont_fin (N := k) inferInstance fun g hg => (kχ g).2 hg
  refine ⟨⟨AutomorphicTensorProduct.finrank_cyc C Nat.prime_two, (LocalCoefficients.BaseChangeRankOne.cyc_gal (AutomorphicTensorProduct.cycN' C Nat.prime_two)).1⟩, η, TotallyRealFunctoriality.InductionCentralCharacter.quadraticChar_unitary C, fun x => ?_, fun w => ?_, fun w y hy => ?_⟩
  · have hc' : Continuous (χ.comp (Subgroup.inclusion (CharactersWithLocalConditions.Gal_anti h))) := hc.comp (continuous_inclusion (CharactersWithLocalConditions.Gal_anti h))
    have b := AutomorphicTensorProduct.isArt_res h hc a
    obtain ⟨g, e⟩ := WeilDeligneTheory.F.toAb_surj (WeilDeligneTheory.globalArtinMap₂ k x)
    rw [b, WeilDeligneTheory.F.hecke_spec hc' x g e]
    have : χ (Subgroup.inclusion (CharactersWithLocalConditions.Gal_anti h) g) = 1 := (kχ _).2 g.2
    simp [this]
  · obtain ⟨c, hc2⟩ := AutomorphicRepresentationsGL.exists_conjAt F w.1
    have mc := AutomorphicRepresentationsGL.conjAt_mem w.2 hc2
    rw [(AutomorphicRepresentationsGL.IsArt.re ClassFieldsTheory.classFieldTheory_of_reciprocity hc a w).1 ⟨c, mc⟩ hc2]
    have nc : c ∉ Gal k := fun m => by
      obtain ⟨φ, -, hφ⟩ := hc2
      let ψ : k →+* ℂ := φ.comp (algebraMap k Qb)
      have r : ComplexEmbedding.IsReal ψ := ComplexEmbedding.isReal_iff.1 (by
        ext x
        show (starRingEnd ℂ) (φ x) = φ x
        rw [← hφ]
        congr 1
        exact m ⟨x, x.2⟩)
      exact InfinitePlace.not_isReal_iff_isComplex.2 (IsTotallyComplex.isComplex (InfinitePlace.mk ψ))
        (InfinitePlace.isReal_mk_iff.2 r)
    have n1 : χ ⟨c, mc⟩ ≠ 1 := fun e => nc ((kχ _).1 e)
    have sq : χ ⟨c, mc⟩ ^ 2 = 1 := by
      rw [← map_pow]
      obtain ⟨ξ, hξ, -⟩ := C.hom
      have e : ξ (⟨c, mc⟩ ^ 2) = 1 := by
        rw [map_pow]
        generalize ξ ⟨c, mc⟩ = a
        revert a
        decide
      exact (kχ _).2 ((hξ _).1 e)
    exact (AutomorphicRepresentationsGL.sq_eq_one_iff_of_ne_zero_unit sq).resolve_left n1
  · exact (AutomorphicRepresentationsGL.IsArt.re ClassFieldsTheory.classFieldTheory_of_reciprocity hc a w).2 y hy
end
section
variable {F k : Fld} [NumberField F] [NumberField k] [IsTotallyReal F] [IsCMField k]
theorem inf_val (h : F ≤ k) (f2 : (letI := (AutomorphicRepresentationsGL.incl h).toAlgebra; Module.finrank F k = 2)) (θ : Hecke k) (i : CP k) :
    letI := (AutomorphicRepresentationsGL.incl h).toAlgebra; ∃ u : RP F, ∀ r : ℝˣ, θ.χ (AutomorphicRepresentationsGL.iC i (uR r)) = (BaseChangeAndInduction.QuadraticCharacterInduction.res θ).re u r := by
  letI := (AutomorphicRepresentationsGL.incl h).toAlgebra
  let u : RP F := ⟨i.1.comap (algebraMap F k), IsTotallyReal.isReal _⟩
  have emb : i.1.embedding.comp (algebraMap F k) = u.1.embedding := by
    have e : InfinitePlace.mk (i.1.embedding.comp (algebraMap F k)) = u.1 := by
      show _ = i.1.comap (algebraMap F k)
      rw [← InfinitePlace.comap_mk, InfinitePlace.mk_embedding]
    rw [← e]
    exact (InfinitePlace.embedding_mk_eq_of_isReal (InfinitePlace.isReal_mk_iff.1 (e ▸ u.2))).symm
  have m1 : i.1.embedding ∈ BaseChangeAndInduction.QuadraticCharacterInduction.ovE k u.1.embedding := BaseChangeAndInduction.QuadraticCharacterInduction.mem_embeddingsAbove.2 emb
  have m2 : AutomorphicRepresentationsGL.conjugation₂ i.1.embedding ∈ BaseChangeAndInduction.QuadraticCharacterInduction.ovE k u.1.embedding := AutomorphicRepresentationsGL.embeddingConj_real u ▸ BaseChangeAndInduction.QuadraticCharacterInduction.conj_mem_embeddingsAbove m1
  have hσ : BaseChangeAndInduction.QuadraticCharacterInduction.ovE k u.1.embedding = {i.1.embedding, AutomorphicRepresentationsGL.conjugation₂ i.1.embedding} :=
    (Finset.eq_of_subset_of_card_le (Finset.insert_subset m1 (Finset.singleton_subset_iff.2 m2))
      (by rw [BaseChangeAndInduction.QuadraticCharacterInduction.card_embeddingsAbove f2, Finset.card_pair (BaseChangeAndInduction.QuadraticCharacterInduction.conj_ne_of_isTotallyComplex _).symm])).symm
  refine ⟨u, fun r => ?_⟩
  rw [TotallyRealFunctoriality.InductionCentralCharacter.res_re' θ u hσ r, TotallyRealFunctoriality.InductionCentralCharacter.heckeChar_embedding_eq_complexComponent]
  rfl
end
end UnitaryTraceFormula.PolarisableRepresentation
namespace UnitaryTraceFormula
open UnramifiedReciprocity PolarisableRepresentation CMHeckeCharacter
theorem theta {F k : Fld} [NumberField F] [NumberField k] [IsTotallyReal F] [IsCMField k] (h : F ≤ k)
    (h2 : (Gal k).relIndex (Gal F) = 2) (χ : Hecke F) (hu : ∀ x, ‖(χ.χ x : ℂ)‖ = 1) (ε : ℤ) (hs : ∀ w : RP F, χ.re w (-1) = (-1) ^ ε)
    (hp : ∀ (w : RP F) (y : ℝˣ), 0 < (y : ℝ) → χ.re w y = 1) (m : ℤ) (T : Finset (Pl k))
    (hT : ∀ w ∈ T, AutomorphyLiftingStatement.conjPlace k w ≠ w ∧ (AutomorphyLiftingStatement.conjPlace k w ∈ T → χ.Unr (AutomorphicTensorProduct.und h w))) :
    ∃ θ : Hecke k, (∀ x, ‖(θ.χ x : ℂ)‖ = 1) ∧ (∀ (i : CP k) (z : ℂˣ), θ.χ (AutomorphicRepresentationsGL.iC i z) = sI z ^ m) ∧ (∀ w ∈ T, θ.Unr w) ∧
      ∀ x, θ.χ x * θ.χ (cI k x) * (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm h χ).χ x = 1 := by
  obtain ⟨⟨f2, gal⟩, η, ηu, ηn, ηs, ηp⟩ := PolarisableRepresentation.eta h h2
  letI := (AutomorphicRepresentationsGL.incl h).toAlgebra
  let ψ : Hecke F := (χ.pow (-1)).hmul (η.pow (ε + m))
  have ψv : ∀ x, ψ.χ x = (χ.χ x)⁻¹ * η.χ x ^ (ε + m) := fun x => by
    show (χ.χ ^ (-1 : ℤ) * η.χ ^ (ε + m)) x = _
    simp
  have ψu : ∀ x, ‖(ψ.χ x : ℂ)‖ = 1 := fun x => by
    rw [ψv, Units.val_mul, norm_mul, Units.val_inv_eq_inv_val, norm_inv, hu, Units.val_zpow_eq_zpow_val, norm_zpow, ηu]
    simp
  obtain ⟨θ₀, u₀, e₀⟩ := CyclicBaseChange.TemperedSphericalNoPole.ext_i f2 SolubleTowers.Sh.extC ψ ψu
  let g : k ≃ₐ[F] k := AlgEquiv.ofRingEquiv (f := AutomorphicRepresentationsGL.cc0 k) fun a => conj_fix' h a
  have g1 : g ≠ 1 := fun e => by
    let ψ' : k →+* ℂ := Classical.choice inferInstance
    refine BaseChangeAndInduction.QuadraticCharacterInduction.conj_ne_of_isTotallyComplex ψ' (RingHom.ext fun x => ?_)
    have e' : IsCMField.complexConj k x = x := DFunLike.congr_fun e x
    show (starRingEnd ℂ) (ψ' x) = ψ' x
    rw [← IsCMField.complexEmbedding_complexConj, e']
  have g2 : g ^ 2 = 1 := AlgEquiv.ext fun x => by
    show IsCMField.complexConj k (IsCMField.complexConj k x) = x
    exact IsCMField.complexConj_apply_apply k x
  have hg : ∀ x, x ∈ Subgroup.zpowers g := fun x => by
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have : Fintype (k ≃ₐ[F] k) := Fintype.ofFinite _
    exact mem_zpowers_of_prime_card (p := 2) ((IsGalois.card_aut_eq_finrank F k).trans f2) g1
  have og : orderOf g = 2 := orderOf_eq_prime g2 g1
  have eg : ∀ x, AutomorphicRepresentationsGL.cjI g.toRingEquiv x = cI k x := fun x => (ideleConj_eq_transport x).symm
  have R : ∀ x, θ₀.χ x * θ₀.χ (cI k x) * (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm h χ).χ x = 1 := fun x => by
    have i1 := NonSolubleDescent.CoboundaryLemmas.ideleIncl_norm_eq_prod_conj hg x
    rw [og, Finset.prod_range_succ, Finset.prod_range_one] at i1
    simp only [Function.iterate_zero, id, Function.iterate_one, eg] at i1
    have e1 : θ₀.χ x * θ₀.χ (cI k x) = ψ.χ (AutomorphicRepresentationsGL.nmI F x) := by
      rw [← map_mul, ← i1, e₀]
    have e2 : η.χ (AutomorphicRepresentationsGL.nmI F x) = 1 := ηn x
    rw [e1, ψv, e2, one_zpow, mul_one]
    exact inv_mul_cancel _
  have inf1 : ∀ (i : CP k) (z : ℂˣ), uC z = z → θ₀.χ (AutomorphicRepresentationsGL.iC i z) = sI z ^ m := fun i z hz => by
    obtain ⟨r₀, hr₀⟩ := Complex.conj_eq_iff_real.1 (congrArg Units.val hz : (starRingEnd ℂ) (z : ℂ) = z)
    have r0 : r₀ ≠ 0 := fun c => z.ne_zero (by rw [hr₀, c]; simp)
    let r : ℝˣ := Units.mk0 r₀ r0
    have er : uR r = z := Units.ext hr₀.symm
    obtain ⟨u, hu'⟩ := inf_val h f2 θ₀ i
    rw [← er, hu' r]
    have e1 : (BaseChangeAndInduction.QuadraticCharacterInduction.res θ₀).re u r = (χ.re u r)⁻¹ * η.re u r ^ (ε + m) := by
      show θ₀.χ (BaseChangeAndInduction.QuadraticCharacterInduction.iI F k (AutomorphicRepresentationsGL.iR u r)) = _
      rw [e₀, ψv]
      rfl
    rw [e1, re_sign (χ.re u) ε (hs u) (hp u) r, re_sign (η.re u) 1 (by simpa using ηs u) (ηp u) r, zpow_one, zpow_add, mul_comm (sI (uR r) ^ ε),
      ← mul_assoc, inv_mul_cancel_comm]
  let τ : IdeleGroup₃ k →* ℂˣ := tH fun _ => m
  have hf : ∀ x : IdeleGroup₃ k, x.2 = 1 → cI k x = x → θ₀.χ x = τ x := fun x x1 hfix => by
    have fx : ∀ i, uC (x.1.2 i) = x.1.2 i := fun i => congrFun (congrArg (fun y : IdeleGroup₃ k => y.1.2) hfix) i
    have ex : x = ∏ i, AutomorphicRepresentationsGL.iC i (x.1.2 i) := by
      refine Prod.ext (Prod.ext (funext fun w => isEmptyElim w) ?_) ?_
      · rw [Prod.fst_prod, Prod.snd_prod]
        exact (Finset.univ_prod_mulSingle _).symm
      · rw [Prod.snd_prod, x1]
        exact (Finset.prod_eq_one fun i _ => rfl).symm
    rw [show τ x = _ from tH_apply _ x]
    conv_lhs => rw [ex]
    rw [map_prod]
    exact Finset.prod_congr rfl fun i _ => inf1 i _ (fx i)
  have hT' : ∀ w ∈ T, AutomorphyLiftingStatement.conjPlace k w ≠ w ∧ (AutomorphyLiftingStatement.conjPlace k w ∈ T → ∀ y : (Fv k w)ˣ, ‖y.val‖ = 1 → θ₀.χ (localIdeleEmbedding₂ w y) * θ₀.χ (cI k (localIdeleEmbedding₂ w y)) = 1) := fun w hw =>
    ⟨(hT w hw).1, fun c y hy => by
      obtain ⟨s, σ, η', C⟩ := AutomorphicRepresentationsGL.CM.cyc_two (AutomorphicRepresentationsGL.cycOf ClassFieldsTheory.classFieldTheory_of_reciprocity) h h2
      have un : (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm h χ).Unr w := (TotallyRealFunctoriality.heckeCharCompNorm_unramified_and_value C χ rfl ((hT w hw).2 c)).1
      have := R (localIdeleEmbedding₂ w y)
      have e : (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm h χ).χ (localIdeleEmbedding₂ w y) = 1 := by
        rw [← AutomorphicRepresentationsGL.Hecke.loc_apply]
        exact un y hy
      rw [e, mul_one] at this
      exact this⟩
  obtain ⟨ξ, a, b, c, d⟩ := exists_correction_mul_eq_one_on_units θ₀ τ (tH_cont _) (norm_tH _) (fun u => by
    show tH _ _ = 1
    rw [tH_apply]
    exact Finset.prod_eq_one fun i _ => by simp) u₀ hf T hT'
  refine ⟨θ₀.hmul ξ, fun x => ?_, fun i z => ?_, fun w hw y hy => ?_, fun x => ?_⟩
  · show ‖((θ₀.χ x * ξ.χ x : ℂˣ) : ℂ)‖ = 1
    rw [Units.val_mul, norm_mul, u₀, a, one_mul]
  · show θ₀.χ _ * ξ.χ _ = _
    rw [mul_comm, b _ rfl, show τ (AutomorphicRepresentationsGL.iC i z) = _ from tH_apply _ _, Finset.prod_eq_single i (fun j _ e => by
      simp [AutomorphicRepresentationsGL.iC, Pi.mulSingle_eq_of_ne e]) (by simp)]
    simp [AutomorphicRepresentationsGL.iC]
  · rw [AutomorphicRepresentationsGL.Hecke.loc_apply]
    show θ₀.χ _ * ξ.χ _ = 1
    rw [mul_comm]
    exact d w hw y hy
  · show (θ₀.χ x * ξ.χ x) * (θ₀.χ (cI k x) * ξ.χ (cI k x)) * _ = 1
    rw [mul_mul_mul_comm, mul_right_comm, R, c, one_mul]
end UnitaryTraceFormula
