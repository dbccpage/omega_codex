import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.RankinSelberg.UnipotentCocompact
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.RankinSelberg.SplitInertData
import Gln.ArtinConjecture.GaloisFields.Adeles.Conjugation.Involution
import Gln.ArtinConjecture.GaloisFields.Statements.ConverseTheorem.FamilyCount
open NumberField IsDedekindDomain MeasureTheory Topology IsCMField
open scoped Classical Pointwise
noncomputable section
namespace ArtinSoluble.X.A12.GlEx
open ArtinGalois.SliceCentralCharacter (AntiInvariantAdeles kA)
open ArtinGalois.PW (conjOf)
open ArtinGaloisProofs.a12_conj LocalHarmonicAnalysis.StrongMultiplicityOne₂
attribute [local irreducible] std psi finiteAdeleAddChar
section
variable {k : Type} [Field k] [NumberField k]
theorem std_loc (δ : k) (w : RamanujanSelberg.Pl k) (y : w.adicCompletion k) (x : RamanujanSelberg.Ad k) (x1 : x.1 = 0) (x2 : x.2 = AutomorphicRepresentationsGL.upd w 0 y) :
    std k (algebraMap k _ δ * x) = psi w (algebraMap k _ δ * y) := by
  have h1 : (algebraMap k (RamanujanSelberg.Ad k) δ * x).1 = algebraMap k (InfiniteAdeleRing k) δ * x.1 := rfl
  have h2 : (algebraMap k (RamanujanSelberg.Ad k) δ * x).2 = algebraMap k (AutomorphicRepresentationsGL.FiniteAdeles₄ k) δ * x.2 := rfl
  rw [x1, mul_zero] at h1
  rw [std_fin _ h1, h2, x2]
  rw [← finiteAdelicChar_update]
  refine congrArg finiteAdeleAddChar (AutomorphicRepresentationsGL.ext_ev fun u => ?_)
  by_cases h : u = w
  · subst h; rw [map_mul, AutomorphicRepresentationsGL.ev_update_self, AutomorphicRepresentationsGL.ev_update_self]; rfl
  · rw [map_mul, AutomorphicRepresentationsGL.ev_update_ne h, AutomorphicRepresentationsGL.ev_update_ne h, map_zero, mul_zero]

theorem exists_psi (hS : LocalCorrespondence.LocalDataNonempty) {δ : k} (h0 : δ ≠ 0) : ∃ (ψ : AddChar (RamanujanSelberg.Ad k) Circle) (Z : ∀ r, ArtinGalois.AdelicMeasuresSpectralDensities.Fix k r)
    (D : ∀ w : RamanujanSelberg.Pl k, LocalCorrespondence.Ms (LocalCorrespondence.lf w)), (∀ x, ψ x = std k (algebraMap k _ δ * x)) ∧ (∀ r, (Z r).ψ = ψ) ∧
    (∀ w, ArtinGalois.EllipticWhittakerLocal.IsCompactMeasureNormalized (D w)) ∧ ∀ (w : RamanujanSelberg.Pl k) y (x : RamanujanSelberg.Ad k), x.1 = 0 → x.2 = AutomorphicRepresentationsGL.upd w 0 y → (D w).ψ y = ψ x := by
  obtain ⟨ψ, hψ⟩ : ∃ ψ : AddChar (RamanujanSelberg.Ad k) Circle, ∀ x, ψ x = std k (algebraMap k _ δ * x) :=
    ⟨(std k).mulShift (algebraMap k _ δ), fun _ => AddChar.mulShift_apply⟩
  have ex (w : RamanujanSelberg.Pl k) : ∃ D : LocalCorrespondence.Ms (LocalCorrespondence.lf w), ArtinGalois.EllipticWhittakerLocal.IsCompactMeasureNormalized D ∧
      ∀ y (x : RamanujanSelberg.Ad k), x.1 = 0 → x.2 = AutomorphicRepresentationsGL.upd w 0 y → D.ψ y = ψ x := by
    obtain ⟨D, d1, d2⟩ := ArtinGaloisProofs.DeepPlaceData.exists_measureData_normalized (x := LocalCorrespondence.lf w) hS ((psi w).mulShift (algebraMap k _ δ))
      (ArtinGaloisProofs.DeepPlaceData.shift_cont (x := LocalCorrespondence.lf w) _ (psi_cont w) _)
      (mt (AddChar.mulShift_unit_eq_one_iff _ ((map_ne_zero _).2 h0).isUnit).1 (psi_ne w))
    refine ⟨D, d2, fun y x a b => ?_⟩
    rw [hψ, std_loc δ w y x a b, d1]; exact AddChar.mulShift_apply
  choose D d1 d2 using ex
  have ne : ψ ≠ 1 := fun h => by
    obtain ⟨P, p1, p2⟩ := Ring.not_isField_iff_exists_prime.1 (RingOfIntegers.not_isField k)
    have w : RamanujanSelberg.Pl k := ⟨P, p2, p1⟩
    exact (D w).ne (AddChar.ext _ _ fun y => (d2 w y (0, AutomorphicRepresentationsGL.upd w 0 y) rfl rfl).trans (DFunLike.congr_fun h _))
  choose Z hZ using exists_fix ψ ((std_cont.comp (continuous_const_mul (algebraMap k (RamanujanSelberg.Ad k) δ))).congr
    fun x => (hψ x).symm) ne fun a => by rw [hψ, ← map_mul, std_rat]
  exact ⟨ψ, Z, D, hψ, hZ, d1, d2⟩

theorem single_eq (w : RamanujanSelberg.Pl k) (y : w.adicCompletion k) :
    RestrictedProduct.single (fun w : RamanujanSelberg.Pl k => w.adicCompletionIntegers k) w y = AutomorphicRepresentationsGL.upd w 0 y := rfl

theorem halves (x : RamanujanSelberg.Ad k) : algebraMap k _ 2⁻¹ * x + algebraMap k _ 2⁻¹ * x = x := by
  rw [← add_mul, ← map_add, show (2⁻¹ + 2⁻¹ : k) = 1 by norm_num, map_one, one_mul]

theorem std_inv (σ : k ≃+* k) {t : InfiniteAdeleRing k → InfiniteAdeleRing k} {s : AutomorphicRepresentationsGL.FiniteAdeles₄ k → AutomorphicRepresentationsGL.FiniteAdeles₄ k}
    (tc : Continuous t) (sc : Continuous s) (ht : ∀ a, t (algebraMap k _ a) = algebraMap k _ (σ a))
    (hs : ∀ a, s (algebraMap k _ a) = algebraMap k _ (σ a)) {x y : RamanujanSelberg.Ad k} (h1 : y.1 = t x.1) (h2 : y.2 = s x.2) :
    std k y = std k x := by
  have tr (a : k) : Algebra.trace ℚ k (σ a) = Algebra.trace ℚ k a :=
    Algebra.trace_eq_of_algEquiv (AlgEquiv.ofRingEquiv (R := ℚ) (f := σ) (by simp)) a
  have a := (InfiniteAdeleRing.denseRange_algebraMap k).equalizer (trInf_cont.comp tc) trInf_cont
    (funext fun a => by simp only [Function.comp]; rw [ht, trInf_rat, trInf_rat, tr])
  have b := (AutomorphicRepresentationsGL.strongApproximation_finiteAdeles (K := k)).equalizer (continuous_finiteAdeleCharacter.comp sc) continuous_finiteAdeleCharacter
    (funext fun a => by simp only [Function.comp]; rw [hs, finiteAdditiveCharacter_algebraMap, finiteAdditiveCharacter_algebraMap, tr])
  rw [std_apply, std_apply, h1, h2, ← congrFun a x.1, ← congrFun b x.2]; rfl
end

variable {k : DworkFamily.St.Fld} [NumberField k] [IsCMField k] {c : RamanujanSelberg.Ad k ≃+* RamanujanSelberg.Ad k} (hc : ArtinGalois.AutomorphicAnalyticInputs.IsConj c)

theorem conjOf_ideal (w : RamanujanSelberg.Pl k) : (conjOf w).asIdeal = complexConj k • w.asIdeal := by
  rw [conjOf_cPl]; exact Ideal.ext fun x => (mem_conj w.asIdeal x).symm

omit [IsCMField k] in
theorem mem_Am {x : RamanujanSelberg.Ad k} : x ∈ AntiInvariantAdeles c ↔ c x = -x :=
  ⟨fun h => (AddSubgroup.closure_le (c.toAddMonoidHom.eqLocus negAddMonoidHom)).2 (fun _ h => h) h,
    fun h => AddSubgroup.subset_closure h⟩

include hc

theorem c_half : c (algebraMap k _ 2⁻¹) = algebraMap k _ 2⁻¹ := by rw [hc.2, map_inv₀, map_ofNat]

theorem std_conj (x : RamanujanSelberg.Ad k) : std k (c x) = std k x :=
  std_inv (complexConj k).toRingEquiv (tau_cont c hc) (sig_cont c hc) (tau_alg c hc) (sig_alg c hc)
    (by rw [c_eq c hc]; exact add_zero _) (by rw [c_eq c hc]; exact zero_add _)

theorem std_minus {x : RamanujanSelberg.Ad k} (h : c x = -x) : std k x = 1 := by
  have := std_conj hc (algebraMap k _ 2⁻¹ * x)
  rwa [map_mul, c_half hc, h, mul_neg, AddChar.map_neg_eq_inv, inv_eq_iff_mul_eq_one, ← AddChar.map_add_eq_mul, halves] at this

theorem c_single {w : RamanujanSelberg.Pl k} (hw : conjOf w = w) {σ : w.adicCompletion k → w.adicCompletion k} (s1 : Continuous σ)
    (s2 : ∀ a : k, σ (algebraMap k _ a) = algebraMap k _ (complexConj k a)) (y : w.adicCompletion k) :
    c (inF (AutomorphicRepresentationsGL.upd w 0 y)) = inF (AutomorphicRepresentationsGL.upd w 0 (σ y)) := by
  rw [map_inF c hc]
  refine congrArg inF (AutomorphicRepresentationsGL.ext_ev fun u => ?_)
  by_cases h : u = w
  · subst h
    have := (AutomorphicRepresentationsGL.strongApproximation_finiteAdeles (K := k)).equalizer ((AutomorphicRepresentationsGL.ev_cont u).comp (sig_cont c hc)) (s1.comp (AutomorphicRepresentationsGL.ev_cont u))
      (funext fun a => by simp only [Function.comp]; rw [sig_alg c hc]; exact (s2 a).symm)
    refine (congrFun this _).trans ?_
    simp only [Function.comp, AutomorphicRepresentationsGL.ev_update_self]
  · have h' : conjOf u ≠ w := fun e => h (by rw [← hw, ← e, ArtinGaloisProofs.g1true.conjOf_conjOf])
    rw [AutomorphicRepresentationsGL.ev_update_ne h, map_zero]
    exact norm_eq_zero.1 ((c_norm c hc (inF (AutomorphicRepresentationsGL.upd w 0 y)) u).trans (norm_eq_zero.2 (AutomorphicRepresentationsGL.ev_update_ne h' 0 y)))

theorem Am_meas : ∃ μ : Measure (AntiInvariantAdeles c), μ.IsAddHaarMeasure ∧
    ∃ D, IsAddFundamentalDomain ((kA k).addSubgroupOf (AntiInvariantAdeles c)) D μ ∧ μ D = 1 := by
  have : BorelSpace (RamanujanSelberg.Ad k) := ⟨rfl⟩
  have cl : IsClosed (AntiInvariantAdeles c : Set (RamanujanSelberg.Ad k)) := by
    rw [show (AntiInvariantAdeles c : Set (RamanujanSelberg.Ad k)) = {x | c x = -x} from Set.ext fun _ => mem_Am]
    exact isClosed_eq hc.1 continuous_neg
  have : LocallyCompactSpace (AntiInvariantAdeles c) := cl.locallyCompactSpace
  have : SecondCountableTopology (AntiInvariantAdeles c) := IsEmbedding.subtypeVal.secondCountableTopology
  have := disc k
  obtain ⟨C, c1, c2⟩ := cocpt k
  refine exists_add_covol _ (DiscreteTopology.preimage_of_continuous_injective (Set.range (algebraMap k (RamanujanSelberg.Ad k)))
    (f := (Subtype.val : AntiInvariantAdeles c → _)) continuous_subtype_val Subtype.val_injective)
    ⟨_, cl.isClosedEmbedding_subtypeVal.isCompact_preimage (c1.image (f := fun x => algebraMap k _ 2⁻¹ * (x - c x))
      (continuous_const.mul (continuous_id.sub hc.1))), fun x => ?_⟩
  obtain ⟨q, hq⟩ := c2 x
  refine ⟨⟨algebraMap k _ 2⁻¹ * (algebraMap k _ q - c (algebraMap k _ q)), mem_Am.2 ?_⟩,
    ⟨2⁻¹ * (q - complexConj k q), ?_⟩, _, hq, ?_⟩
  · rw [map_mul, c_half hc, map_sub, c_invol c hc]; ring
  · show algebraMap k (RamanujanSelberg.Ad k) _ = _ * _
    rw [map_mul, map_sub, hc.2]
  · show _ * _ = _ * _ + x.1
    rw [map_add, mem_Am.1 x.2]; linear_combination halves x.1

theorem nonempty_gl (hS : LocalCorrespondence.LocalDataNonempty) (hb : ArtinGalois.FieldTowers.BaseField k) : Nonempty (ArtinGalois.SliceCentralCharacter.GlobalChoices k) := by
  have : BorelSpace (RamanujanSelberg.Ad k) := ⟨rfl⟩
  obtain ⟨G, hG⟩ := exists_glob k
  obtain ⟨ψ, Z, D, e, hZ, d1, d2⟩ := exists_psi hS G.δne
  have hψ (x) (h : c x = x) : ψ x = 1 := (e x).trans (std_minus hc (by
    rw [map_mul, h, hc.2, ← hG, G.δσ, map_neg, neg_mul]))
  obtain ⟨μ, hμ⟩ := exists_add_covol (kA k) (disc k) ((cocpt k).imp fun C h =>
    ⟨h.1, fun x => let ⟨q, hq⟩ := h.2 x; ⟨_, ⟨q, rfl⟩, hq⟩⟩)
  obtain ⟨μm, hμm⟩ := Am_meas hc
  choose Qs s1 s2 s3 using fun (v : (ArtinGalois.PW.places k).V) (h : (ArtinGalois.PW.places k).split v) =>
    exists_split_local_data_of_cm hS G (w := v.1) (fun e => h (HeightOneSpectrum.ext ((conjOf_ideal v.1).trans e))) D
  choose Qi i1 i2 i3 using fun (v : (ArtinGalois.PW.places k).V) (h : ¬ (ArtinGalois.PW.places k).split v) =>
    exists_inert_local_data_of_cm hS G hG (w := v.1) ((conjOf_ideal v.1).symm.trans (congrArg _ (not_not.1 h))) (hb v.1) D fun σ a b z hz =>
      (d2 v.1 z (inF (AutomorphicRepresentationsGL.upd v.1 0 z)) rfl rfl).trans (hψ _ ((c_single hc (not_not.1 h) a b z).trans (congrArg (fun z => inF (AutomorphicRepresentationsGL.upd v.1 0 z)) hz)))
  refine ⟨⟨c, hc, G, hG, Z, ψ, ⟨hZ, hψ⟩, μ, hμ, μm, hμm, Qs, Qi, fun v h => ?_, fun v h => ?_⟩⟩
  · rw [s3]; exact ⟨s1 v h, d1 _, s2 v h, fun y => d2 _ y _ rfl (single_eq _ y)⟩
  · rw [i3]; exact ⟨i1 v h, d1 _, i2 v h, fun y => d2 _ y _ rfl (single_eq _ y)⟩
end GlEx

theorem exists_global_choices : ArtinGalois.BaseChangeLemmaOfInputs.GlobalExistenceOfTraceFormula := fun hL hT k _ _ hb =>
  let ⟨_, hc, _⟩ := hT.1 k; GlEx.nonempty_gl hc hL.2.1 hb
end ArtinSoluble.X.A12
