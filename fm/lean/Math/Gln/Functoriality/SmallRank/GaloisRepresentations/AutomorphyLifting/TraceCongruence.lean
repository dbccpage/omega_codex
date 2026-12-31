import Gln.Functoriality.SmallRank.Statements.AutomorphyLifting.Polarised
import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingEveryRank.CMFieldStatement
import Gln.Functoriality.SmallRank.GaloisRepresentations.DworkResidualMatching.CuspFormInfinityType
import Gln.Functoriality.SmallRank.HeckeAlgebras.TaylorWilesSystems.Lemmas
import Gln.Functoriality.SmallRank.GaloisRepresentations.Adequacy.CocyclesModuloScalars
import Gln.Functoriality.SmallRank.GaloisRepresentations.TensorProductLifting.KroneckerProduct
import Gln.Functoriality.SmallRank.GaloisRepresentations.ConjugateSelfDual.ModelOverSubfield
import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingAnyWeight.ReducibleStatement
import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingEveryRank.AttachedBaseChange
import Gln.Functoriality.SmallRank.AutomorphicForms.PrimeRankBaseChange.Statement
import Gln.Functoriality.SmallRank.GaloisRepresentations.Patching.Statement
import Gln.Functoriality.SmallRank.GaloisRepresentations.Basics.FrobeniusEigenvalues
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurRegularWeights.Defs
import Gln.Functoriality.SmallRank.Statements.FontaineMazur.RegularWeights
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurPrimeRank.Statement
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing NumberField IsDedekindDomain Polynomial
open scoped Matrix

noncomputable section
namespace AutomorphyLifting.AdequacyTraceCongruence
variable {l n : ℕ} [Fact l.Prime]

theorem as_of {K : Fld} [NumberField K] {r : Rep n (Ol l)} (hr : IsRep (Gal K) r)
    (h : LiftingStatements.Adequate (red r '' (Gal K ⊓ Gal (cyc l) : Subgroup G))) :
    TameTaylorWilesSystems.IsAdequateSpanning (red r '' (Gal K ⊓ Gal (cyc l) : Subgroup G)) := by
  let H := TameTaylorWilesSystems.imS (Gal K ⊓ Gal (cyc l)) (red r) (hr.mono inf_le_left).1.red
  have hf : (H : Set (GL (Fin n) (kl l))).Finite :=
    (TensorProductLifting.fin_img (k := K) inferInstance hr).subset (Set.image_mono fun g hg => hg.1)
  have : Finite H := hf.to_subtype
  refine TameTaylorWilesSystems.Ad.as_of H h.h1 h.h1_adjoint (eq_top_mono (Submodule.span_mono ?_) h.span)
  rintro _ ⟨g, hg, h1, rfl⟩
  exact ⟨g, hg, rfl, h1⟩

theorem big_of {K : Fld} [NumberField K] {r : Rep n (Ol l)} (hr : IsRep (Gal K) r)
    (h : LiftingStatements.Adequate (red r '' (Gal K ⊓ Gal (cyc l) : Subgroup G)))
    (h2 : l = 2 → ∀ z : Qb, z ^ 2 = -1 → z ∈ K) : PolarisedDeformation.Big K (red r) :=
  ⟨TameTaylorWilesSystems.Ad.irr_of_as (as_of hr h), (as_of hr h).choose_spec.2.2.1, h2⟩

theorem tr_gen (r : Rep n (Ol l)) (g : G) : (gen r g).val.trace = (((r g).val.trace : Ol l) : Ql l) :=
  (AddMonoidHom.map_trace (algebraMap (Ol l) (Ql l)) (r g).val).symm

theorem tr_red (r : Rep n (Ol l)) (g : G) :
    (red r g).val.trace = IsLocalRing.residue (Ol l) (r g).val.trace :=
  (AddMonoidHom.map_trace (IsLocalRing.residue (Ol l)) (r g).val).symm

theorem tr_cong (hn : 0 < n) {K : Fld} [NumberField K] {r r' : Rep n (Ol l)} (hr : IsRep (Gal K) r)
    (hr' : IsRep (Gal K) r') (h : AutomorphicRepresentationsGL.ForAlmostAllPrimes₂ fun P => ∀ φ, IsFrob K P φ → ∀ i,
      ‖(gen r φ⁻¹).val.charpoly.coeff i - (gen r' φ⁻¹).val.charpoly.coeff i‖ < 1) :
    ∀ g ∈ Gal K, (red r' g).val.trace = (red r g).val.trace := by
  intro g hg
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let t : G → Ql l := fun g => (gen r' g).val.trace - (gen r g).val.trace
  have ct : ContinuousOn t (Gal K : Set G) :=
    ((continuous_id.matrix_trace).comp_continuousOn hr'.2).sub ((continuous_id.matrix_trace).comp_continuousOn hr.2)
  have cb : Continuous (Metric.ball (0 : Ql l) 1).boolIndicator :=
    (continuous_boolIndicator_iff_isClopen _).2 (IsUltrametricDist.isClopen_ball _ _)
  have key := AutomorphicRepresentationsGL.GaloisRepresentationBasics.dense_frob (WeilDeligneTheory.chebotarev ClassFieldsTheory.chebotarev_holds₂) (k := K) inferInstance
    (f := (Metric.ball (0 : Ql l) 1).boolIndicator ∘ t) (f' := fun _ => true) (cb.comp_continuousOn ct)
    continuousOn_const (by
      obtain ⟨B, hB⟩ := h
      refine ⟨B, fun P hP ho φ hφ => (Set.mem_iff_boolIndicator _ _).1 ?_⟩
      have := hB P hP ho φ hφ (Fintype.card (Fin n) - 1)
      rw [mem_ball_zero_iff]
      simp only [t, Matrix.trace_eq_neg_charpoly_coeff]
      rwa [neg_sub_neg]) hg
  have k2 := mem_ball_zero_iff.1 ((Set.mem_iff_boolIndicator _ _).2 key)
  rw [tr_red, tr_red, ← sub_eq_zero, ← map_sub]
  refine res_zero ?_
  simpa [t, tr_gen] using k2

theorem exists_att_integral_conjugate_iso_red (hn : 0 < n) {K : Fld} [NumberField K] {ι : Ql l ≃+* ℂ} {π : AutomorphicRepresentationsGL.Cusp K (Fin n)} {e : ℤ}
    {r r' : Rep n (Ol l)} (hr : IsRep (Gal K) r) (hi : Irr (Gal K) (red r)) (ha : E.IsAttachedHalfExponent π ι e r')
    (ht : ∀ g ∈ Gal K, (red r' g).val.trace = (red r g).val.trace) :
    ∃ r'', E.IsAttachedHalfExponent π ι e r'' ∧ Iso (Gal K) (red r) (red r'') := by
  obtain ⟨X, h1, h2⟩ := TameTaylorWilesSystems.TaylorWilesLevels.lift l n (Gal K) (red r) r' hn hr.1.red hi ha.1 ht
  have hX : ∀ g ∈ Gal K, gen (cj X r') g = Matrix.GeneralLinearGroup.map (algebraMap (Ol l) (Ql l)) X * gen r' g *
      (Matrix.GeneralLinearGroup.map (algebraMap (Ol l) (Ql l)) X)⁻¹ := fun g _ => by
    simp only [gen, cj, map_mul, map_inv]
  obtain ⟨B, hB⟩ := ha.2
  refine ⟨cj X r', ⟨h1, B, fun P hP ho => ⟨(hB P hP ho).1, ?_⟩⟩, 1, fun g hg => by rw [h2 g hg]; simp⟩
  refine DworkFamily.SatakeParameterLemmas.frobCharpoly_integral_lift ι hX (fun g hg => ?_) (hB P hP ho).2.2
  simp [gen, (hB P hP ho).2.1 g hg]

theorem hp_eq (hn : 0 < n) {K : Fld} [NumberField K] (π : AutomorphicRepresentationsGL.Cusp K (Fin n)) {P : Ideal Zb} (hP : P.IsMaximal)
    {v : HeightOneSpectrum (𝓞 K)} (hv : v.asIdeal = P.under (𝓞 K)) :
    E.hp π (E.hf n) P hP = LiftingStatements.normalisedHeckePolynomial n v (AutomorphicTensorProduct.sat (π.loc (PolarisedDeformation.pt K P hP).v)) := by
  unfold E.hp LiftingStatements.normalisedHeckePolynomial
  rw [← UnitaryTraceFormula.WeakGaloisSubfieldModel.cpow_half_eq_sqrt_pow hn (q := RamanujanSelberg.q v) (Nat.cast_nonneg _), DworkFamily.SatakeParameterLemmas.q_eq hv]
  have e : ((E.hf n : ℤ) : ℂ) = (n : ℂ) - 1 := by
    simp [E.hf, Nat.cast_sub hn]
  rw [e]
  simp

theorem apM_eq_map_range (n u : ℕ) : PolarisedDeformation.apM n u =
    (Multiset.range n).map fun k : ℕ => (u : ℂ) * (((n : ℂ) - 1) / 2 - k) := by
  have h : PolarisedDeformation.apM n u = (PolarisedDeformation.apM n 1).map ((u : ℂ) * ·) := by
    unfold PolarisedDeformation.apM
    simp [Multiset.map_map]
  rw [h, DworkFamily.T.apM_one, Multiset.map_map]
  rfl
end AutomorphyLifting.AdequacyTraceCongruence
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing NumberField IsDedekindDomain Polynomial Filter
open scoped Matrix

noncomputable section
namespace AutomorphyLifting.AdequacyTraceCongruence
variable {l : ℕ} [Fact l.Prime] {F : Fld} [NumberField F] [IsCMField F]

theorem plE_refl (v : RamanujanSelberg.Pl F) : AutomorphicRepresentationsGL.plE (RingEquiv.refl F).symm v = v :=
  HeightOneSpectrum.ext (Ideal.ext fun a => AutomorphicRepresentationsGL.over_placeTransport (RingEquiv.refl F).symm v a)

theorem model (f : RamanujanSelberg.Form F) (h1 : UnitaryTraceFormula.RegAlg f) (h2 : UnitaryTraceFormula.ConjSelfDual f) : ∃ π : AutomorphicRepresentationsGL.Cusp F (Fin f.n),
    PolarisedDeformation.IsUnitaryConjSelfDual π ∧ π.IsRegularAlgebraicConjSelfDual ∧ (∀ v a, RamanujanSelberg.Sat v f.φ a → (π.loc v).Sph ∧ AutomorphicTensorProduct.sat (π.loc v) = a) ∧
    ∀ (τ : F →+* ℂ) m, RamanujanSelberg.HasInfinitesimalCharacter τ f.φ m → π.inf τ = m := by
  obtain ⟨π, hU, hs, hi⟩ := UnitaryTraceFormula.WeakGaloisSubfieldModel.model1 (RingEquiv.refl F) f
  have c := UnitaryTraceFormula.WeakGaloisSubfieldModel.conj_eq_dual_of_conjSelfDual _ f π hU hs h2
  refine ⟨π, ⟨hU, _, c⟩, ⟨UnitaryTraceFormula.WeakGaloisSubfieldModel.regularAlgebraic_of_regAlg _ f π hi h1, c⟩, fun v a h => ?_, fun τ m h => hi τ m h⟩
  have := hs v a h
  rwa [plE_refl] at this

theorem core (hW : UnitaryTraceFormula.WeakGaloisRepresentationsOfCuspForms) {ι : Ql l ≃+* ℂ} {f : RamanujanSelberg.Form F} {r : Rep f.n (Ol l)} (H : LiftingStatements.Hyp F ι f r)
    (h2 : l = 2 → ∀ z : Qb, z ^ 2 = -1 → z ∈ F) : ∃ (π : AutomorphicRepresentationsGL.Cusp F (Fin f.n)) (r' : Rep f.n (Ol l)),
    PolarisedDeformation.IsUnitaryConjSelfDual π ∧ π.IsRegularAlgebraic ∧ E.IsAttachedHalfExponent π ι (E.hf f.n) r' ∧ IsPolarisedLift F r r' ∧
    (∀ v a, RamanujanSelberg.Sat v f.φ a → (π.loc v).Sph) ∧ ∀ (τ : F →+* ℂ) m, RamanujanSelberg.HasInfinitesimalCharacter τ f.φ m → π.inf τ = m := by
  obtain ⟨π, c, rc, hs, hi⟩ := model f H.reg H.conjSelfDual₂
  obtain ⟨R, hR, -, -, hF⟩ := hW F l ι f.n π f.pos rc
  obtain ⟨B, hB⟩ := H.cong
  have hX : ∀ g ∈ Gal F, gen r g = 1 * LiftingStatements.gen r g * 1⁻¹ := fun g _ => by rw [one_mul, inv_one, mul_one]; rfl
  have hr : IsRep (Gal F) r := DworkFamily.SatakeParameterLemmas.lift_rep H.rep hX
  have big := big_of hr H.adequate₂ h2
  have key : ∀ P (hP : P.IsMaximal), Off (insert l B) P → PolarisedDeformation.Sph π P ∧
      PolarisedDeformation.UnramifiedWithFrobeniusCharpoly ι F P R (E.hp π (E.hf f.n) P hP) ∧ ∀ φ, IsFrob F P φ → ∀ i,
      ‖(gen r φ⁻¹).val.charpoly.coeff i - (gen R φ⁻¹).val.charpoly.coeff i‖ < 1 := fun P hP ho => by
    let v : HeightOneSpectrum (𝓞 F) := (PolarisedDeformation.pt F P hP).v
    have hv : v.asIdeal = P.under (𝓞 F) := rfl
    obtain ⟨a, ha, hc⟩ := hB P v hP (fun p hp => ho p (Finset.mem_insert_of_mem hp)) hv
    obtain ⟨s1, s2⟩ := hs v a ha
    have hl : (l : Zb) ∉ P := ho l (Finset.mem_insert_self _ _) Fact.out
    have hw : v ∉ UnitaryTraceFormula.ovP F l := fun hm => hl (by
      have : algebraMap (𝓞 F) Zb (l : 𝓞 F) ∈ P := hm
      simpa using this)
    have e1 : UnitaryTraceFormula.NormalizedHeckePolynomial f.n v (AutomorphicTensorProduct.sat (π.loc v)) = LiftingStatements.normalisedHeckePolynomial f.n v (AutomorphicTensorProduct.sat (π.loc v)) := by
      unfold UnitaryTraceFormula.NormalizedHeckePolynomial LiftingStatements.normalisedHeckePolynomial
      rw [← UnitaryTraceFormula.WeakGaloisSubfieldModel.cpow_half_eq_sqrt_pow f.pos (q := RamanujanSelberg.q v) (Nat.cast_nonneg _)]
      rfl
    have g : PolarisedDeformation.UnramifiedWithFrobeniusCharpoly ι F P R (UnitaryTraceFormula.NormalizedHeckePolynomial f.n v (AutomorphicTensorProduct.sat (π.loc v))) := hF v ⟨P, hP, hv⟩ hw s1
    rw [e1] at g
    refine ⟨⟨hP, s1⟩, by rw [hp_eq f.pos π hP hv]; exact g, fun φ hφ i => ?_⟩
    have g1 := g.2 φ hφ
    have g2 := hc φ hφ i
    rw [← s2, ← g1, Polynomial.map_map] at g2
    have e2 : ι.symm.toRingHom.comp ι.toRingHom = RingHom.id _ := by ext x; simp
    rw [e2, Polynomial.map_id] at g2
    exact g2
  have at1 : E.IsAttachedHalfExponent π ι (E.hf f.n) R := ⟨hR, _, fun P hP ho => ⟨(key P hP ho).1, (key P hP ho).2.1⟩⟩
  obtain ⟨r', a', iso⟩ := exists_att_integral_conjugate_iso_red f.pos hr (big.1.mono inf_le_left) at1
    (tr_cong f.pos hr hR ⟨_, fun P hP ho => (key P hP ho).2.2⟩)
  exact ⟨π, r', c, rc.1, a', ⟨hr, DworkFamily.SatakeParameterLemmas.pol_lift H.rep hX H.pol, iso, H.unr, big⟩,
    fun v a h => (hs v a h).1, hi⟩

theorem conj_eq {v v' : RamanujanSelberg.Pl F} (h : UnitaryTraceFormula.IsConjugatePlace v v') : v' = AutomorphicTensorProduct.cv v := by
  refine HeightOneSpectrum.ext (Ideal.ext fun y => ?_)
  rw [AutomorphicTensorProduct.cv, AutomorphicTensorProduct.mem_below]
  exact (h _ y (IsCMField.complexConj_apply_apply F (y : F)).symm).symm

theorem out {n u : ℕ} (hn : 0 < n) {ι : Ql l ≃+* ℂ} {π : AutomorphicRepresentationsGL.Cusp F (Fin n)} {r : Rep n (Ol l)} (c : PolarisedDeformation.IsUnitaryConjSelfDual π)
    (hA : PolarisedDeformation.HasArithmeticProgressionWeights π u) (ha : E.IsAttachedHalfExponent π ι (E.hf n) r) : LiftingStatements.Aut F ι u (LiftingStatements.gen r) := by
  obtain ⟨hu, _, hc⟩ := c
  obtain ⟨⟨m, hm, φ, hφ⟩, e, fs, fi⟩ := RamanujanSelberg.up F ⟨⟨n, π⟩, hn, hu⟩
  obtain rfl : m = n := e
  have fs' : ∀ v : AutomorphicTensorProduct.Pl F, (π.loc v).Sph → RamanujanSelberg.Sat v φ (AutomorphicTensorProduct.sat (π.loc v)) := fs
  refine ⟨hm, φ, hφ, ?_, fun τ => ?_, ?_⟩
  · have inj : Function.Injective (AutomorphicTensorProduct.cv (k := F)) :=
      Function.Involutive.injective (DworkFamily.BrauerFrobeniusData.conjPlace_conjPlace_of_isCMField AutomorphicTensorProduct.splitF)
    filter_upwards [BaseChangeAndInduction.CuspFormLocalComponents₂.sph_ae π, inj.tendsto_cofinite.eventually (BaseChangeAndInduction.CuspFormLocalComponents₂.sph_ae π)] with v s1 s2
    refine ⟨_, fs' v s1, fun v' h => ?_⟩
    obtain rfl := conj_eq h
    have d1 := (BaseChangeAndInduction.UnitarityOfLifts.sat_dual BaseChangeAndInduction.Main.glob BaseChangeAndInduction.Main.exponentBounds_holds π hn hu v s1).2
    have d2 := (BaseChangeAndInduction.UnitarityOfLifts.spherical_and_satake_conj_below BaseChangeAndInduction.Main.glob BaseChangeAndInduction.Main.exponentBounds_holds π hn hu (IsCMField.complexConj F).toRingEquiv _ s2).2
    have e0 : AutomorphicTensorProduct.below (IsCMField.complexConj F).toRingEquiv.toRingHom (AutomorphicTensorProduct.cv v) = v := DworkFamily.BrauerFrobeniusData.conjPlace_conjPlace_of_isCMField AutomorphicTensorProduct.splitF v
    rw [e0, hc, d1] at d2
    rw [d2]
    exact fs' _ s2
  · have h := fi τ
    have e : π.inf τ = PolarisedDeformation.apM m u := hA τ
    rw [← apM_eq_map_range, ← e]
    exact h
  · obtain ⟨-, B, hB⟩ := ha
    refine ⟨B, fun P v hP ho hv => ?_⟩
    obtain ⟨⟨_, s⟩, -, hf⟩ := hB P hP ho
    have e : (PolarisedDeformation.pt F P hP).v = v := HeightOneSpectrum.ext hv.symm
    have e3 := hp_eq hn π hP hv
    subst e
    refine ⟨_, fs' _ s, fun g hg => ?_⟩
    have g1 := (hf g hg).symm.symm.trans e3
    have e2 : ι.symm.toRingHom.comp ι.toRingHom = RingHom.id _ := by ext x; simp
    have g2 := congrArg (Polynomial.map ι.symm.toRingHom) g1
    rw [Polynomial.map_map, e2, Polynomial.map_id] at g2
    exact g2
end AutomorphyLifting.AdequacyTraceCongruence
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing NumberField IsDedekindDomain Polynomial

noncomputable section
namespace AutomorphyLifting.AdequacyTraceCongruence

theorem liftG_of_automorphyLiftingStepCM (hG : E.AutomorphyLiftingStepCM) (hW : UnitaryTraceFormula.WeakGaloisRepresentationsOfCuspForms) : LiftingStatements.AutomorphyLiftingFiniteInertia := by
  intro l u a _ F _ _ ι f r hn hu hl ha h2 H hfin hp
  obtain ⟨π, r', c, ra, att, lf, -, -⟩ := core hW H h2
  have hX : ∀ g ∈ Gal F, gen r g = 1 * LiftingStatements.gen r g * 1⁻¹ := fun g _ => by rw [one_mul, inv_one, mul_one]; rfl
  obtain ⟨π₁, c₁, ap, a₁⟩ := hG l f.n u a F ι π r' r hn hu hl ha c ra att lf
    (fun P hP hlP => DworkFamily.SatakeParameterLemmas.fin_lift H.rep hX (by
      have := (hfin P hP hlP).image (Matrix.GeneralLinearGroup.map (LiftingStatements.LadicAlgClValuationRing l).subtype)
      rwa [Set.image_image] at this))
    (fun P hP hlP => by
      obtain ⟨⟨F', le, fd, hc⟩, hd⟩ := hp P hP hlP
      exact ⟨⟨F', le, fd, ⟨fd, hP, hlP, lf.rep.mono (inf_le_right.trans (Gal_anti le))⟩, hc⟩,
        ⟨inferInstance, hP, hlP, lf.rep.mono inf_le_right⟩, hd⟩)
  exact out f.pos c₁ ap a₁

theorem liftB_of_automorphyLiftingSplitCM (hB : E.AutomorphyLiftingSplitCM) (hW : UnitaryTraceFormula.WeakGaloisRepresentationsOfCuspForms) : LiftingStatements.AutomorphyLiftingWeightZeroSplit := by
  intro n
  obtain ⟨C, hC⟩ := hB n
  refine ⟨max C 2, ?_⟩
  intro l _ F _ _ ι f r e hn hl hs H hi hu hp
  subst e
  obtain ⟨π, r', c, -, att, lf, sp, inf⟩ := core hW H fun h => by omega
  obtain ⟨π₁, w, a₁⟩ := hC l F ι π r' r hn ⟨by omega, hs⟩
    ⟨c, (PolarisedDeformation.kb.weight_zero_iff_arith_progression_one π).2 fun τ => (inf τ _ (hi τ)).trans (DworkFamily.T.apM_one _).symm⟩
    (fun P hP hlP => by
      obtain ⟨b, hb⟩ := hu (PolarisedDeformation.pt F P hP).v (by
        show algebraMap (𝓞 F) Zb (l : 𝓞 F) ∈ P
        simpa using hlP)
      exact ⟨hP, sp _ b hb⟩) att lf
    (fun P hP hlP => by
      have hloc : PadicHodge.Loc l F P r := ⟨inferInstance, hP, hlP, lf.rep.mono inf_le_right⟩
      have h := hp P hP hlP
      have h' : ∀ j : Qb →+* Ql l, ∃ M : Multiset ℤ, DworkFamily.St.Ind j P →
          DworkFamily.St.HasHodgeTateWeightMultiset (DworkFamily.St.localGaloisSubgroup j F P) (DworkFamily.St.pullbackToLocalGalois j (LiftingStatements.gen r)) 1 M ∧
            ∀ x ∈ M, 0 ≤ x ∧ x ≤ (f.n : ℤ) - 1 := fun j => by
        by_cases hj : DworkFamily.St.Ind j P
        · exact (h j hj).2.2.imp fun M hM _ => hM
        · exact ⟨0, fun x => absurd x hj⟩
      choose M hM using h'
      refine ⟨⟨hloc, fun j hj => (h j hj).1⟩, M, ⟨hloc, fun j hj => ⟨(h j hj).2.1, (hM j hj).1⟩⟩,
        fun j hj x hx => ?_⟩
      have := (hM j hj).2 x hx
      omega)
  exact out f.pos w.1 ((PolarisedDeformation.kb.weight_zero_iff_arith_progression_one π₁).1 w.2) a₁
end AutomorphyLifting.AdequacyTraceCongruence

theorem AutomorphyLifting.LiftingStatements.lift_of (hG : AutomorphyLifting.E.AutomorphyLiftingStepCM) (hB : AutomorphyLifting.E.AutomorphyLiftingSplitCM) (hW : UnitaryTraceFormula.WeakGaloisRepresentationsOfCuspForms) : AutomorphyLifting.LiftingStatements.Lift :=
  ⟨AutomorphyLifting.AdequacyTraceCongruence.liftG_of_automorphyLiftingStepCM hG hW, AutomorphyLifting.AdequacyTraceCongruence.liftB_of_automorphyLiftingSplitCM hB hW⟩
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing NumberField IsDedekindDomain Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace AutomorphyLifting.X
namespace AttachedRepRestriction
variable {l : ℕ} [Fact l.Prime]

theorem hp_HP {n : ℕ} (hn : 0 < n) {K : Fld} [NumberField K] (π : Cusp K (Fin n)) {P : Ideal Zb} (hP : P.IsMaximal)
    (v : HeightOneSpectrum (𝓞 K)) (hv : v.asIdeal = P.under (𝓞 K)) (s : Multiset ℂ)
    (e : AutomorphicTensorProduct.sat (π.loc (PolarisedDeformation.pt K P hP).v) = s) : AutomorphyLifting.E.hp π (AutomorphyLifting.E.hf n) P hP = UnitaryTraceFormula.NormalizedHeckePolynomial n v s := by
  have e1 : UnitaryTraceFormula.NormalizedHeckePolynomial n v s = LiftingStatements.normalisedHeckePolynomial n v s := by
    unfold UnitaryTraceFormula.NormalizedHeckePolynomial LiftingStatements.normalisedHeckePolynomial
    rw [← UnitaryTraceFormula.WeakGaloisSubfieldModel.cpow_half_eq_sqrt_pow hn (q := RamanujanSelberg.q v) (Nat.cast_nonneg _)]
    rfl
  rw [e1, ← e, AutomorphyLifting.AdequacyTraceCongruence.hp_eq hn π hP hv]

theorem exists_att_semisimple_of_selfDual (hW : UnitaryTraceFormula.GaloisTotallyRealSelfDual) {K : Fld} [NumberField K] [IsTotallyReal K] (ι : Ql l ≃+* ℂ) {n : ℕ} (hn : 0 < n)
    (π : Cusp K (Fin n)) (ra : π.IsRegularAlgebraic) (d : π.dual = π) :
    ∃ r : Rep n (Ol l), AutomorphyLifting.E.IsAttachedHalfExponent π ι (AutomorphyLifting.E.hf n) r ∧ AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal K) (gen r) := by
  obtain ⟨r, hr, ss, hF⟩ := hW K l ι n π hn ra d
  obtain ⟨B, hB⟩ := PolarisedDeformation.ka.sph_AE π
  refine ⟨r, ⟨hr, insert l B, fun P hP ho => ?_⟩, ss⟩
  have s := hB P hP fun p hp => ho p (Finset.mem_insert_of_mem hp)
  have hl : (l : Zb) ∉ P := ho l (Finset.mem_insert_self _ _) Fact.out
  have hw : (PolarisedDeformation.pt K P hP).v ∉ UnitaryTraceFormula.ovP K l := fun hm => hl (by
    have : algebraMap (𝓞 K) Zb (l : 𝓞 K) ∈ P := hm
    simpa using this)
  obtain ⟨_, s1⟩ := s
  refine ⟨⟨hP, s1⟩, ?_⟩
  rw [hp_HP hn π hP (PolarisedDeformation.pt K P hP).v rfl _ rfl]
  exact hF _ ⟨P, hP, rfl⟩ hw s1

theorem iso_res {F K : Fld} [NumberField F] [NumberField K] (h : F ≤ K) {ι : Ql l ≃+* ℂ} {n : ℕ}
    {π : Cusp K (Fin n)} {r rK : Rep n (Ol l)} (a : AutomorphyLifting.E.IsAttachedHalfExponent π ι (AutomorphyLifting.E.hf n) r) (ar : IsRep (Gal F) r)
    (s : AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal F) (gen r)) (aK : AutomorphyLifting.E.IsAttachedHalfExponent π ι (AutomorphyLifting.E.hf n) rK) (sK : AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal K) (gen rK)) :
    Iso (Gal K) (gen rK) (gen r) := by
  obtain ⟨q, -, f⟩ := AutomorphyLifting.E.HalfExponentBaseChange.isAttachedHalfExponent_iff.1 a
  obtain ⟨qK, -, fK⟩ := AutomorphyLifting.E.HalfExponentBaseChange.isAttachedHalfExponent_iff.1 aK
  exact AutomorphicRepresentationsGL.GaloisRepresentationBasics.brauerNesbitt_semisimple_of_chebotarev PolarisedDeformation.ka.cheb n l K ι (gen rK) (gen r) _ inferInstance (AutomorphicRepresentationsGL.isRep_genericFibre qK) (AutomorphicRepresentationsGL.isRep_genericFibre q) sK
    (AutomorphicRepresentationsGL.GaloisRepresentationBasics.cliff n l F K (gen r) inferInstance h (AutomorphicRepresentationsGL.isRep_genericFibre ar).1 s) fK f
end AttachedRepRestriction

theorem thmB'_of (h0 : CyclicBaseChange.PrimeRankAutomorphicBaseChange) (hW : UnitaryTraceFormula.GaloisTotallyRealSelfDual) : SemisimpleAttachedRepresentations := by
  intro m F K _ _ _ _ τ hm _ h ra d
  obtain ⟨τK, raK, dK, w, -⟩ := h0 m F K h τ hm ra d
  have bc : PolarisedDeformation.IsWeakBaseChangeOf τ τK := ⟨h, hm.pos, w⟩
  refine ⟨τK, raK, dK, fun l _ ι => ⟨?_, fun r rK a s aK sK => ?_⟩⟩
  · obtain ⟨r, a, s⟩ := AttachedRepRestriction.exists_att_semisimple_of_selfDual hW ι hm.pos τ ra d
    obtain ⟨rK, aK, sK⟩ := AttachedRepRestriction.exists_att_semisimple_of_selfDual hW ι hm.pos τK raK dK
    exact ⟨r, rK, a, s, aK, sK⟩
  · exact AttachedRepRestriction.iso_res h ((AutomorphyLifting.E.HalfExponentBaseChange.baseChange_iff_isAttachedHalfExponent hm.pos a τK h).1 bc) a.1 s aK sK
end AutomorphyLifting.X
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing NumberField IsDedekindDomain Polynomial Filter
open scoped Matrix

noncomputable section
namespace DworkFamily.WeakInductionSupercuspidal

theorem mu_eq (p n : ℕ) [Fact p.Prime] :
    (fun _ => (Multiset.range n).map fun k : ℕ => (k : ℤ) : HodgeTateWeightFamily p) = PolarisedDeformation.eta p n := by
  funext _
  have h : (Finset.univ : Finset (Fin n)).map Fin.valEmbedding = Finset.range n := by
    ext x
    simp only [Finset.mem_map, Finset.mem_univ, true_and, Fin.valEmbedding_apply, Finset.mem_range]
    exact ⟨fun ⟨i, hi⟩ => hi ▸ i.2, fun h => ⟨⟨x, h⟩, rfl⟩⟩
  have e := congrArg Finset.val h
  rw [Finset.map_val, Finset.range_val] at e
  rw [← e, Multiset.map_map]
  rfl

variable {F : Fld} [NumberField F]

section cm
variable {l : ℕ} [Fact l.Prime] [IsCMField F]

omit [IsCMField F] in
theorem hp_eq {n : ℕ} (hn : n.Prime) (hn2 : n ≠ 2) (π : AutomorphicRepresentationsGL.Cusp F (Fin n)) {P : Ideal Zb} (hP : P.IsMaximal)
    {v : HeightOneSpectrum (𝓞 F)} (hv : v.asIdeal = P.under (𝓞 F)) :
    PolarisedDeformation.hp π (PolarisedDeformation.hf n) P hP = AutomorphyLifting.LiftingStatements.normalisedHeckePolynomial n v (AutomorphicTensorProduct.sat (π.loc (PolarisedDeformation.pt F P hP).v)) := by
  unfold PolarisedDeformation.hp AutomorphyLifting.LiftingStatements.normalisedHeckePolynomial
  rw [DworkFamily.SatakeParameterLemmas.q_eq hv, ← DworkFamily.SatakeParameterLemmas.sqrt_pow hn hn2]

theorem out {n : ℕ} (hn : n.Prime) (hn2 : n ≠ 2) {ι : Ql l ≃+* ℂ} {μ : HodgeTateWeightFamily l} {π : AutomorphicRepresentationsGL.Cusp F (Fin n)}
    {r : Rep n (Ol l)} (c : PolarisedDeformation.IsUnitaryConjSelfDual π) (hI : InfMu ι μ π) (ha : PolarisedDeformation.IsAttachedIntegerExponent π ι (PolarisedDeformation.hf n) r) :
    DworkFamily.St.IsAutomorphicOfWeight₂ F ι μ (AutomorphyLifting.LiftingStatements.gen r) := by
  obtain ⟨hu, _, hc⟩ := c
  obtain ⟨⟨m, hm, φ, hφ⟩, e, fs, fi⟩ := RamanujanSelberg.up F ⟨⟨n, π⟩, hn.pos, hu⟩
  obtain rfl : m = n := e
  have fs' : ∀ v : AutomorphicTensorProduct.Pl F, (π.loc v).Sph → RamanujanSelberg.Sat v φ (AutomorphicTensorProduct.sat (π.loc v)) := fs
  refine ⟨hm, φ, hφ, ?_, fun τ j hj => ?_, ?_⟩
  · have inj : Function.Injective (AutomorphicTensorProduct.cv (k := F)) :=
      Function.Involutive.injective (DworkFamily.BrauerFrobeniusData.conjPlace_conjPlace_of_isCMField AutomorphicTensorProduct.splitF)
    filter_upwards [BaseChangeAndInduction.CuspFormLocalComponents₂.sph_ae π, inj.tendsto_cofinite.eventually (BaseChangeAndInduction.CuspFormLocalComponents₂.sph_ae π)] with v s1 s2
    refine ⟨_, fs' v s1, fun v' h => ?_⟩
    obtain rfl := AutomorphyLifting.AdequacyTraceCongruence.conj_eq h
    have d1 := (BaseChangeAndInduction.UnitarityOfLifts.sat_dual BaseChangeAndInduction.Main.glob BaseChangeAndInduction.Main.exponentBounds_holds π hn.pos hu v s1).2
    have d2 := (BaseChangeAndInduction.UnitarityOfLifts.spherical_and_satake_conj_below BaseChangeAndInduction.Main.glob BaseChangeAndInduction.Main.exponentBounds_holds π hn.pos hu (IsCMField.complexConj F).toRingEquiv _ s2).2
    have e0 : AutomorphicTensorProduct.below (IsCMField.complexConj F).toRingEquiv.toRingHom (AutomorphicTensorProduct.cv v) = v := DworkFamily.BrauerFrobeniusData.conjPlace_conjPlace_of_isCMField AutomorphicTensorProduct.splitF v
    rw [e0, hc, d1] at d2
    rw [d2]
    exact fs' _ s2
  · have h := fi τ
    have e : τ = PolarisedDeformation.rsC F (ι.toRingHom.comp j) := RingHom.ext fun x => (hj x).symm
    have e2 : π.inf τ = (μ j).map fun a : ℤ => ((m : ℂ) - 1) / 2 - (a : ℂ) := by
      rw [e]
      exact hI j
    rw [← e2]
    exact h
  · obtain ⟨-, B, hB⟩ := ha
    refine ⟨B, fun P v hP ho hv => ?_⟩
    obtain ⟨⟨_, s⟩, -, hf⟩ := hB P hP ho
    have e : (PolarisedDeformation.pt F P hP).v = v := HeightOneSpectrum.ext hv.symm
    have e3 := hp_eq hn hn2 π hP hv
    subst e
    refine ⟨_, fs' _ s, fun g hg => ?_⟩
    have g1 := (hf g hg).trans e3
    have e2 : ι.symm.toRingHom.comp ι.toRingHom = RingHom.id _ := by ext x; simp
    have g2 := congrArg (Polynomial.map ι.symm.toRingHom) g1
    rw [Polynomial.map_map, e2, Polynomial.map_id] at g2
    exact g2
end cm

theorem inf_w0 {l n : ℕ} [Fact l.Prime] (ι : Ql l ≃+* ℂ) {π : AutomorphicRepresentationsGL.Cusp F (Fin n)} (h : π.Wt 0) :
    InfMu ι (fun _ => (Multiset.range n).map fun k : ℕ => (k : ℤ)) π := fun j => by
  rw [(PolarisedDeformation.kb.weight_zero_iff_arith_progression_one π).1 h, DworkFamily.T.apM_one, Multiset.map_map]
  exact Multiset.map_congr rfl fun k _ => by simp

theorem fontaineMazur_primeRank_statement_of (fmc : DworkFamily.FontaineMazurPrimeRank₂) : DworkFamily.St.FontaineMazurConsecutiveWeights := by
  intro n hn hn2
  obtain ⟨C, hC⟩ := fmc n hn hn2
  refine ⟨max C 2, ?_⟩
  intro p _ F _ _ ι r hp H0 hin
  have H : DworkFamily.St.PolarisedRegularWeightHypotheses F (PolarisedDeformation.eta p n) r := mu_eq p n ▸ H0
  have hX : ∀ g ∈ Gal F, gen r g = 1 * AutomorphyLifting.LiftingStatements.gen r g * 1⁻¹ := fun g _ => by
    rw [one_mul, inv_one, mul_one]; rfl
  have hr : IsRep (Gal F) r := DworkFamily.SatakeParameterLemmas.lift_rep H.rep hX
  have h2 : p ≠ 2 := by
    have := le_max_right C 2
    omega
  obtain ⟨π, hW, ha⟩ := hC p F ι r (lt_of_le_of_lt (le_max_left _ _) hp) hr
    (DworkFamily.SatakeParameterLemmas.pol_lift H.rep hX fun s hs => (H.pol s hs).imp fun X h => h.2) H.unr
    (fun P hP hlP => DworkFamily.SatakeParameterLemmas.fin_lift H.rep hX (by
      have := (hin P hP hlP).image (Matrix.GeneralLinearGroup.map (AutomorphyLifting.LiftingStatements.LadicAlgClValuationRing p).subtype)
      rwa [Set.image_image] at this))
    (fun P hP hlP => by
      obtain ⟨⟨F', le, fd, hc⟩, hd⟩ := H.pcr P hP hlP
      exact ⟨⟨F', le, fd, ⟨fd, hP, hlP, hr.mono (inf_le_right.trans (Gal_anti le))⟩, hc⟩,
        ⟨inferInstance, hP, hlP, hr.mono inf_le_right⟩, hd⟩)
    (AutomorphyLifting.AdequacyTraceCongruence.big_of hr H.adequate₂ fun h => absurd h h2)
  exact out hn hn2 hW.1 (inf_w0 ι hW.2) ha
end DworkFamily.WeakInductionSupercuspidal

end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing NumberField IsDedekindDomain Polynomial Filter
open scoped Matrix

noncomputable section
namespace DworkFamily.BrauerSubgroupMaps
variable {l : ℕ} [Fact l.Prime] {F : Fld} [NumberField F] [IsCMField F]

omit [IsCMField F] in
theorem hp_eq {n : ℕ} (hn : n.Prime) (hn2 : n ≠ 2) (π : AutomorphicRepresentationsGL.Cusp F (Fin n)) {P : Ideal Zb} (hP : P.IsMaximal)
    {v : HeightOneSpectrum (𝓞 F)} (hv : v.asIdeal = P.under (𝓞 F)) :
    PolarisedDeformation.hp π (PolarisedDeformation.hf n) P hP = AutomorphyLifting.LiftingStatements.normalisedHeckePolynomial n v (AutomorphicTensorProduct.sat (π.loc (PolarisedDeformation.pt F P hP).v)) := by
  unfold PolarisedDeformation.hp AutomorphyLifting.LiftingStatements.normalisedHeckePolynomial
  rw [DworkFamily.SatakeParameterLemmas.q_eq hv, ← DworkFamily.SatakeParameterLemmas.sqrt_pow hn hn2]

theorem out {n : ℕ} (hn : n.Prime) (hn2 : n ≠ 2) {ι : Ql l ≃+* ℂ} {μ : HodgeTateWeightFamily l} {π : AutomorphicRepresentationsGL.Cusp F (Fin n)}
    {r : Rep n (Ol l)} (c : PolarisedDeformation.IsUnitaryConjSelfDual π) (hI : InfMu ι μ π) (ha : PolarisedDeformation.IsAttachedIntegerExponent π ι (PolarisedDeformation.hf n) r) :
    DworkFamily.St.IsAutomorphicOfWeight₂ F ι μ (AutomorphyLifting.LiftingStatements.gen r) := by
  obtain ⟨hu, _, hc⟩ := c
  obtain ⟨⟨m, hm, φ, hφ⟩, e, fs, fi⟩ := RamanujanSelberg.up F ⟨⟨n, π⟩, hn.pos, hu⟩
  obtain rfl : m = n := e
  have fs' : ∀ v : AutomorphicTensorProduct.Pl F, (π.loc v).Sph → RamanujanSelberg.Sat v φ (AutomorphicTensorProduct.sat (π.loc v)) := fs
  refine ⟨hm, φ, hφ, ?_, fun τ j hj => ?_, ?_⟩
  · have inj : Function.Injective (AutomorphicTensorProduct.cv (k := F)) :=
      Function.Involutive.injective (DworkFamily.BrauerFrobeniusData.conjPlace_conjPlace_of_isCMField AutomorphicTensorProduct.splitF)
    filter_upwards [BaseChangeAndInduction.CuspFormLocalComponents₂.sph_ae π, inj.tendsto_cofinite.eventually (BaseChangeAndInduction.CuspFormLocalComponents₂.sph_ae π)] with v s1 s2
    refine ⟨_, fs' v s1, fun v' h => ?_⟩
    obtain rfl := AutomorphyLifting.AdequacyTraceCongruence.conj_eq h
    have d1 := (BaseChangeAndInduction.UnitarityOfLifts.sat_dual BaseChangeAndInduction.Main.glob BaseChangeAndInduction.Main.exponentBounds_holds π hn.pos hu v s1).2
    have d2 := (BaseChangeAndInduction.UnitarityOfLifts.spherical_and_satake_conj_below BaseChangeAndInduction.Main.glob BaseChangeAndInduction.Main.exponentBounds_holds π hn.pos hu (IsCMField.complexConj F).toRingEquiv _ s2).2
    have e0 : AutomorphicTensorProduct.below (IsCMField.complexConj F).toRingEquiv.toRingHom (AutomorphicTensorProduct.cv v) = v := DworkFamily.BrauerFrobeniusData.conjPlace_conjPlace_of_isCMField AutomorphicTensorProduct.splitF v
    rw [e0, hc, d1] at d2
    rw [d2]
    exact fs' _ s2
  · have h := fi τ
    have e : τ = PolarisedDeformation.rsC F (ι.toRingHom.comp j) := RingHom.ext fun x => (hj x).symm
    have e2 : π.inf τ = (μ j).map fun a : ℤ => ((m : ℂ) - 1) / 2 - (a : ℂ) := by
      rw [e]
      exact hI j
    rw [← e2]
    exact h
  · obtain ⟨-, B, hB⟩ := ha
    refine ⟨B, fun P v hP ho hv => ?_⟩
    obtain ⟨⟨_, s⟩, -, hf⟩ := hB P hP ho
    have e : (PolarisedDeformation.pt F P hP).v = v := HeightOneSpectrum.ext hv.symm
    have e3 := hp_eq hn hn2 π hP hv
    subst e
    refine ⟨_, fs' _ s, fun g hg => ?_⟩
    have g1 := (hf g hg).trans e3
    have e2 : ι.symm.toRingHom.comp ι.toRingHom = RingHom.id _ := by ext x; simp
    have g2 := congrArg (Polynomial.map ι.symm.toRingHom) g1
    rw [Polynomial.map_map, e2, Polynomial.map_id] at g2
    exact g2
theorem fontaineMazur_regularWeights_statement_of (fmw : DworkFamily.FontaineMazurRegularWeights₂) : DworkFamily.St.FontaineMazurRegularWeights := by
  intro n hn hn2
  obtain ⟨C, hC⟩ := fmw n hn hn2
  refine ⟨max C 2, ?_⟩
  intro p _ F _ _ ι μ r hp hz H
  have hX : ∀ g ∈ Gal F, gen r g = 1 * AutomorphyLifting.LiftingStatements.gen r g * 1⁻¹ := fun g _ => by
    rw [one_mul, inv_one, mul_one]; rfl
  have hr : IsRep (Gal F) r := DworkFamily.SatakeParameterLemmas.lift_rep H.rep hX
  have h2 : p ≠ 2 := by
    have := le_max_right C 2
    omega
  obtain ⟨π, c, -, hI, ha⟩ := hC p F ι r μ (lt_of_le_of_lt (le_max_left _ _) hp) hz hr
    (DworkFamily.SatakeParameterLemmas.pol_lift H.rep hX fun s hs => (H.pol s hs).imp fun X h => h.2) H.unr H.reg
    (fun P hP hlP => by
      obtain ⟨⟨F', le, fd, hc⟩, hd⟩ := H.pcr P hP hlP
      exact ⟨⟨F', le, fd, ⟨fd, hP, hlP, hr.mono (inf_le_right.trans (Gal_anti le))⟩, hc⟩,
        ⟨inferInstance, hP, hlP, hr.mono inf_le_right⟩, hd⟩)
    (AutomorphyLifting.AdequacyTraceCongruence.big_of hr H.adequate₂ fun h => absurd h h2)
  exact out hn hn2 c hI ha
end DworkFamily.BrauerSubgroupMaps

theorem DworkFamily.St.fontaineMazurRegularWeights_of (fmw : DworkFamily.FontaineMazurRegularWeights₂) : DworkFamily.St.FontaineMazurRegularWeights := DworkFamily.BrauerSubgroupMaps.fontaineMazur_regularWeights_statement_of fmw

end
end
