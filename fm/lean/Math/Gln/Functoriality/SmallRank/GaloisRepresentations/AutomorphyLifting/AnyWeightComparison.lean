import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.TraceCongruence
import Gln.Functoriality.SmallRank.Statements.AutomorphyLifting.RegularWeightMonodromy
import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingAnyWeight.Statement

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing NumberField IsDedekindDomain Polynomial Filter
open scoped Matrix

noncomputable section
namespace AutomorphyLifting.LiftingArbitraryWeights
open AutomorphyLifting.AdequacyTraceCongruence
variable {l : ℕ} [Fact l.Prime] {F : Fld} [NumberField F] [IsCMField F]

theorem reg_of {n : ℕ} {π : AutomorphicRepresentationsGL.Cusp F (Fin n)} (ra : π.IsRegularAlgebraic) (τ : F →+* ℂ) :
    (π.inf τ).Nodup ∧ ∀ z ∈ π.inf τ, ∃ m : ℤ, z = m + ((n : ℂ) - 1) / 2 := by
  obtain ⟨a, ha⟩ := ra
  obtain ⟨h1, h2⟩ := ha τ
  rw [h2]
  refine ⟨Multiset.Nodup.map (fun i j e => ?_) Finset.univ.nodup, fun z hz => ?_⟩
  · have e' : ((a τ i - (i : ℕ) : ℤ) : ℂ) = ((a τ j - (j : ℕ) : ℤ) : ℂ) := by
      simp only [AutomorphicRepresentationsGL.rhoB] at e
      push_cast
      linear_combination -e
    have e2 : a τ i - (i : ℕ) = a τ j - (j : ℕ) := Int.cast_injective e'
    rcases lt_trichotomy i j with h | h | h
    · have := h1 h.le
      have : (i : ℕ) < j := h
      omega
    · exact h
    · have := h1 h.le
      have : (j : ℕ) < i := h
      omega
  · obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 hz
    refine ⟨-a τ i + (i : ℕ) - ((n : ℤ) - 1), ?_⟩
    simp only [AutomorphicRepresentationsGL.rhoB]
    push_cast
    ring

theorem outW {n : ℕ} (hn : 0 < n) {ι : Ql l ≃+* ℂ} {π : AutomorphicRepresentationsGL.Cusp F (Fin n)} {r : Rep n (Ol l)}
    {μ : (Qb →+* Ql l) → Multiset ℤ} (c : PolarisedDeformation.IsUnitaryConjSelfDual π) (ra : π.IsRegularAlgebraic) (hI : E.InfinityTypeMatchesHodgeTate ι π μ)
    (ha : E.IsAttachedHalfExponent π ι (E.hf n) r) : LiftingStatements.IsAutomorphicOfRegularWeight F ι μ (LiftingStatements.gen r) := by
  obtain ⟨hu, _, hc⟩ := c
  obtain ⟨⟨m, hm, φ, hφ⟩, e, fs, fi⟩ := RamanujanSelberg.up F ⟨⟨n, π⟩, hn, hu⟩
  obtain rfl : m = n := e
  have fs' : ∀ v : AutomorphicTensorProduct.Pl F, (π.loc v).Sph → RamanujanSelberg.Sat v φ (AutomorphicTensorProduct.sat (π.loc v)) := fs
  refine ⟨hm, φ, hφ, fun τ => ⟨_, fi τ, (reg_of ra τ).1, (reg_of ra τ).2⟩, ?_, fun j => ?_, ?_⟩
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
  · have h := fi (ι.toRingHom.comp (j.comp (algebraMap F Qb)))
    have e := hI (ι.toRingHom.comp j)
    have e2 : ι.symm.toRingHom.comp (ι.toRingHom.comp j) = j := by ext x; simp
    rw [e2] at e
    have e3 : π.inf (ι.toRingHom.comp (j.comp (algebraMap F Qb))) =
        (μ j).map fun x : ℤ => ((m : ℂ) - 1) / 2 - x := e
    rw [← e3]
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

theorem potentiallyCrystalline_deRham_regular_above_ell {n : ℕ} {R : Rep n (Ol l)} {μ : (Qb →+* Ql l) → Multiset ℤ} (hR : IsRep (Gal F) R)
    (hp : LiftingStatements.IsPotentiallyCrystallineOfWeights F μ (LiftingStatements.gen R)) (P : Ideal Zb) (hP : P.IsMaximal) (hlP : (l : Zb) ∈ P) :
    PadicHodge.D.IsPotentiallyCrystalline₂ F P R ∧ PadicHodge.D.dR n l F P R μ ∧ Regular n P μ := by
  obtain ⟨⟨F', le, fd, hc⟩, hd⟩ := hp P hP hlP
  exact ⟨⟨F', le, fd, ⟨fd, hP, hlP, hR.mono (inf_le_right.trans (Gal_anti le))⟩, hc⟩,
    ⟨⟨inferInstance, hP, hlP, hR.mono inf_le_right⟩, fun j hj => ⟨(hd j hj).1, (hd j hj).2.1⟩⟩,
    fun j hj => (hd j hj).2.2⟩

theorem rel_eq (F : Fld) [NumberField F] (l : ℕ) [Fact l.Prime] :
    IntermediateField.relfinrank F (F ⊔ cyc l) = (Gal (cyc l)).relIndex (Gal F) := by
  have fc := fd_cyc (n := l) (Fact.out : l.Prime).pos
  have : FiniteDimensional ℚ (F ⊔ cyc l : Fld) := fd_sup inferInstance fc
  have e : Gal (F ⊔ cyc l) = Gal F ⊓ Gal (cyc l) := Subgroup.ext fun g => mem_Gal_sup
  rw [(relfinrank_eq le_sup_left).1, e, Subgroup.inf_relIndex_left]

theorem liftW_of_liftWF (hL : X.LiftWF) (hW : UnitaryTraceFormula.WeakGaloisRepresentationsOfCuspForms) : LiftingStatements.AutomorphyLiftingRegularWeight := by
  intro l _ F _ _ ι f r μ hn hl H hfin hp
  have l2 : l ≠ 2 := fun e => hl (by rw [e]; exact dvd_mul_right _ _)
  obtain ⟨π, r', c, ra, att, lf, -, -⟩ := core hW H fun h => absurd h l2
  have hX : ∀ g ∈ Gal F, gen r g = 1 * LiftingStatements.gen r g * 1⁻¹ := fun g _ => by rw [one_mul, inv_one, mul_one]; rfl
  obtain ⟨π₁, c₁, ra₁, hI, a₁⟩ := hL l f.n F ι π r' r μ hn hl c ra att lf
    (fun P hP hlP => DworkFamily.SatakeParameterLemmas.fin_lift H.rep hX (by
      have := (hfin P hP hlP).image (Matrix.GeneralLinearGroup.map (LiftingStatements.LadicAlgClValuationRing l).subtype)
      rwa [Set.image_image] at this))
    (potentiallyCrystalline_deRham_regular_above_ell lf.rep hp)
  exact outW f.pos c₁ ra₁ hI a₁

theorem liftM (hL : X.LiftMF) (hW : UnitaryTraceFormula.WeakGaloisRepresentationsOfCuspForms) : LiftingStatements.AutomorphyLiftingWithMonodromy := by
  intro n
  obtain ⟨C, hC⟩ := hL n
  refine ⟨max C 2, ?_⟩
  intro l _ F _ _ ι f r μ e hn hl hs H hp
  subst e
  obtain ⟨π, r', c, ra, att, lf, -, -⟩ := core hW H fun h => by omega
  obtain ⟨π₁, c₁, ra₁, hI, a₁⟩ := hC l F ι π r' r μ (by omega) hn
    (by rw [← rel_eq, ← sq]; exact hs) c ra att lf (potentiallyCrystalline_deRham_regular_above_ell lf.rep hp)
  exact outW f.pos c₁ ra₁ hI a₁
end AutomorphyLifting.LiftingArbitraryWeights

theorem AutomorphyLifting.LiftingStatements.automorphyLiftingWeightAndMonodromy_of_liftWF_liftMF (hW : AutomorphyLifting.X.LiftWF) (hM : AutomorphyLifting.X.LiftMF) (hG : UnitaryTraceFormula.WeakGaloisRepresentationsOfCuspForms) : AutomorphyLifting.LiftingStatements.AutomorphyLiftingWeightAndMonodromy :=
  ⟨AutomorphyLifting.LiftingArbitraryWeights.liftW_of_liftWF hW hG, AutomorphyLifting.LiftingArbitraryWeights.liftM hM hG⟩
