import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.KrasnerCrystalline
import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.TraceCongruence
import Gln.Functoriality.SmallRank.Statements.AutomorphyLifting.RegularWeightMonodromy
import Gln.Functoriality.SmallRank.Statements.AutomorphyLifting.RegularWeightVariant
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalGlobalCompatibility.IwahoriBaseChange
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalGlobalCompatibility.ExactBaseChange
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalGlobalCompatibility.MonodromyDefs
import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingTotallyReal.DihedralCosetSpan
import Gln.Functoriality.SmallRank.Statements.CMFields.QuadraticSteps
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalGlobalCompatibility.SelfDuality
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalGlobalCompatibility.SelfDualUnitary
import Gln.Functoriality.SmallRank.GaloisRepresentations.Basics.WeilDelignePurity
import Gln.Functoriality.SmallRank.GaloisRepresentations.WeilDeligne.PrimitiveTraces
import Gln.Functoriality.SmallRank.GaloisRepresentations.WeilDeligne.Main
import Gln.Functoriality.SmallRank.PadicGroups.IwahoriSegments.IwahoriLevel
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.MainTheorems
import Gln.Functoriality.SmallRank.LFunctions.RankinSelbergData.NonvanishingRightOfHalf
import Gln.Functoriality.SmallRank.AutomorphicForms.AutomorphicInduction.IsobaricSums
import Gln.Functoriality.SmallRank.AutomorphicForms.Ramanujan.Main
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.ExactParameters
import Gln.Functoriality.SmallRank.PadicGroups.UnitaryGeneric.ExponentBound
import Gln.Functoriality.SmallRank.RealGroups.LanglandsClassification.Main
import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.LiftingTheorems
import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingEveryRank.LiftingTheorems
import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingTotallyReal.Main
import Gln.Functoriality.SmallRank.NumberFields.BiquadraticExtensions.Existence
import Gln.Functoriality.SmallRank.GaloisRepresentations.RankOne.ParameterOperations
import Gln.Functoriality.SmallRank.GaloisRepresentations.PotentialAutomorphy.PolarizationCharacters
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalGlobalCompatibility.TotallyReal
import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.Main
import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.StatementComparison
import Gln.Functoriality.SmallRank.GroupTheory.Adequacy.Main
section

open NumberField IsDedekindDomain Polynomial Filter DworkFamily.St

noncomputable section
namespace AutomorphyLifting.KrasnerCrystalline
variable {l n : ℕ} [Fact l.Prime]

theorem prime_mem {R : Type} [CommRing R] {I : Ideal R} (hI : I.IsPrime) (m : ℕ) (h0 : m ≠ 0)
    (hm : (m : R) ∈ I) : ∃ p : ℕ, p.Prime ∧ (p : R) ∈ I := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    by_cases h1 : m = 1
    · subst h1
      exact absurd ((Ideal.eq_top_iff_one I).2 (by simpa using hm)) hI.ne_top
    obtain ⟨p, hp, k, rfl⟩ := Nat.exists_prime_and_dvd h1
    rw [Nat.cast_mul] at hm
    rcases hI.mem_or_mem hm with h | h
    · exact ⟨p, hp, h⟩
    · have k0 : k ≠ 0 := right_ne_zero_of_mul h0
      exact ih k (lt_mul_of_one_lt_left (Nat.pos_of_ne_zero k0) hp.one_lt) k0 h

theorem mem_up {F : Fld} {P : Ideal Zb} {v : HeightOneSpectrum (𝓞 F)} (hv : v.asIdeal = P.under (𝓞 F))
    (p : ℕ) : (p : 𝓞 F) ∈ v.asIdeal ↔ (p : Zb) ∈ P := by
  rw [hv, Ideal.under_def, Ideal.mem_comap, map_natCast]

theorem toB {F : Fld} [NumberField F] {Q : RamanujanSelberg.Pl F → Prop} (h : ∀ᶠ v in cofinite, Q v) :
    ∃ B : Finset ℕ, ∀ (P : Ideal Zb) (v : RamanujanSelberg.Pl F), Off B P → v.asIdeal = P.under (𝓞 F) → Q v := by
  classical
  have e : ∀ v : RamanujanSelberg.Pl F, ∃ p : ℕ, p.Prime ∧ (p : 𝓞 F) ∈ v.asIdeal := fun v =>
    prime_mem v.isPrime _ (Ideal.absNorm_eq_zero_iff.not.2 v.ne_bot) (Ideal.absNorm_mem _)
  choose p hp using e
  have hf := Filter.eventually_cofinite.1 h
  refine ⟨hf.toFinset.image p, fun P v ho hv => by_contra fun hq => ?_⟩
  exact ho (p v) (Finset.mem_image_of_mem _ (hf.mem_toFinset.2 hq)) (hp v).1 ((mem_up hv _).1 (hp v).2)

theorem ofB {F : Fld} [NumberField F] (B : Finset ℕ) :
    ∀ᶠ v : RamanujanSelberg.Pl F in cofinite, ∀ P : Ideal Zb, v.asIdeal = P.under (𝓞 F) → Off B P := by
  have : ∀ p ∈ B, ∀ᶠ v : RamanujanSelberg.Pl F in cofinite, p.Prime → (p : 𝓞 F) ∉ v.asIdeal := fun p _ => by
    by_cases hp : p.Prime
    · have h0 : Ideal.span {(p : 𝓞 F)} ≠ 0 := by
        simpa [Ideal.span_singleton_eq_bot] using hp.ne_zero
      refine Filter.eventually_cofinite.2 ((Ideal.finite_factors h0).subset fun v hv => ?_)
      simp only [Set.mem_ofPred_eq, Classical.not_imp, not_not] at hv
      exact Ideal.dvd_span_singleton.2 hv.2
    · exact Filter.Eventually.of_forall fun v h => absurd h hp
  filter_upwards [(Filter.eventually_all_finset B).2 this] with v h P hv p hp pp hm
  exact h p hp pp ((mem_up hv _).2 hm)

theorem above {F : Fld} [NumberField F] (v : RamanujanSelberg.Pl F) :
    ∃ P : Ideal Zb, P.IsMaximal ∧ v.asIdeal = P.under (𝓞 F) := by
  have := v.isMaximal
  obtain ⟨P, hP, e⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := Zb) v.asIdeal
  exact ⟨P, hP, e.over⟩

theorem inj : Function.Injective (Matrix.GeneralLinearGroup.map (n := Fin n) (LiftingStatements.LadicAlgClValuationRing l).subtype) :=
  fun _ _ h => Units.ext (Matrix.ext fun i j => Subtype.ext (congrArg (fun x => x.val i j) h))

theorem adequate_of₂ {H : Subgroup (GL (Fin n) (LiftingStatements.ladicResidueField l))} (h : AutomorphyLiftingTheorems.Adequate H) :
    LiftingStatements.Adequate (H : Set (GL (Fin n) (LiftingStatements.ladicResidueField l))) := by
  refine ⟨fun c hc g hg => h.1 (fun a => c a) (fun a b => hc a a.2 b b.2) ⟨g, hg⟩, fun c hc => ?_, ?_⟩
  · obtain ⟨m, hm⟩ := h.2.1 (fun a => c a) (fun a b => hc a a.2 b b.2)
    exact ⟨m, fun g hg => hm ⟨g, hg⟩⟩
  · refine eq_top_mono (Submodule.span_mono ?_) h.2.2
    rintro _ ⟨g, hg, h1, rfl⟩
    exact ⟨g, hg, (Nat.Prime.coprime_iff_not_dvd Fact.out).1 h1.symm, rfl⟩

theorem adequate₂ {F : Fld} {r : AbsGaloisRat → GL (Fin n) (LiftingStatements.LadicAlgClValuationRing l)} (hr : IsRep F (LiftingStatements.gen r))
    (h : AutomorphyLiftingTheorems.Adequate (Subgroup.closure (LiftingStatements.red r '' (Gal (F ⊔ cyc l) : Set AbsGaloisRat)))) :
    LiftingStatements.Adequate (LiftingStatements.red r '' (Gal F ⊓ Gal (cyc l) : Subgroup AbsGaloisRat)) := by
  have e : Gal (F ⊔ cyc l) = Gal F ⊓ Gal (cyc l) := IntermediateField.fixingSubgroup_sup
  rw [e] at h
  let f : (Gal F ⊓ Gal (cyc l) : Subgroup AbsGaloisRat) →* GL (Fin n) (LiftingStatements.ladicResidueField l) :=
    MonoidHom.mk' (fun g => LiftingStatements.red r g) fun a b => by
      have : r (a * b) = r a * r b := inj ((hr.1 a a.2.1 b b.2.1).trans (map_mul _ _ _).symm)
      exact (congrArg (Matrix.GeneralLinearGroup.map (IsLocalRing.residue (LiftingStatements.LadicAlgClValuationRing l))) this).trans (map_mul _ _ _)
  have e2 : LiftingStatements.red r '' (Gal F ⊓ Gal (cyc l) : Subgroup AbsGaloisRat) = (f.range : Set _) :=
    Set.ext fun x => ⟨fun ⟨g, hg, a⟩ => ⟨⟨g, hg⟩, a⟩, fun ⟨g, a⟩ => ⟨g, g.2, a⟩⟩
  rw [e2, Subgroup.closure_eq] at h
  rw [e2]
  exact adequate_of₂ h

variable {F : Fld} [NumberField F] [IsCMField F] {ι : Ql l ≃+* ℂ} {μ : (Qb →+* Ql l) → Multiset ℤ}

theorem hyp {f : RamanujanSelberg.Form F} {r : AbsGaloisRat → GL (Fin f.n) (LiftingStatements.LadicAlgClValuationRing l)} (h : AutomorphyLiftingTheorems.Setting F ι f r μ) :
    LiftingStatements.Hyp F ι f r := by
  obtain ⟨-, a, b, c, d, u, g, q, -⟩ := h
  refine ⟨a, b, c, d, ?_, ?_, adequate₂ c q⟩
  · obtain ⟨B, hB⟩ := toB u
    exact ⟨B, fun P hP ho x hx => inj ((hB P (PolarisedDeformation.pt F P hP).v ho rfl P hP rfl x hx).trans (map_one _).symm)⟩
  · obtain ⟨B, hB⟩ := toB g
    refine ⟨B, fun P v hP ho hv => ?_⟩
    obtain ⟨a, s, t⟩ := hB P v ho hv
    refine ⟨a, s, fun x hx i => ?_⟩
    rw [coeff_map]
    exact t P hP hv x hx i

omit [IsCMField F] in
theorem pot {r : AbsGaloisRat → GL (Fin n) (LiftingStatements.LadicAlgClValuationRing l)} (hμ : ∀ j, (μ j).card = n ∧ (μ j).Nodup)
    (h : AutomorphyLiftingTheorems.IsPotentiallyCrystalline₃ F (LiftingStatements.gen r) μ) : LiftingStatements.IsPotentiallyCrystallineOfWeights F μ (LiftingStatements.gen r) := fun P hP hl =>
  ⟨krasner F hP hl r fun j hj => (h P hP hl j hj).1.imp fun _ a => a.2,
    fun j hj => ⟨(h P hP hl j hj).2.1, (h P hP hl j hj).2.2, (hμ j).2, (hμ j).1⟩⟩

theorem aut {ρ : Rep l n} (h : LiftingStatements.IsAutomorphicOfRegularWeight F ι μ ρ) : AutomorphyLiftingTheorems.Automorphic F ι ρ μ := by
  obtain ⟨hn, φ, hφ, a, b, c, B, hB⟩ := h
  refine ⟨⟨n, hn, φ, hφ⟩, rfl, a, b, c, ?_⟩
  obtain ⟨π, -, -, hs, -⟩ := AdequacyTraceCongruence.model ⟨n, hn, φ, hφ⟩ a b
  filter_upwards [ofB (F := F) B] with v ho
  obtain ⟨P₀, h₀, e₀⟩ := above v
  obtain ⟨a₀, s₀, -⟩ := hB P₀ v h₀ (ho _ e₀) e₀
  refine ⟨a₀, s₀, fun P hP hv g hg => ?_⟩
  obtain ⟨a₁, s₁, t⟩ := hB P v hP (ho _ hv) hv
  obtain rfl : a₁ = a₀ := (hs v _ s₁).2.symm.trans (hs v _ s₀).2
  exact t g hg

theorem rk (F : Fld) (l : ℕ) : IntermediateField.relfinrank F (F ⊔ cyc l) =
    Module.finrank F (IntermediateField.adjoin F {z : Qb | z ^ l = 1}) := by
  have e : IntermediateField.extendScalars (le_sup_left : F ≤ F ⊔ cyc l) =
      IntermediateField.adjoin F {z : Qb | z ^ l = 1} := by
    apply IntermediateField.restrictScalars_injective ℚ
    exact (IntermediateField.restrictScalars_adjoin_eq_sup ℚ F {z : Qb | z ^ l = 1}).symm
  rw [IntermediateField.relfinrank_eq_finrank_of_le le_sup_left, e]
end AutomorphyLifting.KrasnerCrystalline

open AutomorphyLifting.KrasnerCrystalline in
theorem AutomorphyLifting.LiftingStatements.automorphy_statement_transfer (h : AutomorphyLifting.LiftingStatements.AutomorphyLiftingWeightAndMonodromy) : AutomorphyLiftingTheorems.LiftW ∧ AutomorphyLiftingTheorems.LiftM := by
  refine ⟨fun n l _ F _ _ ι f r μ hn hl S hf hp => ?_, fun n hn => ?_⟩
  · obtain rfl : f.n = n := S.1
    refine aut (h.1 l F ι f r μ hn hl (hyp S) (fun P hP hlP => ?_) (pot S.2.2.2.2.2.2.2.2 hp))
    refine Set.Finite.of_finite_image ?_ (inj (l := l) (n := f.n)).injOn
    rw [Set.image_image]
    exact hf P hP hlP
  · obtain ⟨C, hC⟩ := h.2 n
    refine ⟨C, fun l _ F _ _ ι f r μ hl hr S hp => ?_⟩
    obtain rfl : f.n = n := S.1
    exact aut (hC l F ι f r μ rfl hn hl ((rk F l).symm ▸ hr) (hyp S) (pot S.2.2.2.2.2.2.2.2 hp))
end
end
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement Polynomial NumberField
open AutomorphicRepresentationsGL (Cusp)
noncomputable section
namespace AutomorphyLifting.MonodromyCompatibility
open AutomorphyLifting.E AutomorphyLifting.X AutomorphyLifting.Y
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HarrisFields Fil HasCongruentHeckePolynomials GaloisPatchingTheorem
namespace TotallyRealIwahoriBaseChange
open PolarisedDeformation.mh1 AutomorphyLifting.LiftingFieldLattice AutomorphyLifting.E.CMTypeTargetWeight

theorem spherical_baseChange_totallyReal {F K : Fld} [NumberField F] [IsTotallyReal F] [NumberField K] (cK : IsCMField K) {n : ℕ}
    {π : Cusp F (Fin n)} {π' : Cusp K (Fin n)} (u : π.Unitary) (u' : π'.Unitary) (bc : IsWeakBaseChangeOf π π')
    (Q : Ideal Zb) (s : Sph π Q) : Sph π' Q := by
  obtain ⟨h, hn, w⟩ := bc
  obtain ⟨hQ, s⟩ := s
  have R := weakBaseChange_totallyReal_cm_exact cK h hn π π' u u' w
  have e1 := AutomorphyLifting.TrivialMonodromyCompatibility.resPt F K h n hn π π' u u' R Q hQ
  have U : SymmetricPowerDeduction.Loc.Unr (AutomorphicRepresentationsGL.Cusp.par (pt F Q hQ) π) :=
    ((LocalCoefficients.Det.parOps LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal n (pt F Q hQ) π).2.2.2.2.2.1).1 s
  have le : (pt F Q hQ).IsLocalExtension (pt K Q hQ) := ⟨h, rfl⟩
  have U' := (AutomorphicRepresentationsGL.GaloisRepresentationBasics.unr_res le U).1
  refine ⟨hQ, ((LocalCoefficients.Det.parOps LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal n (pt K Q hQ) π').2.2.2.2.2.1).2 ?_⟩
  rw [e1]
  exact U'

theorem baseChangeTotallyRealIwahori_of_potentiallyIwahori (hUpT : AutomorphyLifting.Y.UpT) (hV4 : TotallyRealFunctoriality.V4) (hIw : AutomorphyLifting.T.PotentiallyIwahoriLevel) (hFl : PolarisedDeformation.K.Fl) (hIm : PolarisedDeformation.H.ImUp)
    (hAt : AutomorphyLifting.E.At) (hUp : PolarisedDeformation.K.Up) (gl : BaseChangeAndInduction.Glob) : BaseChangeTotallyRealIwahori := by
  intro n
  refine ⟨2, fun C' hC l _ ι π r hl hn hπ cyc att big sph P hP hlP => ?_⟩
  obtain ⟨tr, ra, hd⟩ := hπ
  have : IsTotallyReal π.k := tr
  have n0 : 0 < n := hn.pos
  have n1 : 1 < n := hn.one_lt
  have u : π.π.Unitary := AutomorphyLifting.TrivialMonodromyCompatibility.selfDualIsUnitary_holds π.k n π.π n0 ra hd
  have l2 : l ≠ 2 := by omega
  obtain ⟨B, hB⟩ := att.1.2
  have lfT : AutomorphyLifting.Y.TotallyRealLiftingHypotheses π.k r r := ⟨att.1.1, AutomorphyLifting.MonodromyCompatibility.SelfDualTraceIdentity.tr_self gl n0 hd att.1, AutomorphyLiftingStatement.Iso.refl _ _,
    ⟨B, fun Q hQ o => (hB Q hQ o).2.1⟩, big⟩
  obtain ⟨B₀, hB₀⟩ := hUpT l n π.k ι π.π r r n1 l2 hd ra att.1 lfT
  obtain ⟨Q, hQ, -⟩ := hV4 π.k B₀ (Or.inl tr)
  obtain ⟨fdQ, FQ, lfQ, idx, π₀, csd₀, ra₀, att₀⟩ := hB₀ Q hQ
  have u₀ : π₀.Unitary := csd₀.1
  obtain ⟨N, fN, hN⟩ := hIw n Q.k π₀ n0 fdQ u₀
  obtain ⟨p, pp, pP⟩ := prime_of hP
  obtain ⟨K₁, t, f1, kp1, -, hZ⟩ := AutomorphyLifting.X.MonodromyLiftingTowers.tow (l := l) (n := n) hFl hIm fdQ lfQ.rep
    ⟨lfQ.big, by rw [idx]; exact cyc⟩ fN
    (S := ∅) (Z := {Q | Q.IsMaximal ∧ (p : Zb) ∈ Q}) (B := {p})
    (fun _ h => h.elim) (fun Q hQ => ⟨hQ.1, fun o => o p (by simp) pp hQ.2⟩) (fun _ h => h.elim)
    (fun Q hQ g _ => ⟨max_smul hQ.1 g, by
      have e := Ideal.smul_mem_pointwise_smul g (p : Zb) Q hQ.2
      rwa [show g • (p : Zb) = p from map_natCast (MulSemiringAction.toRingHom G Zb g) p] at e⟩)
    (fun _ _ h => h)
  have : NumberField K₁ := { to_charZero := inferInstance, to_finiteDimensional := f1.1.fd }
  have irr : Irr (Gal K₁) (gen r) := TensorProductLifting.irr_gen (kp1.1.1.mono inf_le_left)
  have A := (hAt l n Q.k ι π₀ (hf n) r).2 n0 u₀ att₀
  obtain ⟨π₁, u₁, bc⟩ := A.2.2.2.2.2.2 K₁ t irr
  have att₁ : IsAttachedHalfExponent π₁ ι (hf n) r := (A.1 K₁ π₁ (le_of_fieldTower₃ t)).1 bc
  have up := hUp n Q.k K₁ π₀ π₁ fdQ t u₀ u₁ bc
  have csd₁ : IsUnitaryConjSelfDual π₁ := up.2.1 csd₀
  obtain ⟨cK, -⟩ := csd₁.2
  have le : π.k ≤ K₁ := FQ.trans (le_of_fieldTower₃ t)
  have bcF : IsWeakBaseChangeOf π.π π₁ := (((hAt l n π.k ι π.π (hf n) r).2 n0 u att.1).1 K₁ π₁ le).2 att₁
  exact ⟨K₁, inferInstance, π₁, le, ⟨hl, n1, f1, kp1.2, csd₁, regularAlgebraic_baseChange_of_tower hUp fdQ t u₀ u₁ bc ra₀, att₁, kp1.1,
    fun Q' hQ' hl' => spherical_baseChange_totallyReal cK u u₁ bcF Q' (sph Q' hQ' hl')⟩,
    hN K₁ π₁ t u₁ bc P hP (hZ P ⟨hP, pP⟩).2, parameterJordanType_baseChange_totallyReal π cK π₁ u u₁ bcF P hP⟩

end TotallyRealIwahoriBaseChange
end AutomorphyLifting.MonodromyCompatibility
end
end
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement Polynomial
open AutomorphicRepresentationsGL (Cusp)
noncomputable section
namespace AutomorphyLifting.MonodromyCompatibility
open AutomorphyLifting.E AutomorphyLifting.X AutomorphyLifting.Y
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HarrisFields Fil HasCongruentHeckePolynomials GaloisPatchingTheorem

namespace PartitionMinSums

def SumMinParts (m : Multiset ℕ) (t : ℕ) : ℕ := (m.map fun k => min k t).sum

def conjugatePartition (m : Multiset ℕ) (i : ℕ) : ℕ := m.countP (fun k => i < k)

lemma sum_conjugatePartition (m : Multiset ℕ) (I : Finset ℕ) :
    ∑ i ∈ I, conjugatePartition m i = (m.map fun k => (I.filter fun i => i < k).card).sum := by
  induction m using Multiset.induction_on with
  | empty => simp [conjugatePartition]
  | cons a m ih =>
    have h : ∀ i, conjugatePartition (a ::ₘ m) i = conjugatePartition m i + if i < a then 1 else 0 := by
      intro i
      simp [conjugatePartition, Multiset.countP_cons]
    simp only [h, Finset.sum_add_distrib, ih, Multiset.map_cons, Multiset.sum_cons]
    rw [Finset.card_filter, add_comm]

lemma card_filter_lt_le (I : Finset ℕ) (k : ℕ) : (I.filter fun i => i < k).card ≤ min k I.card := by
  refine le_min ?_ (Finset.card_filter_le _ _)
  calc (I.filter fun i => i < k).card ≤ (Finset.range k).card :=
        Finset.card_le_card fun i hi => by simpa using (Finset.mem_filter.1 hi).2
    _ = k := Finset.card_range k

lemma card_range_filter (t k : ℕ) : ((Finset.range t).filter fun i => i < k).card = min k t := by
  have : ((Finset.range t).filter fun i => i < k) = Finset.range (min k t) := by
    ext i
    simp [and_comm]
  rw [this, Finset.card_range]

lemma sum_conjugatePartition_range (m : Multiset ℕ) (t : ℕ) : ∑ i ∈ Finset.range t, conjugatePartition m i = SumMinParts m t := by
  rw [sum_conjugatePartition, SumMinParts]
  simp only [card_range_filter]

lemma Fsum_le_Fsum_of_le (m : Multiset ℕ) {s t : ℕ} (h : s ≤ t) : SumMinParts m s ≤ SumMinParts m t :=
  Multiset.sum_map_le_sum_map _ _ fun _ _ => min_le_min_left _ h

lemma Fsum_le_multiset_sum (m : Multiset ℕ) (t : ℕ) : SumMinParts m t ≤ m.sum := by
  have := Multiset.sum_map_le_sum_map (s := m) (fun k => min k t) (fun k => k)
    fun _ _ => min_le_left _ _
  simpa [SumMinParts] using this

lemma Fsum_eq_sum_of_forall_le (m : Multiset ℕ) {s : ℕ} (h : ∀ k ∈ m, k ≤ s) : SumMinParts m s = m.sum := by
  have : (m.map fun k => min k s) = m.map fun k => k :=
    Multiset.map_congr rfl fun k hk => min_eq_left (h k hk)
  simp [SumMinParts, this]

lemma sum_fin (m : Multiset ℕ) {s : ℕ} (I : Finset (Fin s)) :
    ∑ j ∈ I, conjugatePartition m j = ∑ i ∈ I.map Fin.valEmbedding, conjugatePartition m i := by
  rw [Finset.sum_map]
  rfl

lemma dom_self (m : Multiset ℕ) {s : ℕ} : Dom (fun i : Fin s => conjugatePartition m i) m := by
  intro I
  rw [sum_fin, sum_conjugatePartition, ← Finset.card_map Fin.valEmbedding]
  exact Multiset.sum_map_le_sum_map _ _ fun k _ => card_filter_lt_le _ k

lemma exists_bound (m : Multiset ℕ) : ∃ s, (∀ k ∈ m, k ≤ s) ∧ ∀ i < s, ∃ k ∈ m, i < k := by
  induction m using Multiset.induction_on with
  | empty => exact ⟨0, by simp, by simp⟩
  | cons a m ih =>
    obtain ⟨s, h1, h2⟩ := ih
    refine ⟨max a s, ?_, ?_⟩
    · intro k hk
      rcases Multiset.mem_cons.1 hk with rfl | hk
      · exact le_max_left _ _
      · exact (h1 k hk).trans (le_max_right _ _)
    · intro i hi
      rcases lt_max_iff.1 hi with h | h
      · exact ⟨a, Multiset.mem_cons_self _ _, h⟩
      · obtain ⟨k, hk, hik⟩ := h2 i h
        exact ⟨k, Multiset.mem_cons_of_mem hk, hik⟩

lemma exists_enum (m : Multiset ℕ) : ∃ (t : ℕ) (f : Fin t → ℕ), Finset.univ.val.map f = m := by
  refine ⟨m.toList.length, m.toList.get, ?_⟩
  rw [Fin.univ_val_map, List.ofFn_get, Multiset.coe_toList]

lemma galeRyser_conjugatePartition (m : Multiset ℕ) {s : ℕ} (h : ∀ k ∈ m, k ≤ s) :
    GRm m (fun i : Fin s => conjugatePartition m i) := by
  obtain ⟨t, f, hf⟩ := exists_enum m
  refine ⟨t, f, fun j => Finset.univ.filter fun i : Fin s => i.val < f j, hf, ?_, ?_⟩
  · intro j
    have hj : f j ≤ s := h _ (hf ▸ Multiset.mem_map_of_mem f (Finset.mem_univ_val j))
    rw [← Finset.card_map Fin.valEmbedding]
    have : (Finset.univ.filter fun i : Fin s => i.val < f j).map Fin.valEmbedding =
        Finset.range (f j) := by
      ext i
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Fin.valEmbedding_apply, Finset.mem_range]
      constructor
      · rintro ⟨a, ha, rfl⟩
        exact ha
      · intro hi
        exact ⟨⟨i, hi.trans_le hj⟩, hi, rfl⟩
    rw [this, Finset.card_range]
  · intro i
    subst hf
    simp only [conjugatePartition, Multiset.countP_map, Finset.mem_filter, Finset.mem_univ, true_and]
    rfl

lemma dominance_of_galeRyser {lam : Multiset ℕ} {s : ℕ} {b : Fin s → ℕ} (h : GRm lam b) : Dom b lam := by
  obtain ⟨t, f, M, hf, hM, hb⟩ := h
  intro I
  subst hf
  rw [Multiset.map_map]
  change _ ≤ ∑ j, min (f j) I.card
  calc ∑ j ∈ I, b j = ∑ j ∈ I, ∑ a : Fin t, if j ∈ M a then 1 else 0 := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← hb j, Finset.card_filter]
    _ = ∑ a : Fin t, ∑ j ∈ I, if j ∈ M a then 1 else 0 := Finset.sum_comm
    _ ≤ ∑ a : Fin t, min (f a) I.card := by
        refine Finset.sum_le_sum fun a _ => ?_
        rw [← Finset.card_filter]
        refine le_min ?_ (Finset.card_filter_le _ _)
        rw [← hM a]
        exact Finset.card_le_card fun j hj => (Finset.mem_filter.1 hj).2

lemma sumMinParts_le {x y : Multiset ℕ} {s : ℕ} (hs : ∀ k ∈ x, k ≤ s)
    (hD : Dom (fun i : Fin s => conjugatePartition x i) y) (t : ℕ) : SumMinParts x t ≤ SumMinParts y t := by
  have key : ∀ t ≤ s, SumMinParts x t ≤ SumMinParts y t := by
    intro t ht
    have hI : (Finset.univ.filter fun i : Fin s => i.val < t).map Fin.valEmbedding =
        Finset.range t := by
      ext i
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Fin.valEmbedding_apply, Finset.mem_range]
      constructor
      · rintro ⟨a, ha, rfl⟩
        exact ha
      · intro hi
        exact ⟨⟨i, hi.trans_le ht⟩, hi, rfl⟩
    have h := hD (Finset.univ.filter fun i : Fin s => i.val < t)
    rw [sum_fin, hI, sum_conjugatePartition_range, ← Finset.card_map Fin.valEmbedding, hI,
      Finset.card_range] at h
    exact h
  rcases le_total t s with h | h
  · exact key t h
  · calc SumMinParts x t ≤ x.sum := Fsum_le_multiset_sum x t
      _ = SumMinParts x s := (Fsum_eq_sum_of_forall_le x hs).symm
      _ ≤ SumMinParts y s := key s le_rfl
      _ ≤ SumMinParts y t := Fsum_le_Fsum_of_le y h

lemma Fsum_succ_eq_add_conjP (m : Multiset ℕ) (t : ℕ) : SumMinParts m (t + 1) = SumMinParts m t + conjugatePartition m t := by
  rw [← sum_conjugatePartition_range, ← sum_conjugatePartition_range, Finset.sum_range_succ]

lemma count_succ (m : Multiset ℕ) (a : ℕ) :
    m.count (a + 1) + conjugatePartition m (a + 1) = conjugatePartition m a := by
  induction m using Multiset.induction_on with
  | empty => simp [conjugatePartition]
  | cons c m ih =>
    have h : ∀ i, conjugatePartition (c ::ₘ m) i = conjugatePartition m i + if i < c then 1 else 0 := by
      intro i
      simp [conjugatePartition, Multiset.countP_cons]
    rw [h, h, Multiset.count_cons, ← ih]
    by_cases h1 : a + 1 = c
    · subst h1
      simp
      omega
    · by_cases h2 : a + 1 < c
      · have h3 : a < c := by omega
        simp [h1, h2, h3]
        omega
      · have h3 : ¬ a < c := by omega
        simp [h1, h2, h3]

lemma multiset_eq_of_Fsum_eq {x y : Multiset ℕ} (hx : 0 ∉ x) (hy : 0 ∉ y) (h : ∀ t, SumMinParts x t = SumMinParts y t) :
    x = y := by
  have hc : ∀ t, conjugatePartition x t = conjugatePartition y t := by
    intro t
    have h1 := Fsum_succ_eq_add_conjP x t
    have h2 := Fsum_succ_eq_add_conjP y t
    rw [h, h t] at h1
    omega
  ext a
  cases a with
  | zero => simp [Multiset.count_eq_zero_of_notMem hx, Multiset.count_eq_zero_of_notMem hy]
  | succ a =>
    have h1 := count_succ x a
    have h2 := count_succ y a
    rw [hc, hc] at h1
    omega

end PartitionMinSums

open PartitionMinSums in
theorem comb : Comb := by
  intro n lam mu h0 h0' hl hm H
  obtain ⟨s, hs, hs'⟩ := exists_bound lam
  obtain ⟨u, hu, hu'⟩ := exists_bound mu
  have sumc : ∀ (m : Multiset ℕ) (s : ℕ), (∀ k ∈ m, k ≤ s) →
      ∑ i : Fin s, conjugatePartition m i = m.sum := by
    intro m s h
    have := sum_fin m (Finset.univ : Finset (Fin s))
    have hu : (Finset.univ : Finset (Fin s)).map Fin.valEmbedding = Finset.range s := by
      ext i
      simp only [Finset.mem_map, Finset.mem_univ, true_and, Fin.valEmbedding_apply,
        Finset.mem_range]
      constructor
      · rintro ⟨a, rfl⟩
        exact a.2
      · intro hi
        exact ⟨⟨i, hi⟩, rfl⟩
    rw [this, hu, sum_conjugatePartition_range, Fsum_eq_sum_of_forall_le m h]
  have pos : ∀ (m : Multiset ℕ) (s : ℕ), (∀ i < s, ∃ k ∈ m, i < k) →
      ∀ j : Fin s, 0 < conjugatePartition m j := by
    intro m s h j
    obtain ⟨k, hk, hjk⟩ := h j j.2
    exact Multiset.countP_pos.2 ⟨k, hk, hjk⟩
  have h1 : ∀ t, SumMinParts lam t ≤ SumMinParts mu t := sumMinParts_le hs
    ((H s _ (pos lam s hs') ((sumc lam s hs).trans hl)).1 (galeRyser_conjugatePartition lam hs))
  have h2 : ∀ t, SumMinParts mu t ≤ SumMinParts lam t := sumMinParts_le hu
    (dominance_of_galeRyser ((H u _ (pos mu u hu') ((sumc mu u hu).trans hm)).2 (dom_self mu)))
  exact multiset_eq_of_Fsum_eq h0 h0' fun t => le_antisymm (h1 t) (h2 t)

end AutomorphyLifting.MonodromyCompatibility
end
end
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement Polynomial
open AutomorphicRepresentationsGL (Cusp)
noncomputable section
namespace AutomorphyLifting.MonodromyCompatibility
open AutomorphyLifting.E AutomorphyLifting.X AutomorphyLifting.Y
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HarrisFields Fil HasCongruentHeckePolynomials GaloisPatchingTheorem

namespace JordanTypePartSums
open Finset Module

theorem sum_map_parameterJordanType {x : WeilDeligneTheory.Pt} (φ : WeilDeligneTheory.Par x) (h : ℕ → ℕ) :
    ((parameterJordanType φ).map h).sum = (φ.map fun a => ⌊(a.1.1.1 1).re⌋₊ * h (a.1.2 + 1)).sum := by
  unfold parameterJordanType
  rw [Multiset.map_bind, Multiset.sum_bind]
  congr 1
  refine Multiset.map_congr rfl fun a _ => ?_
  simp [Multiset.map_replicate, Multiset.sum_replicate]

theorem multiset_sum_map_finset_sum₂ {α : Type} (s : Finset ℕ) (f : ℕ → Multiset α) (F : α → ℕ) :
    ((∑ j ∈ s, f j).map F).sum = ∑ j ∈ s, ((f j).map F).sum := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Multiset.map_add, Multiset.sum_add, ih]

theorem dim_prim {x : WeilDeligneTheory.Pt} {n : ℕ} (V : WeilDeligneTheory.WeilDeligneRep₂ x.k x.P ℂ n) (j : ℕ) :
    ((WeilDeligneTheory.dec x.k x.P (V.prim j)).map fun c => ⌊(c.1.1 1).re⌋₊).sum +
      finrank ℂ (WeilDeligneTheory.P.KerInfRangePow₂ (WeilDeligneTheory.P.L V.N) (j + 1)) = finrank ℂ (WeilDeligneTheory.P.KerInfRangePow₂ (WeilDeligneTheory.P.L V.N) j) := by
  have hW : WeilDeligneTheory.T.Weil := WeilDeligneTheory.monodromy_and_kummer_and_steinberg.1
  obtain ⟨m, hB⟩ := WeilDeligneTheory.P.isSmoothCharacterBounded_prim V j
  have h1 := congrFun (hB.dec hW) 1
  rw [WeilDeligneTheory.multiset_map_sum_apply₃] at h1
  have nr : ∀ s, WeilDeligneTheory.nrm x.k x.P s 1 = 1 := fun s => by simp [WeilDeligneTheory.nrm, WeilDeligneTheory.deg_one hW]
  have dimc : ∀ c : WeilDeligneTheory.BoundedIrreducibleWeilCharacter x.k x.P, ∃ d : ℕ, c.1 1 = d :=
    fun c => let ⟨d, _, h⟩ := c.isB (b := False); ⟨d, h.one⟩
  have h2 : ((WeilDeligneTheory.dec x.k x.P (V.prim j)).map fun c => ((⌊(c.1.1 1).re⌋₊ : ℕ) : ℂ)).sum = V.prim j 1 := by
    rw [← h1]
    congr 1
    refine Multiset.map_congr rfl fun c _ => ?_
    obtain ⟨d, hd⟩ := dimc c.1
    simp [hd, nr]
  have h3 : V.prim j 1 = (finrank ℂ (WeilDeligneTheory.P.KerInfRangePow₂ (WeilDeligneTheory.P.L V.N) j) : ℂ) -
      finrank ℂ (WeilDeligneTheory.P.KerInfRangePow₂ (WeilDeligneTheory.P.L V.N) (j + 1)) := by
    have := WeilDeligneTheory.P.prim_eq V j 1
    simp only [OneMemClass.coe_one, map_one] at this
    rw [this, WeilDeligneTheory.P.pr, show WeilDeligneTheory.P.L (1 : Matrix (Fin n) (Fin n) ℂ) = 1 from Matrix.mulVecLin_one,
      WeilDeligneTheory.P.EquivariantJordanDecomposition.traceOn_one, WeilDeligneTheory.P.EquivariantJordanDecomposition.traceOn_one]
  have h4 : ((((WeilDeligneTheory.dec x.k x.P (V.prim j)).map fun c => ⌊(c.1.1 1).re⌋₊).sum : ℕ) : ℂ) +
      (finrank ℂ (WeilDeligneTheory.P.KerInfRangePow₂ (WeilDeligneTheory.P.L V.N) (j + 1)) : ℂ) = finrank ℂ (WeilDeligneTheory.P.KerInfRangePow₂ (WeilDeligneTheory.P.L V.N) j) := by
    rw [Nat.cast_multiset_sum, Multiset.map_map]
    simp only [Function.comp_def]
    rw [h2, h3]; ring
  exact_mod_cast h4

theorem rank_formula {x : WeilDeligneTheory.Pt} {n : ℕ} (V : WeilDeligneTheory.WeilDeligneRep₂ x.k x.P ℂ n) (J : ℕ) :
    ((parameterJordanType V.par).map fun m => min m J).sum + (V.N ^ J).rank = n := by
  have A : ((parameterJordanType V.par).map fun m => min m J).sum = ∑ j ∈ range n,
      ((WeilDeligneTheory.dec x.k x.P (V.prim j)).map fun c => ⌊(c.1.1 1).re⌋₊).sum * min (j + 1) J := by
    refine (sum_map_parameterJordanType (x := x) V.par _).trans ?_
    refine (multiset_sum_map_finset_sum₂ (α := (WeilDeligneTheory.BoundedIrreducibleWeilCharacter x.k x.P × ℕ) × ℝ) (range n) _ _).trans ?_
    refine sum_congr rfl fun j _ => ?_
    refine (congrArg Multiset.sum (Multiset.map_map _ _ _)).trans ?_
    exact Multiset.sum_map_mul_right (s := WeilDeligneTheory.dec x.k x.P (V.prim j))
      (f := fun c => ⌊(c.1.1 1).re⌋₊) (a := min (j + 1) J)
  rw [A]
  have key := comb n (fun j => ((WeilDeligneTheory.dec x.k x.P (V.prim j)).map fun c => ⌊(c.1.1 1).re⌋₊).sum)
    (fun j => finrank ℂ (WeilDeligneTheory.P.KerInfRangePow₂ (WeilDeligneTheory.P.L V.N) j)) (fun j => finrank ℂ (LinearMap.range (WeilDeligneTheory.P.L V.N ^ j)))
    (dim_prim V) (fun j => finrank_ker_inf_range_pow_add_finrank_range_pow_succ (WeilDeligneTheory.P.L V.N) j) (by simp [WeilDeligneTheory.P.N_pow V]) J
  have r0 : finrank ℂ (LinearMap.range (WeilDeligneTheory.P.L V.N ^ 0)) = n := by
    rw [pow_zero, Module.End.one_eq_id, LinearMap.range_id, finrank_top, Module.finrank_fin_fun]
  have rJ : (V.N ^ J).rank = finrank ℂ (LinearMap.range (WeilDeligneTheory.P.L V.N ^ J)) := by
    rw [Matrix.rank, ← WeilDeligneTheory.P.L_pow]
  rw [rJ]
  exact key.trans r0

theorem zero_not_mem {x : WeilDeligneTheory.Pt} (φ : WeilDeligneTheory.Par x) : 0 ∉ parameterJordanType φ := by
  unfold parameterJordanType
  simp only [Multiset.mem_bind, not_exists, not_and]
  intro a _ h
  exact absurd (Multiset.eq_of_mem_replicate h) (by omega)

theorem sum_parameterJordanType_eq_rank {x : WeilDeligneTheory.Pt} {n : ℕ} (V : WeilDeligneTheory.WeilDeligneRep₂ x.k x.P ℂ n) : (parameterJordanType V.par).sum = n := by
  have := sum_map_parameterJordanType (x := x) V.par id
  rw [Multiset.map_id] at this
  rw [this]
  exact WeilDeligneTheory.P.par_dim V

end JordanTypePartSums
end AutomorphyLifting.MonodromyCompatibility
end
end
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement Polynomial
open AutomorphicRepresentationsGL (Cusp)
noncomputable section
namespace AutomorphyLifting.MonodromyCompatibility
open AutomorphyLifting.E AutomorphyLifting.X AutomorphyLifting.Y
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HarrisFields Fil HasCongruentHeckePolynomials GaloisPatchingTheorem

namespace JordanTypePartSums

theorem exists_t {l : ℕ} [Fact l.Prime] (x : WeilDeligneTheory.Pt) (t : G → Ql l) (ht : WeilDeligneTheory.IsTameInertiaHom x.k x.P t) (M : Fld)
    [FiniteDimensional ℚ M] : ∃ σ ∈ WeilDeligneTheory.LocalInertiaGroup x.k x.P, σ ∈ Gal M ∧ t σ ≠ 0 := by
  obtain ⟨tadd, -, a, ha, hta⟩ := ht
  have W : WeilDeligneTheory.T.Weil := WeilDeligneTheory.monodromy_and_kummer_and_steinberg.1
  let y : WeilDeligneTheory.Pt := WeilDeligneTheory.ptP (x.k ⊔ M) inferInstance x.P x.max
  have hle : x.IsLocalExtension y := ⟨le_sup_left, rfl⟩
  obtain ⟨-, f, -, -, -, hfin, hidx⟩ := W.sub x y hle
  have h0 : (y.W).relIndex x.W ≠ 0 := hfin.index_ne_zero
  rw [hidx] at h0
  have h1 : (WeilDeligneTheory.LocalInertiaGroup y.k y.P).relIndex (WeilDeligneTheory.LocalInertiaGroup x.k x.P) ≠ 0 := fun e => h0 (by rw [e, zero_mul])
  obtain ⟨m, hm0, -, hm⟩ := Subgroup.exists_pow_mem_of_relIndex_ne_zero h1 ha
  obtain ⟨hmy, hmx⟩ := Subgroup.mem_inf.1 hm
  have hG : a ^ m ∈ Gal (x.k ⊔ M) := (Subgroup.mem_inf.1 hmy).2
  rw [Gal_sup] at hG
  have tp : ∀ k : ℕ, t (a ^ (k + 1)) = ((k + 1 : ℕ) : Ql l) * t a := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, tadd _ (Subgroup.pow_mem _ ha _) _ ha, ih]
      push_cast; ring
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  refine ⟨a ^ (k + 1), hmx, (Subgroup.mem_inf.1 hG).2, ?_⟩
  rw [tp k]
  exact mul_ne_zero (Nat.cast_ne_zero.2 (by omega)) hta

end JordanTypePartSums

theorem galoisJordanTypeDominance_holds : GaloisJordanTypeDominance := by
  intro l n _ K _ ι r P hP hl hr
  have W : WeilDeligneTheory.T.Weil := WeilDeligneTheory.monodromy_and_kummer_and_steinberg.1
  set x := pt K P hP with hx
  have hrep : IsRep x.D r := hr.mono fun g hg => (Subgroup.mem_inf.1 hg).2
  have hV : WeilDeligneTheory.IsAttachedWeilDeligne x.k x.P (fun g => (gen r g).val) (WeilDeligneTheory.wd x.k x.P fun g => (gen r g).val) :=
    AutomorphicRepresentationsGL.Wf.wd_spec hl (AutomorphicRepresentationsGL.Wf.isRep_genericFibre_of_isRep hrep)
  set V := WeilDeligneTheory.wd x.k x.P fun g => (gen r g).val
  have eT : localWeilDeligneParameter K P hP ι r = (V.map ι.toRingHom).par := rfl
  rw [eT]
  refine ⟨JordanTypePartSums.zero_not_mem _, JordanTypePartSums.sum_parameterJordanType_eq_rank _, fun s b hb hsum => ?_⟩
  have RF : ∀ J, ((parameterJordanType (V.map ι.toRingHom).par).map fun m => min m J).sum + (V.N ^ J).rank = n := by
    intro J
    have := JordanTypePartSums.rank_formula (V.map ι.toRingHom) J
    rwa [show (V.map ι.toRingHom).N ^ J = (V.N ^ J).map ι.toRingHom from
      (map_pow ι.toRingHom.mapMatrix V.N J).symm, JordanTypePartSums.rank_map_eq] at this
  obtain ⟨F, t, -, ht, hw⟩ := hV
  obtain ⟨N₀, fd₀, hN₀⟩ := V.smooth
  have U : ∀ σ ∈ WeilDeligneTheory.LocalInertiaGroup x.k x.P, σ ∈ Gal N₀ → (gen r σ).val = IsNilpotent.exp (t σ • V.N) := by
    intro σ hσ hσ0
    have := hw 0 σ hσ ⟨σ, (W.le x).1 hσ⟩ (by simp)
    rw [hN₀ ⟨σ, (W.le x).1 hσ⟩ hσ hσ0, one_mul] at this
    exact this
  have bI : ∀ I : Finset (Fin s), ∑ j ∈ I, b j ≤ n := fun I =>
    hsum ▸ Finset.sum_le_sum_of_subset (Finset.subset_univ I)
  constructor
  · rintro ⟨N, fdN, hN⟩ I
    obtain ⟨σ, hσ, hσM, htσ⟩ := JordanTypePartSums.exists_t x t ht (N ⊔ N₀)
    rw [Gal_sup] at hσM
    obtain ⟨h1, h2⟩ := Subgroup.mem_inf.1 hσM
    have hty := hN σ (Subgroup.mem_inf.2 ⟨hσ, h1⟩)
    rw [PolarisedDeformation.mt1.jordanTypeEquations_iff, U σ hσ h2] at hty
    have e1 := hty.2 I
    rw [(JordanTypePartSums.exp_rank V.nil (t σ) I.card).2 htσ] at e1
    have e2 := RF I.card
    have e3 := bI I
    omega
  · intro hD
    refine ⟨N₀, fd₀, fun g hg => ?_⟩
    obtain ⟨hg1, hg2⟩ := Subgroup.mem_inf.1 hg
    rw [PolarisedDeformation.mt1.jordanTypeEquations_iff, U g hg1 hg2, hsum]
    refine ⟨JordanTypePartSums.exp_charpoly V.nil (t g), fun I => ?_⟩
    have e1 := (JordanTypePartSums.exp_rank V.nil (t g) I.card).1
    have e2 := RF I.card
    have e3 := hD I
    have e4 := bI I
    omega

end AutomorphyLifting.MonodromyCompatibility
end
end
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement Polynomial
open AutomorphicRepresentationsGL (Cusp)
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AutomorphyLifting.MonodromyCompatibility
open AutomorphyLifting.E AutomorphyLifting.X AutomorphyLifting.Y
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HarrisFields Fil HasCongruentHeckePolynomials GaloisPatchingTheorem
namespace JordanTypeOfParameter
theorem htMain : AutomorphicRepresentationsGL.LocalLanglandsGL := LocalCoefficients.ht LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal
theorem isRec (x : WeilDeligneTheory.Pt) : AutomorphicRepresentationsGL.IsRec x (AutomorphicRepresentationsGL.rec' x) := (LocalCoefficients.recs LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal).1 x
theorem parameterJordanType_finset_sum {x : WeilDeligneTheory.Pt} {ι : Type} (s : Finset ι) (F : ι → WeilDeligneTheory.Par x) : parameterJordanType (∑ i ∈ s, F i) = ∑ i ∈ s, parameterJordanType (F i) :=
  PolarisedDeformation.da.multiset_bind_finset_sum₄ s F _
theorem parameterJordanType_singleton {x : WeilDeligneTheory.Pt} (a : WeilDeligneTheory.IrrF x × ℝ) :
    parameterJordanType ({a} : WeilDeligneTheory.Par x) = Multiset.replicate ⌊(a.1.1.1 1).re⌋₊ (a.1.2 + 1) :=
  Multiset.singleton_bind _ _
theorem parameterJordanType_twist {x : WeilDeligneTheory.Pt} (φ : WeilDeligneTheory.Par x) {z : ℂ} (hz : z.im = 0) : parameterJordanType (AutomorphicRepresentationsGL.Lc.twP z φ) = parameterJordanType φ := by
  simp only [parameterJordanType, AutomorphicRepresentationsGL.Lc.twP, Multiset.bind_map]
  exact Multiset.bind_congr fun a _ => by simp only [AutomorphicRepresentationsGL.Lc.tw1, hz, AutomorphicRepresentationsGL.Lc.twistIrr_zero]
theorem parameterJordanType_unlinked_segments (x : WeilDeligneTheory.Pt) {n r : ℕ} {ρ : AutomorphicComparison.Rp (AutomorphicComparison.GLv (Fin n) x.v)} {l : Fin r → ℕ} (g : ρ.Good)
    (s : AutomorphicTensorProduct.HasUnlinkedSegmentLengths ρ l) (f : AutomorphicRepresentationsGL.Fixes ρ (AutomorphicRepresentationsGL.Iw x.v n)) : parameterJordanType (AutomorphicRepresentationsGL.rec' x _ ρ) = Finset.univ.val.map l := by
  obtain ⟨β, π, Δ, e, q, u, i, hl⟩ := s
  rw [AutomorphicTensorProduct.ParahoricSubgroups.iwahori_eq_parahoricSubgroup] at f
  have W := LocalCoefficients.wlf
  have P := htMain
  have R := isRec x
  have K := (AutomorphicTensorProduct.ParahoricSubgroups.key (x := x) q (AutomorphicTensorProduct.ParahoricSubgroups.fix_iso (AutomorphicRepresentationsGL.ZelevinskyClassification.sy i) f)).2.1
  choose a t r using fun i => AutomorphicRepresentationsGL.Lt.sc_rec P (Δ i)
  have u := (AutomorphicRepresentationsGL.Lt.not_linked_iff_unlinked W P (a := fun i => ((a i, (Δ i).k), t i)) fun i => ⟨rfl, r i⟩).1 u
  have gi := fun i => AutomorphicRepresentationsGL.Lt.good_fin (q i).2.1
  have ri : ∀ i, AutomorphicRepresentationsGL.rec' x _ (π i) = {((a i, (Δ i).k), t i)} := fun i =>
    (AutomorphicRepresentationsGL.Red.rec_reidx P _ (gi i)).symm.trans (AutomorphicRepresentationsGL.Lt.seg_rec P (q i) (r i))
  obtain ⟨i1, i2⟩ := i
  have h : AutomorphicRepresentationsGL.rec' x _ ρ = ∑ i, {((a i, (Δ i).k), t i)} :=
    R.lang n β π _ ρ (fun i => ⟨gi i, ri i⟩) (fun i j _ => u _ (by simp; exact ⟨i, ⟨rfl, rfl⟩, rfl⟩) _ (by simp; exact ⟨j, ⟨rfl, rfl⟩, rfl⟩)) g
      (AutomorphicComparison.quo_of _ i1.toLinearMap i1.surjective i2)
  have d : ∀ i, ⌊((a i).1 1).re⌋₊ = 1 := fun i => by
    have h1 := R.dim _ (π i) (gi i)
    rw [ri i, K i] at h1
    simp only [SymmetricPowerDeduction.Loc.parameterDim, WeilDeligneTheory.locOf, Multiset.map_singleton, Multiset.sum_singleton] at h1
    exact Nat.eq_of_mul_eq_mul_right (Nat.succ_pos _) (h1.trans (one_mul _).symm)
  rw [h, parameterJordanType_finset_sum]
  simp only [parameterJordanType_singleton, d, Multiset.replicate_one]
  rw [← AutomorphicComparison.sum_sing, ← e.sum_comp]
  simp only [hl]
end JordanTypeOfParameter
end AutomorphyLifting.MonodromyCompatibility
end
end
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement Polynomial
open AutomorphicRepresentationsGL (Cusp)
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AutomorphyLifting.MonodromyCompatibility
open AutomorphyLifting.E AutomorphyLifting.X AutomorphyLifting.Y
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HarrisFields Fil HasCongruentHeckePolynomials GaloisPatchingTheorem
namespace JordanTypeOfParameter
theorem blocks_of {n s : ℕ} (b : Fin s → ℕ) (hb : ∀ j, 0 < b j) (hs : ∑ j, b j = n) :
    ∃ β : SymplecticTransfer.Blocks n, β.r = s ∧ ∀ j : Fin s, AutomorphicTensorProduct.sz β j = b j := by
  obtain ⟨β, a, e, c⟩ := LocalHarmonicAnalysis.LinkedSegments.blocks_list (n := n) (List.finRange s) b (fun j _ => hb j) (by
    rw [← hs, ← List.ofFn_id, List.map_ofFn, List.sum_ofFn]; rfl)
  have hr : β.r = s := by simpa using congrArg List.length e
  subst hr
  have ha : a = id := List.ofFn_injective (e.trans (List.ofFn_id _).symm)
  subst ha
  exact ⟨β, rfl, fun j => (AutomorphicTensorProduct.ParahoricSubgroups.sz_eq β j).trans (c j)⟩
theorem parameterJordanType_global_eq_local {K : Fld} [NumberField K] {n : ℕ} (π : Cusp K (Fin n)) (P : Ideal Zb) (hP : P.IsMaximal)
    (g : (π.loc (pt K P hP).v).Good) : parameterJordanType (recT π P hP) = parameterJordanType (AutomorphicRepresentationsGL.rec' (pt K P hP) _ (π.loc (pt K P hP).v)) := by
  rw [recT, AutomorphicRepresentationsGL.Red.rec_tw LocalCoefficients.wlf htMain g]
  exact parameterJordanType_twist _ (by simp)
end JordanTypeOfParameter
theorem automorphicJordanTypeIwahori_holds : AutomorphicJordanTypeIwahori := by
  intro n K _ π P hP hn hu ⟨_, f⟩
  obtain ⟨g, w, -⟩ := BaseChangeAndInduction.Main.glob K n π (pt K P hP).v hn
  obtain ⟨r, l, s⟩ := AutomorphicTensorProduct.exists_segments_of_generic hn g w
  rw [JordanTypeOfParameter.parameterJordanType_global_eq_local π P hP g, JordanTypeOfParameter.parameterJordanType_unlinked_segments _ g s f]
  refine ⟨?_, s.sum f, fun t b hb hsum => ?_⟩
  · simp only [Multiset.mem_map, not_exists, not_and]
    exact fun j _ h => (s.pos j).ne' h
  · constructor
    · rintro ⟨_, β, rfl, hz, hF⟩
      obtain ⟨M, h1, h2⟩ := (AutomorphicTensorProduct.iwahori_segment_product_holds K _ n r _ l β hn g s f).1 hF
      exact ⟨r, l, M, rfl, h1, fun i => (h2 i).trans (hz i)⟩
    · rintro ⟨t', f', M, e, h1, h2⟩
      obtain ⟨E, hE⟩ := PolarisedDeformation.da.ex_equiv e.symm
      obtain ⟨β, rfl, hz⟩ := JordanTypeOfParameter.blocks_of b hb hsum
      refine ⟨hP, β, rfl, hz, (AutomorphicTensorProduct.iwahori_segment_product_holds K _ n r _ l β hn g s f).2 ⟨fun j => M (E j), fun j => (h1 _).trans (hE j), fun i => ?_⟩⟩
      rw [hz i, ← h2 i]
      exact Finset.card_equiv E fun j => by simp
end AutomorphyLifting.MonodromyCompatibility
end
end
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement Polynomial NumberField
open AutomorphicRepresentationsGL (Cusp)
noncomputable section
namespace AutomorphyLifting.MonodromyCompatibility
open AutomorphyLifting.E AutomorphyLifting.X AutomorphyLifting.Y
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HarrisFields Fil HasCongruentHeckePolynomials GaloisPatchingTheorem
namespace ParameterRestrictionEquality

theorem small_restrict_parameter {x y : WeilDeligneTheory.Pt} (s : G) {φ : WeilDeligneTheory.Par x} (h : SymmetricPowerDeduction.Loc.Small φ) :
    SymmetricPowerDeduction.Loc.Small (AutomorphicRepresentationsGL.resP x y s φ) := fun a ha => by
  unfold AutomorphicRepresentationsGL.resP at ha
  obtain ⟨b, hb, hab⟩ := Multiset.mem_bind.1 ha
  obtain ⟨c, -, rfl⟩ := Multiset.mem_map.1 hab
  exact h b hb

theorem par_eq {n : ℕ} {K K' : Fld} [NumberField K] [NumberField K'] (cK : IsCMField K) (cK' : IsCMField K')
    (h : K ≤ K') (hn : 0 < n) (π : Cusp K (Fin n)) (π' : Cusp K' (Fin n)) (u : π.Unitary) (u' : π'.Unitary)
    (w : AutomorphicTensorProduct.WBC h {AutomorphicTensorProduct.cf π hn} {AutomorphicTensorProduct.cf π' hn}) (P : Ideal Zb) (hP : P.IsMaximal) :
    AutomorphicRepresentationsGL.Cusp.par (pt K' P hP) π' = AutomorphicRepresentationsGL.resP (pt K P hP) (pt K' P hP) 1 (AutomorphicRepresentationsGL.Cusp.par (pt K P hP) π) := by
  have ov : WeilDeligneTheory.Ov (pt K P hP) (pt K' P hP) 1 := ⟨h, one_mem _, by simp [WeilDeligneTheory.ptP]⟩
  have R := ((CyclicBaseChange.Top.o3.X2' K K' h (Or.inr cK) (Or.inr cK') {AutomorphicTensorProduct.cf π hn} {AutomorphicTensorProduct.cf π' hn}
    (fun x hx => by rw [Multiset.mem_singleton.1 hx]; exact u)
    (fun x hx => by rw [Multiset.mem_singleton.1 hx]; exact u')).1 w) P hP
  have R' : WeilDeligneTheory.chP (pt K' P hP) (Cusp.par (pt K' P hP) π') =
      WeilDeligneTheory.chP (pt K' P hP) (AutomorphicRepresentationsGL.resP (pt K P hP) (pt K' P hP) 1 (Cusp.par (pt K P hP) π)) := by
    rw [LocalLanglandsCorrespondence.ParameterRestrictionInduction₂.paramChar_restrict_of_over ov]
    have e1 : (({AutomorphicTensorProduct.cf π' hn} : AutomorphicTensorProduct.Isob K').bind fun ρ => Cusp.par (pt K' P hP) ρ.f) = Cusp.par (pt K' P hP) π' :=
      Multiset.singleton_bind _ _
    have e2 : (({AutomorphicTensorProduct.cf π hn} : AutomorphicTensorProduct.Isob K).bind fun ρ => Cusp.par (pt K P hP) ρ.f) = Cusp.par (pt K P hP) π :=
      Multiset.singleton_bind _ _
    have R2 := R
    unfold LocalLanglandsCorrespondence.wI LocalLanglandsCorrespondence.parI at R2
    exact e1 ▸ e2 ▸ R2
  have S := (((CyclicBaseChange.Top.o2.recS LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal) (pt K' P hP)).2 _ _).1.1 R'
  exact (CyclicBaseChange.Top.o2.smF LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal).1 _ _ _ (LocalHarmonicAnalysis.cuspidal_exponents_small LocalCoefficients.wlf (LocalCoefficients.Det.locP LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal) LocalHarmonicAnalysis.locAll.1 (pt K' P hP) n π' hn u')
    (small_restrict_parameter 1 (LocalHarmonicAnalysis.cuspidal_exponents_small LocalCoefficients.wlf (LocalCoefficients.Det.locP LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal) LocalHarmonicAnalysis.locAll.1 (pt K P hP) n π hn u)) S

end ParameterRestrictionEquality
end AutomorphyLifting.MonodromyCompatibility
end
end
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement Polynomial
open AutomorphicRepresentationsGL (Cusp)
noncomputable section
namespace AutomorphyLifting.MonodromyCompatibility
open AutomorphyLifting.E AutomorphyLifting.X AutomorphyLifting.Y
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HarrisFields Fil HasCongruentHeckePolynomials GaloisPatchingTheorem

theorem baseChangePreservesJordanType_holds : TotallyRealIwahoriBaseChange.BaseChangePreservesJordanType := by
  intro n K K' _ _ π π' n0 fd t u u' bc P hP
  obtain ⟨h, hn, w⟩ := bc
  have fd' : Fd K' := (AutomorphicTensorProduct.TensorProductFromCohomology.lifting_auxiliary_third_holds n K K' π π' fd t u u' ⟨h, hn, w⟩).1
  obtain ⟨cK, -⟩ := PolarisedDeformation.fd_cm K fd
  obtain ⟨cK', -⟩ := PolarisedDeformation.fd_cm K' fd'
  have ov : WeilDeligneTheory.Ov (pt K P hP) (pt K' P hP) 1 := ⟨h, one_mem _, by simp [WeilDeligneTheory.ptP]⟩
  have hT : recT π P hP = SymmetricPowerDeduction.Loc.shift ((1 - (n : ℝ)) / 2) (AutomorphicRepresentationsGL.Cusp.par (pt K P hP) π) :=
    (LocalCoefficients.Det.parOps LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal n (pt K P hP) π).2.2.2.1
  have hT' : recT π' P hP = SymmetricPowerDeduction.Loc.shift ((1 - (n : ℝ)) / 2) (AutomorphicRepresentationsGL.Cusp.par (pt K' P hP) π') :=
    (LocalCoefficients.Det.parOps LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal n (pt K' P hP) π').2.2.2.1
  rw [hT, hT', TotallyRealIwahoriBaseChange.parameterJordanType_shift, TotallyRealIwahoriBaseChange.parameterJordanType_shift, ParameterRestrictionEquality.par_eq cK cK' h hn π π' u u' w P hP]
  exact TotallyRealIwahoriBaseChange.parameterJordanType_restrict ov _

end AutomorphyLifting.MonodromyCompatibility
end
end
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement Polynomial
open AutomorphicRepresentationsGL (Cusp)
noncomputable section
namespace AutomorphyLifting.MonodromyCompatibility

theorem iwahoriBaseChange_of_baseChangePreservesJordanType (hRec : TotallyRealIwahoriBaseChange.BaseChangePreservesJordanType) : BcJ :=
  TotallyRealIwahoriBaseChange.iwahoriBaseChange_of_potentiallyIwahoriLevel AutomorphyLifting.potentiallyIwahoriLevel_holds AutomorphicTensorProduct.TensorProductFromCohomology.fieldConstructions_unconditional PolarisedDeformation.H.imUp AutomorphyLifting.E.at' AutomorphicTensorProduct.TensorProductFromCohomology.lifting_auxiliary_third_holds hRec

theorem baseChangeTotallyRealIwahori_holds : BaseChangeTotallyRealIwahori :=
  TotallyRealIwahoriBaseChange.baseChangeTotallyRealIwahori_of_potentiallyIwahori AutomorphyLifting.Y.upTMain TotallyRealFunctoriality.v4 AutomorphyLifting.potentiallyIwahoriLevel_holds AutomorphicTensorProduct.TensorProductFromCohomology.fieldConstructions_unconditional PolarisedDeformation.H.imUp AutomorphyLifting.E.at' AutomorphicTensorProduct.TensorProductFromCohomology.lifting_auxiliary_third_holds AutomorphicTensorProduct.TensorProductFromCohomology.global_property_holds

end AutomorphyLifting.MonodromyCompatibility
end
end
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement Polynomial
open AutomorphicRepresentationsGL (Cusp)
noncomputable section
namespace AutomorphyLifting.MonodromyCompatibility
theorem jordanTypeCM_of_baseChangePreservesJordanType (hRec : TotallyRealIwahoriBaseChange.BaseChangePreservesJordanType) : JtX :=
  jordanTypeCM_of_exactMonodromy AutomorphyLifting.Y.monoXMain comb galoisJordanTypeDominance_holds galUp automorphicJordanTypeIwahori_holds (iwahoriBaseChange_of_baseChangePreservesJordanType hRec)
theorem orthogonalMonodromyRankThree_holds : OrthogonalMonodromyRankThree := OrthogonalMonodromyRank.orthogonalMonodromyRankThree_of_dominance galoisJordanTypeDominance_holds (SelfDualFormSymmetry.sdJ BaseChangeAndInduction.Main.glob)
end AutomorphyLifting.MonodromyCompatibility
end
end
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement Polynomial
open AutomorphicRepresentationsGL (Cusp)
noncomputable section
namespace AutomorphyLifting.MonodromyCompatibility
theorem jordanTypeTotallyReal_holds : JordanTypeTotallyReal := jordanTypeTotallyReal_of_baseChange AutomorphyLifting.Y.monoXMain comb galoisJordanTypeDominance_holds galUp automorphicJordanTypeIwahori_holds baseChangeTotallyRealIwahori_holds
theorem localGlobalRankThreeTotallyReal_of_localGlobal (h1 : AutomorphyLifting.TrivialMonodromyCompatibility.LocalGlobalTrivialMonodromyTotallyReal) (hF : FrobeniusCompatibilitySpecialRankThree) : LocalGlobalRankThreeTotallyReal := localGlobalRankThreeTotallyReal_of_jordanType h1 galoisJordanTypeDominance_holds jordanTypeTotallyReal_holds orthogonalMonodromyRankThree_holds hF
end AutomorphyLifting.MonodromyCompatibility
end
end
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement Polynomial
open AutomorphicRepresentationsGL (Cusp)
noncomputable section
namespace AutomorphyLifting.MonodromyCompatibility
theorem jtX : JtX := jordanTypeCM_of_baseChangePreservesJordanType baseChangePreservesJordanType_holds
end AutomorphyLifting.MonodromyCompatibility
end
end
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement Polynomial
open AutomorphicRepresentationsGL (Cusp)
noncomputable section
namespace AutomorphyLifting.MonodromyCompatibility
open AutomorphyLifting.E AutomorphyLifting.X AutomorphyLifting.Y
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HarrisFields Fil HasCongruentHeckePolynomials GaloisPatchingTheorem
namespace GaloisSquareCharacter
theorem nrm_sq (x : WeilDeligneTheory.Pt) (u : ℝ) (g : G) :
    WeilDeligneTheory.nrm x.k x.P u g ^ 2 = WeilDeligneTheory.nrm x.k x.P ((2 * u : ℝ)) g := by
  rw [nrm_eq, nrm_eq, ← Complex.ofReal_pow, rpow_pow]; congr 2; push_cast; ring
theorem sq_one {x : WeilDeligneTheory.Pt} (b : WeilDeligneTheory.BoundedIrreducibleWeilCharacter x.k x.P) (hb : ⌊(b.1 1).re⌋₊ = 1)
    (hd : WeilDeligneTheory.mk0 x.k x.P (fun g => b.1 g⁻¹) = b) : ∀ g ∈ x.W, b.1 g ^ 2 = 1 := by
  intro g hg
  obtain ⟨f, hf1, hfb⟩ := char_one b hb
  have hB : ∀ g (hg : g ∈ x.W), b.1 g = f ⟨g, hg⟩ := fun g hg => by rw [hfb]; simp [WeilDeligneTheory.subgroupExtendByZero₃, hg]
  unfold WeilDeligneTheory.mk0 at hd
  by_cases hI : WeilDeligneTheory.IsIrr x.k x.P (fun g => b.1 g⁻¹)
  · simp only [hI, ↓reduceDIte] at hd
    have e : b.1 g⁻¹ = b.1 g := congrArg (fun c : WeilDeligneTheory.BoundedIrreducibleWeilCharacter x.k x.P => c.1 g) hd
    have hm : f ⟨g, hg⟩ * f ⟨g⁻¹, inv_mem hg⟩ = 1 := by
      rw [← map_mul]; convert map_one f; exact Subtype.ext (mul_inv_cancel g)
    rw [← hB g hg, ← hB _ (inv_mem hg), e] at hm
    rw [sq]; exact hm
  · simp only [hI, ↓reduceDIte] at hd
    have e : (WeilDeligneTheory.trivialIrreducibleWeilCharacter x.k x.P).1 g = b.1 g := congrArg (fun c : WeilDeligneTheory.BoundedIrreducibleWeilCharacter x.k x.P => c.1 g) hd
    rw [← e]; simp [WeilDeligneTheory.trivialIrreducibleWeilCharacter, WeilDeligneTheory.triv, WeilDeligneTheory.subgroupExtendByZero₃, hg]
theorem autSq : AutSq := by
  intro π hR P hP b v hb hpar
  have hO := LocalCoefficients.Det.parOps LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal 3 (π.pt P hP) π.π
  have hT := LocalCoefficients.Det.parT_eq_shift_par LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal π P hP
  have hp : π.par P hP = {((b, 2), v + 1)} := by
    have : π.par P hP = SymmetricPowerDeduction.Loc.shift 1 (π.normalizedTwistParameter P hP) := by
      rw [hT]; simp only [SymmetricPowerDeduction.Loc.shift, Multiset.map_map, Function.comp_def]; norm_num
    rw [this, hpar]; rfl
  have hd : π.par P hP = SymmetricPowerDeduction.Loc.dualP (π.par P hP) := by
    have h := hO.1
    have e := hR.2.2
    unfold AutomorphicRepresentationsGL.FC.par AutomorphicRepresentationsGL.FC.loc
    unfold AutomorphicRepresentationsGL.Cusp.par at h
    first | (erw [e] at h; exact h) | (simp only [e] at h; exact h)
  rw [hp] at hd
  have h3 : ({((b, 2), v + 1)} : Multiset ((WeilDeligneTheory.locOf (π.pt P hP)).Irr × ℝ)) =
      {((WeilDeligneTheory.locOf (π.pt P hP)).dual (b, 2), -(v + 1))} := hd
  have h4 := congrArg (fun c => c.1.1) (Multiset.singleton_inj.1 h3)
  have h1 : b = WeilDeligneTheory.mk0 _ _ (fun g => b.1 g⁻¹) := h4
  refine ⟨2 * v, fun g hg => ?_⟩
  rw [mul_pow, sq_one b hb h1.symm g hg, one_mul, nrm_sq]
end GaloisSquareCharacter
end AutomorphyLifting.MonodromyCompatibility
end
end
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement Polynomial
open AutomorphicRepresentationsGL (Cusp)
noncomputable section
namespace AutomorphyLifting.MonodromyCompatibility
open AutomorphyLifting.E AutomorphyLifting.X AutomorphyLifting.Y
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HarrisFields Fil HasCongruentHeckePolynomials GaloisPatchingTheorem
namespace GaloisSquareCharacter
theorem tr_pow {E : Type} [Field E] {n : ℕ} (ρ N : Matrix (Fin n) (Fin n) E) (c : E)
    (h : ρ * N = c • (N * ρ)) (i : ℕ) : ρ * N ^ i = c ^ i • (N ^ i * ρ) := by
  induction i with
  | zero => simp
  | succ i ih =>
    calc ρ * N ^ (i + 1) = (ρ * N ^ i) * N := by rw [pow_succ, mul_assoc]
      _ = c ^ i • (N ^ i * (ρ * N)) := by rw [ih, smul_mul_assoc, mul_assoc]
      _ = c ^ (i + 1) • (N ^ (i + 1) * ρ) := by
        rw [h, mul_smul_comm, smul_smul, ← mul_assoc, ← pow_succ, ← pow_succ]
theorem tr_zero {E : Type} [Field E] {n : ℕ} (ρ N : Matrix (Fin n) (Fin n) E) (c : E)
    (h : ρ * N = c • (N * ρ)) {i : ℕ} (hc : c ^ i ≠ 1) : (ρ * N ^ i).trace = 0 := by
  have e : (ρ * N ^ i).trace = c ^ i * (ρ * N ^ i).trace := by
    conv_lhs => rw [tr_pow ρ N c h i]
    rw [Matrix.trace_smul, smul_eq_mul, Matrix.trace_mul_comm (N ^ i) ρ]
  have : (1 - c ^ i) * (ρ * N ^ i).trace = 0 := by rw [sub_mul, one_mul, ← e, sub_self]
  exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 (Ne.symm hc))
theorem tr_exp {E : Type} [Field E] [CharZero E] {n : ℕ} (ρ N : Matrix (Fin n) (Fin n) E) (c : E)
    (h : ρ * N = c • (N * ρ)) (hc : ∀ i, 1 ≤ i → c ^ i ≠ 1) (hN : IsNilpotent N) (s : E) :
    (ρ * IsNilpotent.exp (s • N)).trace = ρ.trace := by
  obtain ⟨k, hk⟩ := hN
  have hk' : (s • N) ^ (k + 1) = 0 := by rw [_root_.smul_pow, pow_succ N, hk, zero_mul, smul_zero]
  rw [IsNilpotent.exp_eq_sum hk', Finset.mul_sum, Matrix.trace_sum, Finset.sum_range_succ']
  have z : ∀ i ∈ Finset.range k, (ρ * (((i + 1).factorial : ℚ)⁻¹ • (s • N) ^ (i + 1))).trace = 0 := by
    intro i _
    rw [_root_.smul_pow, Matrix.mul_smul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul,
      tr_zero ρ N c h (hc (i + 1) (by omega)), smul_zero, smul_zero]
  rw [Finset.sum_eq_zero z, zero_add]
  simp
theorem tr_wd {l n : ℕ} [Fact l.Prime] (x : WeilDeligneTheory.Pt) (r : Rep n (Ol l)) (hrep : IsRep x.D r)
    (hl : (l : Zb) ∉ x.P) {w : G} (hw : w ∈ x.W) (hd : WeilDeligneTheory.deg x.k x.P w ≠ 0) :
    (gen r w).val.trace = ((WeilDeligneTheory.wd x.k x.P fun g => (gen r g).val).ρ ⟨w, hw⟩).trace := by
  haveI := x.max
  have hW : WeilDeligneTheory.T.Weil := WeilDeligneTheory.monodromy_and_kummer_and_steinberg.1
  obtain ⟨F, t, hF, -, hwd⟩ := AutomorphicRepresentationsGL.Wf.wd_spec hl (AutomorphicRepresentationsGL.Wf.isRep_genericFibre_of_isRep hrep)
  set V := WeilDeligneTheory.wd x.k x.P fun g => (gen r g).val
  have hF1 : F⁻¹ ∈ x.W := Subgroup.subset_closure hF
  have hF2 : F ∈ x.W := by simpa using inv_mem hF1
  have dF1 : WeilDeligneTheory.deg x.k x.P F⁻¹ = 1 := ((hW.ker x _ hF1).2).2 hF
  have dF : WeilDeligneTheory.deg x.k x.P F = -1 := by
    have := hW.mul x _ hF1 _ hF2
    rw [inv_mul_cancel, dF1] at this
    have h1 : WeilDeligneTheory.deg x.k x.P 1 = 0 := ((hW.ker x 1 (one_mem _)).1).2 (one_mem _)
    omega
  set σ := F ^ WeilDeligneTheory.deg x.k x.P w * w with hσd
  have hFz : ∀ m : ℤ, F ^ m ∈ x.W := fun m => zpow_mem hF2 m
  have dz : ∀ m : ℕ, WeilDeligneTheory.deg x.k x.P (F ^ m) = -(m : ℤ) := by
    intro m
    induction m with
    | zero => simp only [pow_zero, Nat.cast_zero, neg_zero]; exact ((hW.ker x 1 (one_mem _)).1).2 (one_mem _)
    | succ m ih => rw [pow_succ, hW.mul x _ (pow_mem hF2 _) _ hF2, ih, dF]; push_cast; ring
  have dzz : ∀ m : ℤ, WeilDeligneTheory.deg x.k x.P (F ^ m) = -m := by
    intro m
    rcases Int.eq_nat_or_neg m with ⟨j, rfl | rfl⟩
    · rw [zpow_natCast, dz]
    · have := hW.mul x _ (hFz (-(j : ℤ))) _ (pow_mem hF2 j)
      rw [← zpow_natCast, ← zpow_add, neg_add_cancel, zpow_zero, zpow_natCast, dz] at this
      have h1 : WeilDeligneTheory.deg x.k x.P 1 = 0 := ((hW.ker x 1 (one_mem _)).1).2 (one_mem _)
      omega
  have hσW : σ ∈ x.W := mul_mem (hFz _) hw
  have dσ : WeilDeligneTheory.deg x.k x.P σ = 0 := by rw [hσd, hW.mul x _ (hFz _) _ hw, dzz]; ring
  have hσ : σ ∈ WeilDeligneTheory.LocalInertiaGroup x.k x.P := ((hW.ker x _ hσW).1).1 dσ
  have e := hwd (-WeilDeligneTheory.deg x.k x.P w) σ hσ ⟨w, hw⟩ (by
    show w = _
    rw [hσd, ← mul_assoc, ← zpow_add, neg_add_cancel, zpow_zero, one_mul])
  have e' : (gen r w).val = V.ρ ⟨w, hw⟩ * IsNilpotent.exp (t σ • V.N) := e
  rw [e']
  refine tr_exp _ _ _ (V.rel ⟨w, hw⟩) (fun i hi h => hd ?_) V.nil _
  rw [← zpow_natCast, ← zpow_mul] at h
  rcases mul_eq_zero.1 (WeilDeligneTheory.eq_zero_of_qq_zpow_eq_one h) with h | h
  · exact h
  · omega
end GaloisSquareCharacter
end AutomorphyLifting.MonodromyCompatibility
end
end
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement Polynomial
open AutomorphicRepresentationsGL (Cusp)
noncomputable section
namespace AutomorphyLifting.MonodromyCompatibility
open AutomorphyLifting.E AutomorphyLifting.X AutomorphyLifting.Y
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HarrisFields Fil HasCongruentHeckePolynomials GaloisPatchingTheorem
namespace GaloisSquareCharacter
theorem nrm_Y (x : WeilDeligneTheory.Pt) (e : ℝ) (g : G) : WeilDeligneTheory.nrm x.k x.P e g =
    ((((x.q : ℝ) ^ (WeilDeligneTheory.deg x.k x.P g : ℝ)) ^ e : ℝ) : ℂ) := by
  rw [nrm_eq, ← Real.rpow_mul (by positivity)]
theorem seg_Y (x : WeilDeligneTheory.Pt) (u : ℝ) (g : G) : WeilDeligneTheory.seg x 2 (u : ℂ) g =
    (((((x.q : ℝ) ^ (WeilDeligneTheory.deg x.k x.P g : ℝ)) ^ u) * (((x.q : ℝ) ^ (WeilDeligneTheory.deg x.k x.P g : ℝ)) + 1 +
      ((x.q : ℝ) ^ (WeilDeligneTheory.deg x.k x.P g : ℝ))⁻¹) : ℝ) : ℂ) := by
  have hY : 0 < (x.q : ℝ) ^ (WeilDeligneTheory.deg x.k x.P g : ℝ) := Real.rpow_pos_of_pos (by linarith [q_gt x]) _
  set Y := (x.q : ℝ) ^ (WeilDeligneTheory.deg x.k x.P g : ℝ)
  have : WeilDeligneTheory.seg x 2 (u : ℂ) g = ∑ i ∈ Finset.range 3, WeilDeligneTheory.nrm x.k x.P ((u + 1 - i : ℝ) : ℂ) g := by
    simp only [WeilDeligneTheory.seg, Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1; push_cast; ring
  rw [this]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, nrm_Y, zero_add]
  have e0 : Y ^ (u + 1 - ((0 : ℕ) : ℝ)) = Y ^ u * Y := by
    rw [Nat.cast_zero, sub_zero, Real.rpow_add hY, Real.rpow_one]
  have e1 : Y ^ (u + 1 - ((1 : ℕ) : ℝ)) = Y ^ u := by norm_num
  have e2 : Y ^ (u + 1 - ((2 : ℕ) : ℝ)) = Y ^ u * Y⁻¹ := by
    rw [show u + 1 - ((2 : ℕ) : ℝ) = u + (-1) by push_cast; ring, Real.rpow_add hY, Real.rpow_neg_one]
  rw [e0, e1, e2]; push_cast; ring
theorem alg (A M Y S : ℂ) (hA : A ≠ 0) (hM : M ≠ 0) (hS : S ≠ 0)
    (h : Y ^ 2 * (A * (M * S)) = A⁻¹ * (M⁻¹ * S)) : (A * M) ^ 2 = (Y ^ 2)⁻¹ := by
  have e : Y ^ 2 * (A * M) ^ 2 * S = S := by
    calc Y ^ 2 * (A * M) ^ 2 * S = (Y ^ 2 * (A * (M * S))) * (A * M) := by ring
      _ = (A⁻¹ * (M⁻¹ * S)) * (A * M) := by rw [h]
      _ = S := by field_simp
  have e2 : Y ^ 2 * (A * M) ^ 2 = 1 := by
    have := mul_right_cancel₀ hS (e.trans (one_mul S).symm)
    exact this
  exact eq_inv_of_mul_eq_one_right e2
theorem galSq_at {l : ℕ} [Fact l.Prime] (ι : Ql l ≃+* ℂ) (x : WeilDeligneTheory.Pt) (r : Rep 3 (Ol l)) (hrep : IsRep x.D r)
    (hlP : (l : Zb) ∉ x.P) (tri : ∀ g ∈ x.W, eps l g ^ (3 - 1) * (gen r g).val.trace = (gen r g⁻¹).val.trace)
    (a : WeilDeligneTheory.BoundedIrreducibleWeilCharacter x.k x.P) (u : ℝ) (da : ⌊(a.1 1).re⌋₊ = 1)
    (hpar : WeilDeligneTheory.wdPar x ι (fun g => (gen r g).val) = {((a, 2), u)}) :
    ∃ s : ℝ, ∀ g ∈ x.W, (a.1 g * WeilDeligneTheory.nrm x.k x.P u g) ^ 2 = WeilDeligneTheory.nrm x.k x.P s g := by
  have hW : WeilDeligneTheory.T.Weil := WeilDeligneTheory.monodromy_and_kummer_and_steinberg.1
  have hPF : WeilDeligneTheory.T.ParFacts := WeilDeligneTheory.monodromy_and_kummer_and_steinberg.2.2.2.2.1
  set V := WeilDeligneTheory.wd x.k x.P fun g => (gen r g).val
  have hch := hPF.chP x 3 (V.map ι.toRingHom)
  have hpar' : (V.map ι.toRingHom).par = {((a, 2), u)} := hpar
  rw [hpar'] at hch
  have hch' : WeilDeligneTheory.ch (V.map ι.toRingHom).ρ = a.1 * WeilDeligneTheory.seg x 2 u := by
    rw [← hch]
    show ((({((a, 2), u)} : Multiset ((WeilDeligneTheory.locOf x).Irr × ℝ)).map fun e => e.1.1.1 * WeilDeligneTheory.seg x e.1.2 e.2).sum) = _
    first | (erw [Multiset.map_singleton, Multiset.sum_singleton]) | simp
  obtain ⟨f, hf1, hfa⟩ := char_one a da
  have hA' : ∀ g (hg : g ∈ x.W), a.1 g = f ⟨g, hg⟩ := fun g hg => by rw [hfa]; simp [WeilDeligneTheory.subgroupExtendByZero₃, hg]
  have h1 : WeilDeligneTheory.deg x.k x.P 1 = 0 := ((hW.ker x 1 (one_mem _)).1).2 (one_mem _)
  have dinv : ∀ w ∈ x.W, WeilDeligneTheory.deg x.k x.P w⁻¹ = -WeilDeligneTheory.deg x.k x.P w := fun w hw => by
    have := hW.mul x _ (inv_mem hw) _ hw
    rw [inv_mul_cancel, h1] at this; omega
  have hQ : (0 : ℝ) < x.q := by linarith [q_gt x]
  have key : ∀ w (hw : w ∈ x.W), WeilDeligneTheory.deg x.k x.P w ≠ 0 →
      ι (gen r w).val.trace = a.1 w * WeilDeligneTheory.seg x 2 u w := by
    intro w hw hd
    rw [tr_wd x r hrep hlP hw hd]
    have := congrFun hch' w
    simp only [Pi.mul_apply, WeilDeligneTheory.ch, WeilDeligneTheory.subgroupExtendByZero₃, dif_pos hw] at this
    rw [← this]
    simp [WeilDeligneTheory.WeilDeligneRep₂.map, Matrix.trace, map_sum]
    rfl
  have C : ∀ w (hw : w ∈ x.W), WeilDeligneTheory.deg x.k x.P w ≠ 0 →
      (a.1 w * WeilDeligneTheory.nrm x.k x.P u w) ^ 2 = WeilDeligneTheory.nrm x.k x.P ((-2 : ℝ)) w := by
    intro w hw hd
    have e := congrArg ι (tri w hw)
    rw [map_mul, map_pow, AutomorphicRepresentationsGL.La.eps_W x hlP hw, key w hw hd,
      key w⁻¹ (inv_mem hw) (by rw [dinv w hw]; omega), map_zpow₀, map_natCast] at e
    have ai : a.1 w⁻¹ = (a.1 w)⁻¹ := by
      rw [hA' _ (inv_mem hw), hA' w hw]
      apply eq_inv_of_mul_eq_one_left
      rw [← map_mul]
      convert map_one f; exact Subtype.ext (inv_mul_cancel w)
    rw [ai, seg_Y, seg_Y, dinv w hw] at e
    rw [nrm_Y, nrm_Y]
    set d := WeilDeligneTheory.deg x.k x.P w
    have hY : 0 < (x.q : ℝ) ^ (d : ℝ) := Real.rpow_pos_of_pos hQ _
    set Y := (x.q : ℝ) ^ (d : ℝ) with hYd
    have eY : (x.q : ℝ) ^ ((-d : ℤ) : ℝ) = Y⁻¹ := by rw [Int.cast_neg, Real.rpow_neg hQ.le]
    have eZ : ((x.q : ℂ) ^ d) = ((Y : ℝ) : ℂ) := by
      rw [hYd, Real.rpow_intCast]; push_cast; rfl
    rw [eY, eZ, Real.inv_rpow hY.le, inv_inv] at e
    have hYu : 0 < Y ^ u := Real.rpow_pos_of_pos hY _
    have hS : (0 : ℝ) < Y + 1 + Y⁻¹ := by have := inv_pos.2 hY; linarith
    have hA0 : a.1 w ≠ 0 := by rw [hA' w hw]; intro h0; have := hf1 ⟨w, hw⟩; rw [h0, norm_zero] at this; simp at this
    have hfin := alg (a.1 w) ((Y ^ u : ℝ) : ℂ) ((Y : ℝ) : ℂ) (((Y + 1 + Y⁻¹ : ℝ)) : ℂ) hA0
      (by exact_mod_cast hYu.ne') (by exact_mod_cast hS.ne') (by
        have e' := e
        push_cast at e' ⊢
        rw [e']; ring)
    rw [hfin, Real.rpow_neg hY.le, Real.rpow_two]; push_cast; rfl
  refine ⟨-2, fun w hw => ?_⟩
  by_cases hd : WeilDeligneTheory.deg x.k x.P w = 0
  · obtain ⟨hΦ, hdΦ, -⟩ := hW.phi x
    have hΦw : WeilDeligneTheory.Phi x.k x.P * w ∈ x.W := mul_mem hΦ hw
    have d2 : WeilDeligneTheory.deg x.k x.P (WeilDeligneTheory.Phi x.k x.P * w) ≠ 0 := by rw [hW.mul x _ hΦ _ hw, hdΦ, hd]; norm_num
    have c1 := C _ hΦw d2
    have c2 := C _ hΦ (by rw [hdΦ]; norm_num)
    have am : a.1 (WeilDeligneTheory.Phi x.k x.P * w) = a.1 (WeilDeligneTheory.Phi x.k x.P) * a.1 w := by
      rw [hA' _ hΦw, hA' _ hΦ, hA' _ hw, ← map_mul]; rfl
    have nm : ∀ e : ℝ, WeilDeligneTheory.nrm x.k x.P e (WeilDeligneTheory.Phi x.k x.P * w) = WeilDeligneTheory.nrm x.k x.P e (WeilDeligneTheory.Phi x.k x.P) * WeilDeligneTheory.nrm x.k x.P e w := by
      intro e; rw [nrm_eq, nrm_eq, nrm_eq, hW.mul x _ hΦ _ hw]; push_cast
      rw [← Complex.ofReal_mul, ← Real.rpow_add hQ]; congr 2; ring
    rw [am, nm, nm] at c1
    have hN : WeilDeligneTheory.nrm x.k x.P ((-2 : ℝ)) (WeilDeligneTheory.Phi x.k x.P) ≠ 0 := by
      rw [nrm_eq]; exact Complex.ofReal_ne_zero.2 (Real.rpow_pos_of_pos hQ _).ne'
    rw [← c2] at hN c1
    have : (a.1 (WeilDeligneTheory.Phi x.k x.P) * WeilDeligneTheory.nrm x.k x.P (↑u) (WeilDeligneTheory.Phi x.k x.P)) ^ 2 *
        (a.1 w * WeilDeligneTheory.nrm x.k x.P (↑u) w) ^ 2 =
        (a.1 (WeilDeligneTheory.Phi x.k x.P) * WeilDeligneTheory.nrm x.k x.P (↑u) (WeilDeligneTheory.Phi x.k x.P)) ^ 2 * WeilDeligneTheory.nrm x.k x.P ((-2 : ℝ)) w := by
      rw [← c1]; ring
    exact mul_left_cancel₀ hN this
  · exact C w hw hd
theorem galSq : GalSq := by
  intro l _ ι π r hR hA hB P hP hlP a u da hpar
  have hW : WeilDeligneTheory.T.Weil := WeilDeligneTheory.monodromy_and_kummer_and_steinberg.1
  have tri := SelfDualTraceIdentity.tr_self BaseChangeAndInduction.Main.glob (K := π.k) (a := π.π) (by norm_num : 0 < 3) hR.2.2 hA.1
  exact galSq_at ι (π.pt P hP) r (hA.1.1.mono fun g hg => (Subgroup.mem_inf.1 hg).2) hlP
    (fun g hg => tri g (Subgroup.mem_inf.1 ((hW.le _).2 hg)).2) a u da hpar
end GaloisSquareCharacter
end AutomorphyLifting.MonodromyCompatibility
end
end
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement Polynomial
open AutomorphicRepresentationsGL (Cusp)
noncomputable section
namespace AutomorphyLifting.MonodromyCompatibility
open AutomorphyLifting.E AutomorphyLifting.X AutomorphyLifting.Y
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HarrisFields Fil HasCongruentHeckePolynomials GaloisPatchingTheorem
theorem frobeniusCompatibilitySpecialRankThree_of_det_eq (hD : GaloisSquareCharacter.DetEq) : FrobeniusCompatibilitySpecialRankThree := frobeniusCompatibilitySpecialRankThree_of_squares hD GaloisSquareCharacter.galSq GaloisSquareCharacter.autSq
end AutomorphyLifting.MonodromyCompatibility
end
end
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement Polynomial
open AutomorphicRepresentationsGL (Cusp)
noncomputable section
namespace AutomorphyLifting.MonodromyCompatibility
theorem localGlobalRankThreeTotallyReal_of_frobenius (hF : FrobeniusCompatibilitySpecialRankThree) : LocalGlobalRankThreeTotallyReal := localGlobalRankThreeTotallyReal_of_localGlobal AutomorphyLifting.TrivialMonodromyCompatibility.localGlobalTotallyReal_holds hF
end AutomorphyLifting.MonodromyCompatibility
end
end
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement Polynomial
open AutomorphicRepresentationsGL (Cusp)
noncomputable section
namespace AutomorphyLifting.MonodromyCompatibility
theorem frobeniusCompatibilitySpecialRankThree_holds : FrobeniusCompatibilitySpecialRankThree := frobeniusCompatibilitySpecialRankThree_of_det_eq detEq
theorem ne3 : LocalGlobalRankThreeTotallyReal := localGlobalRankThreeTotallyReal_of_frobenius frobeniusCompatibilitySpecialRankThree_holds
end AutomorphyLifting.MonodromyCompatibility
end
end
section

namespace AutomorphyLifting.LiftingStatements
theorem restated_lifting_theorems_hold : AutomorphyLiftingRestated.LiftG ∧ AutomorphyLiftingRestated.LiftB := automorphyLiftingRestated_of_lift lift
theorem weight_and_monodromy_lifting_hold : AutomorphyLiftingTheorems.LiftW ∧ AutomorphyLiftingTheorems.LiftM := automorphy_statement_transfer automorphyLiftingWeightAndMonodromy_holds
end AutomorphyLifting.LiftingStatements
end
section

end
