import Gln.Functoriality.SmallRank.Statements.Ramanujan.Temperedness
import Gln.Functoriality.SmallRank.AutomorphicForms.Temperedness.CommutingEndomorphismGrowth
import Gln.Functoriality.SmallRank.Statements.CMFields.TensorSymmetricPowers
import Gln.Functoriality.SmallRank.GaloisRepresentations.Automorphy.QuadraticDescent
import Gln.Functoriality.SmallRank.AutomorphicForms.TensorProduct.LocalFactorsOnClasses
import Gln.Functoriality.SmallRank.RealGroups.UnitaryExponents.PartialSums
import Gln.Functoriality.SmallRank.LFunctions.AutomorphicLFunctions.AlgebraicProperties
import Gln.Functoriality.SmallRank.RealGroups.LanglandsClassification.Main
section
open NumberField IsDedekindDomain Filter
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace CyclicBaseChange
section
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct
def Adj : Prop := ∀ (F K : Fld) [NumberField F] [NumberField K] (h : F ≤ K) (A C : Isob F) (A' B : Isob K), AutomorphicTensorProduct.Unit A → AutomorphicTensorProduct.Unit C →
  AutomorphicTensorProduct.Unit A' → AutomorphicTensorProduct.Unit B → WBC h A A' → IsWeakAutomorphicInduction h B C → ipI C A = ipI B A'
def ResInd : Prop := ∀ (F K : Fld) [NumberField F] [NumberField K] (g : GalOver F K) (C : Isob F) (B C' : Isob K), AutomorphicTensorProduct.Unit B →
  AutomorphicTensorProduct.Unit C → AutomorphicTensorProduct.Unit C' → IsWeakAutomorphicInduction g.1 B C → WBC g.1 C C' → ∀ ρ ∈ C', ∃ b ∈ B, ρ.rk = b.rk
def TotallyRealGaloisClosure : Prop := ∀ (F K : Fld) [NumberField F] [NumberField K] [IsTotallyReal K], F ≤ K →
  ∃ (L : Fld) (_ : NumberField L), IsTotallyReal L ∧ K ≤ L ∧ GalOver F L
def BcF : Prop := ∀ (F K : Fld) [NumberField F] [NumberField K] (h : F ≤ K),
  (∀ (A : Isob F) (A' : Isob K), WBC h A A' → rank A' = rank A) ∧
  (∀ (A B : Isob F) (A' B' : Isob K), WBC h A A' → WBC h B B' → WBC h (A + B) (A' + B')) ∧
  (∀ (A : Isob F) (A' : Isob K), AutomorphicTensorProduct.Unit A → AutomorphicTensorProduct.Unit A' → WBC h A A' → WBC h (dualI A) (dualI A')) ∧
  ∀ (L : Fld) [NumberField L] (h' : K ≤ L) (A : Isob F) (A' : Isob K) (A'' : Isob L), WBC h A A' → WBC h' A' A'' →
    WBC (h.trans h') A A''
def InfinitesimalCharacterBaseChange₂ : Prop := (∀ (F K : Fld) [NumberField F] [IsTotallyReal F] [NumberField K] [IsTotallyReal K] (h : F ≤ K) (A : Isob F)
    (A' : Isob K), AutomorphicTensorProduct.Unit A → AutomorphicTensorProduct.Unit A' → WBC h A A' → ∀ φ, isobaricInfinitesimalCharacter A' φ = isobaricInfinitesimalCharacter A (φ.comp (incl h))) ∧
  ∀ (K : Fld) [NumberField K] [IsTotallyReal K] (b : CF K), b.f.Unitary → b.rk = 1 → ∀ φ, ∀ z ∈ b.f.inf φ, z.re = 0
def One : Prop := ∀ (F K : Fld) [NumberField F] [IsTotallyReal F] [NumberField K] [IsTotallyReal K] (h : F ≤ K) (a : CF F)
  (A' : Isob K), a.f.Unitary → a.rk.Prime → (∃ φ, ∃ z ∈ a.f.inf φ, z.re ≠ 0) → AutomorphicTensorProduct.Unit A' → WBC h {a} A' → A'.card = 1
def OneOf : Prop := BaseChangeAndInduction.UnitaryIsobaricStrongMultiplicityOne → TotallyRealFunctoriality.WeakInductionRealOrCM → TotallyRealFunctoriality.WeakBaseChangeRealOrCM → Adj → ResInd → TotallyRealGaloisClosure → BcF → InfinitesimalCharacterBaseChange₂ → One
def ExactCuspidalBaseChange : Prop := ∀ (F K : Fld) [NumberField F] [IsTotallyReal F] [NumberField K] [IsTotallyReal K] (h : F ≤ K) (π : UC F),
  π.1.1.Prime → (∃ φ, ∃ z ∈ π.1.2.inf φ, z.re ≠ 0) → ∃ π' : UC K, π'.1.1 = π.1.1 ∧ WBC h {TotallyRealFunctoriality.ofUnitaryCusp π} {TotallyRealFunctoriality.ofUnitaryCusp π'} ∧
    TotallyRealAndCMFunctoriality.IsRes h (TotallyRealAndCMFunctoriality.cuspidalLocalParameters π) (TotallyRealAndCMFunctoriality.cuspidalLocalParameters π')
def PrimeRankAutomorphicBaseChange : Prop := ∀ (m : ℕ) (F K : Fld) [NumberField F] [IsTotallyReal F] [NumberField K] [IsTotallyReal K] (h : F ≤ K)
  (τ : Cusp F (Fin m)) (hm : m.Prime), τ.IsRegularAlgebraic → τ.dual = τ → ∃ τK : Cusp K (Fin m), τK.IsRegularAlgebraic ∧ τK.dual = τK ∧
    WBC h {cf τ hm.pos} {cf τK hm.pos} ∧ ∀ (u : τ.Unitary), ∃ u' : τK.Unitary,
      TotallyRealAndCMFunctoriality.IsRes h (TotallyRealAndCMFunctoriality.cuspidalLocalParameters ⟨⟨m, τ⟩, hm.pos, u⟩) (TotallyRealAndCMFunctoriality.cuspidalLocalParameters ⟨⟨m, τK⟩, hm.pos, u'⟩)
end
section
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open RamanujanSelberg
open CharactersWithLocalConditions (Fld)
def R6c (F : Type) [Field F] [NumberField F] (K : Type) [Field K] [NumberField K] [Algebra F K] : Prop := ∀ π : UC F,
  π.1.1.Prime → (∃ τ, ∃ z ∈ inf π τ, z.re ≠ 0) → ∃ π' : UC K, π'.1.1 = π.1.1 ∧
  (∀ w : Pl K, sph π (w.under (𝓞 F)) → sph π' w ∧ sat π' w = (sat π (w.under (𝓞 F))).map (· ^ w.asIdeal.inertiaDeg (𝓞 F))) ∧
  ∀ τ : K →+* ℂ, inf π' τ = inf π (τ.comp (algebraMap F K))
def BaseChangeTransferStatement : Prop := UnramifiedParameterSatakeMatch → IsobaricParameterSatakeMatch → UnramifiedParameterRestriction₂ → ExactCuspidalBaseChange → ∀ (F K : Fld) [NumberField F] [IsTotallyReal F] [NumberField K] [IsTotallyReal K]
  [Algebra F K], Inc F K → R6c F K
def CuspidalBaseChangeConclusion : Prop := Tr → Mod → DnF → Up → (∀ (F K : Fld) [NumberField F] [IsTotallyReal F] [NumberField K] [IsTotallyReal K]
  [Algebra F K], Inc F K → R6c F K) → BaseChangeCuspidalPrimeRank
end
end CyclicBaseChange
end
end
section
open NumberField IsDedekindDomain Filter
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace CyclicBaseChange
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct
namespace UnitaryDualIsobaric
theorem ex_re {F : Fld} [NumberField F] {m : ℕ} (hm : 2 ≤ m) (τ : Cusp F (Fin m)) (ra : τ.IsRegularAlgebraic) :
    ∃ φ, ∃ z ∈ τ.inf φ, z.re ≠ 0 := by
  obtain ⟨a, ha⟩ := ra
  obtain ⟨φ⟩ : Nonempty (F →+* ℂ) := inferInstance
  let i0 : Fin m := ⟨0, by omega⟩
  let i1 : Fin m := ⟨1, by omega⟩
  have hle : a φ i1 ≤ a φ i0 := (ha φ).1 (by simp [i0, i1, Fin.le_def])
  by_contra hc
  push Not at hc
  have mem : ∀ i, -((a φ i : ℂ) + rhoB m i) ∈ τ.inf φ := fun i => by
    rw [(ha φ).2]
    exact Multiset.mem_map.2 ⟨i, Finset.mem_univ_val i, rfl⟩
  have h0 := hc φ _ (mem i0)
  have h1 := hc φ _ (mem i1)
  have key : -((a φ i1 : ℂ) + rhoB m i1) - -((a φ i0 : ℂ) + rhoB m i0) = ((a φ i0 - a φ i1 + 1 : ℤ) : ℂ) := by
    simp [rhoB, i0, i1]
    ring
  have := congrArg Complex.re key
  rw [Complex.sub_re, h0, h1, sub_zero, Complex.intCast_re] at this
  have h2 : a φ i0 - a φ i1 + 1 = 0 := by exact_mod_cast this.symm
  omega
theorem dual_singleton_cuspForm {k : Fld} [NumberField k] {n : ℕ} (τ : Cusp k (Fin n)) (p : 0 < n) :
    dualI ({cf τ p} : AutomorphicTensorProduct.Isob k) = {cf τ.dual p} := Multiset.map_singleton _ _
theorem infinitesimalChar_singleton_cuspForm {k : Fld} [NumberField k] {n : ℕ} (τ : Cusp k (Fin n)) (p : 0 < n) (φ : k →+* ℂ) :
    isobaricInfinitesimalCharacter ({cf τ p} : AutomorphicTensorProduct.Isob k) φ = τ.inf φ := Multiset.singleton_bind _ _
theorem dual_of {k : Fld} [NumberField k] {n : ℕ} {τ : Cusp k (Fin n)} {p : 0 < n}
    (e : ({cf τ.dual p} : AutomorphicTensorProduct.Isob k) = {cf τ p}) : τ.dual = τ := by
  have := Multiset.singleton_inj.1 e
  have := congrArg Subtype.val this
  exact eq_of_heq (Sigma.mk.inj this).2
theorem unit_dual {k : Fld} [NumberField k] {n : ℕ} {τ : Cusp k (Fin n)} (u : τ.Unitary) : τ.dual.Unitary :=
  u.elim fun s h => ⟨-s, by simp [h.1], τ.cen_dual h.2⟩
theorem unit_one {k : Fld} [NumberField k] {n : ℕ} {τ : Cusp k (Fin n)} {p : 0 < n} (u : τ.Unitary) :
    AutomorphicTensorProduct.Unit ({cf τ p} : AutomorphicTensorProduct.Isob k) := fun π h => by
  rw [Multiset.mem_singleton.1 h]
  exact u
end UnitaryDualIsobaric
open UnitaryDualIsobaric
theorem primeRankAutomorphicBaseChange_holds (I : AutomorphicTensorProduct.In) (f : BcF) (i : InfinitesimalCharacterBaseChange₂) (t : ExactCuspidalBaseChange) : PrimeRankAutomorphicBaseChange := by
  intro m F K _ _ _ _ h τ hm ra sd
  have u : τ.Unitary := sd_unit τ sd
  obtain ⟨π', e, w, r⟩ := t F K h ⟨⟨m, τ⟩, hm.pos, u⟩ hm (ex_re hm.two_le τ ra)
  obtain ⟨⟨m', τK⟩, p', uK⟩ := π'
  obtain rfl : m' = m := e
  have w' : WBC h {cf τ hm.pos} {cf τK hm.pos} := w
  have ua := unit_one (p := hm.pos) u
  have ub := unit_one (p := hm.pos) uK
  refine ⟨τK, ?_, ?_, w', fun _ => ⟨uK, r⟩⟩
  · obtain ⟨a, ha⟩ := ra
    refine ⟨fun φ => a (φ.comp (incl h)), fun φ => ⟨(ha _).1, ?_⟩⟩
    have := i.1 F K h _ _ ua ub w' φ
    rw [infinitesimalChar_singleton_cuspForm, infinitesimalChar_singleton_cuspForm] at this
    rw [this, (ha _).2]
  · have d := (f F K h).2.2.1 _ _ ua ub w'
    rw [dual_singleton_cuspForm, dual_singleton_cuspForm, sd] at d
    refine dual_of (p := hm.pos) (I.smo K _ _ (unit_one (unit_dual uK)) ub ?_)
    filter_upwards [d, w'] with v a b
    rw [a, b]
end CyclicBaseChange
end
end
section
open NumberField Filter
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace CyclicBaseChange
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct
namespace BaseChangeInfinitePlaces
variable {k : Fld} [NumberField k]
theorem auxMultisetMap_add (s t : Multiset (ℤ × ℂ)) : pz (s + t) = pz s + pz t := Multiset.map_add _ _ _
theorem restrictRealToComplex_add (s t : Multiset (SymmetricPowerDeduction.RI × ℝ)) : restrictRealParameterToComplex (s + t) = restrictRealParameterToComplex s + restrictRealParameterToComplex t := Multiset.add_bind _ _ _
theorem infinitesimalChar_eq_of_isReal (A : Isob k) (φ : k →+* ℂ) (r : (InfinitePlace.mk φ).IsReal) :
    isobaricInfinitesimalCharacter A φ = pz (restrictRealParameterToComplex (TotallyRealFunctoriality.realParameterOfSum A ⟨_, r⟩)) := by
  induction A using Multiset.induction_on with
  | empty => simp [isobaricInfinitesimalCharacter, TotallyRealFunctoriality.realParameterOfSum, pz, restrictRealParameterToComplex]
  | cons a s ih =>
    simp only [isobaricInfinitesimalCharacter, TotallyRealFunctoriality.realParameterOfSum, Multiset.cons_bind] at ih ⊢
    rw [ih, restrictRealToComplex_add, auxMultisetMap_add, Cusp.inf, dif_pos r]
theorem re_zero (b : CF k) (hu : b.f.Unitary) (h1 : b.rk = 1) (w : RP k) (z : ℂ) (hz : z ∈ pz (restrictRealParameterToComplex (b.f.parR w))) :
    z.re = 0 := by
  obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.1 hz
  obtain ⟨a, ha, hm⟩ := Multiset.mem_bind.1 hx
  have par := (LocalHarmonicAnalysis.parR_iff b.f w _).2 rfl
  have m := RankinSelbergTheory.UnitaryExponents.msR hu w par a ha
  have d : SymmetricPowerDeduction.Loc.parameterDim (l := WeilDeligneTheory.locR) (b.f.parR w) = 1 := (AutomorphicRepresentationsGL.parR_dim par).trans h1
  rw [h1] at m
  have a0 : a.2 = 0 := by simpa using m
  obtain ⟨t, ht⟩ := Multiset.exists_cons_of_mem ha
  rw [ht] at d
  obtain ⟨c | c, y⟩ := a
  · simp at hm
    subst hm
    simpa using a0
  · simp [SymmetricPowerDeduction.Loc.parameterDim, WeilDeligneTheory.locR, SymmetricPowerDeduction.RI.dim] at d
    omega
end BaseChangeInfinitePlaces
open BaseChangeInfinitePlaces
theorem infinitesimalCharacterBaseChange_holds (I : AutomorphicTensorProduct.In) (r : TotallyRealFunctoriality.ReRes) : InfinitesimalCharacterBaseChange₂ := by
  refine ⟨fun F K _ tF _ tK h A A' uA uA' W φ => ?_, fun K _ tK b hu h1 φ z hz => ?_⟩
  · have rK := tK.isReal (InfinitePlace.mk φ)
    have rF := tF.isReal (InfinitePlace.mk (φ.comp (incl h)))
    rw [infinitesimalChar_eq_of_isReal A' φ rK, infinitesimalChar_eq_of_isReal A _ rF,
      (r F K h A A' (.inl tK) uA uA' W).1 ⟨_, rF⟩ ⟨_, rK⟩ (InfinitePlace.comap_mk _ _)]
  · rw [Cusp.inf, dif_pos (tK.isReal _)] at hz
    exact re_zero b hu h1 _ z hz
end CyclicBaseChange
end
end
