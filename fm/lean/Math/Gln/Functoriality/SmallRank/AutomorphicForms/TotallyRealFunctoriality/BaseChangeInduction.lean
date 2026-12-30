import Gln.Functoriality.SmallRank.AutomorphicForms.TotallyRealFunctoriality.WeilCharacterTransfer
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.ExactParameters
import Gln.Functoriality.SmallRank.Statements.Functoriality.ArtinAutomorphy
open NumberField Filter
open scoped Classical Pointwise
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace TotallyRealFunctoriality
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction SymmetricPowerDeduction.Loc
namespace x2
variable {F K : Fld} [NumberField F] [NumberField K]
def chH (x : Pt) : Par x →+ (G → ℂ) where
  toFun := chP x
  map_zero' := rfl
  map_add' a b := by simp [chP]
theorem placesOver_eq_toFinset₂ (h : F ≤ K) (v : AutomorphicTensorProduct.Pl F) : BaseChangeAndInduction.ov h v = (AutomorphicRepresentationsGL.finite_placeLiesOver h v).toFinset := Finset.ext fun w => by
  rw [Set.Finite.mem_toFinset]
  let _ := (incl h).toAlgebra
  exact mem_placesOver_iff₃
theorem par_ind (S : SupercuspidalCorrespondenceExists) (hs : SmallExponentRigidity) (hr : LocalLanglandsCorrespondence.RecS) (h : F ≤ K) (σ : UC K) (A : Isob F) (uA : AutomorphicTensorProduct.Unit A)
    (e : IsWeilInduction h {ofUnitaryCusp σ} A) (v : AutomorphicTensorProduct.Pl F) :
    LocalLanglandsCorrespondence.parI (ptV F v) A = AutomorphicRepresentationsGL.indFin h (fun w => σ.1.2.par (ptV K w)) v := by
  refine (hs S).1 _ _ _ (fun a ha => ?_) (fun a ha => ?_) (((hr S _).2 _ _).1.1 ?_)
  · obtain ⟨ρ, hρ, m⟩ := Multiset.mem_bind.1 ha
    exact ((hs S).2 F ρ v (uA ρ hρ)).1 a m
  · obtain ⟨w, -, m⟩ := Multiset.mem_sum.1 ha
    obtain ⟨b, hb, m⟩ := Multiset.mem_bind.1 m
    obtain ⟨c, -, rfl⟩ := Multiset.mem_map.1 m
    exact ((hs S).2 K (ofUnitaryCusp σ) w σ.2.2).1 b hb
  · refine (e v).trans ?_
    change _ = chH _ _
    rw [AutomorphicRepresentationsGL.indFin, map_sum, ← placesOver_eq_toFinset₂]
    refine Finset.sum_congr rfl fun w hw => ?_
    have o : AutomorphicRepresentationsGL.PlaceLiesOver₆ h v w := by
      have := Finset.mem_coe.2 ((placesOver_eq_toFinset₂ h v) ▸ hw)
      simpa using this
    rw [show LocalLanglandsCorrespondence.wI (ptV K w) {ofUnitaryCusp σ} = chP (ptV K w) (σ.1.2.par (ptV K w)) by rw [LocalLanglandsCorrespondence.wI, LocalLanglandsCorrespondence.parI, Multiset.singleton_bind]; rfl]
    exact (LocalLanglandsCorrespondence.ParameterRestrictionInduction₂.paramChar_induced (_root_.AutomorphicRepresentationsGL.CM.liesOver_point_of_placeLiesOver o) _).symm
theorem par_res (S : SupercuspidalCorrespondenceExists) (T : LocalLanglandsCorrespondence.ReciprocityTransport) (hs : SmallExponentRigidity) (hr : LocalLanglandsCorrespondence.RecS) (h : F ≤ K) (A : Isob F) (A' : Isob K) (uA : AutomorphicTensorProduct.Unit A)
    (uA' : AutomorphicTensorProduct.Unit A') (e : IsWeilRestriction A A') {v : AutomorphicTensorProduct.Pl F} {w : AutomorphicTensorProduct.Pl K} (ow : AutomorphicRepresentationsGL.PlaceLiesOver₆ h v w) :
    LocalLanglandsCorrespondence.parI (ptV K w) A' = resP (ptV F v) (ptV K w) (WeilDeligneTheory.mv (ptV F v) (ptV K w)) (LocalLanglandsCorrespondence.parI (ptV F v) A) := by
  have o := _root_.AutomorphicRepresentationsGL.CM.liesOver_point_of_placeLiesOver ow
  refine (hs S).1 _ _ _ (fun a ha => ?_) (fun a ha => ?_) (((hr S _).2 _ _).1.1 ?_)
  · obtain ⟨ρ, hρ, m⟩ := Multiset.mem_bind.1 ha
    exact ((hs S).2 K ρ w (uA' ρ hρ)).1 a m
  · obtain ⟨b, hb, m⟩ := Multiset.mem_bind.1 ha
    obtain ⟨c, -, rfl⟩ := Multiset.mem_map.1 m
    obtain ⟨ρ, hρ, m'⟩ := Multiset.mem_bind.1 hb
    exact ((hs S).2 F ρ v (uA ρ hρ)).1 b m'
  · have t := LocalLanglandsCorrespondence.ParameterRestrictionInduction₂.isobaricChar_point o.mid A
    have t' : LocalLanglandsCorrespondence.wI (PolarisedDeformation.pt F (ptV K w).P (ptV K w).max) A = LocalLanglandsCorrespondence.wI o.mid A := t
    have r : LocalLanglandsCorrespondence.wI (ptV K w) A' = restrictConjCharacter (ptV K w).W 1 (LocalLanglandsCorrespondence.wI (PolarisedDeformation.pt F (ptV K w).P (ptV K w).max) A) :=
      (LocalLanglandsCorrespondence.ParameterRestrictionInduction₂.isobaricChar_point (ptV K w) A').symm.trans (e (ptV K w).P (ptV K w).max)
    rw [t', LocalLanglandsCorrespondence.ParameterRestrictionInduction₂.wI_mid_eq_resC S T o A, LocalLanglandsCorrespondence.ParameterRestrictionInduction₂.res_comp o] at r
    rw [LocalLanglandsCorrespondence.ParameterRestrictionInduction₂.paramChar_restrict_of_over o]
    exact r
theorem realParameter_singleton (σ : UC K) (w : RP K) : realParameterOfSum {ofUnitaryCusp σ} w = (TotallyRealAndCMFunctoriality.cuspidalLocalParameters σ).re w := Multiset.singleton_bind _ _
end x2

open x2 in
theorem c1_gen (S : SupercuspidalCorrespondenceExists) (hd : IsobaricUnitaryDecomposition) (hs : SmallExponentRigidity) (hr : LocalLanglandsCorrespondence.RecS) (ha : WeakInductionRealOrCM) (hx : X2) (hi : ReInd)
    (P : ∀ (K : Fld) [NumberField K], Prop) (hP : ∀ (K : Fld) [NumberField K], P K → IsTotallyRealOrCM₂ K) : TotallyRealAndCMFunctoriality.C1 P := by
  intro F K _ tF _ h tK σ
  have tK' := hP K tK
  obtain ⟨A, uA, w⟩ := ha F K h (.inl tF) tK' {ofUnitaryCusp σ} (AutomorphicTensorProduct.unit_one.2 σ.2.2)
  have ind := (hx F K h (.inl tF) tK' A {ofUnitaryCusp σ} uA (AutomorphicTensorProduct.unit_one.2 σ.2.2)).2 w
  obtain ⟨T, -, un, fin, re, -⟩ := hd S F A
  refine ⟨T, un uA, fun v => (fin v).trans (par_ind S hs hr h σ A uA ind v), fun v => (re v).trans ?_⟩
  refine (hi F K h {ofUnitaryCusp σ} A (AutomorphicTensorProduct.unit_one.2 σ.2.2) uA w v).trans ?_
  congr 1
  · exact Finset.sum_congr rfl fun u _ => Multiset.singleton_bind _ _
  · exact Finset.sum_congr rfl fun u _ => congrArg _ (Multiset.singleton_bind _ _)
theorem c1 (S : SupercuspidalCorrespondenceExists) (hd : IsobaricUnitaryDecomposition) (hs : SmallExponentRigidity) (hr : LocalLanglandsCorrespondence.RecS) (ha : WeakInductionRealOrCM) (hx : X2) (hi : ReInd) :
    TotallyRealAndCMFunctoriality.C1 TotallyRealAndCMFunctoriality.IsTotallyRealField ∧ TotallyRealAndCMFunctoriality.C1 TotallyRealAndCMFunctoriality.IsCMNumberField :=
  ⟨c1_gen S hd hs hr ha hx hi _ fun _ _ t => .inl t, c1_gen S hd hs hr ha hx hi _ fun _ _ t => .inr t⟩

open x2 in
theorem c6_gen (S : SupercuspidalCorrespondenceExists) (T : LocalLanglandsCorrespondence.ReciprocityTransport) (hd : IsobaricUnitaryDecomposition) (hs : SmallExponentRigidity) (hr : LocalLanglandsCorrespondence.RecS) (hb : WeakBaseChangeRealOrCM) (hx : X2) (hi : ReRes)
    (P : ∀ (K : Fld) [NumberField K], Prop) (hP : ∀ (K : Fld) [NumberField K], P K → IsTotallyRealOrCM₂ K) : TotallyRealAndCMFunctoriality.IsobaricBaseChange P := by
  intro F K _ tF _ h tK π
  have tK' := hP K tK
  have u1 : AutomorphicTensorProduct.Unit {ofUnitaryCusp π} := AutomorphicTensorProduct.unit_one.2 π.2.2
  obtain ⟨A', uA', W⟩ := hb F K h (.inl tF) tK' {ofUnitaryCusp π} u1
  have res := (hx F K h (.inl tF) tK' {ofUnitaryCusp π} A' u1 uA').1 W
  obtain ⟨T', -, un, fin, re, co⟩ := hd S K A'
  obtain ⟨r1, r2⟩ := hi F K h {ofUnitaryCusp π} A' tK' u1 uA' W
  refine ⟨T', un uA', fun v w ow => (fin w).trans ?_, fun v w e => (re w).trans ((r1 v w e).trans (realParameter_singleton π v)),
    fun v w e => (co w).trans ((r2 v w e).trans (congrArg _ (realParameter_singleton π v)))⟩
  refine (par_res S T hs hr h _ A' u1 uA' res ow).trans ?_
  rw [show LocalLanglandsCorrespondence.parI (ptV F v) {ofUnitaryCusp π} = π.1.2.par (ptV F v) by rw [LocalLanglandsCorrespondence.parI, Multiset.singleton_bind]; rfl]
  rfl
theorem c6 (S : SupercuspidalCorrespondenceExists) (T : LocalLanglandsCorrespondence.ReciprocityTransport) (hd : IsobaricUnitaryDecomposition) (hs : SmallExponentRigidity) (hr : LocalLanglandsCorrespondence.RecS) (hb : WeakBaseChangeRealOrCM) (hx : X2) (hi : ReRes) :
    TotallyRealAndCMFunctoriality.IsobaricBaseChange TotallyRealAndCMFunctoriality.IsTotallyRealField ∧ TotallyRealAndCMFunctoriality.IsobaricBaseChange TotallyRealAndCMFunctoriality.IsCMNumberField :=
  ⟨c6_gen S T hd hs hr hb hx hi _ fun _ _ t => .inl t, c6_gen S T hd hs hr hb hx hi _ fun _ _ t => .inr t⟩
end TotallyRealFunctoriality
