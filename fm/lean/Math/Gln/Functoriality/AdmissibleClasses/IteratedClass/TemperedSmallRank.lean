import Gln.Functoriality.Icosahedral.IntegralExponentsTempered
import Gln.Functoriality.Icosahedral.ExponentAdditivity
import Gln.Functoriality.SmallRank.AutomorphicForms.RamanujanGL6GL7.Main
import Gln.Functoriality.SmallRank.Assembly.SolubleTransfers.RankOneConverse
import Gln.Functoriality.SmallRank.AutomorphicForms.TotallyRealFunctoriality.SegmentParameters
import Gln.Functoriality.AdmissibleClasses.Statements.BaseChangeGL2
open NumberField Filter
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AdmissibleClasses.P.TemperedSmallRank
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct CyclicBaseChange
open CyclicBaseChange.InfiniteExponentShift
open AdmissibleClasses.Q (IsIterationField IsRestrictedIterationField SolubleRationalExtensionFacts T3G DelG LowRankTemperedOnClass TDelG ACa)
open UnitaryConverseTheorem.SolubleBaseChangeInduction (Q0 rationals_le)
variable {k : Fld} [NumberField k]
theorem tp0 (s : SolubleRationalExtensionFacts) (g : IsIterationField k) : ∃ (F : Fld) (_ : NumberField F) (h : F ≤ k), SolubleTowers.HasTensorProducts h := by
  obtain ⟨F, _, h, t⟩ := g
  exact ⟨F, inferInstance, h, t Q0 k h s.1 (sup_eq_left.2 (rationals_le k)).symm⟩
theorem support_weakTensor_eq_support_tensor (h3 : T3G) (hs : LocalLanglandsCorrespondence.RecS) (S : SupercuspidalCorrespondenceExists) (x : Pt) (tc : IsIterationField x.k) (X Z B : Isob x.k)
    (uX : AutomorphicTensorProduct.Unit X) (uZ : AutomorphicTensorProduct.Unit Z) (W : IsWeakTensorProduct₂ X Z B) :
    SymmetricPowerDeduction.Loc.sup (LocalLanglandsCorrespondence.parI x B) = SymmetricPowerDeduction.Loc.sup (SymmetricPowerDeduction.Loc.tenP (LocalLanglandsCorrespondence.parI x X) (LocalLanglandsCorrespondence.parI x Z)) := by
  have e := congrFun (h3 x.k tc X Z B uX uZ W) x.P
  rw [Pi.mul_apply, SolubleTowers.N.ExactTensorProducts.weilSystem_eq_localChar_of_isMaximal B x.max, SolubleTowers.N.ExactTensorProducts.weilSystem_eq_localChar_of_isMaximal X x.max, SolubleTowers.N.ExactTensorProducts.weilSystem_eq_localChar_of_isMaximal Z x.max,
    LocalLanglandsCorrespondence.ParameterRestrictionInduction₂.isobaricChar_point, LocalLanglandsCorrespondence.ParameterRestrictionInduction₂.isobaricChar_point, LocalLanglandsCorrespondence.ParameterRestrictionInduction₂.isobaricChar_point] at e
  have r := (hs S x).2 (LocalLanglandsCorrespondence.parI x X) (LocalLanglandsCorrespondence.parI x Z)
  have r' := (hs S x).2 (LocalLanglandsCorrespondence.parI x B) (SymmetricPowerDeduction.Loc.tenP (LocalLanglandsCorrespondence.parI x X) (LocalLanglandsCorrespondence.parI x Z))
  exact r'.1.1 (e.trans r.2.1.symm)
theorem exT (h3 : T3G) (hs : LocalLanglandsCorrespondence.RecS) (S : SupercuspidalCorrespondenceExists) (tc : IsIterationField k) (v : AutomorphicTensorProduct.Pl k) (π ρ : CF k) (B : Isob k)
    (uπ : π.f.Unitary) (uρ : ρ.f.Unitary) (W : IsWeakTensorProduct₂ {π} {ρ} B) (σ : CF k) (hσ : σ ∈ B) (e : ℝ) (he : e ∈ exF v σ) :
    ∃ a ∈ exF v π, ∃ b ∈ exF v ρ, ∃ m : ℤ, e = a + b + m := by
  obtain ⟨c, hc, rfl⟩ := Multiset.mem_map.1 he
  have H := LocalCoefficients.wlf.laws (ptV k v)
  have t := support_weakTensor_eq_support_tensor h3 hs S (ptV k v) tc {π} {ρ} B (one_unit uπ) (one_unit uρ) W
  have s1 : LocalLanglandsCorrespondence.parI (ptV k v) {π} = π.f.par (ptV k v) := Multiset.singleton_bind _ _
  have s2 : LocalLanglandsCorrespondence.parI (ptV k v) {ρ} = ρ.f.par (ptV k v) := Multiset.singleton_bind _ _
  rw [H.supTensor, s1, s2] at t
  have e0 := SymmetricPowerDeduction.Loc.sup_bind (l := locOf (ptV k v)) B fun π => π.f.par (ptV k v)
  have m1 : c ∈ SymmetricPowerDeduction.Loc.sup (LocalLanglandsCorrespondence.parI (ptV k v) B) :=
    (show SymmetricPowerDeduction.Loc.sup (LocalLanglandsCorrespondence.parI (ptV k v) B) = _ from e0) ▸ Multiset.mem_bind.2 ⟨σ, hσ, hc⟩
  rw [t] at m1
  obtain ⟨a, ha, m2⟩ := Multiset.mem_bind.1 m1
  obtain ⟨b, hb, m3⟩ := Multiset.mem_bind.1 m2
  obtain ⟨d, -, rfl⟩ := Multiset.mem_map.1 m3
  exact ⟨a.2, Multiset.mem_map_of_mem _ ha, b.2, Multiset.mem_map_of_mem _ hb, 0, by simp⟩
theorem inv (h3 : T3G) (g : IsIterationField k) (v : AutomorphicTensorProduct.Pl k) : CyclicBaseChange.Inv (CyclicBaseChange.exF v) :=
  ⟨finiteExponents_ne_zero SolubleTowers.M.Z v, finiteExponents_eq_unitaryPart_shift SolubleTowers.M.Z v, fun π ρ B uπ uρ W σ hσ e he => exT h3 SolubleTowers.N.ExactTensorProducts.rs SolubleTowers.M.Z g v π ρ B uπ uρ W σ hσ e he⟩
theorem quad (ac : ACa) (S : Finset (AutomorphicTensorProduct.Pl k)) : ∃ (η : Hecke k) (p : AutomorphicTensorProduct.Pl k), SymSquareTwistedExteriorOrders.SymExtSquareOrders η ∧ UH η ∧ p ∉ S ∧ ¬ η.Unr p := by
  obtain ⟨E, _, s, σ, χ, -, C, -, H⟩ := SolubleTowers.M.qe k (S.image (und (rationals_le k)))
  obtain ⟨n, p, hp, hr⟩ := H k le_rfl
  obtain ⟨_, -⟩ := SolubleTowers.twF.2.2.2.2.2.2 k E
  obtain ⟨t, τ, -, C'⟩ := (SolubleTowers.cmp Q0 E 2 s σ χ C Nat.prime_two k (k ⊔ E : Fld) (rationals_le k) rfl).resolve_left n
  exact ⟨_, p, SymSquareTwistedExteriorOrders.symExtSquareOrders_of_asai Top.inn AutomorphicTensorProduct.fl SymSquareTwistedExteriorOrders.asF C' (ac k _ 2 t τ _ C' Nat.prime_two trivial).2.1, BaseChangeAndInduction.isUnitaryHeckeCharacter_of_cyclic_prime C' Nat.prime_two,
    fun m => hp (Finset.mem_image_of_mem _ m), hr⟩
end AdmissibleClasses.P.TemperedSmallRank
namespace AdmissibleClasses.P
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct CyclicBaseChange
open AdmissibleClasses.Q (IsIterationField IsRestrictedIterationField SolubleRationalExtensionFacts T3G DelG LowRankTemperedOnClass TDelG ACa)
theorem tempered_of_one_place_over_class : TDelG := by
  intro s h3 k _ g π u ⟨v, hv⟩
  obtain ⟨F, _, h, t⟩ := TemperedSmallRank.tp0 s g
  have z : ∀ t ∈ CyclicBaseChange.exF v π, t = 0 := by
    have h0 := ((TotallyRealFunctoriality.smf CyclicBaseChange.Top.inn LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal).2 k π v u).2.2.1.2 hv
    intro t ht
    obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 ht
    exact h0 a ha
  exact CyclicBaseChange.E.TotallyComplexBase.integralExponentsForceTempered F k h t (CyclicBaseChange.exF v) (TemperedSmallRank.inv h3 g v) π u fun a ha b hb => ⟨0, by rw [z a ha, z b hb]; simp⟩
theorem ramanujanRankSixSelfDualSeven_of_soluble (ac : ACa) (s : SolubleRationalExtensionFacts) : RamanujanAeRankLeSixSelfDualSeven := by
  intro k _ g π H
  obtain ⟨F, _, h, t⟩ := TemperedSmallRank.tp0 s g
  refine SymSquareTwistedExteriorOrders.tempered_almost_everywhere Top.inn A.dual_cusp_form_properties RamanujanGL6.c6 RamanujanGL6.c7 ⟨k, inferInstance, le_rfl, SymSquareTwistedExteriorOrders.unitaryPairLiesInSystem_of_symExtSquareOrders Top.inn (RamanujanGL6.rankinSelbergRegularity_holds Top.inn) Top.sh0 Top.sh
    (SymSquareTwistedExteriorOrders.gt_of Top.inn h t) (TemperedSmallRank.quad ac), fun A u => ⟨A, u, rfl, Eventually.of_forall fun w => ?_⟩⟩ π H
  rw [LocalBaseChange₃.placeUnder_refl₅, LocalBaseChange₃.fd_refl]; simp
theorem rankTwo_over_class (ac : ACa) (s : SolubleRationalExtensionFacts) : LowRankTemperedOnClass := fun k _ g π u r => ramanujanRankSixSelfDualSeven_of_soluble ac s k g ⟨π.1, π.2, u⟩ (.inl (by show π.rk ≤ 6; omega))
theorem tempered_of_cuspidal_place (d : DelG) (k : Fld) [NumberField k] (p : IsRestrictedIterationField k) (σ : CF k) (u : σ.f.Unitary) (c : ∃ u, LocalHarmonicAnalysis.LinkedSegments.Cu (localComponentClass σ.f u)) :
    ∀ v, ∀ a ∈ σ.f.par (ptV k v), a.2 = 0 := by
  obtain ⟨w, cu⟩ := c
  have ae : CMBaseChange.IsTemperedAlmostEverywhere₃ {σ} := d k p.1 σ u ⟨w, fun c hc => by
    rw [cu.supp, Multiset.mem_singleton] at hc
    rw [hc]
    exact AutomorphicTensorProduct.cc_unit u w⟩
  exact (p.2 ⟨σ.1, σ.2, u⟩ ae).1
theorem classHypothesesOfExactLifts_holds : ClassHypothesesOfExactLifts := fun b up tp xc d r =>
  ⟨up, fun n k K _ _ h _ t A => b n k K h t A, fun k _ _ p => tp k p.1,
    fun k k' _ _ e s σ η C he p A A' u u' => (xc k k' e s σ η C he p.1 A A' u u').1,
    fun k _ _ p => d k p.1, fun k _ _ p π u e => r k p.1 π u (by omega), fun k _ _ p => p.2⟩
end AdmissibleClasses.P
