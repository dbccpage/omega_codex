import Gln.Functoriality.AdmissibleClasses.IteratedClass.CyclicLifts
import Gln.Functoriality.SmallRank.AutomorphicForms.RamanujanGL6GL7.Main
open NumberField Filter
open scoped Classical
noncomputable section
namespace FunctorialityAllFields
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct
open UnitaryConverseTheorem.SolubleBaseChangeInduction (Q0 rationals_le)
open CyclicBaseChange.SymSquareTwistedExteriorOrders
theorem tempered_ae_of_bound_zero (I : AutomorphicTensorProduct.In) {k : Fld} [NumberField k] {σ : CF k} (u : σ.f.Unitary) (b : CyclicBaseChange.ExponentBoundAE {σ} 0) : CMBaseChange.IsTemperedAlmostEverywhere₃ {σ} :=
  UnitaryConverseTheorem.SolubleBaseChangeInduction.DL.temperedAlmostEverywhere_of_norm_satake_le_one I (UnitaryConverseTheorem.SolubleBaseChangeInduction.IsobaricSumExponents.unit_one u) (b.mono fun v h α m => by simpa using h α m)
theorem tempered_ae_of_rank_le_six_of_up (I : AutomorphicTensorProduct.In) {K : Fld} [NumberField K] (U : Up K) (π : CF K) (u : π.f.Unitary) (r : π.rk ≤ 6) : CMBaseChange.IsTemperedAlmostEverywhere₃ {π} := by
  obtain ⟨L, _, h, s, b⟩ := U
  obtain ⟨A', uA, e, W⟩ := b {π} (UnitaryConverseTheorem.SolubleBaseChangeInduction.IsobaricSumExponents.unit_one u)
  refine down I h W fun σ m => tempered_ae_of_bound_zero I (uA σ m) (bd6 s CyclicBaseChange.RamanujanGL6.c6 (uA σ m) ?_)
  have := UnitaryConverseTheorem.SolubleBaseChangeInduction.IsobaricSumExponents.rk_le m
  rw [e, UnitaryConverseTheorem.SolubleBaseChangeInduction.IsobaricSumExponents.rank_one] at this
  exact this.trans r
theorem sysAll (I : AutomorphicTensorProduct.In) {F K : Fld} [NumberField F] [NumberField K] (h : F ≤ K) (t : SolubleTowers.HasTensorProducts h) : UnitaryPairLiesInSystem K := by
  refine unitaryPairLiesInSystem_of_symExtSquareOrders I (CyclicBaseChange.RamanujanGL6.rankinSelbergRegularity_holds I) (CyclicBaseChange.sh0 I) (CyclicBaseChange.sh (CyclicBaseChange.sh0 I) (CyclicBaseChange.symS I)) (gt_of I h t) fun S => ?_
  obtain ⟨E, _, s, σ, χ, -, C, -, H⟩ := SolubleTowers.M.qe K (S.image (und (rationals_le K)))
  obtain ⟨n, p, hp, hr⟩ := H K le_rfl
  obtain ⟨_, -⟩ := SolubleTowers.twF.2.2.2.2.2.2 K E
  obtain ⟨t, τ, -, C'⟩ := (SolubleTowers.cmp Q0 E 2 s σ χ C Nat.prime_two K (K ⊔ E : Fld) (rationals_le K) rfl).resolve_left n
  exact ⟨_, p, symExtSquareOrders_of_asai I AutomorphicTensorProduct.fl asF C' (AdmissibleClasses.Q.aCa K _ 2 t τ _ C' Nat.prime_two trivial).2.1, BaseChangeAndInduction.isUnitaryHeckeCharacter_of_cyclic_prime C' Nat.prime_two,
    fun m => hp (Finset.mem_image_of_mem _ m), hr⟩
theorem tempered_ae_of_rank_le_six_of_tp (I : AutomorphicTensorProduct.In) {F K : Fld} [NumberField F] [NumberField K] (h : F ≤ K) (t : SolubleTowers.HasTensorProducts h) (π : CF K) (u : π.f.Unitary)
    (r : π.rk ≤ 6) : CMBaseChange.IsTemperedAlmostEverywhere₃ {π} := tempered_ae_of_bound_zero I u (bd6 (sysAll I h t) CyclicBaseChange.RamanujanGL6.c6 u r)
end FunctorialityAllFields
