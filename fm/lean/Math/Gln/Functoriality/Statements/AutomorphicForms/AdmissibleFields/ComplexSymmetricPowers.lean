import Gln.Functoriality.Statements.Statements.AdmissibleFields.ExactLifts
import Gln.Functoriality.SmallRank.AutomorphicForms.TotallyRealFunctoriality.CharacterParameters
import Gln.Functoriality.SmallRank.RealGroups.ArchimedeanTransfer.TwoTwists
import Gln.Functoriality.Statements.AutomorphicForms.AdmissibleFields.ExactLifts
import Gln.Functoriality.SmallRank.Statements.Functoriality.ArtinAutomorphy
section
open NumberField
open scoped Classical
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AdmissibleField
namespace ComplexSymmetricPowers
open AutomorphicRepresentationsGL hiding WBC
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory SymmetricPowerDeduction.Loc AutomorphicTensorProduct BaseChangeAndInduction
open AdmissibleField.In
def pairSymPow (a b : ℤ × ℂ) (j : ℕ) : Multiset (ℤ × ℂ) :=
  (Multiset.range (j + 1)).map fun i : ℕ => (j - i) • a + i • b
theorem pairSymPow_zero (a b : ℤ × ℂ) : pairSymPow a b 0 = {0} := by
  simp [pairSymPow]
theorem pairSymPow_succ (a b : ℤ × ℂ) (n : ℕ) : pairSymPow a b (n + 1) = (pairSymPow a b n).map (a + ·) + {(n + 1) • b} := by
  unfold pairSymPow
  rw [Multiset.range_succ (n + 1), Multiset.map_cons, Multiset.map_map, ← Multiset.singleton_add, add_comm]
  refine congrArg₂ (· + ·) (Multiset.map_congr rfl fun i hi => ?_) (by simp)
  have hi' : i ≤ n := Nat.lt_succ_iff.1 (Multiset.mem_range.1 hi)
  simp only [Function.comp]
  rw [Nat.succ_sub hi', succ_nsmul', add_assoc]
theorem pairSymPow_one (a b : ℤ × ℂ) : pairSymPow a b 1 = {a, b} := by
  rw [pairSymPow_succ, pairSymPow_zero]
  simp [Multiset.insert_eq_cons, ← Multiset.singleton_add]
theorem complexTensor_pair (a b : ℤ × ℂ) (φ : Multiset (ℤ × ℂ)) : tenC {a, b} φ = φ.map (a + ·) + φ.map (b + ·) := by
  simp [tenC, Multiset.insert_eq_cons]
theorem complexTensor_singleton (φ : Multiset (ℤ × ℂ)) (c : ℤ × ℂ) : tenC φ {c} = φ.map (· + c) := by
  simp only [tenC, Multiset.map_singleton]
  exact Multiset.bind_singleton _ _
theorem complexTensor_pair_pairSymPow (a b : ℤ × ℂ) (k : ℕ) :
    tenC {a, b} (pairSymPow a b (k + 1)) = pairSymPow a b (k + 2) + tenC (pairSymPow a b k) {a + b} := by
  have e : (pairSymPow a b (k + 1)).map (b + ·) = (pairSymPow a b k).map (· + (a + b)) + {(k + 2) • b} := by
    rw [pairSymPow_succ a b k, Multiset.map_add, Multiset.map_map, Multiset.map_singleton, succ_nsmul' b (k + 1)]
    refine congrArg (· + _) (Multiset.map_congr rfl fun x _ => ?_)
    simp only [Function.comp]
    abel
  rw [complexTensor_pair, complexTensor_singleton, e, pairSymPow_succ a b (k + 1)]
  abel
theorem sym_uniq (a b : ℤ × ℂ) (ψ : ℕ → Multiset (ℤ × ℂ)) (h0 : ψ 0 = {0}) (h1 : ψ 1 = {a, b})
    (hr : ∀ k, tenC {a, b} (ψ (k + 1)) = ψ (k + 2) + tenC (ψ k) {a + b}) (j : ℕ) : ψ j = pairSymPow a b j := by
  have key : ∀ j, ψ j = pairSymPow a b j ∧ ψ (j + 1) = pairSymPow a b (j + 1) := by
    intro j
    induction j with
    | zero => exact ⟨h0.trans (pairSymPow_zero a b).symm, h1.trans (pairSymPow_one a b).symm⟩
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      have e := hr k
      rw [ih.1, ih.2, complexTensor_pair_pairSymPow] at e
      exact (add_right_cancel e).symm
  exact (key j).1
variable {K : Fld} [NumberField K]
theorem exists_complexParameter_pair_central (I : T.LocInf) (f : Cusp K (Fin 2)) {ω : Hecke K} (h : f.IsCC ω) (w : CP K) :
    ∃ a b, f.parC w = {a, b} ∧ ω.cusp.parC w = {a + b} := by
  obtain ⟨a, b, e⟩ := Multiset.card_eq_two.1 (BaseChangeAndInduction.Ar.card_complexParam I f w)
  obtain ⟨c, e'⟩ := Multiset.card_eq_one.1 (BaseChangeAndInduction.Ar.card_complexParam I ω.cusp w)
  refine ⟨a, b, e, ?_⟩
  have x := ((I _ _ f).2 w).2.2.2 _ h
  have y := ((I _ _ ω.cusp).2 w).2.2.2 _ (Cusp.IsChar.isCentralCharacter_of_isChar (π := ω.cusp) (χ := ω) rfl)
  rw [e] at x
  rw [e'] at y
  obtain ⟨p, q⟩ := complexCharacter_injective fun z => (y z).symm.trans (x z)
  rw [e']
  simp [Multiset.insert_eq_cons] at p q
  exact congrArg _ (Prod.ext p q)
theorem complexParameter_trivial_hecke (w : CP K) : (Hecke.one K).cusp.parC w = {(0, 0)} :=
  Hecke.complexParam_cusp_eq LocalHarmonicAnalysis.locAll.2.1 _ w 0 0 fun z => by simp [Hecke.co, Hecke.one, chC]
end ComplexSymmetricPowers
end AdmissibleField
end
end
section
open NumberField IsDedekindDomain Filter
open scoped Classical
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AdmissibleField
namespace ComplexSymmetricPowers
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction SymmetricPowerDeduction.Loc
open TotallyRealAndCMFunctoriality (Fam cuspidalLocalParameters isobaricLocalParameters IsSymPowerFinitePlace IsSymPowerRealPlace)
open TotallyRealFunctoriality (realParameterOfSum coI ofUnitaryCusp)
open TotallyRealFunctoriality.SymmetricPowerRankTwo TotallyRealFunctoriality.CentralCharacterParameters
open AdmissibleField.In
section
variable {K : Fld} [NumberField K]
theorem auxStatement_of_admissible (H : Prerequisites₂) (a : SolubleTowers.Adm K) : SolubleTowers.TPw K := by
  obtain ⟨F, L, _, -, hF, hL, s⟩ := id a
  exact (H.ew K K le_rfl a ⟨le_rfl, L, hL, TotallyRealAndCMFunctoriality.solStep_mid hF hL s⟩).1
theorem temperedAE_of_tempered (H : Prerequisites₂) {σ : UC K} (T : TotallyRealAndCMFunctoriality.Tempered σ) : CMBaseChange.IsTemperedAlmostEverywhere₃ {ofUnitaryCusp σ} :=
  ((PolarisedDeformation.mm2.sph_ae' _).and (Eventually.of_forall T.1)).mono fun v h =>
    ((H.smf H.Z).2 K (ofUnitaryCusp σ) v σ.2.2).2.2.2 (h.1 _ (Multiset.mem_singleton_self _)) |>.1 h.2
theorem symAll (H : Prerequisites₂) (E : Exact) (a : SolubleTowers.Adm K) (f : Cusp K (Fin 2)) (hn : 0 < 2) (u : f.Unitary) :
    ∃ V : ℕ → AutomorphicTensorProduct.Isob K, (∀ j, AutomorphicTensorProduct.Unit (V j)) ∧
      (∀ j, ∀ᶠ v in cofinite, ∀ x y, sat (f.loc v) = {x, y} → satI (V j) v = TensorProductLocalParameters.hsym x y j) ∧
      ∀ j, (∀ v, IsSymPowerFinitePlace (ptV K v) j (f.par (ptV K v)) (LocalLanglandsCorrespondence.parI (ptV K v) (V j))) ∧
        (∀ w, IsSymPowerRealPlace j (f.parR w) (realParameterOfSum (V j) w)) ∧ ∀ w, IsSymC j (f.parC w) (coI (V j) w) := by
  let π : UC K := ⟨⟨2, f⟩, hn, u⟩
  let ω : Hecke K := CMBaseChange.om (cf f two_pos)
  have hω : f.IsCC ω := f.exists_cc.choose_spec
  have uω : ω.cusp.Unitary := TotallyRealAndCMFunctoriality.cc_unitary u hω
  let Ω : UC K := ⟨⟨1, ω.cusp⟩, one_pos, uω⟩
  have tπ : CMBaseChange.IsTemperedAlmostEverywhere₃ {ofUnitaryCusp π} := temperedAE_of_tempered H (H.k67 K a π (.inl (by show 2 ≤ 6; omega)))
  have tΩ : CMBaseChange.IsTemperedAlmostEverywhere₃ {ofUnitaryCusp Ω} := temperedAE_of_tempered H (H.k67 K a Ω (.inl (by show 1 ≤ 6; omega)))
  have uP : AutomorphicTensorProduct.Unit {ofUnitaryCusp π} := TotallyRealFunctoriality.unitary_singleton_unitaryCusp π
  have uW : AutomorphicTensorProduct.Unit {ofUnitaryCusp Ω} := TotallyRealFunctoriality.unitary_singleton_unitaryCusp Ω
  have t := auxStatement_of_admissible H a
  obtain ⟨V, V0, V1, hV⟩ := H.c4 K f t u fun v s => H.tpall K {ofUnitaryCusp π} a uP tπ v (isobaric_spherical_singleton_iff.2 s)
  have uV : ∀ j, AutomorphicTensorProduct.Unit (V j) := fun j => (hV j).1
  have sV : ∀ j v x y, (f.loc v).Sph → sat (f.loc v) = {x, y} → satI (V j) v = TensorProductLocalParameters.hsym x y j :=
    fun j v x y s e => ((hV j).2.2 v x y s e).2
  have AE := TotallyRealFunctoriality.ae_pair H.I u
  have R : ∀ k, (∀ v, tenP (f.par (ptV K v)) (LocalLanglandsCorrespondence.parI (ptV K v) (V (k + 1))) =
      LocalLanglandsCorrespondence.parI (ptV K v) (V (k + 2)) + tenP (LocalLanglandsCorrespondence.parI (ptV K v) (V k)) (ω.cusp.par (ptV K v))) ∧
      (∀ w, TotallyRealAndCMFunctoriality.RealParameterComparison.tn (f.parR w) (realParameterOfSum (V (k + 1)) w) = realParameterOfSum (V (k + 2)) w + TotallyRealAndCMFunctoriality.RealParameterComparison.tn (realParameterOfSum (V k) w) (ω.cusp.parR w)) ∧
      ∀ w, tenC (f.parC w) (coI (V (k + 1)) w) = coI (V (k + 2)) w + tenC (coI (V k) w) (ω.cusp.parC w) := fun k => by
    obtain ⟨B, uB, w⟩ := t {ofUnitaryCusp π} (V (k + 1)) uP (uV _) tπ
    obtain ⟨B', uB', w'⟩ := t {ofUnitaryCusp Ω} (V k) uW (uV _) tΩ
    obtain ⟨-, i⟩ := (E.2 K a _ _ B uP (uV _) w).2 (.inl tπ)
    obtain ⟨-, i'⟩ := (E.2 K a _ _ B' uW (uV _) w').2 (.inl tΩ)
    rw [WeakLiftExact.fam_one] at i i'
    have e : B = V (k + 2) + B' := H.I.smo K _ _ uB (fun ρ m => (Multiset.mem_add.1 m).elim (uV _ ρ) (uB' ρ)) (by
      filter_upwards [AE, w, w'] with v h1 b1 b2
      obtain ⟨s0, x, y, t, hab, -, -, -, -, -, hw⟩ := h1
      rw [b1, show satI (V (k + 2) + B') v = satI (V (k + 2)) v + satI B' v from Multiset.add_bind _ _ _, b2,
        sV k v x y s0 hab, sV (k + 1) v x y s0 hab, sV (k + 2) v x y s0 hab, isobaric_satake_singleton, isobaric_satake_singleton]
      show tens (sat (f.loc v)) _ = _ + tens (sat (ω.cusp.loc v)) _
      rw [hab, hw, CMBaseChange.clebschGordan_tens_hsym]
      simp [tens, mul_comm])
    rw [e] at i
    refine ⟨fun v => ?_, fun w => ?_, fun w => ?_⟩
    · exact (i.1 v).symm.trans ((Multiset.add_bind _ _ _).trans (congrArg _ ((i'.1 v).trans (TotallyRealFunctoriality.tensorParameter_comm _ _ _))))
    · exact (i.2.1 w).symm.trans ((Multiset.add_bind _ _ _).trans (congrArg _ ((i'.2.1 w).trans (laws_real.tensorComm₂ _ _))))
    · exact (i.2.2 w).symm.trans ((Multiset.add_bind _ _ _).trans (congrArg _ ((i'.2.2 w).trans (WeakLiftExact.complexTensor_comm _ _))))
  have B := bas H.Z
  refine ⟨V, uV, fun j => ?_, fun j => ⟨fun v => ?_, fun w => ?_, fun w => ?_⟩⟩
  · filter_upwards [AE] with v h x y e
    exact sV j v x y h.1 e
  · refine TotallyRealAndCMFunctoriality.isSymPowerFinitePlace_of_recurrence (ptV K v) _ _ (fun k => LocalLanglandsCorrespondence.parI (ptV K v) (V k)) ((LocalCoefficients.Det.parOps H.Z _ (ptV K v) f).2.2.2.2.1)
      (cc_det' H.Z (ptV K v) f hω) ?_ ?_ (fun k => (R k).1 v) j
    · show LocalLanglandsCorrespondence.parI (ptV K v) (V 0) = _
      rw [V0]
      exact (Multiset.singleton_bind _ _).trans (one_par' H.Z (ptV K v))
    · show LocalLanglandsCorrespondence.parI (ptV K v) (V 1) = _
      rw [V1]
      exact TotallyRealFunctoriality.localParameter_singleton_unitaryCusp v π
  · refine TotallyRealAndCMFunctoriality.real_symPower_of_recurrence (f.parR w) (ω.cusp.parR w) (fun k => realParameterOfSum (V k) w) (parR_dim (((B.locInf _ _ f).1 w).1 _ |>.2 rfl))
      (parR_dim (((B.locInf _ _ ω.cusp).1 w).1 _ |>.2 rfl)) ?_ (TotallyRealAndCMFunctoriality.cc_sign B f hω _) ?_ ?_ (fun k => (R k).2.1 w) j
    · have := tw_parR B f.dual ω w
      rw [TotallyRealFunctoriality.dual_tw H.I u, ((B.locInf _ _ f).1 w).2.1] at this
      exact this.symm
    · show realParameterOfSum (V 0) w = _
      rw [V0]
      exact (Multiset.singleton_bind _ _).trans (one_parR B w)
    · show realParameterOfSum (V 1) w = _
      rw [V1]
      exact TotallyRealFunctoriality.realParameterOfSum_singleton_unitaryCusp π w
  · obtain ⟨p, q, e1, e2⟩ := exists_complexParameter_pair_central B.locInf f hω w
    refine ⟨p, q, e1, sym_uniq p q (fun k => coI (V k) w) ?_ ?_ (fun k => ?_) j⟩
    · show coI (V 0) w = _
      rw [V0]
      exact (Multiset.singleton_bind _ _).trans (complexParameter_trivial_hecke w)
    · show coI (V 1) w = _
      rw [V1]
      exact (Multiset.singleton_bind _ _).trans e1
    · have := (R k).2.2 w
      rwa [e1, e2] at this
end
end ComplexSymmetricPowers
open ComplexSymmetricPowers
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction SymmetricPowerDeduction.Loc
open TotallyRealFunctoriality (ofUnitaryCusp)
open AdmissibleField.In
theorem exSym (H : Prerequisites₂) (E : Exact) : ExSym := by
  intro K _ a π j S hπ uS ev
  obtain ⟨⟨n, f⟩, hn, u⟩ := π
  obtain rfl : n = 2 := hπ
  obtain ⟨V, uV, sV, R⟩ := symAll H E a f hn u
  have e : S = V j := H.I.smo K _ _ uS (uV j) (by
    filter_upwards [ev, sV j, TotallyRealFunctoriality.ae_pair H.I u] with v h1 h2 h3
    obtain ⟨-, x, y, -, hab, -⟩ := h3
    rw [h1 x y (by rw [isobaric_satake_singleton]; exact hab), h2 x y hab])
  subst e
  exact R j
theorem symmetricPowerClause_of_exact (H : Prerequisites₂) (E : Exact) : SymmetricPowerClause := by
  intro K _ a π hπ j
  obtain ⟨⟨n, f⟩, hn, u⟩ := π
  obtain rfl : n = 2 := hπ
  obtain ⟨V, uV, -, R⟩ := symAll H E a f hn u
  obtain ⟨S, -, us, e⟩ := WeakLiftExact.exists_isobaric_rec_eq_family H (V j)
  refine ⟨S, us (uV j), ?_⟩
  rw [e]
  exact R j
end AdmissibleField
end
end
