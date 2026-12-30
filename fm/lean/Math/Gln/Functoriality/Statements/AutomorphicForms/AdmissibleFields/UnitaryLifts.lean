import Gln.Functoriality.Statements.Statements.AdmissibleFields.ExactLifts
import Gln.Functoriality.SmallRank.AutomorphicForms.SolubleTransfers.UnitaryNormalization
import Gln.Functoriality.SmallRank.AutomorphicForms.SystemsOfForms.Basic
import Gln.Functoriality.SmallRank.AutomorphicForms.TotallyRealFunctoriality.BaseChangeInduction
import Gln.Functoriality.SmallRank.AutomorphicForms.SolubleTransfers.TensorProductBaseCase
import Gln.Functoriality.SmallRank.AutomorphicForms.TensorProduct.ConjugateSelfTwists
import Gln.Functoriality.SmallRank.AutomorphicForms.SolubleTransfers.NonUnitaryCyclicLifts
import Gln.Functoriality.SmallRank.AutomorphicForms.WeakLifts.EulerPolynomials
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.SatakeFrobeniusTraces
import Gln.Functoriality.SmallRank.AutomorphicForms.ArthurClozel.StrongLifting
import Gln.Functoriality.SmallRank.GaloisRepresentations.RankOne.ParameterOperations
section
open NumberField Filter
open scoped Classical Pointwise
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AdmissibleField.UnitaryExactLifts
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction SolubleTowers SolubleTowers.N
open SolubleTowers.N.DeepCharacterCandidates
open BaseChangeAndInduction.UnitarityOfLifts (uu yy U unitaryNormalisation_unitary f_eq)
open AutomorphicTensorProduct (twA twF sumTwistedBaseChange absTwist_unitaryPart U_twF)
section
variable {K K' : Fld} [NumberField K] [NumberField K']
theorem bcU (H : Prerequisites₂) (h : K ≤ K') (m : IsSolubleTotallyRealCompositumPair K K') (A : Isob K) (u : AutomorphicTensorProduct.Unit A) :
    ∃ B : Isob K', AutomorphicTensorProduct.Unit B ∧ wS B = CharacterSystemRestriction K' (wS A) ∧ WBC h A B ∧ rank B = rank A ∧
      ∀ w, SphI A (und h w) → SphI B w ∧ satI B w = (satI A (und h w)).map (· ^ fd h w) := by
  obtain ⟨B₁, x⟩ := (H.mx K K' m).2 A u
  have w₁ := (H.xw K K' h A B₁).2.1 u x
  obtain ⟨B₂, u₂, r₂, -, sp⟩ := (H.mw K K' h m).2 A u
  have w₂ : WBC h A B₂ := by
    filter_upwards [BaseChangeAndInduction.eventually_placeUnder (h := h) (BaseChangeAndInduction.UnitarityOfLifts.all_sph H.I.glob A)] with w s using (sp w s).2
  have e : B₁ = B₂ := H.I.smo K' _ _ x.1 u₂ (by
    filter_upwards [w₁, w₂] with w a b
    rw [a, b])
  subst e
  exact ⟨B₁, x.1, x.2, w₁, r₂, sp⟩
theorem aiU (H : Prerequisites₂) (h : K ≤ K') (m : IsSolubleTotallyRealCompositumPair K K') (B : Isob K') (u : AutomorphicTensorProduct.Unit B) :
    ∃ A : Isob K, AutomorphicTensorProduct.Unit A ∧ wS A = IndS K K' (wS B) ∧ IsWeakAutomorphicInduction h B A := by
  obtain ⟨A, x⟩ := (H.mx K K' m).1 B u
  exact ⟨A, x.1, x.2, (H.xw K K' h A B).1 u x⟩
theorem weilInduction_of_system_eq (H : Prerequisites₂) (h : K ≤ K') {A : Isob K} {B : Isob K'} (e : wS A = IndS K K' (wS B)) : TotallyRealFunctoriality.IsWeilInduction h B A := by
  intro v
  have hP := (ptV K v).max
  have sB := (H.ws K' B 0).1
  have sA := (H.ws K A 0).1
  have hv : (PolarisedDeformation.pt K _ hP).v = v :=
    IsDedekindDomain.HeightOneSpectrum.ext ((PolarisedDeformation.pt K _ hP).ov.symm.trans (ptV K v).ov)
  funext g
  rw [← weilSystem_placePoint_eq_localChar]
  by_cases hg : g ∈ WW K (ptV K v).P
  · have D := SystemsOfFormsBasic.decomp_g h _ hP (fun w => mv (ptV K v) (ptV K' w)) (fun w hw => by
      rw [hv] at hw
      have m := mv_spec h v w hw
      exact ⟨m.1, by rw [← m.2]; exact (ptV K' w).ov⟩) (wS B) sB.2.2 hg
    rw [hv] at D
    rw [e]
    show ∑ᶠ t : Gal K ⧸ (Gal K').subgroupOf (Gal K), _ = _
    rw [D, Finset.sum_apply]
    refine Finset.sum_congr rfl fun w hw => ?_
    have m := mv_spec h v w hw
    have hg' : g ∈ (ptV K v).W := hg
    rw [restrictConjCharacter_of_mem hg', inv_inv, ← m.2, weilSystem_placePoint_eq_localChar]
    rfl
  · rw [isCharacterSystem_eq_zero_of_not_mem sA hP hg, Finset.sum_apply]
    refine (Finset.sum_eq_zero fun w _ => ?_).symm
    have hg' : g ∉ (ptV K v).W := hg
    simp [restrictConjCharacter, subgroupExtendByZero₃, hg']
end
end AdmissibleField.UnitaryExactLifts
end
end
section
open NumberField Filter
open scoped Classical Pointwise
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AdmissibleField.UnitaryExactLifts
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction SolubleTowers SolubleTowers.N
open SolubleTowers.N.DeepCharacterCandidates
open BaseChangeAndInduction.UnitarityOfLifts (uu yy U unitaryNormalisation_unitary f_eq)
open AutomorphicTensorProduct (twA twF sumTwistedBaseChange absTwist_unitaryPart U_twF)
section
variable {K K' : Fld} [NumberField K] [NumberField K']
theorem tw_U (ξ : CF K') : (twA (yy ξ) {U ξ} : Isob K') = {ξ} := by
  rw [twA, Multiset.map_singleton, absTwist_unitaryPart]
theorem isCharacterSystem_heckeCharacter (H : Prerequisites₂) (η : Hecke K) : IsCharacterSystem K 1 (LocalLanglandsCorrespondence.hq η) := by
  have s := (H.ws K (CMBaseChange.heckeCharIsobaric η) 0).1
  rw [((H.ws K (CMBaseChange.heckeCharIsobaric η) 0).2.2.2.2.1 η).2] at s
  simpa [rank, CMBaseChange.heckeCharIsobaric] using s
theorem wS_twist_eq_induction (H : Prerequisites₂) (h : K ≤ K') (ξ : CF K') {A : Isob K} (e : wS A = IndS K K' (wS {U ξ})) :
    wS (twA (yy ξ) A) = IndS K K' (wS {ξ}) := by
  have sB := (H.ws K' ({U ξ} : Isob K') 0).1
  have t := ((H.syA K K' h (rank ({U ξ} : Isob K')) 1 (wS {U ξ}) (LocalLanglandsCorrespondence.hq (Hecke.abs K (yy ξ)))).1 sB).2.1 (isCharacterSystem_heckeCharacter H _)
  rw [UnitaryNormalization.wS_twA_eq_mul_hq_abs H.ws, e, ← t, SystemInvariantPart.resSystem_heckeSystem h, UnitaryNormalization.heckeCharCompNorm_abs h, ← UnitaryNormalization.wS_twA_eq_mul_hq_abs H.ws, tw_U]
theorem induceSystem_zero : IndS K K' (0 : PrimeIndexedFunctionSystem) = 0 := by
  funext P g
  simp [IndS]
theorem wS_cqA_eq_induction (H : Prerequisites₂) (h : K ≤ K') (Aξ : CF K' → Isob K) (B : Isob K')
    (e : ∀ ξ ∈ B, wS (Aξ ξ) = IndS K K' (wS {U ξ})) : wS (sumTwistedBaseChange Aξ B) = IndS K K' (wS B) := by
  induction B using Multiset.induction_on with
  | empty => simp [sumTwistedBaseChange, UnitaryNormalization.weilSystem_zero_eq H.ws, induceSystem_zero]
  | cons a s ih =>
    have i := ih fun ρ m => e ρ (Multiset.mem_cons_of_mem m)
    have c : sumTwistedBaseChange Aξ (a ::ₘ s) = twA (yy a) (Aξ a) + sumTwistedBaseChange Aξ s := by simp [sumTwistedBaseChange]
    have sa := (H.ws K' ({a} : Isob K') 0).1
    have ss := (H.ws K' s 0).1
    have d := (((H.syA K K' h _ _ _ _).1 sa).2.2.1 ss).2.2
    rw [c, (H.ws K _ _).2.1, i, wS_twist_eq_induction H h a (e a (Multiset.mem_cons_self a s)), ← Multiset.singleton_add,
      (H.ws K' _ _).2.1, d]
theorem isWeakInduction_iff_eventually_euler {h : K ≤ K'} {B : Isob K'} {A : Isob K} :
    IsWeakAutomorphicInduction h B A ↔ ∀ᶠ v in cofinite, eulerPolynomial₂ (satI A v) = CMBaseChange.inducedEulerFactor h B v := by
  refine Filter.eventually_congr (Eventually.of_forall fun v => ?_)
  rw [CMBaseChange.inducedEulerFactor, BaseChangeAndInduction.Ai.finprod_places_over_eq_prod]
theorem isWeakInduction_absTwist (H : Prerequisites₂) (h : K ≤ K') (ξ : CF K') {A₀ : Isob K} (w : IsWeakAutomorphicInduction h {U ξ} A₀) : IsWeakAutomorphicInduction h {ξ} (twA (yy ξ) A₀) := by
  rw [isWeakInduction_iff_eventually_euler] at w ⊢
  filter_upwards [w, BaseChangeAndInduction.UnitarityOfLifts.all_sph H.I.glob A₀, BaseChangeAndInduction.ev_ov'.1 (BaseChangeAndInduction.UnitarityOfLifts.all_sph H.I.glob ({U ξ} : Isob K'))] with v e s t
  have := NonUnitaryCyclicLifts.ai1 H.I h (U ξ) (yy ξ) v s t e
  rwa [absTwist_unitaryPart] at this
theorem isWeakInduction_cqA (H : Prerequisites₂) (h : K ≤ K') (Aξ : CF K' → Isob K) (B : Isob K') (w : ∀ ξ ∈ B, IsWeakAutomorphicInduction h {U ξ} (Aξ ξ)) :
    IsWeakAutomorphicInduction h B (sumTwistedBaseChange Aξ B) := by
  induction B using Multiset.induction_on with
  | empty =>
    rw [isWeakInduction_iff_eventually_euler]
    refine Eventually.of_forall fun v => ?_
    simp [sumTwistedBaseChange, satI, eulerPolynomial₂, NonUnitaryCyclicLifts.inducedEulerFactor_zero]
  | cons a s ih =>
    have i := ih fun ρ m => w ρ (Multiset.mem_cons_of_mem m)
    have c : sumTwistedBaseChange Aξ (a ::ₘ s) = twA (yy a) (Aξ a) + sumTwistedBaseChange Aξ s := by simp [sumTwistedBaseChange]
    have t := isWeakInduction_absTwist H h a (w a (Multiset.mem_cons_self a s))
    rw [isWeakInduction_iff_eventually_euler] at i t ⊢
    filter_upwards [i, t] with v p q
    rw [c, NonUnitaryCyclicLifts.satake_isobaric_add₃, NonUnitaryCyclicLifts.eulerPoly_add₆, ← Multiset.singleton_add, NonUnitaryCyclicLifts.inducedEulerFactor_add, p, q]
theorem isWeakInduction_unique₄ (H : Prerequisites₂) {h : K ≤ K'} {B : Isob K'} {A A₀ : Isob K} (w : IsWeakAutomorphicInduction h B A) (w₀ : IsWeakAutomorphicInduction h B A₀) : A = A₀ := by
  rw [isWeakInduction_iff_eventually_euler] at w w₀
  refine AutomorphicTensorProduct.strongMultiplicityOneNonunitary_holds H.I K A A₀ ?_
  filter_upwards [w, w₀, BaseChangeAndInduction.UnitarityOfLifts.all_sph H.I.glob A, BaseChangeAndInduction.UnitarityOfLifts.all_sph H.I.glob A₀] with v p q s t
  exact BaseChangeAndInduction.eq_of_eulerPoly_eq (LocalLanglandsCorrespondence.pg.ne_zero_of_mem_satake_isobaric H.I s) (LocalLanglandsCorrespondence.pg.ne_zero_of_mem_satake_isobaric H.I t) (p.trans q.symm)
end
end AdmissibleField.UnitaryExactLifts
end
end
section
open NumberField Filter
open scoped Classical Pointwise
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AdmissibleField.UnitaryExactLifts
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction SolubleTowers SolubleTowers.N
open BaseChangeAndInduction.UnitarityOfLifts (uu yy U unitaryNormalisation_unitary f_eq)
open AutomorphicTensorProduct (twA twF sumTwistedBaseChange absTwist_unitaryPart U_twF)
section
variable {K K' : Fld} [NumberField K] [NumberField K']
theorem par_sh (S : SupercuspidalCorrespondenceExists) (x : Pt) {n : ℕ} (f : Cusp x.k (Fin n)) (y : ℝ) :
    (f.twAbs y).par x = SymmetricPowerDeduction.Loc.shift y (f.par x) :=
  (LocalCoefficients.Det.parOps S _ x f).2.2.1 _
theorem isobaricParameter_singleton₂ (x : Pt) (a : CF x.k) : LocalLanglandsCorrespondence.parI x {a} = a.f.par x := Multiset.singleton_bind _ _
theorem isobaricParameter_add₂ (x : Pt) (A B : Isob x.k) : LocalLanglandsCorrespondence.parI x (A + B) = LocalLanglandsCorrespondence.parI x A + LocalLanglandsCorrespondence.parI x B := Multiset.add_bind _ _ _
theorem isobaricParameter_absTwist (S : SupercuspidalCorrespondenceExists) (x : Pt) (y : ℝ) (B : Isob x.k) : LocalLanglandsCorrespondence.parI x (twA y B) = SymmetricPowerDeduction.Loc.shift y (LocalLanglandsCorrespondence.parI x B) := by
  unfold LocalLanglandsCorrespondence.parI twA SymmetricPowerDeduction.Loc.shift
  rw [Multiset.bind_map, Multiset.map_bind]
  exact Multiset.bind_congr fun a _ => par_sh S x a.f y
theorem par_U (S : SupercuspidalCorrespondenceExists) (x : Pt) (ρ : CF x.k) : ρ.f.par x = SymmetricPowerDeduction.Loc.shift (yy ρ) ((U ρ).f.par x) :=
  (congrArg (fun f => Cusp.par x f) (f_eq ρ)).trans (par_sh S x (uu ρ) (yy ρ))
theorem isobaricParameter_eq_shift_unitary (S : SupercuspidalCorrespondenceExists) (v : AutomorphicTensorProduct.Pl K) (ρ : CF K) :
    LocalLanglandsCorrespondence.parI (ptV K v) {ρ} = SymmetricPowerDeduction.Loc.shift (yy ρ) (LocalLanglandsCorrespondence.parI (ptV K v) {U ρ}) :=
  (isobaricParameter_singleton₂ (ptV K v) ρ).trans ((par_U S (ptV K v) ρ).trans (congrArg _ (isobaricParameter_singleton₂ (ptV K v) (U ρ)).symm))
theorem restrictParameter_add₂ (x y : Pt) (s : G) (φ ψ : Par x) : resP x y s (φ + ψ) = resP x y s φ + resP x y s ψ := Multiset.add_bind _ _ _
theorem induceParameter_add (x y : Pt) (s : G) (φ ψ : Par y) : indP x y s (φ + ψ) = indP x y s φ + indP x y s ψ := Multiset.add_bind _ _ _
theorem induceParameter_shift (x y : Pt) (s : G) (c : ℝ) (φ : Par y) : indP x y s (SymmetricPowerDeduction.Loc.shift c φ) = SymmetricPowerDeduction.Loc.shift c (indP x y s φ) := by
  unfold indP SymmetricPowerDeduction.Loc.shift
  rw [Multiset.bind_map, Multiset.map_bind]
  exact Multiset.bind_congr fun a _ => (Multiset.map_map (fun a : (locOf x).Irr × ℝ => (a.1, a.2 + c))
    (fun c : (locOf x).Irr => (c, a.2)) (induceIndecomposable x y s a.1)).symm
theorem shift_sum {ι : Type} (s : Finset ι) (x : Pt) (c : ℝ) (T : ι → Par x) :
    SymmetricPowerDeduction.Loc.shift c (∑ i ∈ s, T i) = ∑ i ∈ s, SymmetricPowerDeduction.Loc.shift c (T i) := ArthurClozelStrongLifting.multiset_map_finset_sum₂₁ s T _
theorem indFin_add (h : K ≤ K') (φ ψ : ∀ w, Par (ptV K' w)) (v : AutomorphicTensorProduct.Pl K) :
    indFin h (fun w => φ w + ψ w) v = indFin h φ v + indFin h ψ v := by
  simp only [indFin, induceParameter_add, Finset.sum_add_distrib]
theorem indFin_shift (h : K ≤ K') (c : ℝ) (φ : ∀ w, Par (ptV K' w)) (v : AutomorphicTensorProduct.Pl K) :
    indFin h (fun w => SymmetricPowerDeduction.Loc.shift c (φ w)) v = SymmetricPowerDeduction.Loc.shift c (indFin h φ v) := by
  simp only [indFin, induceParameter_shift]
  exact (shift_sum _ _ _ _).symm
theorem parameter_sumTwistedBaseChange_eq_restrict (S : SupercuspidalCorrespondenceExists) (h : K ≤ K') {Bρ : CF K → Isob K'} {A : Isob K} {v : AutomorphicTensorProduct.Pl K} {w : AutomorphicTensorProduct.Pl K'}
    (e : ∀ ρ ∈ A, LocalLanglandsCorrespondence.parI (ptV K' w) (Bρ ρ) = resP (ptV K v) (ptV K' w) (mv (ptV K v) (ptV K' w)) (LocalLanglandsCorrespondence.parI (ptV K v) {U ρ})) :
    LocalLanglandsCorrespondence.parI (ptV K' w) (sumTwistedBaseChange Bρ A) = resP (ptV K v) (ptV K' w) (mv (ptV K v) (ptV K' w)) (LocalLanglandsCorrespondence.parI (ptV K v) A) := by
  induction A using Multiset.induction_on with
  | empty => simp [sumTwistedBaseChange, LocalLanglandsCorrespondence.parI, resP]
  | cons a s ih =>
    have i := ih fun ρ m => e ρ (Multiset.mem_cons_of_mem m)
    have c : sumTwistedBaseChange Bρ (a ::ₘ s) = twA (yy a) (Bρ a) + sumTwistedBaseChange Bρ s := by simp [sumTwistedBaseChange]
    rw [c, isobaricParameter_add₂, i, isobaricParameter_absTwist S, e a (Multiset.mem_cons_self a s), ← Multiset.singleton_add, isobaricParameter_add₂, restrictParameter_add₂,
      isobaricParameter_eq_shift_unitary S v a, ArthurClozelStrongLifting.restrictParameter_shift]
theorem parameter_sumTwistedBaseChange_eq_induce (S : SupercuspidalCorrespondenceExists) (h : K ≤ K') {Aξ : CF K' → Isob K} {B : Isob K'} {v : AutomorphicTensorProduct.Pl K}
    (e : ∀ ξ ∈ B, LocalLanglandsCorrespondence.parI (ptV K v) (Aξ ξ) = indFin h (fun w => LocalLanglandsCorrespondence.parI (ptV K' w) {U ξ}) v) :
    LocalLanglandsCorrespondence.parI (ptV K v) (sumTwistedBaseChange Aξ B) = indFin h (fun w => LocalLanglandsCorrespondence.parI (ptV K' w) B) v := by
  induction B using Multiset.induction_on with
  | empty => simp [sumTwistedBaseChange, LocalLanglandsCorrespondence.parI, indFin, indP]
  | cons a s ih =>
    have i := ih fun ρ m => e ρ (Multiset.mem_cons_of_mem m)
    have c : sumTwistedBaseChange Aξ (a ::ₘ s) = twA (yy a) (Aξ a) + sumTwistedBaseChange Aξ s := by simp [sumTwistedBaseChange]
    have d : (fun w => LocalLanglandsCorrespondence.parI (ptV K' w) (a ::ₘ s)) =
        fun w => SymmetricPowerDeduction.Loc.shift (yy a) (LocalLanglandsCorrespondence.parI (ptV K' w) {U a}) + LocalLanglandsCorrespondence.parI (ptV K' w) s := by
      funext w
      rw [← Multiset.singleton_add, isobaricParameter_add₂, isobaricParameter_eq_shift_unitary S w a]
    rw [c, isobaricParameter_add₂, i, isobaricParameter_absTwist S, e a (Multiset.mem_cons_self a s), d, indFin_add, indFin_shift]
end
end AdmissibleField.UnitaryExactLifts
end
end
section
open NumberField Filter
open scoped Classical Pointwise
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AdmissibleField
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction SolubleTowers SolubleTowers.N
open BaseChangeAndInduction.UnitarityOfLifts (uu yy U unitaryNormalisation_unitary f_eq)
open AutomorphicTensorProduct (twA twF sumTwistedBaseChange absTwist_unitaryPart U_twF)
open AdmissibleField.UnitaryExactLifts
theorem weakTensorProductsExist_holds (H : Prerequisites₂) : AdmissibleField.In.WeakTensorProductsExist := by
  intro K _ a X Z uX uZ
  obtain ⟨F, L, _, tF, hF, hL, s⟩ := a
  obtain ⟨B, t⟩ := H.second_assembled_auxiliary_statement F K hF tF ⟨hF, L, hL, s⟩ X Z uX uZ
  have W : IsWeakTensorProduct₂ X Z B := (SolubleTowers.Tc.eventually_goodPlace₂ H.I hF (X + Z)).mono fun w g => (t w trivial g).2
  exact ⟨B, AutomorphicTensorProduct.conjugate_selfTwist_rank_of_hypotheses H.I K X Z B W, W⟩
namespace UnitaryExactLifts
section
variable {K K' : Fld} [NumberField K] [NumberField K']
theorem unitary_sumTwistedBaseChange {k k' : Fld} [NumberField k] [NumberField k'] {Bρ : CF k → Isob k'} {A : Isob k}
    (u : ∀ ρ, AutomorphicTensorProduct.Unit (Bρ ρ)) (uA : AutomorphicTensorProduct.Unit A) : AutomorphicTensorProduct.Unit (sumTwistedBaseChange Bρ A) := fun π m => by
  obtain ⟨ρ, mρ, ξ, mξ, rfl⟩ := AutomorphicTensorProduct.exists_of_mem_sumTwistedBaseChange m
  rw [TotallyRealFunctoriality.T3.realExponent_eq_zero_of_unitary (uA ρ mρ), AutomorphicTensorProduct.absTwist_cuspForm_zero]
  exact u ρ ξ mξ
theorem res_one (H : Prerequisites₂) (h : K ≤ K') {A : Isob K} {B : Isob K'} (uA : AutomorphicTensorProduct.Unit A) (uB : AutomorphicTensorProduct.Unit B)
    (e : wS B = CharacterSystemRestriction K' (wS A)) {v w} (o : AutomorphicRepresentationsGL.PlaceLiesOver₆ h v w) :
    LocalLanglandsCorrespondence.parI (ptV K' w) B = resP (ptV K v) (ptV K' w) (mv (ptV K v) (ptV K' w)) (LocalLanglandsCorrespondence.parI (ptV K v) A) := by
  refine TotallyRealFunctoriality.x2.par_res H.Z H.recT H.smf H.recS h A B uA uB (fun P hP => ?_) o
  have := congrFun e P
  rw [SystemsOfFormsBasic.weilSystem_of_isMaximal _ hP, CharacterSystemRestriction, SystemsOfFormsBasic.weilSystem_of_isMaximal _ hP] at this
  exact this
theorem ind_one (H : Prerequisites₂) (h : K ≤ K') (ξ : CF K') {A : Isob K} (uA : AutomorphicTensorProduct.Unit A) (e : wS A = IndS K K' (wS {U ξ})) (v : AutomorphicTensorProduct.Pl K) :
    LocalLanglandsCorrespondence.parI (ptV K v) A = indFin h (fun w => LocalLanglandsCorrespondence.parI (ptV K' w) {U ξ}) v := by
  have p := TotallyRealFunctoriality.x2.par_ind H.Z H.smf H.recS h (⟨(U ξ).1, (U ξ).2, unitaryNormalisation_unitary ξ⟩ : UC K') A uA (weilInduction_of_system_eq H h e) v
  refine p.trans (congrArg (fun φ => indFin h φ v) (funext fun w => ?_))
  exact (isobaricParameter_singleton₂ (ptV K' w) (U ξ)).symm
end
end UnitaryExactLifts
theorem lifts (H : Prerequisites₂) (MA : AdmissibleField.In.MixAdm) : AdmissibleField.In.Lifts := by
  intro K K' _ _ h a a'
  have m := MA K K' h a a'
  refine ⟨fun A => ?_, fun B => ?_⟩
  · have X := fun ρ : CF K => bcU H h m {U ρ} (NonUnitaryCyclicLifts.unitary_unitaryNormalization ρ)
    choose Bρ uB xB wB rB sB using X
    have W := TotallyRealFunctoriality.T3.weakBaseChange_sumTwistedBaseChange H.I h (Bρ := Bρ) (A := A) fun ρ _ => wB ρ
    refine ⟨sumTwistedBaseChange Bρ A, W, BaseChangeAndInduction.rank_eq_of_weakBaseChange H.I.glob W, unitary_sumTwistedBaseChange uB, fun w hw => ?_⟩
    have X : ∀ ρ ∈ A, SphI (Bρ ρ) w ∧ satI (Bρ ρ) w = (satI {U ρ} (und h w)).map (· ^ fd h w) := fun ρ m =>
      sB ρ w (NonUnitaryCyclicLifts.spherical_unitaryNormalization (hw ρ m))
    refine ⟨fun π m => ?_, ?_⟩
    · obtain ⟨ρ, mρ, ξ, mξ, rfl⟩ := AutomorphicTensorProduct.exists_of_mem_sumTwistedBaseChange m
      exact AutomorphicTensorProduct.Sl.sph_abs _ ((X ρ mρ).1 ξ mξ)
    · rw [sumTwistedBaseChange, AutomorphicTensorProduct.isobaricSatake_bind, satI, Multiset.map_bind]
      refine Multiset.bind_congr fun ρ m => ?_
      have := NonUnitaryCyclicLifts.bc1 H.I h (U ρ) (yy ρ) w (X ρ m).1 (NonUnitaryCyclicLifts.spherical_unitaryNormalization (hw ρ m)) (X ρ m).2
      rwa [absTwist_unitaryPart, AutomorphicTensorProduct.isobaric_satake_singleton] at this
  · have X := fun ξ : CF K' => aiU H h m {U ξ} (NonUnitaryCyclicLifts.unitary_unitaryNormalization ξ)
    choose Aξ uA xA wA using X
    exact ⟨sumTwistedBaseChange Aξ B, isWeakInduction_cqA H h Aξ B fun ξ _ => wA ξ, unitary_sumTwistedBaseChange uA⟩
theorem exRes (H : Prerequisites₂) (MA : AdmissibleField.In.MixAdm) : AdmissibleField.In.ExRes := by
  intro K K' _ _ h a a' A A' W
  have m := MA K K' h a a'
  have X := fun ρ : CF K => bcU H h m {U ρ} (NonUnitaryCyclicLifts.unitary_unitaryNormalization ρ)
  choose Bρ uB xB wB rB sB using X
  have W₀ := TotallyRealFunctoriality.T3.weakBaseChange_sumTwistedBaseChange H.I h (Bρ := Bρ) (A := A) fun ρ _ => wB ρ
  obtain rfl : A' = sumTwistedBaseChange Bρ A := AutomorphicTensorProduct.strongMultiplicityOneNonunitary_holds H.I K' _ _ (by
    filter_upwards [W, W₀] with w p q
    rw [p, q])
  exact ⟨UnitaryNormalization.wS_cqA_eq_ResS H.ws h Bρ A fun ρ _ => xB ρ, fun v w o =>
    parameter_sumTwistedBaseChange_eq_restrict H.Z h fun ρ _ => res_one H h (NonUnitaryCyclicLifts.unitary_unitaryNormalization ρ) (uB ρ) (xB ρ) o⟩
theorem exInd (H : Prerequisites₂) (MA : AdmissibleField.In.MixAdm) : AdmissibleField.In.ExInd := by
  intro K K' _ _ h a a' A B W
  have m := MA K K' h a a'
  have X := fun ξ : CF K' => aiU H h m {U ξ} (NonUnitaryCyclicLifts.unitary_unitaryNormalization ξ)
  choose Aξ uA xA wA using X
  obtain rfl : A = sumTwistedBaseChange Aξ B := isWeakInduction_unique₄ H W (isWeakInduction_cqA H h Aξ B fun ξ _ => wA ξ)
  exact ⟨wS_cqA_eq_induction H h Aξ B fun ξ _ => xA ξ, fun v =>
    parameter_sumTwistedBaseChange_eq_induce H.Z h fun ξ _ => ind_one H h ξ (uA ξ) (xA ξ) v⟩
end AdmissibleField
end
end
