import Gln.Functoriality.SmallRank.AutomorphicForms.SystemsOfForms.MatrixAveraging
import Gln.Functoriality.SmallRank.GaloisRepresentations.SolubleArtin.LocalFactors
import Gln.Functoriality.SmallRank.GaloisRepresentations.SolubleArtin.CocycleRestriction
import Gln.Functoriality.SmallRank.AutomorphicForms.SolubleTransfers.SymmetricPowerInduction
import Gln.Functoriality.SmallRank.GaloisRepresentations.SolubleArtin.MonomialOrbits
import Gln.Functoriality.SmallRank.AutomorphicForms.SolubleTransfers.AlmostEverywhereTempered
import Gln.Functoriality.SmallRank.AutomorphicForms.CMBaseChange.WeakLiftUniqueness
import Gln.Functoriality.SmallRank.ClassFieldTheory.CyclicExtensions.LocalComponents
import Gln.Functoriality.SmallRank.LFunctions.TensorProduct.StrongMultiplicityOne
import Gln.Functoriality.SmallRank.AutomorphicForms.SolubleTransfers.CyclicStepTranslation
import Gln.Functoriality.SmallRank.ClassFieldTheory.ArtinMap.TraceNormFormulas
import Gln.Functoriality.SmallRank.GaloisRepresentations.SolubleArtin.InductionConfiguration
import Gln.Functoriality.SmallRank.AutomorphicForms.CyclicBaseChange.UnitaryTwists
import Gln.Functoriality.SmallRank.LFunctions.QuadraticBaseChangeGL2.RealPlace
import Gln.Functoriality.SmallRank.LFunctions.EpsilonFactors.MackeyDecomposition
section
open NumberField Filter
open scoped Classical Pointwise
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SolubleTowers.SystemSatakeClasses
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction LocalLanglandsCorrespondence LocalLanglandsCorrespondence.pg LocalLanglandsCorrespondence.virtualInductionSum_of_inputs
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm)
open SolubleTowers.N
variable {k K : Fld} [NumberField k] [NumberField K]

theorem cS_W (ψ : Gal K →* ℂˣ) {P : Ideal Zb} (hP : P.IsMaximal) {g : G} (hg : g ∈ WW K P) :
    cS K ψ P g = (ψ ⟨g, InductionMatching.W_le P hP hg⟩ : ℂ) := by
  rw [cS, if_pos hP, restrictConjCharacter_of_mem hg]
  simp only [inv_one, one_mul, mul_one]
  exact subgroupExtendByZero_of_mem₂ _ (InductionMatching.W_le P hP hg)
theorem cS_out (ψ : Gal K →* ℂˣ) (P : Ideal Zb) {g : G} (hg : g ∉ WW K P) : cS K ψ P g = 0 := by
  rw [cS]; split_ifs
  · exact restrictConjCharacter_of_not_mem hg
  · rfl
theorem charSystem_nonmaximal_eq_zero (ψ : Gal K →* ℂˣ) {P : Ideal Zb} (hP : ¬ P.IsMaximal) : cS K ψ P = 0 := by
  rw [cS, if_neg hP]
theorem cS_mul (ψ ψ' : Gal K →* ℂˣ) : cS K (ψ * ψ') = cS K ψ * cS K ψ' := by
  funext P g
  by_cases hP : P.IsMaximal
  · by_cases hg : g ∈ WW K P
    · simp [Pi.mul_apply, cS_W _ hP hg]
    · simp [Pi.mul_apply, cS_out _ P hg]
  · simp [Pi.mul_apply, charSystem_nonmaximal_eq_zero _ hP]
theorem mul_cS_one {m : ℕ} {Θ : PrimeIndexedFunctionSystem} (h : IsCharacterSystem K m Θ) : Θ * cS K 1 = Θ := by
  funext P g
  by_cases hP : P.IsMaximal
  · by_cases hg : g ∈ WW K P
    · simp [Pi.mul_apply, cS_W _ hP hg]
    · have := ((galA (PolarisedDeformation.pt K P hP) m m (Θ P) (Θ P)).1 (h.1 P hP)).2.1 g hg
      simp [Pi.mul_apply, this]
  · simp [Pi.mul_apply, charSystem_nonmaximal_eq_zero _ hP, h.2.1 P hP]
theorem res_cS (h : k ≤ K) (ψ : Gal k →* ℂˣ) : CharacterSystemRestriction K (cS k ψ) = cS K (ψ.comp (inc h)) := by
  funext P g
  by_cases hP : P.IsMaximal
  · by_cases hg : g ∈ WW K P
    · obtain ⟨f, -, -, e, -⟩ := M9.sub_data h P hP
      have hg' : g ∈ WW k P := by rw [e] at hg; exact hg.1
      rw [CharacterSystemRestriction, restrictConjCharacter_of_mem hg, cS_W _ hP hg]
      simp only [inv_one, one_mul, mul_one]
      rw [cS_W _ hP hg']
      rfl
    · rw [CharacterSystemRestriction, restrictConjCharacter_of_not_mem hg, cS_out _ _ hg]
  · rw [CharacterSystemRestriction, charSystem_nonmaximal_eq_zero _ hP, charSystem_nonmaximal_eq_zero _ hP]
    by_cases hg : g ∈ WW K P
    · rw [restrictConjCharacter_of_mem hg]; rfl
    · rw [restrictConjCharacter_of_not_mem hg]; rfl
theorem weilSystem_apply_spherical (I : In) (Z : SupercuspidalCorrespondenceExists) (A : Isob K) (P : Ideal Zb) (hP : P.IsMaximal) (s : SphI A (PolarisedDeformation.pt K P hP).v) {g : G}
    (hg : g ∈ WW K P) : wS A P g = ((satI A (PolarisedDeformation.pt K P hP).v).map (· ^ (-deg K P g))).sum := by
  rw [wS, dif_pos hP, rect.isobaricChar_eq_sum_isobaricSupport Z I.glob (recS galA) (PolarisedDeformation.pt K P hP) A]
  obtain ⟨sc, hs⟩ := Z (PolarisedDeformation.pt K P hP)
  have key : ∀ π ∈ A, ((supp (localComponentClass π.f (PolarisedDeformation.pt K P hP).v)).map (wc (PolarisedDeformation.pt K P hP))).sum g =
      ((AutomorphicTensorProduct.sat (π.f.loc (PolarisedDeformation.pt K P hP).v)).map (· ^ (-deg K P g))).sum := fun π m => by
    obtain ⟨-, -, -, -, -, -, -, -, -, G10, -⟩ := I.glob K _ π.f (PolarisedDeformation.pt K P hP).v π.2
    obtain ⟨-, Zm, e1, e2⟩ := G10 (s π m)
    rw [e1, e2, UnramifiedConstituents.multiset_map_sum_apply, Multiset.map_map, Multiset.map_map]
    refine congrArg _ (Multiset.map_congr rfl fun z _ => ?_)
    have c := UnramifiedConstituents.class_normPow_pointPlace_eq (k := K) P hP z
    have w := continuous_galois_character_reciprocity.wc_ch_eq_chQ Z hs (nu_cont (x := PolarisedDeformation.pt K P hP) z)
    simp only [Function.comp]
    rw [← c, w, UnramifiedConstituents.character_normPow_eq_pow_neg_deg (x := PolarisedDeformation.pt K P hP) z hg, UnramifiedConstituents.q_eq (x := PolarisedDeformation.pt K P hP)]
    rfl
  clear s
  induction A using Multiset.induction_on with
  | empty => simp [isobaricSupport, satI]
  | cons π A ih =>
    have a := ih fun ρ m => key ρ (Multiset.mem_cons_of_mem m)
    have b := key π (Multiset.mem_cons_self _ _)
    simp only [isobaricSupport, satI, Multiset.cons_bind, Multiset.map_add, Multiset.sum_add, Pi.add_apply] at a ⊢
    rw [a]
    exact congrArg (· + _) b
theorem sat_res (I : In) (Z : SupercuspidalCorrespondenceExists) (h : k ≤ K) {A : Isob k} {S : Isob K} {Θ : PrimeIndexedFunctionSystem} {P : Ideal Zb} (hP : P.IsMaximal)
    (hA : wS A P = Θ P) (hR : CharacterSystemRestriction K Θ P = wS S P) (sA : SphI A (PolarisedDeformation.pt k P hP).v) (sS : SphI S (PolarisedDeformation.pt K P hP).v) :
    satI S (PolarisedDeformation.pt K P hP).v = (satI A (PolarisedDeformation.pt k P hP).v).map (· ^ fd h (PolarisedDeformation.pt K P hP).v) := by
  obtain ⟨f, -, ef, e, d⟩ := M9.sub_data h P hP
  rw [ef]
  refine InductionMatching.sat_eq (k := K) P hP fun g hg => ?_
  have hg' : g ∈ WW k P := by rw [e] at hg; exact hg.1
  rw [← weilSystem_apply_spherical I Z S P hP sS hg, ← hR, CharacterSystemRestriction, restrictConjCharacter_of_mem hg, ← hA]
  simp only [inv_one, one_mul, mul_one]
  rw [weilSystem_apply_spherical I Z A P hP sA hg', Multiset.map_map, d g hg]
  refine congrArg _ (Multiset.map_congr rfl fun a _ => ?_)
  simp only [Function.comp]
  rw [← zpow_natCast, ← zpow_mul]
  congr 1
  ring
theorem ex_P (v : AutomorphicTensorProduct.Pl K) : ∃ P hP, (PolarisedDeformation.pt K P hP).v = v :=
  (CMBaseChange.f1 K K ⟨le_rfl, fun g hg h hh => mul_mem (mul_mem hg hh) (inv_mem hg)⟩).2.2.2.2.2.1 v
theorem weakBaseChange_of_system_restriction (I : In) (Z : SupercuspidalCorrespondenceExists) (h : k ≤ K) {A : Isob k} {S : Isob K} {Θ : PrimeIndexedFunctionSystem} (U : Finset (AutomorphicTensorProduct.Pl k))
    (hA : ∀ P hP, (PolarisedDeformation.pt k P hP).v ∉ U → wS A P = Θ P) (hR : CharacterSystemRestriction K Θ = wS S) : WBC h A S := by
  have e1 : ∀ᶠ v in cofinite, v ∉ U := U.finite_toSet.eventually_cofinite_notMem
  filter_upwards [BaseChangeAndInduction.eventually_placeUnder (h := h) e1, BaseChangeAndInduction.eventually_placeUnder (h := h) (UnitarityOfLifts.all_sph I.glob A), UnitarityOfLifts.all_sph I.glob S] with w a b c
  obtain ⟨P, hP, rfl⟩ := ex_P w
  rw [M9.under_pointPlace_of_le h P hP] at a b ⊢
  exact sat_res I Z h hP (hA P hP a) (congrFun hR P) b c
section orbit
variable {K' : Fld} [NumberField K'] {d : ℕ} {t : G} {τ : K' ≃+* K'} {μ : Hecke K}
theorem isWeakInduction_orbit_of_weakBaseChange (I : In) (D : CycExt K K' d t τ μ) (dp : d.Prime) {A : Isob K} {S : Isob K'} (w : WBC D.le A S) :
    IsWeakAutomorphicInduction D.le S (twistOrbitSum μ d A) := by
  have W0 : IsWeakAutomorphicInduction D.le {LocalBaseChange₃.trivialCuspForm K'} (twistOrbitSum μ d {LocalBaseChange₃.trivialCuspForm K}) :=
    ((I.p1 K K' d t τ _ D dp _ _ _ _ LocalBaseChange₃.unitary_trivialCuspForm LocalBaseChange₃.unitary_trivialCuspForm LocalBaseChange₃.unitary_trivialCuspForm LocalBaseChange₃.unitary_trivialCuspForm).1 (LocalBaseChange₃.weakBaseChange_one₃ D.le)).2.2.2.2
  rw [PolarisedDeformation.da.isWeakInduction_iff] at W0 ⊢
  filter_upwards [W0, (BaseChangeAndInduction.eventually_iff_forall_placesOver (h := D.le)).1 w, CMBaseChange.ae_orbT I μ d {LocalBaseChange₃.trivialCuspForm K}, CMBaseChange.ae_orbT I μ d A] with v e0 e2 a0 a1
  have E := LocalBaseChange₃.eulerPoly_tensor_eq_prod_expand (ov D.le v) (fd D.le) (satI (twistOrbitSum μ d {LocalBaseChange₃.trivialCuspForm K}) v) (fun _ => {1}) (satI A v)
    (by rw [e0]; exact Finset.prod_congr rfl fun x _ => by rw [LocalBaseChange₃.isobaricSatake_trivialCuspForm])
  simp only [CMBaseChange.tensor_singleton_one_left] at E
  have E4 : tens (satI (twistOrbitSum μ d {LocalBaseChange₃.trivialCuspForm K}) v) (satI A v) = satI (twistOrbitSum μ d A) v := by
    rw [a0, a1, CMBaseChange.tensor_finset_sum_left]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [LocalBaseChange₃.isobaricSatake_trivialCuspForm]
    simp only [tens, Multiset.map_singleton, Multiset.singleton_bind, one_mul]
    exact Multiset.map_congr rfl fun a _ => by ring
  rw [← E4, E]
  refine Finset.prod_congr rfl fun x hx => ?_
  rw [e2 x hx, BaseChangeAndInduction.mem_placesOver₆.1 hx]
theorem orb_eq (I : In) (D : CycExt K K' d t τ μ) (dp : d.Prime) {A A' : Isob K} {S : Isob K'} (w : WBC D.le A S)
    (w' : WBC D.le A' S) : twistOrbitSum μ d A = twistOrbitSum μ d A' := by
  have a := isWeakInduction_orbit_of_weakBaseChange I D dp w
  have b := isWeakInduction_orbit_of_weakBaseChange I D dp w'
  refine AutomorphicTensorProduct.strongMultiplicityOneNonunitary_holds I _ _ _ ?_
  filter_upwards [a, b, ae_card I.glob (twistOrbitSum μ d A), ae_card I.glob (twistOrbitSum μ d A')] with v x y c e
  exact eq_of_eulerPoly_eq c.2 e.2 (x.trans y.symm)
open BaseChangeAndInduction.TwistActionPoleCount in
theorem per (D : CycExt K K' d t τ μ) (dp : d.Prime) (a : CF K) : (HeckePowerTwist μ 1)^[d] a = a := by
  rw [At.it, Tt_fix_iff]
  exact PotentialAutomorphyCyclicTowers.tw_one _ fun x => Units.ext (by rw [hecke_val_pow, eta_pow AutomorphicTensorProduct.places D dp]; rfl)
open BaseChangeAndInduction.TwistActionPoleCount in
theorem twist_of (I : In) (hO : EqualOrbitSums) (D : CycExt K K' d t τ μ) (dp : d.Prime) {A : Isob K} {a : CF K} {S : Isob K'} (w : WBC D.le A S)
    (w' : WBC D.le {a} S) : ∃ j < d, A = {(HeckePowerTwist μ 1)^[j] a} := by
  have e := orb_eq I D dp w w'
  rw [At.twistOrbit_eq_sum_iterate, At.twistOrbit_eq_sum_iterate] at e
  obtain ⟨f, hf⟩ := hO (CF K) Unit (HeckePowerTwist μ 1) d A (fun _ => a) dp.pos (per D dp) (by simpa using e)
  refine ⟨f () % d, Nat.mod_lt _ dp.pos, ?_⟩
  have pp : Function.IsPeriodicPt (HeckePowerTwist μ 1) d a := per D dp a
  rw [pp.iterate_mod_apply, hf]
  simp
end orbit
end SolubleTowers.SystemSatakeClasses
end
end
section
open NumberField Filter
open scoped Classical Pointwise
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SolubleTowers.SystemSatakeClasses
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction LocalLanglandsCorrespondence LocalLanglandsCorrespondence.pg LocalLanglandsCorrespondence.virtualInductionSum_of_inputs
open SolubleTowers.N
variable {k K : Fld} [NumberField k] [NumberField K]
theorem galChar_mul_hasFiniteLevel {ψ ψ' : Gal K →* ℂˣ} (h : HasFiniteLevel₅ ψ) (h' : HasFiniteLevel₅ ψ') : HasFiniteLevel₅ (ψ * ψ') := by
  obtain ⟨N, fN, e⟩ := h
  obtain ⟨N', fN', e'⟩ := h'
  exact ⟨N ⊔ N', M9.fd_sup fN fN', fun g hg => by
    rw [MonoidHom.mul_apply, e g (Gal_anti le_sup_left hg), e' g (Gal_anti le_sup_right hg), mul_one]⟩
theorem hasFiniteLevel_galChar_inv {ψ : Gal K →* ℂˣ} (h : HasFiniteLevel₅ ψ) : HasFiniteLevel₅ ψ⁻¹ := by
  obtain ⟨N, fN, e⟩ := h
  exact ⟨N, fN, fun g hg => by rw [MonoidHom.inv_apply, e g hg, inv_one]⟩
theorem hasFiniteLevel_galChar_pow {ψ : Gal K →* ℂˣ} (h : HasFiniteLevel₅ ψ) (j : ℕ) : HasFiniteLevel₅ (ψ ^ j) := by
  obtain ⟨N, fN, e⟩ := h
  exact ⟨N, fN, fun g hg => by rw [MonoidHom.pow_apply, e g hg, one_pow]⟩
theorem hasFiniteLevel_restrict (h : k ≤ K) {ψ : Gal k →* ℂˣ} (f : HasFiniteLevel₅ ψ) : HasFiniteLevel₅ (ψ.comp (inc h)) := by
  obtain ⟨N, fN, e⟩ := f
  exact ⟨N, fN, fun g hg => e _ hg⟩
theorem temperedAE_of_unitary_rank_one (I : In) {a : CF K} (u : a.f.Unitary) (r : a.rk = 1) : CMBaseChange.IsTemperedAlmostEverywhere₃ {a} := by
  filter_upwards [UnitarityOfLifts.all_sph I.glob {a}, ae_card I.glob {a}] with v s c
  have sv : (a.f.loc v).Sph := s a (Multiset.mem_singleton_self _)
  refine ⟨s, fun α m => ?_⟩
  have ex := ((I.exp K a.rk a.f v a.2 u).1 sv).2
  have es : satI {a} v = AutomorphicTensorProduct.sat (a.f.loc v) := by simp [satI]
  have c1 : (AutomorphicTensorProduct.sat (a.f.loc v)).card = 1 := by
    rw [← es, c.1]; simp [rank, r]
  obtain ⟨β, hβ⟩ := Multiset.card_eq_one.1 c1
  rw [es, hβ, Multiset.mem_singleton] at m
  subst m
  rw [hβ] at ex
  simp only [Multiset.map_singleton, Multiset.singleton_inj] at ex
  have n0 : α ≠ 0 := c.2 α (by rw [es, hβ]; exact Multiset.mem_singleton_self _)
  have e1 : (‖α‖ : ℂ) ^ 2 = 1 := by
    rw [← Complex.conj_mul', ex, inv_mul_cancel₀ n0]
  have e2 : ‖α‖ ^ 2 = 1 := by exact_mod_cast e1
  nlinarith [norm_nonneg α, sq_nonneg (‖α‖ - 1), sq_nonneg (‖α‖ + 1)]
theorem step0 {F₀ L k' k'' : Fld} [NumberField k'] [NumberField k''] {d : ℕ} {s : G} {σ : k'' ≃+* k''} {η : Hecke k'}
    (C : CycExt k' k'' d s σ η) (b : k' ≤ L) (S : SolStep F₀ L) : ∃ E, k'' ≤ E ∧ SolStep F₀ E := by
  obtain ⟨ξ, hξ, -⟩ := C.hom
  obtain ⟨E, hS, hE⟩ := WeilDeligneTheory.B.core_field (Tw.sol_of S) (ξ.comp (Subgroup.inclusion (CharactersWithLocalConditions.Gal_anti b))) k''
    fun g hg => (hξ _).2 hg
  refine ⟨E, fun x hx => mem_of_fixed fun g hg => ?_, hS.step⟩
  obtain ⟨gL, f⟩ := (hE g).1 hg
  exact CharactersWithLocalConditions.mem_Gal.1 ((hξ _).1 (f 1 (one_mem _) ⟨g, gL⟩ (by simp))) x hx
theorem tw0 {F₀ L : Fld} {n : ℕ} {k K : Fld} (h : PrimeCyclicTowerLe n k K) (b : k ≤ L) (S : SolStep F₀ L) : ∃ E, K ≤ E ∧ SolStep F₀ E := by
  induction h with
  | refl n k => exact ⟨L, b, S⟩
  | step n k k' k'' d s σ η C _ hd ih =>
    obtain ⟨E, e, S'⟩ := ih b
    exact step0 C e S'
theorem adm_mid (T : TwF) {F M K : Fld} [NumberField F] (ad : Adm F) (s : SolStep F M) (h : F ≤ K) (hM : K ≤ M) : Adm K := by
  obtain ⟨F₀, L, nF, tr, a, b, S⟩ := ad
  obtain ⟨n, t⟩ := T.2.1 F M inferInstance s
  obtain ⟨E, e, S'⟩ := tw0 t b S
  exact ⟨F₀, E, nF, tr, a.trans h, hM.trans e, S'⟩
theorem card_fib' (h : k ≤ K) (φ : k →+* ℂ) :
    (Finset.univ.filter (fun φ' : K →+* ℂ => φ'.comp (incl h) = φ)).card = k.relfinrank K := by
  let _ := (incl h).toAlgebra
  let _ := φ.toAlgebra
  have fr : k.relfinrank K = Module.finrank k K := (relfinrank_eq h).1.trans (F.index_Gal h)
  have : FiniteDimensional k K := Module.Finite.of_restrictScalars_finite ℚ k K
  have e : {ψ : K →+* ℂ // ψ.comp (incl h) = φ} ≃ (K →ₐ[k] ℂ) :=
    { toFun ψ := { ψ.1 with commutes' := fun a => congrArg (fun f : k →+* ℂ => f a) ψ.2 }
      invFun f := ⟨f.toRingHom, RingHom.ext f.commutes⟩
      left_inv _ := rfl
      right_inv _ := rfl }
  rw [fr, ← AlgHom.card k K ℂ, ← Fintype.card_congr e, Fintype.card_subtype]
theorem emb_ext {A B : Fld} {C : Fld} (hA : A ≤ C) (hB : B ≤ C) (e : C = A ⊔ B) [NumberField C] [NumberField A] [NumberField B]
    (f f' : C →+* ℂ) (a : f.comp (incl hA) = f'.comp (incl hA)) (b : f.comp (incl hB) = f'.comp (incl hB)) : f = f' := by
  let E : IntermediateField ℚ Qb :=
    { carrier := {x | ∃ hx : x ∈ C, f ⟨x, hx⟩ = f' ⟨x, hx⟩}
      mul_mem' := fun {x y} ⟨hx, ex⟩ ⟨hy, ey⟩ => ⟨mul_mem hx hy, by
        have := map_mul f ⟨x, hx⟩ ⟨y, hy⟩
        have t := map_mul f' ⟨x, hx⟩ ⟨y, hy⟩
        rw [ex, ey, ← t] at this
        exact this⟩
      add_mem' := fun {x y} ⟨hx, ex⟩ ⟨hy, ey⟩ => ⟨add_mem hx hy, by
        have := map_add f ⟨x, hx⟩ ⟨y, hy⟩
        have t := map_add f' ⟨x, hx⟩ ⟨y, hy⟩
        rw [ex, ey, ← t] at this
        exact this⟩
      algebraMap_mem' := fun r => ⟨C.algebraMap_mem r, by
        have x1 := map_ratCast f r
        have x2 := map_ratCast f' r
        exact (congrArg f (Subtype.ext (by simp))).trans (x1.trans (x2.symm.trans (congrArg f' (Subtype.ext (by simp)))))⟩
      inv_mem' := fun x ⟨hx, ex⟩ => ⟨inv_mem hx, by
        have := map_inv₀ f ⟨x, hx⟩
        have t := map_inv₀ f' ⟨x, hx⟩
        rw [ex, ← t] at this
        exact this⟩ }
  have hAE : A ≤ E := fun x hx => ⟨hA hx, RingHom.congr_fun a ⟨x, hx⟩⟩
  have hBE : B ≤ E := fun x hx => ⟨hB hx, RingHom.congr_fun b ⟨x, hx⟩⟩
  have hCE : C ≤ E := e ▸ sup_le hAE hBE
  exact RingHom.ext fun x => (hCE x.2).2
end SolubleTowers.SystemSatakeClasses
end
end
section
open NumberField Filter
open scoped Classical Pointwise
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SolubleTowers.SystemSatakeClasses
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction LocalLanglandsCorrespondence LocalLanglandsCorrespondence.pg LocalLanglandsCorrespondence.virtualInductionSum_of_inputs
open SolubleTowers.N
variable {k K : Fld} [NumberField k] [NumberField K]
theorem sum_emb {F F₁ K K₁ : Fld} [NumberField F] [NumberField F₁] [NumberField K] [NumberField K₁] (h : F ≤ K) (h₀ : F ≤ F₁)
    (h₁ : F₁ ≤ K₁) (h₂ : K ≤ K₁) (e : K₁ = K ⊔ F₁) (dg : F₁.relfinrank K₁ = F.relfinrank K) (φ₁ : F₁ →+* ℂ) (φ : F →+* ℂ)
    (hφ : φ₁.comp (incl h₀) = φ) (f : (K →+* ℂ) → Multiset ℂ) :
    ∑ φ'' ∈ Finset.univ.filter (fun φ'' : K₁ →+* ℂ => φ''.comp (incl h₁) = φ₁), f (φ''.comp (incl h₂)) =
      ∑ ψ ∈ Finset.univ.filter (fun ψ : K →+* ℂ => ψ.comp (incl h) = φ), f ψ := by
  set A := Finset.univ.filter (fun φ'' : K₁ →+* ℂ => φ''.comp (incl h₁) = φ₁) with hA
  set B := Finset.univ.filter (fun ψ : K →+* ℂ => ψ.comp (incl h) = φ) with hB
  have inj : ∀ x ∈ A, ∀ y ∈ A, x.comp (incl h₂) = y.comp (incl h₂) → x = y := fun x hx y hy e' =>
    emb_ext h₂ h₁ e x y e' (((Finset.mem_filter.1 hx).2).trans ((Finset.mem_filter.1 hy).2).symm)
  have sub : A.image (fun x => x.comp (incl h₂)) ⊆ B := fun ψ m => by
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 m
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    rw [← hφ, ← (Finset.mem_filter.1 hx).2]
    rfl
  have c : B.card ≤ (A.image (fun x => x.comp (incl h₂))).card := by
    rw [Finset.card_image_of_injOn (fun x hx y hy e' => inj x hx y hy e'), hA, hB, card_fib', card_fib', dg]
  rw [← Finset.eq_of_subset_of_card_le sub c, Finset.sum_image inj]
theorem weilSystem_zero (hW : WsA) (K : Fld) [NumberField K] : wS (0 : Isob K) = 0 := by
  have := (hW K 0 0).2.1
  rw [add_zero] at this
  exact left_eq_add.1 this
theorem weilSystem_sum (hW : WsA) {ι : Type} (s : Finset ι) (X : ι → Isob K) : wS (∑ j ∈ s, X j) = ∑ j ∈ s, wS (X j) := by
  induction s using Finset.induction_on with
  | empty => simpa using weilSystem_zero hW K
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, (hW K _ _).2.1, ih]
theorem exists_unitary_isWeakInduction (I : In) (h : k ≤ K) (hA : UnitaryConverseTheorem.SolubleBaseChangeInduction.AllAutomorphicInduction h) (B : Isob K) (u : AutomorphicTensorProduct.Unit B) : ∃ A, AutomorphicTensorProduct.Unit A ∧ IsWeakAutomorphicInduction h B A := by
  induction B using Multiset.induction_on with
  | empty =>
    exact ⟨0, fun π m => by simp at m, PolarisedDeformation.da.isWeakInduction_iff.2 (Eventually.of_forall fun v => by simp [satI, eulerPolynomial₂])⟩
  | cons b B ih =>
    obtain ⟨A, uA, wA⟩ := ih fun π m => u π (Multiset.mem_cons_of_mem m)
    obtain ⟨A₁, u₁, w₁, -⟩ := hA b (u b (Multiset.mem_cons_self _ _))
    refine ⟨A₁ + A, fun π m => ?_, ?_⟩
    · rcases Multiset.mem_add.1 m with m | m
      · exact u₁ π m
      · exact uA π m
    · have := ((I.wops k K h A₁ A {b} B).1 w₁).1 wA
      simpa using this
section cyc
variable {K' : Fld} [NumberField K'] {d : ℕ} {t : G} {τ : K' ≃+* K'} {μ : Hecke K}
theorem res_pow (D : CycExt K K' d t τ μ) (j : ℕ) (a : K') : (((τ ^ j) a : K') : Qb) = (t ^ j) a := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [pow_succ', pow_succ']
    show ((τ ((τ ^ j) a) : K') : Qb) = t ((t ^ j) a)
    rw [D.res, ih]
theorem xi_pow (D : CycExt K K' d t τ μ) {ξ : Gal K →* Multiplicative (ZMod d)} (h1 : ξ ⟨t, D.mem⟩ = Multiplicative.ofAdd 1) (j : ℕ) :
    ξ (⟨t, D.mem⟩ ^ j) = Multiplicative.ofAdd (j : ZMod d) := by
  rw [map_pow, h1, ← ofAdd_nsmul]; simp
theorem sum_cyc (D : CycExt K K' d t τ μ) (dp : d.Prime) (F : (Gal K ⧸ (Gal K').subgroupOf (Gal K)) → ℂ) :
    ∑ᶠ q, F q = ∑ j ∈ Finset.range d, F (QuotientGroup.mk (⟨t, D.mem⟩ ^ j)⁻¹) := by
  obtain ⟨ξ, hξ, h1⟩ := D.hom
  haveI : NeZero d := ⟨dp.ne_zero⟩
  set f : ℕ → (Gal K ⧸ (Gal K').subgroupOf (Gal K)) := fun j => QuotientGroup.mk (⟨t, D.mem⟩ ^ j)⁻¹ with hf
  have inj : ∀ i ∈ Finset.range d, ∀ j ∈ Finset.range d, f i = f j → i = j := fun i hi j hj e => by
    have m := QuotientGroup.eq.1 e
    have m' : ξ (((⟨t, D.mem⟩ ^ i)⁻¹ : Gal K)⁻¹ * (⟨t, D.mem⟩ ^ j)⁻¹) = 1 := (hξ _).2 (Subgroup.mem_subgroupOf.1 m)
    rw [map_mul, inv_inv, map_inv, xi_pow D h1, xi_pow D h1, ← ofAdd_neg, ← ofAdd_add, ofAdd_eq_one, add_neg_eq_zero,
      ZMod.natCast_eq_natCast_iff'] at m'
    rwa [Nat.mod_eq_of_lt (Finset.mem_range.1 hi), Nat.mod_eq_of_lt (Finset.mem_range.1 hj)] at m'
  have sur : ∀ q, q ∈ (Finset.range d).image f := fun q => by
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
    refine Finset.mem_image.2 ⟨(Multiplicative.toAdd (ξ x⁻¹)).val, Finset.mem_range.2 (ZMod.val_lt _), QuotientGroup.eq.2 ?_⟩
    refine Subgroup.mem_subgroupOf.2 ((hξ _).1 ?_)
    rw [inv_inv, map_mul, xi_pow D h1, ZMod.natCast_zmod_val, ofAdd_toAdd, map_inv, inv_mul_cancel]
  rw [finsum_eq_finset_sum_of_support_subset (s := (Finset.range d).image f) _ fun q _ => sur q, Finset.sum_image inj]
theorem res_ind (hW : WsA) (hS : SyA) (D : CycExt K K' d t τ μ) (dp : d.Prime) (b : Isob K') :
    CharacterSystemRestriction K' (IndS K K' (wS b)) = wS (orb τ d b) := by
  have isb := (hW K' b b).1
  have isI := ((hS K K' D.le _ 0 (wS b) 0).1 isb).1
  have iso := (hW K' (orb τ d b) 0).1
  funext P g
  by_cases hP : P.IsMaximal
  · by_cases hg : g ∈ WW K' P
    · rw [CharacterSystemRestriction, restrictConjCharacter_of_mem hg, IndS]
      simp only [inv_one, one_mul, mul_one]
      rw [sum_cyc D dp, orb, weilSystem_sum hW, Finset.sum_apply, Finset.sum_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      obtain ⟨u, hu⟩ := QuotientGroup.mk_out_eq_mul ((Gal K').subgroupOf (Gal K)) ((⟨t, D.mem⟩ ^ j : Gal K)⁻¹)
      have hu' : (Subgroup.mem_subgroupOf.1 u.2 : ((u : Gal K) : G) ∈ Gal K') = Subgroup.mem_subgroupOf.1 u.2 := rfl
      have um : (((u : Gal K) : G))⁻¹ ∈ Gal K' := inv_mem (Subgroup.mem_subgroupOf.1 u.2)
      have e := isb.2.2 _ um ((t ^ j) • P) (t ^ j * g * (t ^ j)⁻¹)
      have c := (hW K' b b).2.2.2.2.2.2 (t ^ j) (τ ^ j) (res_pow D j) P g
      rw [c, ← e, hu]
      have v : (((⟨t, D.mem⟩ ^ j : Gal K)⁻¹ * (u : Gal K) : Gal K) : G) = (t ^ j)⁻¹ * ((u : Gal K) : G) := by simp
      rw [v]
      congr 1
      · rw [mul_inv_rev, inv_inv, mul_smul]
    · rw [CharacterSystemRestriction, restrictConjCharacter_of_not_mem hg]
      exact (((galA (PolarisedDeformation.pt K' P hP) _ 0 _ 0).1 (iso.1 P hP)).2.1 g hg).symm
  · rw [CharacterSystemRestriction, isI.2.1 P hP, iso.2.1 P hP]
    by_cases hg : g ∈ WW K' P
    · rw [restrictConjCharacter_of_mem hg]; rfl
    · rw [restrictConjCharacter_of_not_mem hg]; rfl
end cyc
end SolubleTowers.SystemSatakeClasses
end
end
section
open NumberField Filter
open scoped Classical Pointwise
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SolubleTowers.SystemSatakeClasses
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction LocalLanglandsCorrespondence LocalLanglandsCorrespondence.pg LocalLanglandsCorrespondence.virtualInductionSum_of_inputs
open SolubleTowers.N
structure Hy : Prop where
  I : In
  Z : SupercuspidalCorrespondenceExists
  ws : WsA
  xw : ExactLiftsAreWeakLifts
  sy : SyA
  xc : WeakCyclicLiftsExact₂
  ac : CyclicInductionAndBaseChange
  ia : CyclicTransferInfinitesimalCharacters
  it : InfCharTensorTotallyComplex
  tw : TwF
  ar : ArtinReciprocityForCharacters
  hd : ArchimedeanWhittakerTheory.HeckeInfinityTypesDense
  ms : RankinSelbergTheory.ArchimedeanComponentProperty
  orb : EqualOrbitSums
theorem twist_hecke_one {K : Fld} [NumberField K] (B : Isob K) : twI (Hecke.one K) B = B := by
  conv_rhs => rw [← Multiset.map_id B]
  refine Multiset.map_congr rfl fun π _ => ?_
  show cf (π.f.tw (Hecke.one K)) π.2 = π
  rw [AutomorphicRepresentationsGL.PotentialAutomorphyCyclicTowers.tw_one π.f fun x => rfl]
  rfl
variable (c : Kf)
theorem k₁M : c.K₁ ≤ c.M := by rw [c.e]; exact sup_le c.hM c.le
theorem admissible_intermediate_field (T : TwF) : Adm c.K := adm_mid T (InductionConfiguration.adm c.toCfg T) c.sol c.h c.hM
theorem fl1 {K : Fld} [NumberField K] : HasFiniteLevel₅ (1 : Gal K →* ℂˣ) := ⟨K, inferInstance, fun _ _ => rfl⟩
theorem tw1 (B : Isob c.K₁) : c.IsArtinTwist 1 B B := ⟨Hecke.one _, fun a => by rw [ClassFieldsTheory.D.hecke_one]; rfl, by rw [AutomorphicTensorProduct.ComplexGammaQuotient.heckeCharCompNorm_one, twist_hecke_one]⟩
theorem dg : c.F₁.relfinrank c.K₁ = c.F.relfinrank c.K := by
  have m1 := IntermediateField.relfinrank_mul_relfinrank c.C.le c.h₁
  have m2 := IntermediateField.relfinrank_mul_relfinrank c.h c.D.le
  rw [AutomorphicTensorProduct.relfinrank_cyc c.C c.pp] at m1
  rw [AutomorphicTensorProduct.relfinrank_cyc c.D c.pp, mul_comm] at m2
  exact Nat.eq_of_mul_eq_mul_left c.pp.pos (m1.trans m2.symm)
variable {c}
theorem qq₁ (H : Hy) {n : ℕ} (hQ : ExactLiftsUpToDegree n) (hn : c.F.relfinrank c.M ≤ n) : AIx c.F₁ c.K₁ :=
  (hQ c.F₁ c.M c.F₁ c.K₁ (InductionConfiguration.tc₁ c.toCfg) (InductionConfiguration.sol₁ c.toCfg H.tw) ((InductionConfiguration.rank_lt c.toCfg).trans_le hn) le_rfl c.h₁ (k₁M c)).1
theorem qq₂ (H : Hy) {n : ℕ} (hQ : ExactLiftsUpToDegree n) (hn : c.F.relfinrank c.M ≤ n) : TPx c.K₁ :=
  (hQ c.F₁ c.M c.K₁ c.K₁ (InductionConfiguration.tc₁ c.toCfg) (InductionConfiguration.sol₁ c.toCfg H.tw) ((InductionConfiguration.rank_lt c.toCfg).trans_le hn) c.h₁ le_rfl (k₁M c)).2.2
theorem inv_of (H : Hy) {a : CF c.K} {S : Isob c.K₁} (ua : a.f.Unitary) (uS : AutomorphicTensorProduct.Unit S) (w : WBC c.D.le {a} S) : c.Inv S :=
  ⟨uS, ((H.I.p1 _ _ _ _ _ _ c.D c.pp {a} {a} S S (At.un1 ua) (At.un1 ua) uS uS).1 w).1⟩
theorem tensor_twist_realised (H : Hy) {n : ℕ} (hQ : ExactLiftsUpToDegree n) (hn : c.F.relfinrank c.M ≤ n) (fm : c.FlatSystemMul) (fd : c.FlatSystemDescent) (r1 : c.WeakCyclicLiftsExact) {a σ : CF c.K}
    {S₁ : Isob c.K₁} {Θ : PrimeIndexedFunctionSystem} (ua : a.f.Unitary) (uS : AutomorphicTensorProduct.Unit S₁) (wS₁ : WBC c.D.le {a} S₁) (fl : c.IsFlatSystemOf S₁ Θ) (uσ : σ.f.Unitary)
    (tσ : CMBaseChange.IsTemperedAlmostEverywhere₃ {σ}) (aσ : c.HasTwistedInduction σ) : RealizesInducedTensor c.F c.h a Θ σ := by
  have aK := admissible_intermediate_field c H.tw
  have ac := H.ac c.K c.K₁ c.p c.t c.τ _ c.D c.pp aK
  obtain ⟨σ₁, uσ₁, wσ₁, -⟩ := ac.2.1 σ uσ
  have flσ := r1 σ σ₁ uσ aσ uσ₁ wσ₁
  have tσ₁ := AlmostEverywhereTempered.tempered_ae_of_weakBaseChange H.I tσ wσ₁
  obtain ⟨B, uB, eB⟩ := qq₂ H hQ hn σ₁ S₁ uσ₁ uS tσ₁
  have flB : c.IsFlatSystemOf B (Θ * wS {σ}) := fm S₁ σ₁ B Θ (wS {σ}) (inv_of H ua uS wS₁) (inv_of H uσ uσ₁ wσ₁) tσ₁ fl flσ
    ⟨uB, by rw [eB, mul_comm]⟩
  obtain ⟨y, uy, ey⟩ := flB.2.2 1 fl1
  have ds := fd B B _ 1 y uB flB fl1 (tw1 c B) uy ey
  rw [mul_cS_one flB.1] at ey
  refine ⟨y, uy, ey, fun φ => ?_⟩
  obtain ⟨-, Y, uY, wY, aY⟩ := ds
  obtain ⟨φ₁, hφ₁⟩ : ∃ φ₁ : c.F₁ →+* ℂ, φ₁.comp (incl c.C.le) = φ := by
    have : 0 < (Finset.univ.filter (fun φ' : c.F₁ →+* ℂ => φ'.comp (incl c.C.le) = φ)).card := by
      rw [card_fib', AutomorphicTensorProduct.relfinrank_cyc c.C c.pp]; exact c.pp.pos
    obtain ⟨x, hx⟩ := Finset.card_pos.1 this
    exact ⟨x, (Finset.mem_filter.1 hx).2⟩
  have tc₁ : IsTotallyComplex c.F₁ := (H.tw.2.2.2.2.2.1 c.F₁).2.2 (InductionConfiguration.tc₁ c.toCfg)
  have tcK : IsTotallyComplex c.K₁ := by
    let _ := (incl c.h₁).toAlgebra
    exact isTotallyComplex_of_algebra c.F₁ c.K₁
  have e1 := (H.ia c.F c.F₁ _ _ _ _ c.C c.pp (InductionConfiguration.adm c.toCfg H.tw) y Y uy uY).1 wY φ₁
  have e2 := UnitaryConverseTheorem.SolubleBaseChangeInduction.CyclicInfinitesimalCharacter.infinitesimalCharacter_eq_sum_of_isWeakInduction c.h₁ H.hd H.I.gammaComparisonOverExtensions₂ H.I.glob H.I.fe H.I.gj0 H.ms uB uY aY φ₁
  rw [hφ₁] at e1
  rw [← e1, e2, ← sum_emb c.h c.C.le c.h₁ c.D.le c.e (dg c) φ₁ φ hφ₁ fun ψ => (isobaricInfinitesimalCharacter {a} ψ).bind fun x => (isobaricInfinitesimalCharacter {σ} ψ).map (x + ·)]
  refine Finset.sum_congr rfl fun φ'' _ => ?_
  have wt := (H.xw c.K₁ c.K₁ le_rfl 0 B).2.2 σ₁ S₁ uσ₁ uS tσ₁ ⟨uB, eB⟩
  rw [H.it c.K₁ σ₁ S₁ B uσ₁ uS uB wt φ'', (H.ia _ _ _ _ _ _ c.D c.pp aK {σ} σ₁ (At.un1 uσ) uσ₁).1 wσ₁ φ'',
    (H.ia _ _ _ _ _ _ c.D c.pp aK {a} S₁ (At.un1 ua) uS).1 wS₁ φ'', Multiset.bind_map_comm]
  refine Multiset.bind_congr fun x _ => Multiset.map_congr rfl fun z _ => add_comm _ _
end SolubleTowers.SystemSatakeClasses
end
end
section
open NumberField Filter
open scoped Classical Pointwise
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SolubleTowers.SystemSatakeClasses
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction LocalLanglandsCorrespondence LocalLanglandsCorrespondence.pg LocalLanglandsCorrespondence.virtualInductionSum_of_inputs
open SolubleTowers.N
variable {c : Kf}
theorem flat (H : Hy) {n : ℕ} (hQ : ExactLiftsUpToDegree n) (hn : c.F.relfinrank c.M ≤ n) {a : CF c.K} {b : CF c.K₁} {S₁ : Isob c.K₁}
    (ub : AutomorphicTensorProduct.Unit {b}) (hS : S₁ = orb c.τ c.p {b}) (wa : IsWeakAutomorphicInduction c.D.le {b} {a}) (wS₁ : WBC c.D.le {a} S₁) :
    c.IsFlatSystemOf S₁ (IndS c.K c.K₁ (wS {b})) := by
  have isb := (H.ws c.K₁ {b} {b}).1
  refine ⟨?_, ?_, fun ψ f => ?_⟩
  · have := ((H.sy c.K c.K₁ c.D.le _ 0 (wS {b}) 0).1 isb).1
    have r1 := ((H.I.wops _ _ c.D.le {a} {a} S₁ S₁).2 wS₁).2.1
    have r2 := ((H.I.wops _ _ c.D.le {a} {a} {b} {b}).1 wa).2.1
    rwa [r1, r2]
  · rw [hS]; exact res_ind H.ws H.sy c.D c.pp {b}
  · have iψ : IsCharacterSystem c.K 1 (cS c.K ψ) := (H.sy c.K c.K le_rfl 0 0 0 0).2.2.1 ψ f
    have e1 := ((H.sy c.K c.K₁ c.D.le _ 1 (wS {b}) (cS c.K ψ)).1 isb).2.1 iψ
    rw [res_cS c.D.le ψ] at e1
    have f₁ := hasFiniteLevel_restrict c.D.le f
    obtain ⟨μ, ar, -⟩ := (H.ar c.K₁).1 _ f₁
    have eB := (H.ws c.K₁ {b} {b}).2.2.2.1 _ μ f₁ ar
    have uB : AutomorphicTensorProduct.Unit (twI μ {b}) := LocalBaseChange₃.unitary_isobaricTwist_of_unitary H.I.glob ub (InductionMatching.unitary_hecke_of_artin_reciprocity H.ar f₁ ar)
    obtain ⟨y₁, uy₁, ey₁⟩ := qq₁ H hQ hn _ uB
    have ai := (H.ac c.F c.F₁ _ _ _ _ c.C c.pp (InductionConfiguration.adm c.toCfg H.tw)).1
    obtain ⟨y, uy, wy⟩ := exists_unitary_isWeakInduction H.I c.C.le ai y₁ uy₁
    obtain ⟨-, ey⟩ := (H.xc _ _ _ _ _ _ c.C c.pp c.tc y y₁ uy uy₁).2 wy
    have isB := (H.ws c.K₁ (twI μ {b}) 0).1
    refine ⟨y, uy, ?_⟩
    rw [ey, ey₁, ← e1, ← eB]
    have t1 := ((H.sy c.F c.F₁ c.C.le _ 0 (wS (twI μ {b})) 0).2.2.2 c.K₁ c.h₁).1 isB
    have t2 := ((H.sy c.F c.K c.h _ 0 (wS (twI μ {b})) 0).2.2.2 c.K₁ c.D.le).1 isB
    rw [t1, t2]
open BaseChangeAndInduction.TwistActionPoleCount in
theorem sys_twist (H : Hy) {a : CF c.K} {S₁ : Isob c.K₁} {Θ : PrimeIndexedFunctionSystem} (wS₁ : WBC c.D.le {a} S₁) (fl : c.IsFlatSystemOf S₁ Θ)
    (cc : ∀ T : Finset (AutomorphicTensorProduct.Pl c.K), IsAutomorphicAwayFrom Θ T) : ∃ j, wS ({(HeckePowerTwist (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm c.h c.η) 1)^[j] a} : Isob c.K) = Θ := by
  by_contra no
  push_neg at no
  have bad : ∀ j : ℕ, ∃ v : AutomorphicTensorProduct.Pl c.K, ∃ P hP, (PolarisedDeformation.pt c.K P hP).v = v ∧
      wS ({(HeckePowerTwist (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm c.h c.η) 1)^[j] a} : Isob c.K) P ≠ Θ P := fun j => by
    obtain ⟨P, hP⟩ := Function.ne_iff.1 (no j)
    have m : P.IsMaximal := by
      by_contra m
      exact hP (by rw [wS, dif_neg m, fl.1.2.1 P m])
    exact ⟨_, P, m, rfl, hP⟩
  choose v hv using bad
  obtain ⟨U, A, dis, hA⟩ := cc ((Finset.range c.p).image v)
  obtain ⟨j, hj, rfl⟩ := twist_of H.I H.orb c.D c.pp (weakBaseChange_of_system_restriction H.I H.Z c.D.le U hA fl.2.1) wS₁
  obtain ⟨P, hP, e, ne⟩ := hv j
  refine ne (hA P hP fun m => Finset.disjoint_left.1 dis m ?_)
  rw [e]
  exact Finset.mem_image_of_mem _ (Finset.mem_range.2 hj)
open BaseChangeAndInduction.TwistActionPoleCount in
theorem automorphicInduction_rank_step (H : Hy) (hC : SolubleTowers.N.Conv) (hC1 : SolubleTowers.N.ConverseTheoremRankOne) {n : ℕ} (hQ : ExactLiftsUpToDegree n) (hn : c.F.relfinrank c.M ≤ n) (fe : c.FlatSystemExists)
    (fm : c.FlatSystemMul) (fd : c.FlatSystemDescent) (r1 : c.WeakCyclicLiftsExact) (a0 : c.HeckeCharactersHaveInduction) {a : CF c.K} (ua : a.f.Unitary)
    (ih : ∀ σ : CF c.K, σ.f.Unitary → σ.rk < a.rk → c.HasTwistedInduction σ) : c.HasTwistedInduction a := by
  have aK := admissible_intermediate_field c H.tw
  have ac := H.ac c.K c.K₁ c.p c.t c.τ _ c.D c.pp aK
  obtain ⟨S₁, uS, wS₁, -⟩ := ac.2.1 a ua
  obtain ⟨Θ, fl⟩ : ∃ Θ, c.IsFlatSystemOf S₁ Θ := by
    by_cases e : twI (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm c.h c.η) {a} = {a}
    · obtain ⟨b, ub, hS, -, wa⟩ := (ac.2.2.1 a S₁ (At.un1 ua) uS wS₁).2 e
      exact ⟨_, flat H hQ hn ub hS wa wS₁⟩
    · exact fe S₁ (inv_of H ua uS wS₁) ((ac.2.2.1 a S₁ (At.un1 ua) uS wS₁).1 e)
  have cc : ∀ T : Finset (AutomorphicTensorProduct.Pl c.K), IsAutomorphicAwayFrom Θ T := by
    rcases Nat.lt_or_ge 1 a.rk with h2 | h1
    · exact hC c.K c.K₁ c.p c.t c.τ _ c.D c.pp c.F c.h a S₁ Θ c.tc aK ua uS wS₁ fl h2 fun σ uσ r tσ =>
        tensor_twist_realised H hQ hn fm fd r1 ua uS wS₁ fl uσ tσ (ih σ uσ (by omega))
    · have r : a.rk = 1 := le_antisymm h1 a.2
      exact hC1 c.K c.K₁ c.p c.t c.τ _ c.D c.pp c.F c.h a S₁ Θ c.tc aK ua uS wS₁ fl r fun χ g => by
        have u : (cf χ.cusp one_pos).f.Unitary := hecke_cusp_unitary_of_norm_eq_one g.1
        exact tensor_twist_realised H hQ hn fm fd r1 ua uS wS₁ fl u (temperedAE_of_unitary_rank_one H.I u rfl) (a0 χ g)
  obtain ⟨j, hj⟩ := sys_twist H wS₁ fl cc
  obtain ⟨hχ, art⟩ := c.D.eta.choose_spec
  set χ := c.D.eta.choose with hχd
  have fχ : HasFiniteLevel₅ χ := ⟨c.K₁, inferInstance, fun g h => (hχ g).2 h⟩
  have step : ∀ (j : ℕ) (ψ' : Gal c.K →* ℂˣ), wS ({(HeckePowerTwist (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm c.h c.η) 1)^[j] a} : Isob c.K) * cS c.K ψ' =
      wS {a} * cS c.K (χ ^ j * ψ') := fun j => by
    induction j with
    | zero =>
      intro ψ'
      have e : χ ^ 0 * ψ' = ψ' := MonoidHom.ext fun g => by simp
      rw [e]; rfl
    | succ j ih' =>
      intro ψ'
      have e : ({(HeckePowerTwist (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm c.h c.η) 1)^[j + 1] a} : Isob c.K) =
          twI (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm c.h c.η) {(HeckePowerTwist (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm c.h c.η) 1)^[j] a} := by
        rw [Function.iterate_succ_apply', At.tt_one]
        simp [twI]
      have e2 : χ ^ j * (χ * ψ') = χ ^ (j + 1) * ψ' := MonoidHom.ext fun g => by
        simp only [MonoidHom.mul_apply, MonoidHom.pow_apply, pow_succ, mul_assoc]
      rw [e, (H.ws c.K _ 0).2.2.2.1 χ _ fχ art, mul_assoc, ← cS_mul, ih', e2]
  intro ψ f
  obtain ⟨y, uy, ey⟩ := fl.2.2 ((χ ^ j)⁻¹ * ψ) (galChar_mul_hasFiniteLevel (hasFiniteLevel_galChar_inv (hasFiniteLevel_galChar_pow fχ j)) f)
  refine ⟨y, uy, ?_⟩
  have e3 : χ ^ j * ((χ ^ j)⁻¹ * ψ) = ψ := MonoidHom.ext fun g => by
    simp only [MonoidHom.mul_apply, MonoidHom.inv_apply, mul_inv_cancel_left]
  rw [ey, ← hj, step, e3]
end SolubleTowers.SystemSatakeClasses
end
end
section
open NumberField Filter
open scoped Classical Pointwise
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SolubleTowers.N
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
open SolubleTowers.SystemSatakeClasses
theorem gA (I : In) (Z : SupercuspidalCorrespondenceExists) (hW : WsA) (hX : ExactLiftsAreWeakLifts) (hS : SyA) (hC : WeakCyclicLiftsExact₂) (hAC : CyclicInductionAndBaseChange) (hIA : CyclicTransferInfinitesimalCharacters) (hIT : InfCharTensorTotallyComplex) (hT : TwF)
    (hAr : ArtinReciprocityForCharacters) (hd : ArchimedeanWhittakerTheory.HeckeInfinityTypesDense) (hM : RankinSelbergTheory.ArchimedeanComponentProperty) (hO : EqualOrbitSums) (hV : SolubleTowers.N.Conv) (hV1 : ConverseTheoremRankOne) : ExactInductionOfFlatDescent := by
  have H : Hy := ⟨I, Z, hW, hX, hS, hC, hAC, hIA, hIT, hT, hAr, hd, hM, hO⟩
  intro n hQ c hn fe fm fd r1 a0 B uB
  have all : ∀ (m : ℕ) (a : CF c.K), a.rk = m → a.f.Unitary → c.HasTwistedInduction a := fun m => by
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro a e ua
      exact automorphicInduction_rank_step H hV hV1 hQ hn fe fm fd r1 a0 ua fun σ uσ r => ih σ.rk (e ▸ r) σ rfl uσ
  induction B using Multiset.induction_on with
  | empty =>
    refine ⟨0, ⟨fun π m => by simp at m, ?_⟩⟩
    rw [weilSystem_zero hW, weilSystem_zero hW]
    funext P g
    simp [IndS]
  | cons b B ih =>
    obtain ⟨A, uA, eA⟩ := ih fun π m => uB π (Multiset.mem_cons_of_mem m)
    have ub := uB b (Multiset.mem_cons_self _ _)
    have isb := (hW c.K {b} {b}).1
    obtain ⟨y, uy, ey⟩ := all _ b rfl ub 1 fl1
    rw [mul_cS_one isb] at ey
    refine ⟨y + A, ⟨fun π m => ?_, ?_⟩⟩
    · rcases Multiset.mem_add.1 m with m | m
      · exact uy π m
      · exact uA π m
    · have e : b ::ₘ B = {b} + B := rfl
      rw [e, (hW c.F _ _).2.1, (hW c.K _ _).2.1, ey, eA]
      exact ((((hS c.F c.K c.h _ _ (wS {b}) (wS B)).1 isb).2.2.1 (hW c.K B B).1).2.2).symm
end SolubleTowers.N
end
end
