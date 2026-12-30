import Gln.Functoriality.SmallRank.AutomorphicForms.SystemsOfForms.MatrixAveraging
import Gln.Functoriality.SmallRank.GaloisRepresentations.SolubleArtin.InductionConfiguration
import Gln.Functoriality.SmallRank.AutomorphicForms.SolubleTransfers.AlmostEverywhereTempered
import Gln.Functoriality.SmallRank.GaloisRepresentations.SolubleArtin.MonomialOrbits
import Gln.Functoriality.SmallRank.AutomorphicForms.SolubleTransfers.CyclicStepTranslation
import Gln.Functoriality.SmallRank.ClassFieldTheory.ArtinMap.TraceNormFormulas
import Gln.Functoriality.SmallRank.AutomorphicForms.TensorProduct.LocalFactorsOnClasses
import Gln.Functoriality.SmallRank.LFunctions.TensorProduct.StrongMultiplicityOne
import Gln.Functoriality.SmallRank.AutomorphicForms.QuadraticInduction.ConverseTheorem
import Gln.Functoriality.SmallRank.ClassFieldTheory.CyclicExtensions.PrimeDegreePlaces
import Gln.Functoriality.SmallRank.AutomorphicForms.CMBaseChange.CyclicTranslation
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.LocalBrauerTheorem
section
open NumberField Filter
open scoped Classical Pointwise
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SolubleTowers.SystemsFieldPairs
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction LocalLanglandsCorrespondence
open SolubleTowers.N
structure Hy : Prop where
  I : In
  W : WsA
  X : ExactLiftsAreWeakLifts
  S : SyA
  FirstAuxiliaryHypothesis : SolubleTowers.N.WeakCyclicLiftsExact₂
  AC : SolubleTowers.CyclicInductionAndBaseChange
  Art : SolubleTowers.ArtinReciprocityForCharacters
  T : TwF
  ThirdAuxiliaryHypothesis : Cmp
variable {k K : Fld} [NumberField k] [NumberField K]
theorem weilSystem_map_zero (hW : WsA) (K : Fld) [NumberField K] : wS (0 : Isob K) = 0 := by
  have := (hW K 0 0).2.1
  rw [add_zero] at this
  exact left_eq_add.1 this
theorem weilSystem_map_sum (hW : WsA) {ι : Type} (s : Finset ι) (X : ι → Isob K) : wS (∑ j ∈ s, X j) = ∑ j ∈ s, wS (X j) := by
  induction s using Finset.induction_on with
  | empty => simpa using weilSystem_map_zero hW K
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, (hW K _ _).2.1, ih]
theorem unit_sum {ι : Type} (s : Finset ι) (X : ι → Isob K) (h : ∀ i ∈ s, AutomorphicTensorProduct.Unit (X i)) : AutomorphicTensorProduct.Unit (∑ j ∈ s, X j) := fun π m => by
  obtain ⟨i, hi, hm⟩ := Multiset.mem_sum.1 m
  exact h i hi π hm
theorem unit_add {A B : Isob K} (a : AutomorphicTensorProduct.Unit A) (b : AutomorphicTensorProduct.Unit B) : AutomorphicTensorProduct.Unit (A + B) := fun π m => by
  rcases Multiset.mem_add.1 m with m | m
  · exact a π m
  · exact b π m
theorem heckeIsobaric_unitary {a : Hecke K} (u : UH a) : AutomorphicTensorProduct.Unit (CMBaseChange.heckeCharIsobaric a) := fun π m => by
  obtain rfl : π = _ := Multiset.mem_singleton.1 m
  exact (Hecke.unitary_iff _).2 u
theorem res_zero : CharacterSystemRestriction K (0 : PrimeIndexedFunctionSystem) = 0 := by
  funext P g
  by_cases hg : g ∈ WW K P
  · show restrictConjCharacter _ 1 (0 : G → ℂ) g = 0
    rw [restrictConjCharacter_of_mem hg]; rfl
  · show restrictConjCharacter _ 1 (0 : G → ℂ) g = 0
    rw [restrictConjCharacter_of_not_mem hg]
theorem res_add (Θ Θ' : PrimeIndexedFunctionSystem) : CharacterSystemRestriction K (Θ + Θ') = CharacterSystemRestriction K Θ + CharacterSystemRestriction K Θ' := by
  funext P g
  show restrictConjCharacter _ 1 (Θ P + Θ' P) g = restrictConjCharacter _ 1 (Θ P) g + restrictConjCharacter _ 1 (Θ' P) g
  by_cases hg : g ∈ WW K P
  · rw [restrictConjCharacter_of_mem hg, restrictConjCharacter_of_mem hg, restrictConjCharacter_of_mem hg]; rfl
  · rw [restrictConjCharacter_of_not_mem hg, restrictConjCharacter_of_not_mem hg, restrictConjCharacter_of_not_mem hg, add_zero]
theorem res_self {Θ : PrimeIndexedFunctionSystem} {m : ℕ} (s : IsCharacterSystem K m Θ) : CharacterSystemRestriction K Θ = Θ := by
  funext P g
  by_cases hg : g ∈ WW K P
  · simp [CharacterSystemRestriction, restrictConjCharacter, subgroupExtendByZero₃, hg]
  · have e : CharacterSystemRestriction K Θ P g = 0 := by simp [CharacterSystemRestriction, restrictConjCharacter, subgroupExtendByZero₃, hg]
    rw [e]
    by_cases hP : P.IsMaximal
    · exact ((LocalLanglandsCorrespondence.galA (PolarisedDeformation.pt K P hP) m 0 (Θ P) 0).1 (s.1 P hP)).2.1 g hg |>.symm
    · rw [s.2.1 P hP]; rfl
theorem ind_self {Θ : PrimeIndexedFunctionSystem} {m : ℕ} (s : IsCharacterSystem K m Θ) : IndS K K Θ = Θ := by
  funext P g
  have sub : ∀ a b : Gal K ⧸ (Gal K).subgroupOf (Gal K), a = b := fun a b => by
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective a
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective b
    exact QuotientGroup.eq.2 (Subgroup.mem_subgroupOf.2 (x⁻¹ * y).2)
  let _ : Unique (Gal K ⧸ (Gal K).subgroupOf (Gal K)) := ⟨⟨QuotientGroup.mk 1⟩, fun a => sub _ _⟩
  rw [IndS, finsum_unique]
  have := s.2.2 (((default : Gal K ⧸ (Gal K).subgroupOf (Gal K)).out : G)⁻¹) (inv_mem (default : Gal K ⧸ (Gal K).subgroupOf (Gal K)).out.2) P g
  simpa using this
theorem rank_eq {Θ : PrimeIndexedFunctionSystem} {m m' : ℕ} (a : IsCharacterSystem K m Θ) (b : IsCharacterSystem K m' Θ) : m = m' := by
  obtain ⟨P, hP⟩ := Ideal.exists_maximal Zb
  have x := ((LocalLanglandsCorrespondence.galA (PolarisedDeformation.pt K P hP) m 0 (Θ P) 0).1 (a.1 P hP)).1
  have y := ((LocalLanglandsCorrespondence.galA (PolarisedDeformation.pt K P hP) m' 0 (Θ P) 0).1 (b.1 P hP)).1
  exact_mod_cast x.symm.trans y
theorem isobaric_eq_of_weilSystem_eq (I : AutomorphicTensorProduct.In) (WS : WsA) {A B : Isob k} (e : wS A = wS B) : A = B := by
  refine AutomorphicTensorProduct.strongMultiplicityOneNonunitary_holds I k A B ?_
  filter_upwards [UnitarityOfLifts.all_sph I.glob A, UnitarityOfLifts.all_sph I.glob B] with v a b
  obtain ⟨P, hP, rfl⟩ := CMBaseChange.exists_maximal_ideal_place_eq v
  have s := ((WS k A B).2.2.2.2.2.1 P hP).1 (congrFun e P)
  rw [AutomorphicTensorProduct.TensorLocalData.isobaric_satake_eq_map_support I A _ a, AutomorphicTensorProduct.TensorLocalData.isobaric_satake_eq_map_support I B _ b, s]
theorem weilGroup_inf_gal (h : k ≤ K) (P : Ideal Zb) (hP : P.IsMaximal) : WW k P ⊓ Gal K = WW K P :=
  (LocalCoefficients.Loc.WeilGroupRankOne.weil.sub (PolarisedDeformation.pt k P hP) (PolarisedDeformation.pt K P hP) ⟨h, rfl⟩).1.symm
theorem cj (hP : P.IsMaximal) {s : G} (hs : s ∈ Gal K) (g : G) : s * g * s⁻¹ ∈ WW K (s • P) ↔ g ∈ WW K P := by
  have c := (WeilDeligneTheory.weil.conj (PolarisedDeformation.pt K P hP) s (s * g * s⁻¹) hs).1
  rw [show s⁻¹ * (s * g * s⁻¹) * s = g by group] at c
  exact c
theorem hasFiniteLevel_comp_inc (h : k ≤ K) {ψ : Gal k →* ℂˣ} (f : HasFiniteLevel₅ ψ) : HasFiniteLevel₅ (ψ.comp (inc h)) := by
  obtain ⟨N, fN, e⟩ := f
  exact ⟨N, fN, fun g hg => e _ hg⟩
theorem cS_res (h : k ≤ K) (χ : Gal k →* ℂˣ) : CharacterSystemRestriction K (cS k χ) = cS K (χ.comp (inc h)) := by
  funext P
  by_cases hP : P.IsMaximal
  · funext g
    simp only [CharacterSystemRestriction, cS, if_pos hP]
    by_cases hg : g ∈ WW K P
    · have gK : g ∈ Gal K := (weilGroup_le_loc.trans loc_le) hg
      have gF : g ∈ Gal k := CharactersWithLocalConditions.Gal_anti h gK
      have gW : g ∈ WW k P := by rw [← weilGroup_inf_gal h P hP] at hg; exact hg.1
      rw [restrictConjCharacter_of_mem hg]
      simp only [inv_one, one_mul, mul_one]
      rw [restrictConjCharacter_of_mem gW, restrictConjCharacter_of_mem hg]
      simp only [inv_one, one_mul, mul_one, subgroupExtendByZero₃, dif_pos gK, dif_pos gF]
      rfl
    · rw [restrictConjCharacter_of_not_mem hg, restrictConjCharacter_of_not_mem hg]
  · simp only [CharacterSystemRestriction, cS, if_neg hP]
    funext g
    simp [restrictConjCharacter, subgroupExtendByZero₃]
theorem isCharacterSystem_twist_charSystem (S : SyA) (h : k ≤ K) {m : ℕ} {Θ : PrimeIndexedFunctionSystem} (hs : IsCharacterSystem K m Θ) {ψ : Gal K →* ℂˣ} (f : HasFiniteLevel₅ ψ) :
    IsCharacterSystem K (m * 1) (Θ * cS K ψ) :=
  (((S k K h m 1 Θ (cS K ψ)).1 hs).2.2.1 ((S k K h 0 0 0 0).2.2.1 ψ f)).2.1
theorem ind_tw (S : SyA) (h : k ≤ K) {m : ℕ} {Θ : PrimeIndexedFunctionSystem} (hs : IsCharacterSystem K m Θ) {χ : Gal k →* ℂˣ} (f : HasFiniteLevel₅ χ) :
    IndS k K Θ * cS k χ = IndS k K (Θ * cS K (χ.comp (inc h))) := by
  have hF : IsCharacterSystem k 1 (cS k χ) := (S k k le_rfl 0 0 0 0).2.2.1 χ f
  rw [← cS_res h χ]
  exact (((S k K h m 1 Θ (cS k χ)).1 hs).2.1 hF).symm
theorem charSystem_eq_heckeSystem (hArt : SolubleTowers.ArtinReciprocityForCharacters) {ψ : Gal K →* ℂˣ} {μ : Hecke K} (f : HasFiniteLevel₅ ψ) (a : AutomorphicRepresentationsGL.IsArt ψ μ) : cS K ψ = LocalLanglandsCorrespondence.hq μ := by
  funext P g
  by_cases hP : P.IsMaximal
  · by_cases hg : g ∈ WW K P
    · have hk : g ∈ Gal K := (weilGroup_le_loc.trans loc_le) hg
      have := ((hArt K).2.2 ψ μ f a).2 P hP ⟨g, hk⟩ ⟨g, hg⟩ rfl
      have l : cS K ψ P g = (ψ ⟨g, hk⟩ : ℂ) := by simp [cS, hP, restrictConjCharacter, subgroupExtendByZero₃, hg, hk]
      have r : LocalLanglandsCorrespondence.hq μ P g = (μ.loc (PolarisedDeformation.pt K P hP).v (weilReciprocityMap (PolarisedDeformation.pt K P hP) ⟨g, hg⟩) : ℂ) := by
        simp only [LocalLanglandsCorrespondence.hq, dif_pos hP, chQ]
        exact subgroupExtendByZero_of_mem₂ _ hg
      rw [l, r, this]
    · have l : cS K ψ P g = 0 := by simp [cS, hP, restrictConjCharacter, subgroupExtendByZero₃, hg]
      have r : LocalLanglandsCorrespondence.hq μ P g = 0 := by
        simp only [LocalLanglandsCorrespondence.hq, dif_pos hP, chQ]
        exact subgroupExtendByZero_of_not_mem _ hg
      rw [l, r]
  · simp [cS, LocalLanglandsCorrespondence.hq, hP]
theorem temperedAE_singleton_of_rank_eq_one (I : In) {a : CF K} (u : a.f.Unitary) (r : a.rk = 1) : CMBaseChange.IsTemperedAlmostEverywhere₃ {a} := by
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
theorem exists_weakInduction_of_allAutomorphicInduction (I : In) (h : k ≤ K) (hA : UnitaryConverseTheorem.SolubleBaseChangeInduction.AllAutomorphicInduction h) (B : Isob K) (u : AutomorphicTensorProduct.Unit B) : ∃ A, AutomorphicTensorProduct.Unit A ∧ IsWeakAutomorphicInduction h B A := by
  induction B using Multiset.induction_on with
  | empty =>
    exact ⟨0, fun π m => by simp at m, TotallyRealFunctoriality.isWeakInduction_iff_eulerPoly.2 (Eventually.of_forall fun v => by simp [satI, eulerPolynomial₂])⟩
  | cons b B ih =>
    obtain ⟨A, uA, wA⟩ := ih fun π m => u π (Multiset.mem_cons_of_mem m)
    obtain ⟨A₁, u₁, w₁, -⟩ := hA b (u b (Multiset.mem_cons_self _ _))
    refine ⟨A₁ + A, unit_add u₁ uA, ?_⟩
    have := ((I.wops k K h A₁ A {b} B).1 w₁).1 wA
    simpa using this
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
end SolubleTowers.SystemsFieldPairs
end
end
section
open NumberField Filter
open scoped Classical Pointwise
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SolubleTowers.SystemsFieldPairs
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction LocalLanglandsCorrespondence
open SolubleTowers.N
section cyc
variable {K K' : Fld} [NumberField K] [NumberField K'] {d : ℕ} {t : G} {τ : K' ≃+* K'} {μ : Hecke K}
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
  have : NeZero d := ⟨dp.ne_zero⟩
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
  rw [finsum_eq_finsetSum_of_support_subset (s := (Finset.range d).image f) _ fun q _ => sur q, Finset.sum_image inj]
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
      rw [sum_cyc D dp, orb, weilSystem_map_sum hW, Finset.sum_apply, Finset.sum_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      obtain ⟨u, hu⟩ := QuotientGroup.mk_out_eq_mul ((Gal K').subgroupOf (Gal K)) ((⟨t, D.mem⟩ ^ j : Gal K)⁻¹)
      have um : (((u : Gal K) : G))⁻¹ ∈ Gal K' := inv_mem (Subgroup.mem_subgroupOf.1 u.2)
      have e := isb.2.2 _ um ((t ^ j) • P) (t ^ j * g * (t ^ j)⁻¹)
      have c := (hW K' b b).2.2.2.2.2.2 (t ^ j) (τ ^ j) (res_pow D j) P g
      rw [c, ← e, hu]
      have v : (((⟨t, D.mem⟩ ^ j : Gal K)⁻¹ * (u : Gal K) : Gal K) : G) = (t ^ j)⁻¹ * ((u : Gal K) : G) := by simp
      rw [v]
      congr 1
      · rw [mul_inv_rev, inv_inv, mul_smul]
    · rw [CharacterSystemRestriction, restrictConjCharacter_of_not_mem hg]
      exact (((LocalLanglandsCorrespondence.galA (PolarisedDeformation.pt K' P hP) _ 0 _ 0).1 (iso.1 P hP)).2.1 g hg).symm
  · rw [CharacterSystemRestriction, isI.2.1 P hP, iso.2.1 P hP]
    by_cases hg : g ∈ WW K' P
    · rw [restrictConjCharacter_of_mem hg]; rfl
    · rw [restrictConjCharacter_of_not_mem hg]; rfl
theorem inv_res (I : In) (hW : WsA) (D : CycExt K K' d t τ μ) {m : ℕ} {Θ : PrimeIndexedFunctionSystem} (hs : IsCharacterSystem K m Θ) {X : Isob K'}
    (e : wS X = CharacterSystemRestriction K' Θ) : cjI τ X = X := by
  refine isobaric_eq_of_weilSystem_eq I hW ?_
  funext P g
  rw [(hW K' X 0).2.2.2.2.2.2 t τ D.res P g, e]
  show restrictConjCharacter (WW K' (t • P)) 1 (Θ (t • P)) (t * g * t⁻¹) = restrictConjCharacter (WW K' P) 1 (Θ P) g
  by_cases hP : P.IsMaximal
  · have tP : (t • P).IsMaximal := WeilDeligneTheory.max_smul t hP
    have nr := (AutomorphicTensorProduct.galOver_of_cyc D).2
    have iff : t * g * t⁻¹ ∈ WW K' (t • P) ↔ g ∈ WW K' P := by
      rw [← weilGroup_inf_gal D.le (t • P) tP, ← weilGroup_inf_gal D.le P hP, Subgroup.mem_inf, Subgroup.mem_inf, cj hP D.mem g]
      refine and_congr_right fun _ => ⟨fun h => ?_, fun h => nr t D.mem g h⟩
      have := nr t⁻¹ (inv_mem D.mem) _ h
      rwa [show t⁻¹ * (t * g * t⁻¹) * t⁻¹⁻¹ = g by group] at this
    by_cases hg : g ∈ WW K' P
    · rw [restrictConjCharacter_of_mem (iff.2 hg), restrictConjCharacter_of_mem hg]
      simp only [inv_one, one_mul, mul_one]
      exact hs.2.2 t D.mem P g
    · rw [restrictConjCharacter_of_not_mem (fun h => hg (iff.1 h)), restrictConjCharacter_of_not_mem hg]
  · have tP : ¬ (t • P).IsMaximal := fun h => hP (by simpa using WeilDeligneTheory.max_smul t⁻¹ h)
    rw [hs.2.1 P hP, hs.2.1 _ tP]
    by_cases h1 : t * g * t⁻¹ ∈ WW K' (t • P)
    · rw [restrictConjCharacter_of_mem h1]
      by_cases h2 : g ∈ WW K' P
      · rw [restrictConjCharacter_of_mem h2]; rfl
      · rw [restrictConjCharacter_of_not_mem h2]; rfl
    · rw [restrictConjCharacter_of_not_mem h1]
      by_cases h2 : g ∈ WW K' P
      · rw [restrictConjCharacter_of_mem h2]; rfl
      · rw [restrictConjCharacter_of_not_mem h2]
end cyc
theorem surj' {k k₁ L : Fld} [NumberField k] [NumberField k₁] {p : ℕ} {s t : G} {σ : k₁ ≃+* k₁} {η : Hecke k}
    (C : CycExt k k₁ p s σ η) (pp : p.Prime) (hl : k ≤ L) (tL : t ∈ Gal L) (ts : t⁻¹ * s ∈ Gal k₁) :
    ∀ g ∈ Gal k, ∃ a ∈ Gal L, a⁻¹ * g ∈ Gal k₁ := by
  intro g hg
  obtain ⟨ξ, hξ, hs⟩ := C.hom
  have tF : t ∈ Gal k := CharactersWithLocalConditions.Gal_anti hl tL
  have et : ξ ⟨t, tF⟩ = Multiplicative.ofAdd 1 := by
    have e1 : ξ (⟨t, tF⟩⁻¹ * ⟨s, C.mem⟩) = 1 := (hξ _).2 ts
    rw [map_mul, map_inv, hs, inv_mul_eq_one] at e1
    exact e1
  have : NeZero p := ⟨pp.ne_zero⟩
  refine ⟨t ^ (Multiplicative.toAdd (ξ ⟨g, hg⟩)).val, pow_mem tL _, ?_⟩
  have tp : t ^ (Multiplicative.toAdd (ξ ⟨g, hg⟩)).val ∈ Gal k := pow_mem tF _
  refine (hξ ⟨_, mul_mem (inv_mem tp) hg⟩).1 ?_
  have e2 : (⟨_, mul_mem (inv_mem tp) hg⟩ : Gal k) = (⟨t, tF⟩ ^ (Multiplicative.toAdd (ξ ⟨g, hg⟩)).val)⁻¹ * ⟨g, hg⟩ := rfl
  rw [e2, map_mul, map_inv, map_pow, et, inv_mul_eq_one, ← ofAdd_nsmul]
  apply Multiplicative.toAdd.injective
  simp
def SettledUpToDegree (n : ℕ) : Prop := ∀ c : Kf, c.F.relfinrank c.M ≤ n → c.FlatSystemsAutomorphic ∧ c.WeakCyclicLiftsExact ∧ AIx c.F c.K ∧ TPx c.K
abbrev mkK (c : Cfg) (K : Fld) [NumberField K] [NumberField (K ⊔ c.F₁ : Fld)] (a : c.F ≤ K) (b : K ≤ c.M) (t : G)
    (τ : (K ⊔ c.F₁ : Fld) ≃+* (K ⊔ c.F₁ : Fld)) (ts : t⁻¹ * c.s ∈ Gal c.F₁)
    (D : CycExt K (K ⊔ c.F₁ : Fld) c.p t τ (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm a c.η)) : Kf :=
  { toCfg := c, K := K, K₁ := K ⊔ c.F₁, h := a, hM := b, e := rfl, t := t, τ := τ, ts := ts, D := D }
section
variable (H : Hy) (c : Cfg) {n : ℕ}
include H
theorem kf_ex {K : Fld} [NumberField K] (a : c.F ≤ K) (e : ¬ c.F₁ ≤ K) : ∃ (_ : NumberField (K ⊔ c.F₁ : Fld)) (t : G)
    (τ : (K ⊔ c.F₁ : Fld) ≃+* (K ⊔ c.F₁ : Fld)), t⁻¹ * c.s ∈ Gal c.F₁ ∧ CycExt K (K ⊔ c.F₁ : Fld) c.p t τ (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm a c.η) := by
  obtain ⟨nf, -⟩ := H.T.2.2.2.2.2.2 K c.F₁
  rcases H.ThirdAuxiliaryHypothesis c.F c.F₁ c.p c.s c.σ c.η c.C c.pp K (K ⊔ c.F₁) a rfl with h | ⟨t, τ, ts, D⟩
  · exact absurd h e
  · exact ⟨nf, t, τ, ts, D⟩
theorem qF (q : ExactLiftsUpToDegree n) (hc : c.F.relfinrank c.M ≤ n) {K K' : Fld} [NumberField K] [NumberField K'] (a : c.F₁ ≤ K) (b : K ≤ K')
    (m : K' ≤ c.M) : AIx K K' ∧ BCx K K' ∧ TPx K := by
  have tc : IsTowerOverCMField c.F₁ := by
    obtain ⟨k, nk, r, cm, tw⟩ := c.tc
    exact ⟨k, nk, r + 1, cm, .step r k c.F c.F₁ c.p c.s c.σ c.η c.C tw c.pp⟩
  have sol : SolStep c.F₁ c.M := by
    have := (H.T.2.2.2.1 c.F c.M c.F₁ inferInstance c.C.le c.sol).1
    rwa [sup_eq_left.2 c.le] at this
  exact q c.F₁ c.M K K' tc sol (lt_of_lt_of_le (InductionConfiguration.rank_lt c) hc) a b m
theorem aiF (q : ExactLiftsUpToDegree n) (hc : c.F.relfinrank c.M ≤ n) (hK : SettledUpToDegree n) {K' : Fld} [NumberField K'] (a : c.F ≤ K') (b : K' ≤ c.M) :
    AIx c.F K' := by
  by_cases f : c.F₁ ≤ K'
  · intro B u
    obtain ⟨A₁, u₁, e₁⟩ := (qF H c q hc le_rfl f b).1 B u
    have adm : Adm c.F := (H.T.2.2.2.2.2.1 c.F).2.1 (Or.inr c.tc)
    obtain ⟨A, uA, wA⟩ := exists_weakInduction_of_allAutomorphicInduction H.I c.C.le (H.AC c.F c.F₁ c.p c.s c.σ c.η c.C c.pp adm).1 A₁ u₁
    have x := (H.FirstAuxiliaryHypothesis c.F c.F₁ c.p c.s c.σ c.η c.C c.pp c.tc A A₁ uA u₁).2 wA
    refine ⟨A, x.1, ?_⟩
    rw [x.2, e₁]
    exact ((H.S c.F c.F₁ c.C.le _ 0 (wS B) 0).2.2.2 K' f).1 (H.W K' B 0).1
  · obtain ⟨_, t, τ, ts, D⟩ := kf_ex H c a f
    exact (hK (mkK c K' a b t τ ts D) hc).2.2.1
end
section
variable (H : Hy) (d : Kf)
include H
theorem ai1 (aix : AIx d.F d.K) {a : CF d.K} (u : a.f.Unitary) : d.HasTwistedInduction a := fun ψ f => by
  obtain ⟨μ, art, fo⟩ := (H.Art d.K).1 ψ f
  obtain ⟨A, xa⟩ := aix _ (CuspFormLocalComponents₂.unitary_isobaricTwist (BaseChangeAndInduction.QuadraticCharacterInduction.isUnitaryHeckeCharacter_of_isOfFinOrder fo) (At.un1 u))
  exact ⟨A, xa.1, by rw [xa.2, (H.W d.K {a} 0).2.2.2.1 ψ μ f art]⟩
theorem admissible_field_of_pair : Adm d.K := adm_mid H.T ((H.T.2.2.2.2.2.1 d.F).2.1 (Or.inr d.tc)) d.sol d.h d.hM
theorem bcK (aix : AIx d.F d.K) (r : d.WeakCyclicLiftsExact) (A : Isob d.K) (u : AutomorphicTensorProduct.Unit A) : ∃ A₁ : Isob d.K₁, AutomorphicTensorProduct.Unit A₁ ∧ wS A₁ = CharacterSystemRestriction d.K₁ (wS A) := by
  induction A using Multiset.induction_on with
  | empty => exact ⟨0, fun π m => by simp at m, by rw [weilSystem_map_zero H.W, weilSystem_map_zero H.W, res_zero]⟩
  | cons a A ih =>
    obtain ⟨A₁, u₁, e₁⟩ := ih fun π m => u π (Multiset.mem_cons_of_mem m)
    have ua := u a (Multiset.mem_cons_self _ _)
    obtain ⟨S, uS, w, -⟩ := (H.AC d.K d.K₁ d.p d.t d.τ _ d.D d.pp (admissible_field_of_pair H d)).2.1 a ua
    have fl := r a S ua (ai1 H d aix ua) uS w
    refine ⟨S + A₁, unit_add uS u₁, ?_⟩
    rw [← Multiset.singleton_add, (H.W _ _ _).2.1, (H.W _ _ _).2.1, res_add, fl.2.1, e₁]
theorem close (cd : d.FlatSystemsAutomorphic) {m : ℕ} {Θ : PrimeIndexedFunctionSystem} (hs : IsCharacterSystem d.K m Θ) {X₁ : Isob d.K₁} (u : AutomorphicTensorProduct.Unit X₁) (e : wS X₁ = CharacterSystemRestriction d.K₁ Θ)
    (tw : ∀ ψ : Gal d.K →* ℂˣ, HasFiniteLevel₅ ψ → ∃ y : Isob d.F, AutomorphicTensorProduct.Unit y ∧ wS y = IndS d.F d.K (Θ * cS d.K ψ)) :
    ∃ X : Isob d.K, AutomorphicTensorProduct.Unit X ∧ wS X = Θ := by
  have hr : IsCharacterSystem d.K₁ m (CharacterSystemRestriction d.K₁ Θ) := (H.S d.K d.K₁ d.D.le m 0 Θ 0).2.1 hs
  have hx : IsCharacterSystem d.K₁ (rank X₁) (CharacterSystemRestriction d.K₁ Θ) := e ▸ (H.W d.K₁ X₁ 0).1
  obtain rfl : rank X₁ = m := rank_eq hx hr
  exact cd X₁ Θ ⟨u, inv_res H.I H.W d.D hs e⟩ ⟨hs, e.symm, tw⟩
end
end SolubleTowers.SystemsFieldPairs
end
end
section
open NumberField Filter
open scoped Classical Pointwise
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SolubleTowers.SystemsFieldPairs
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction LocalLanglandsCorrespondence
open SolubleTowers.N
theorem exists_unitary_ind_twist_ind (H : Hy) {F K K' : Fld} [NumberField F] [NumberField K] [NumberField K'] (a : F ≤ K) (b : K ≤ K') (ai : AIx F K')
    (B : Isob K') (u : AutomorphicTensorProduct.Unit B) (ψ : Gal K →* ℂˣ) (f : HasFiniteLevel₅ ψ) :
    ∃ y : Isob F, AutomorphicTensorProduct.Unit y ∧ wS y = IndS F K (IndS K K' (wS B) * cS K ψ) := by
  have fl' := hasFiniteLevel_comp_inc b f
  obtain ⟨μ, art, fo⟩ := (H.Art K').1 _ fl'
  obtain ⟨y, uy, ey⟩ := ai (twI μ B) (CuspFormLocalComponents₂.unitary_isobaricTwist (BaseChangeAndInduction.QuadraticCharacterInduction.isUnitaryHeckeCharacter_of_isOfFinOrder fo) u)
  refine ⟨y, uy, ?_⟩
  have isB := (H.W K' B 0).1
  rw [ey, (H.W K' B 0).2.2.2.1 _ μ fl' art, ind_tw H.S b isB f]
  exact (((H.S F K a _ 0 _ 0).2.2.2 K' b).1 (isCharacterSystem_twist_charSystem H.S b isB fl')).symm
section
variable (H : Hy) (d : Kf) {n : ℕ} (q : ExactLiftsUpToDegree n) (hc : d.F.relfinrank d.M ≤ n) (hK : SettledUpToDegree n) {K' : Fld} [NumberField K'] (b : d.K ≤ K') (m : K' ≤ d.M)
include H q hc hK b m
theorem aiK : AIx d.K K' := by
  intro B u
  have isB := (H.W K' B 0).1
  have isΘ := ((H.S d.K K' b _ 0 (wS B) 0).1 isB).1
  have key : ∃ X₁ : Isob d.K₁, AutomorphicTensorProduct.Unit X₁ ∧ wS X₁ = CharacterSystemRestriction d.K₁ (IndS d.K K' (wS B)) := by
    by_cases f : d.F₁ ≤ K'
    · have l : d.K₁ ≤ K' := by rw [d.e]; exact sup_le b f
      obtain ⟨Y, uY, eY⟩ := (qF H d.toCfg q hc d.h₁ l m).1 B u
      refine ⟨orb d.τ d.p Y, unit_sum _ _ fun j _ => BaseChangeAndInduction.LocalBaseChange₃.unitary_isobaricConj₂ uY _, ?_⟩
      rw [← res_ind H.W H.S d.D d.pp Y, eY, ((H.S d.K d.K₁ d.D.le _ 0 (wS B) 0).2.2.2 K' l).1 isB]
    · obtain ⟨_, t, τ, ts, D⟩ := kf_ex H d.toCfg (d.h.trans b) f
      have hk := hK (mkK d.toCfg K' (d.h.trans b) m t τ ts D) hc
      obtain ⟨B₁, uB, eB⟩ := bcK H (mkK d.toCfg K' (d.h.trans b) m t τ ts D) hk.2.2.1 hk.2.1 B u
      have se : K' ⊔ d.K₁ = K' ⊔ d.F₁ := by rw [d.e, ← sup_assoc, sup_eq_left.2 b]
      have le₁ : d.K₁ ≤ K' ⊔ d.F₁ := se ▸ le_sup_right
      have m₂ : K' ⊔ d.F₁ ≤ d.M := sup_le m d.le
      obtain ⟨Y, uY, eY⟩ := (qF H d.toCfg q hc d.h₁ le₁ m₂).1 B₁ uB
      refine ⟨Y, uY, ?_⟩
      have sj : ∀ g ∈ Gal d.K, ∃ a ∈ Gal K', a⁻¹ * g ∈ Gal d.K₁ := fun g hg => by
        obtain ⟨a, ha, e⟩ := surj' d.C d.pp (d.h.trans b) D.mem ts g (CharactersWithLocalConditions.Gal_anti d.h hg)
        refine ⟨a, ha, ?_⟩
        rw [d.e, CharactersWithLocalConditions.Gal_sup]
        exact Subgroup.mem_inf.2 ⟨(Gal d.K).mul_mem ((Gal d.K).inv_mem (CharactersWithLocalConditions.Gal_anti b ha)) hg, e⟩
      have mk := ((H.S d.K K' b _ 0 (wS B) 0).1 isB).2.2.2.2 d.K₁ (AutomorphicTensorProduct.galOver_of_cyc d.D) sj
      rw [mk, se, eY]
      exact congrArg _ eB
  obtain ⟨X₁, uX, eX⟩ := key
  exact close H d (hK d hc).1 isΘ uX eX (exists_unitary_ind_twist_ind H d.h b (aiF H d.toCfg q hc hK (d.h.trans b) m) B u)
theorem exact_baseChange_of_pair : BCx d.K K' := by
  intro A u
  have hk := hK d hc
  obtain ⟨A₁, u₁, e₁⟩ := bcK H d hk.2.2.1 hk.2.1 A u
  have isA := (H.W d.K A 0).1
  by_cases f : d.F₁ ≤ K'
  · have l : d.K₁ ≤ K' := by rw [d.e]; exact sup_le b f
    obtain ⟨A', uA, eA⟩ := (qF H d.toCfg q hc d.h₁ l m).2.1 A₁ u₁
    exact ⟨A', uA, by rw [eA, e₁]; exact ((H.S d.K d.K₁ d.D.le 0 0 (wS A) 0).2.2.2 K' l).2⟩
  · obtain ⟨_, t, τ, ts, D⟩ := kf_ex H d.toCfg (d.h.trans b) f
    have hk' := hK (mkK d.toCfg K' (d.h.trans b) m t τ ts D) hc
    have se : K' ⊔ d.K₁ = K' ⊔ d.F₁ := by rw [d.e, ← sup_assoc, sup_eq_left.2 b]
    have le₁ : d.K₁ ≤ K' ⊔ d.F₁ := se ▸ le_sup_right
    have m₂ : K' ⊔ d.F₁ ≤ d.M := sup_le m d.le
    obtain ⟨X₁, uX, eX⟩ := (qF H d.toCfg q hc d.h₁ le₁ m₂).2.1 A₁ u₁
    have isΘ : IsCharacterSystem K' (rank A) (CharacterSystemRestriction K' (wS A)) := (H.S d.K K' b _ 0 (wS A) 0).2.1 isA
    have eX' : wS X₁ = CharacterSystemRestriction (K' ⊔ d.F₁) (CharacterSystemRestriction K' (wS A)) := by
      rw [eX, e₁, ((H.S d.K d.K₁ d.D.le 0 0 (wS A) 0).2.2.2 (K' ⊔ d.F₁) le₁).2,
        ((H.S d.K K' b 0 0 (wS A) 0).2.2.2 (K' ⊔ d.F₁) le_sup_left).2]
    refine close H (mkK d.toCfg K' (d.h.trans b) m t τ ts D) hk'.1 isΘ uX eX' fun ψ' f' => ?_
    obtain ⟨μ, art, fo⟩ := (H.Art K').1 ψ' f'
    have uμ : UH μ := BaseChangeAndInduction.QuadraticCharacterInduction.isUnitaryHeckeCharacter_of_isOfFinOrder fo
    obtain ⟨W, uW, eW⟩ := aiK H d q hc hK b m (CMBaseChange.heckeCharIsobaric μ) (heckeIsobaric_unitary uμ)
    have wai := ((H.X d.K K' b W (CMBaseChange.heckeCharIsobaric μ)).1 (heckeIsobaric_unitary uμ)) ⟨uW, eW⟩
    have tp : CMBaseChange.IsTemperedAlmostEverywhere₃ W := AlmostEverywhereTempered.tempered_ae_of_isWeakInduction H.I uW (temperedAE_singleton_of_rank_eq_one H.I ((Hecke.unitary_iff _).2 uμ) rfl) wai
    obtain ⟨B₂, uB, eB⟩ := hk.2.2.2 W A uW u tp
    obtain ⟨y, uy, ey⟩ := hk.2.2.1 B₂ uB
    refine ⟨y, uy, ?_⟩
    have isC : IsCharacterSystem K' 1 (cS K' ψ') := (H.S d.K K' b 0 0 0 0).2.2.1 ψ' f'
    have pr := ((H.S d.K K' b 1 (rank A) (cS K' ψ') (wS A)).1 isC).2.1 isA
    have isM := (((H.S d.K K' b 1 (rank A) (cS K' ψ') (CharacterSystemRestriction K' (wS A))).1 isC).2.2.1 isΘ).2.1
    have tr := ((H.S d.F d.K d.h _ 0 _ 0).2.2.2 K' b).1 isM
    have e₂ : wS W = IndS d.K K' (cS K' ψ') := by
      rw [eW, ((H.W K' 0 0).2.2.2.2.1 μ).2, charSystem_eq_heckeSystem H.Art f' art]
    rw [ey, eB, e₂, ← pr, tr, mul_comm]
end
theorem pair (H : Hy) : ExactLiftsForFieldPairs := by
  intro n q hK c K K' _ _ hc a b m
  by_cases f : c.F₁ ≤ K
  · exact qF H c q hc f b m
  · obtain ⟨_, t, τ, ts, D⟩ := kf_ex H c a f
    have hk := hK (mkK c K a (b.trans m) t τ ts D) hc
    exact ⟨aiK H (mkK c K a (b.trans m) t τ ts D) q hc hK b m, exact_baseChange_of_pair H (mkK c K a (b.trans m) t τ ts D) q hc hK b m, hk.2.2.2⟩
end SolubleTowers.SystemsFieldPairs
end
end
section
open NumberField Filter
open scoped Classical Pointwise
set_option linter.unusedVariables false
noncomputable section
namespace SolubleTowers.N
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
theorem gPair (I : In) (hW : WsA) (hX : ExactLiftsAreWeakLifts) (hS : SyA) (hC : WeakCyclicLiftsExact₂) (hAC : SolubleTowers.CyclicInductionAndBaseChange) (hA : SolubleTowers.ArtinReciprocityForCharacters) (hT : TwF) (hM : Cmp) : ExactLiftsForFieldPairs :=
  SolubleTowers.SystemsFieldPairs.pair ⟨I, hW, hX, hS, hC, hAC, hA, hT, hM⟩
theorem qAll : AllDescentProperties → GDiag → AllFlatSystemBase → GEx → GMul → InductionOfFlatSystems → G0' → AllWeakCyclicLiftsExact → ExactInductionOfFlatDescent → AllCandidatesFinite → ExactTensorOfInduction → ExactLiftsForFieldPairs → WeakTensorProductsExact → TwF → Cmp → WsA → SyA → ExactLiftsAllDegrees := by
  intro gD gG g0 gE gM gP gZ gR gA gC gT gQ xT tw _ hW _ n
  induction n with
  | zero => exact fun F M K K' _ _ _ _ _ _ h => absurd h (Nat.not_lt_zero _)
  | succ n ih =>
    intro F M K K' _ _ _ _ tc sol lt a b m
    have hn : F.relfinrank M ≤ n := Nat.lt_succ_iff.1 lt
    by_cases e : F = M
    · subst e
      obtain rfl : K' = F := le_antisymm m (a.trans b)
      obtain rfl : K = K' := le_antisymm b (m.trans a)
      exact ⟨fun B u => ⟨B, u, (SolubleTowers.SystemsFieldPairs.ind_self (hW _ B 0).1).symm⟩, fun A u => ⟨A, u, (SolubleTowers.SystemsFieldPairs.res_self (hW _ A 0).1).symm⟩, xT _ tc⟩
    · obtain ⟨k₁, _, d, s, σ, η, dp, C, so, -⟩ := tw.2.2.1 F M sol e
      let c : Cfg := { F := F, M := M, F₁ := k₁, p := d, s := s, σ := σ, η := η, C := C, pp := dp, tc := tc, sol := sol, le := so.1 }
      have base : ∀ c : Kf, c.F.relfinrank c.M ≤ n → c.DeepInductionsCuspidalDistinct ∧ c.Fin ∧ c.Diag ∧ c.FiniteOrderCharactersFlat ∧ c.FlatSystemDescent ∧ c.AIp := fun c hc => by
        obtain ⟨de, fi, fd⟩ := gD n ih c hc
        have dg := gG n ih c hc
        have f0 := g0 c
        exact ⟨de, fi, dg, f0, fd, gP n ih c hc (gE n ih c hc de fi dg f0 fd) (gM n ih c hc fi dg fd)⟩
      refine gQ n ih (fun c hc => ?_) c K K' hn a b m
      obtain ⟨de, fi, dg, f0, fd, -⟩ := base c hc
      have fe := gE n ih c hc de fi dg f0 fd
      have fm := gM n ih c hc fi dg fd
      have rs := gR n ih c hc
      have ax := gA n ih c hc fe fm fd rs (gZ n ih base c hc)
      have cd := gC n ih c hc de fi fd ax
      exact ⟨cd, rs, ax, gT n ih c hc fm rs cd ax⟩
end SolubleTowers.N
end
end
