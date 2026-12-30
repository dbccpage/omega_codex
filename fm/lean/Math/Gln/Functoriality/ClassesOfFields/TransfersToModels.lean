import Gln.Functoriality.ClassesOfFields.ProductsInGaloisExtensions
import Gln.Functoriality.AdmissibleClasses.IteratedClass.Towers
import Gln.Functoriality.AdmissibleClasses.ExactLifts.WeakInduction
import Gln.Functoriality.AdmissibleClasses.Statements.AlternatingA5
import Gln.Functoriality.Statements.LFunctions.CompletedLFunctions.Contragredient
import Gln.Functoriality.Statements.Assembly.AutomorphicRepresentations.Functoriality
open NumberField Filter
open scoped Classical Pointwise
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ArtinSoluble.H.Bridge
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction SolubleTowers.N
open SolubleTowers.M (I Z ws)
open AutomorphicRepComparison (FamPar famC)
variable {k K : Fld} [NumberField k] [NumberField K] {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {a ε} {r : LocalCorrespondence.Rec}

theorem archimedeanCoordinates_holds : AutomorphicRepComparison.AutomorphicHypotheses := AutomorphicRepComparison.automorphicHypotheses_of_assumption ModusPonensForm.ga1

theorem exponent_zero_iff_unitary {n} (π : Cusp k (Fin n)) : AutomorphicRepComparison.HasDeterminantExponent π 0 ↔ π.Unitary := by
  simp [AutomorphicRepComparison.HasDeterminantExponent, BaseChangeAndInduction.CuspFormLocalComponents₂.twAbs_zero]

theorem rep (L : LocalCorrespondence.IsLocalLanglandsData a ε r) (σ : k ≃+* F) (π : CF k) (u : π.f.Unitary) :
    ∃ ρ : AutomorphicRepresentation.Rep F π.rk, ρ.Cuspidal ∧ ρ.HasCentralExponent₃ 0 ∧ ∀ φ, ρ.Rec r φ → FamPar σ φ (famC π.f) := by
  obtain ⟨ρ, l⟩ := (AutomorphicRepComparison.cuspidalModelLifting_holds archimedeanCoordinates_holds a ε r L k F σ π.rk).2 π.2 π.f
  exact ⟨ρ, l.cusp, (l.expo 0).2 ((exponent_zero_iff_unitary _).2 u), fun φ => (l.rc φ).1⟩

theorem sum (L : LocalCorrespondence.IsLocalLanglandsData a ε r) (σ : k ≃+* F) {M : AutomorphicRepresentation.Match} {n} {ψ : AutomorphicRepresentation.Fam F n} (h : AutomorphicRepresentation.Automorphic r M ψ {0}) {ψ₀} (p : FamPar σ ψ ψ₀) :
    ∃ A : Isob k, AutomorphicTensorProduct.Unit A ∧ ∀ v, LocalLanglandsCorrespondence.parI (ptV k v) A = ψ₀.fin v := by
  obtain ⟨t, m, ρ, x, _, _, ⟨s, e⟩, z, -⟩ := h
  choose π l using fun i => (AutomorphicRepComparison.cuspidalModelLifting_holds archimedeanCoordinates_holds a ε r L k F σ (m i)).1 (ρ i) (s.choose_spec.1 i).1
  have q := ((AutomorphicRepComparison.formalSumModelLifting_holds archimedeanCoordinates_holds a ε r L k F σ).2.2 n ψ t m ρ π l s).2
  refine ⟨Finset.univ.val.map fun i => cf (π i) (l i).cusp.1, Multiset.forall_mem_map_iff.2 fun i _ => ?_, fun v => ?_⟩
  · exact (exponent_zero_iff_unitary _).1 (((l i).expo 0).1 (Set.mem_singleton_iff.1 (z i) ▸ e i))
  obtain ⟨v, rfl⟩ := (plE σ).surjective v
  rw [← (((archimedeanCoordinates_holds.df.ex k F σ v n).2 _).2 _ (q.1 v)).2.1 _ (p.1 v), LocalLanglandsCorrespondence.parI, Multiset.bind_map]
  rfl

theorem localCharacter_singleton (π : CF k) (v) : LocalLanglandsCorrespondence.CharacterInduction.wV {π} v = chP (ptV k v) ((famC π.f).fin v) := congrArg (chP _) (Multiset.singleton_bind _ _)

theorem ind (h : k ≤ K) {A : Isob k} {π : CF K} (e : ∀ v, LocalLanglandsCorrespondence.parI (ptV k v) A = indFin h (famC π.f).fin v) : wS A = IndS k K (wS {π}) := by
  have sA := (ws k A 0).1
  have sI := ((syA k K h _ 0 _ 0).1 (ws K {π} 0).1).1
  funext P
  by_cases hP : P.IsMaximal
  swap; · rw [sA.2.1 P hP, sI.2.1 P hP]
  obtain ⟨t, m, eP⟩ := AdmissibleClasses.E.MonomialExactness.conj_of h hP _ (LocalLanglandsCorrespondence.CharacterInduction.pt_v (k := k) (PolarisedDeformation.pt k P hP).v)
  funext g
  rw [← sA.2.2 _ (inv_mem m), ← sI.2.2 _ (inv_mem m) P, ← eP, AdmissibleClasses.E.WeakInductionTempered.system_eq_induced_at_chosenPrime ws syA h _ (B := {π})]
  refine (congrArg (TotallyRealFunctoriality.x2.chH _) (e _)).trans ?_
  rw [indFin, map_sum, ← TotallyRealFunctoriality.x2.placesOver_eq_toFinset₂]
  refine Finset.sum_congr rfl fun w hw => ?_
  rw [localCharacter_singleton]
  exact LocalLanglandsCorrespondence.ParameterRestrictionInduction₂.paramChar_induced (LocalLanglandsCorrespondence.CharacterInduction.pointOver_placeConjugator hw) _

theorem res (h : k ≤ K) {A : Isob K} {π : CF k}
    (e : ∀ v w, PlaceLiesOver₆ h v w → LocalLanglandsCorrespondence.parI (ptV K w) A = resP (ptV k v) (ptV K w) (mv (ptV k v) (ptV K w)) ((famC π.f).fin v)) :
    wS A = CharacterSystemRestriction K (wS {π}) := by
  funext P
  by_cases hP : P.IsMaximal
  swap; · rw [CharacterSystemRestriction, ExactTensorProducts.weilSystem_eq_zero_of_not_isMaximal A hP, ExactTensorProducts.weilSystem_eq_zero_of_not_isMaximal _ hP, LocalLanglandsCorrespondence.tg.restrictChar_zero]
  have m : (PolarisedDeformation.pt K P hP).v ∈ ov h (PolarisedDeformation.pt k P hP).v := AutomorphicTensorProduct.mem_placesOver₅.2 (PolarisedDeformation.ke.under_place_point_of_le k K P hP h)
  rw [CharacterSystemRestriction, ExactTensorProducts.weilSystem_eq_localChar_of_isMaximal A hP, ExactTensorProducts.weilSystem_eq_localChar_of_isMaximal _ hP]
  refine (LocalLanglandsCorrespondence.CharacterInduction.baseChangeAtPlace_iff Z ExactTensorProducts.rt m hP rfl {π} A).2 ((congrArg (chP _) (e _ _ (LocalLanglandsCorrespondence.CharacterInduction.ovF.2 m))).trans ?_)
  rw [localCharacter_singleton]
  exact LocalLanglandsCorrespondence.ParameterRestrictionInduction₂.paramChar_restrict_of_over (LocalLanglandsCorrespondence.CharacterInduction.pointOver_placeConjugator m) _

theorem additive (T : PrimeIndexedFunctionSystem → PrimeIndexedFunctionSystem) (add : ∀ x y, T (x + y) = T x + T y)
    (h : ∀ π : CF k, π.f.Unitary → ∃ B : Isob K, AutomorphicTensorProduct.Unit B ∧ wS B = T (wS {π})) (A : Isob k) (u : AutomorphicTensorProduct.Unit A) :
    ∃ B : Isob K, AutomorphicTensorProduct.Unit B ∧ wS B = T (wS A) := by
  induction A using Multiset.induction_on with
  | empty => exact ⟨0, by simp [AutomorphicTensorProduct.Unit], by rw [Up.isobaricParameter_zero₂, Up.isobaricParameter_zero₂]; exact (AddMonoidHom.mk' T add).map_zero.symm⟩
  | cons π A ih =>
    obtain ⟨B, b, e⟩ := h π (u π (by simp))
    obtain ⟨C, c, f⟩ := ih fun ρ m => u ρ (by simp [m])
    refine ⟨B + C, fun ρ m => (Multiset.mem_add.1 m).elim (b ρ) (c ρ), ?_⟩
    rw [← Multiset.singleton_add, (ws k _ _).2.1, (ws K _ _).2.1, add, e, f]

theorem tr (L : LocalCorrespondence.IsLocalLanglandsData a ε r) (h : k ≤ K) (s : k ≃+* F) (σ : K ≃+* E) (c : ∀ x, σ (incl h x) = algebraMap F E (s x))
    (t : AutomorphicRepresentation.Transfers F E r) : AdmissibleClasses.Q.Tr k K := by
  have cv := CompletedLFunctionTheory.conv archimedeanCoordinates_holds (CompletedLFunctionTheory.finiteFactors_statement_holds archimedeanCoordinates_holds) k K F E h s σ c
  refine ⟨additive (IndS k K) (fun _ _ => SolubleTowers.WeilGroupMonotonicity.ind_add') fun π u => ?_, additive (CharacterSystemRestriction K) (fun x y => ?_) fun π u => ?_⟩
  · obtain ⟨ρ, c, x, p⟩ := rep L σ π u
    obtain ⟨φ, ψ, rφ, i, au⟩ := t.1 _ ρ 0 c x
    obtain ⟨ψ₀, q, f, -⟩ := cv.1 _ φ _ ψ (p φ rφ) i
    obtain ⟨A, uA, e⟩ := sum L s au q
    exact ⟨A, uA, ind h fun v => (e v).trans (f v)⟩
  · funext P g
    by_cases m : g ∈ WW K P <;> simp [CharacterSystemRestriction, restrictConjCharacter, subgroupExtendByZero₃, m]
  · obtain ⟨ρ, c, x, p⟩ := rep L s π u
    obtain ⟨φ, ψ, rφ, i, au⟩ := t.2 _ ρ 0 c x
    obtain ⟨ψ₀, q, f, -⟩ := cv.2 _ φ _ ψ (p φ rφ) i
    obtain ⟨A, uA, e⟩ := sum L σ au q
    exact ⟨A, uA, res h fun v w o => (e w).trans (f v w o)⟩

end ArtinSoluble.H.Bridge
