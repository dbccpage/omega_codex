import Gln.Functoriality.Statements.Statements.CompletedLFunctions.ComparisonStatements
import Gln.Functoriality.Statements.LFunctions.CompletedLFunctions.Part01
import Gln.Functoriality.Statements.AutomorphicForms.Parameters.InductionBaseChange
import Gln.Functoriality.Statements.AutomorphicForms.ModelComparison.FormalSumsMain
import Gln.Functoriality.SmallRank.AutomorphicForms.ArthurClozel.StrongLifting
import Gln.Functoriality.Statements.AutomorphicForms.CuspidalRepresentations.TransferCuspidality
section
open NumberField IsDedekindDomain Complex Filter
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace CompletedLFunctionTheory
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk Langlands GaloisRepresentationFacts
open CharactersWithLocalConditions (Fld)
open WeilDeligneTheory (ptV)
open SymmetricPowerDeduction.Loc (tenP dualP ParameterLFactorInv)
open AdmissibleField.In (IndFin IndInf)
open CompletedLFunctionResults (pol)
namespace InducedFamilyEpsilon
variable {f k : Fld} [NumberField f] [NumberField k]
def und (h : f ≤ k) (w : AdelicSymplecticBasics.Pl k) : AdelicSymplecticBasics.Pl f := (AutomorphicRepresentationsGL.ptk f _ (WeilDeligneTheory.ptV k w).max).v
theorem liesOver_iff_under_eq (h : f ≤ k) (v : AdelicSymplecticBasics.Pl f) (w : AdelicSymplecticBasics.Pl k) : PlaceLiesOver₆ h v w ↔ und h w = v := by
  have e : PlaceLiesOver₆ h (und h w) w := (AutomorphicRepresentationsGL.CM.over_iff h _ w (WeilDeligneTheory.ptV k w).ov).2 rfl
  constructor
  · intro o
    exact HeightOneSpectrum.ext (e.symm.trans o)
  · rintro rfl
    exact e
theorem regroup (h : f ≤ k) (g : AdelicSymplecticBasics.Pl k → ℂ) {y y' : ℂ} (H : HasProd g y)
    (H' : HasProd (fun v => ∏ w ∈ (finite_placeLiesOver h v).toFinset, g w) y') : y = y' := by
  have H1 : HasProd (g ∘ (Equiv.sigmaFiberEquiv (und h))) y :=
    (Equiv.sigmaFiberEquiv (und h)).hasProd_iff.2 H
  have H2 : HasProd (fun v => ∏ w ∈ (finite_placeLiesOver h v).toFinset, g w) y := by
    refine H1.sigma fun v => ?_
    have e := Finset.hasProd (finite_placeLiesOver h v).toFinset g
    let q : ((finite_placeLiesOver h v).toFinset : Set (AdelicSymplecticBasics.Pl k)) ≃ {w // und h w = v} :=
      Equiv.subtypeEquivRight fun w => by simp [liesOver_iff_under_eq h v w]
    exact (q.hasProd_iff (f := fun c : {w // und h w = v} => g c.1)).1 e
  exact H2.unique H'
theorem euler (I1 : InducedFiniteFactors) (h : f ≤ k) {φ' : TotallyRealAndCMFunctoriality.Fam k} {φ : TotallyRealAndCMFunctoriality.Fam f} (F : IndFin h φ' φ) {s : ℂ} {y y' : ℂ}
    (H : HasProd (fun v => (LF φ v s)⁻¹) y) (H' : HasProd (fun w => (LF φ' w s)⁻¹) y') : y' = y := by
  refine regroup h _ H' ?_
  refine H.congr_fun fun v => ?_
  rw [LF, F v, (I1 f k h φ' v).1 s, Finset.prod_inv_distrib]
theorem dualFin (I1 : InducedFiniteFactors) (h : f ≤ k) {φ' : TotallyRealAndCMFunctoriality.Fam k} {φ : TotallyRealAndCMFunctoriality.Fam f} (F : IndFin h φ' φ) :
    IndFin h (dualF φ') (dualF φ) := fun v => by
  change dualP (φ.fin v) = _
  rw [F v]
  exact (I1 f k h φ' v).2.1
theorem infiniteLFactor_eq_of_induced (I2 : InducedParameterCompatibility) (h : f ≤ k) {φ' : TotallyRealAndCMFunctoriality.Fam k} {φ : TotallyRealAndCMFunctoriality.Fam f} (F : IndInf h φ' φ) (s : ℂ) : LI φ s = LI φ' s := by
  have e := ((I2.1 f k h).1 φ' φ F).2.2.1
  simp only [LI]
  rw [Finset.prod_congr rfl fun v _ => e v s]
  exact Finset.prod_fiberwise _ _ _
def EntireNonzero (F : ℂ → ℂ) : Prop := Differentiable ℂ F ∧ F ≠ 0
theorem EntireNonzero.mul {F G : ℂ → ℂ} (a : EntireNonzero F) (b : EntireNonzero G) : EntireNonzero fun s => F s * G s := by
  refine ⟨a.1.mul b.1, fun e => ?_⟩
  have aF : AnalyticOnNhd ℂ F Set.univ := fun z _ => a.1.analyticAt z
  have aG : AnalyticOnNhd ℂ G Set.univ := fun z _ => b.1.analyticAt z
  rcases aF.eq_zero_or_eq_zero_of_mul_eq_zero aG (fun z _ => congrFun e z) isPreconnected_univ with x | x
  · exact a.2 (funext fun z => x z trivial)
  · exact b.2 (funext fun z => x z trivial)
theorem EntireNonzero.comp {F : ℂ → ℂ} (a : EntireNonzero F) : EntireNonzero fun s => F (1 - s) := by
  refine ⟨a.1.comp ((differentiable_const _).sub differentiable_id), fun e => a.2 ?_⟩
  funext s
  have := congrFun e (1 - s)
  simpa using this
theorem nzPol (p : Multiset ℂ) : EntireNonzero (pol p) := by
  induction p using Multiset.induction_on with
  | empty => exact ⟨Du.diffPol 0, fun e => by simpa [pol] using congrFun e 0⟩
  | cons a p ih =>
    have b : EntireNonzero fun s => s - a := ⟨differentiable_id.sub (differentiable_const _), fun e => by simpa using congrFun e (a + 1)⟩
    have := b.mul ih
    convert this using 2
    simp [pol]
theorem nzOf {F : ℂ → ℂ} (d : Differentiable ℂ F) {s : ℂ} (e : F s ≠ 0) : EntireNonzero F := ⟨d, fun x => e (by simp [x])⟩
theorem cancel {F G : ℂ → ℂ} (d : Differentiable ℂ F) (b : EntireNonzero G) (e : ∀ s, F s * G s = 0) : F = 0 := by
  have aF : AnalyticOnNhd ℂ F Set.univ := fun z _ => d.analyticAt z
  have aG : AnalyticOnNhd ℂ G Set.univ := fun z _ => b.1.analyticAt z
  rcases aF.eq_zero_or_eq_zero_of_mul_eq_zero aG (fun z _ => e z) isPreconnected_univ with x | x
  · exact funext fun z => x z trivial
  · exact absurd (funext fun z => x z trivial) b.2
theorem cm (T : Multiset ℝ) : (do let a ← T; pure (a : ℂ)) = T.map fun t : ℝ => (t : ℂ) := by
  simp only [bind_pure_comp, Multiset.fmap_def]
theorem polePolynomial_one_sub (T : Multiset ℝ) (s : ℂ) : pol (T.map fun t => 1 + t * I) s =
    (-1) ^ Multiset.card T * pol (T.map fun t => -(t * I)) (1 - s) := by
  rw [cm]
  induction T using Multiset.induction_on with
  | empty => simp [pol]
  | cons a T ih =>
    simp only [pol, Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons] at ih ⊢
    rw [ih]; ring
theorem pol2 (T : Multiset ℝ) (s : ℂ) : pol ((T.map (-·) : Multiset ℝ).map fun t => 1 + t * I) (1 - s) =
    (-1) ^ Multiset.card T * pol (T.map fun t => t * I) s := by
  rw [cm, cm]
  induction T using Multiset.induction_on with
  | empty => simp [pol]
  | cons a T ih =>
    simp only [pol, Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons] at ih ⊢
    rw [ih]; push_cast; ring
theorem cross (I1 : InducedFiniteFactors) (h : f ≤ k) {φ' : TotallyRealAndCMFunctoriality.Fam k} {φ : TotallyRealAndCMFunctoriality.Fam f} (F : IndFin h φ' φ) {T T' : Multiset ℝ} {a b : ℂ → ℂ}
    (ha : IsEntireFinitePart φ T a) (hb : IsEntireFinitePart φ' T' b) (s : ℂ) :
    a s * pol (T'.map fun t => 1 + t * I) s = b s * pol (T.map fun t => 1 + t * I) s := by
  have da : AnalyticOnNhd ℂ (fun s => a s * pol (T'.map fun t => 1 + t * I) s) Set.univ :=
    fun z _ => (ha.1.mul (Du.diffPol _)).analyticAt z
  have db : AnalyticOnNhd ℂ (fun s => b s * pol (T.map fun t => 1 + t * I) s) Set.univ :=
    fun z _ => (hb.1.mul (Du.diffPol _)).analyticAt z
  have key : (fun s => a s * pol (T'.map fun t => 1 + t * I) s) =ᶠ[nhds (2 : ℂ)]
      fun s => b s * pol (T.map fun t => 1 + t * I) s := by
    have o : {s : ℂ | 1 < s.re} ∈ nhds (2 : ℂ) :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simp)
    filter_upwards [o] with s hs
    obtain ⟨y, Hy, ey⟩ := ha.2.2.1 s hs
    obtain ⟨y', Hy', ey'⟩ := hb.2.2.1 s hs
    have := euler I1 h F Hy Hy'
    rw [ey, ey', this]; ring
  exact congrFun (da.eq_of_eventuallyEq db key) s
end InducedFamilyEpsilon
end CompletedLFunctionTheory
end
end
section
open NumberField IsDedekindDomain Complex Filter
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace CompletedLFunctionTheory
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk Langlands GaloisRepresentationFacts
open CharactersWithLocalConditions (Fld)
open WeilDeligneTheory (ptV)
open SymmetricPowerDeduction.Loc (tenP dualP ParameterLFactorInv)
open AdmissibleField.In (atEm IndFin IndInf ResFin ResInf)
open AutomorphicRepComparison (famC sumParameterFamily FamPar IsSumOfCuspidalParameters IsRepresentationOfModelCuspForm AutomorphicHypotheses AdmissibleModelClauses J1 J6)
open CompletedLFunctionResults
open AutomorphicRepresentation (Rep Fam)
namespace InducedFamilyEpsilon
section
variable {f k : Fld} [NumberField f] [NumberField k]
theorem ind_unique (h : f ≤ k) {φ : TotallyRealAndCMFunctoriality.Fam k} {ψ ψ₁ : TotallyRealAndCMFunctoriality.Fam f} (a : IndFin h φ ψ) (a₁ : IndFin h φ ψ₁)
    (b : IndInf h φ ψ) (b₁ : IndInf h φ ψ₁) : ψ = ψ₁ := by
  have e1 : ψ.fin = ψ₁.fin := funext fun v => (a v).trans (a₁ v).symm
  have e2 : ψ.re = ψ₁.re := funext fun v => (b.1 v).trans (b₁.1 v).symm
  have e3 : ψ.co = ψ₁.co := funext fun v => (b.2 v).trans (b₁.2 v).symm
  cases ψ; cases ψ₁; simp_all
theorem res_unique (h : f ≤ k) {φ : TotallyRealAndCMFunctoriality.Fam f} {ψ ψ₁ : TotallyRealAndCMFunctoriality.Fam k} (a : ResFin h φ ψ) (a₁ : ResFin h φ ψ₁)
    (b : ResInf h φ ψ) (b₁ : ResInf h φ ψ₁) : ψ = ψ₁ := by
  have e1 : ψ.fin = ψ₁.fin := funext fun w => by
    have o := (liesOver_iff_under_eq h _ w).2 rfl
    exact (a _ w o).trans (a₁ _ w o).symm
  have e2 : ψ.re = ψ₁.re := funext fun w => by
    have r : (w.1.comap (incl h)).IsReal := InfinitePlace.IsReal.comap _ w.2
    exact (b.1 ⟨_, r⟩ w rfl).trans (b₁.1 ⟨_, r⟩ w rfl).symm
  have e3 : ψ.co = ψ₁.co := funext fun w => (b.2 w).trans (b₁.2 w).symm
  cases ψ; cases ψ₁; simp_all
def IsUnitaryCuspSum (φ : TotallyRealAndCMFunctoriality.Fam k) : Prop := ∃ (r : ℕ) (m : Fin r → ℕ) (ρ : ∀ i, Cusp k (Fin (m i))),
  (∀ i, 0 < m i ∧ (ρ i).Unitary) ∧ φ = sumParameterFamily fun i => famC (ρ i)
theorem familySum_fin_one (φ : TotallyRealAndCMFunctoriality.Fam k) : sumParameterFamily (fun _ : Fin 1 => φ) = φ := by
  cases φ; simp [sumParameterFamily]
theorem IsUnitaryCuspSum.of_sum {ψ : TotallyRealAndCMFunctoriality.Fam k} {N : ℕ} (H : IsSumOfCuspidalParameters ψ N {0}) : IsUnitaryCuspSum ψ := by
  obtain ⟨r, m, ρ, y, -, H, rfl⟩ := H
  refine ⟨r, m, ρ, fun i => ⟨(H i).1, ?_⟩, rfl⟩
  obtain ⟨-, u, e⟩ := H i
  have e' : y i = 0 := e
  rw [AutomorphicRepComparison.HasDeterminantExponent, e'] at u
  simpa [AutomorphicRepresentationsGL.ArthurClozelStrongLifting.tw_zero] using u
theorem IsUnitaryCuspSum.cusp {n : ℕ} (π : Cusp k (Fin n)) (hn : 0 < n) (u : π.Unitary) : IsUnitaryCuspSum (famC π) :=
  ⟨1, fun _ => n, fun _ => π, fun _ => ⟨hn, u⟩, (familySum_fin_one _).symm⟩
theorem IsUnitaryCuspSum.exists_functionalEquation_tensor_unitaryCuspSum (C : IsobaricSumPairProperties) {φ ψ : TotallyRealAndCMFunctoriality.Fam k} (a : IsUnitaryCuspSum φ) (b : IsUnitaryCuspSum ψ) : ∃ T, HasFunctionalEquationWithPoles (tenF φ ψ) T := by
  obtain ⟨r, m, ρ, i1, rfl⟩ := a
  obtain ⟨r', m', ρ', i2, rfl⟩ := b
  obtain ⟨T, p, -⟩ := C k r m ρ r' m' ρ' i1 i2
  exact ⟨T, p⟩
theorem IsUnitaryCuspSum.pre (S : SupercuspidalCorrespondenceExists) (C : IsobaricSumPairProperties) (D : DuD) {φ : TotallyRealAndCMFunctoriality.Fam k} (a : IsUnitaryCuspSum φ) : ∃ T, HasFunctionalEquationWithPoles φ T := by
  obtain ⟨-, -, -, o, ou, oe, -⟩ := D S k
  have := IsUnitaryCuspSum.exists_functionalEquation_tensor_unitaryCuspSum C a (IsUnitaryCuspSum.cusp o one_pos ou)
  rwa [oe] at this
theorem IsUnitaryCuspSum.exp (G : InfiniteLFactorGammaRealProduct) {φ : TotallyRealAndCMFunctoriality.Fam k} (a : IsUnitaryCuspSum φ) : HasBoundedInfiniteExponents φ (1 / 2) := by
  obtain ⟨r, m, ρ, i1, rfl⟩ := a
  exact (G k (sumParameterFamily fun i => famC (ρ i)) (1 / 2)).2.1 (Fin r) (fun i => famC (ρ i)) fun i =>
    ((G k (famC (ρ i)) (1 / 2)).2.2.2.2 _ (ρ i) (i1 i).1 (i1 i).2).1
theorem exp_one {φ : TotallyRealAndCMFunctoriality.Fam k} (e : HasBoundedInfiniteExponents φ (1 / 2)) : HasBoundedInfiniteExponents φ 1 := fun t p hp => by
  have := e t p hp
  linarith
theorem IsUnitaryCuspSum.infiniteExponents_lt_one_tensor_unitaryCuspSum (G : InfiniteLFactorGammaRealProduct) {φ ψ : TotallyRealAndCMFunctoriality.Fam k} (a : IsUnitaryCuspSum φ) (b : IsUnitaryCuspSum ψ) : HasBoundedInfiniteExponents (tenF φ ψ) 1 := by
  have := ((G k φ (1 / 2)).1 (a.exp G)).2.2.2 ψ |>.1 (1 / 2) (b.exp G)
  norm_num at this
  exact this
end
section
variable {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {rec : LocalCorrespondence.Rec} {f k : Fld} [NumberField f] [NumberField k] {F K : Type} [Field F]
  [NumberField F] [Field K] [NumberField K]
theorem epsEq (W : WKc) (E : InducedGlobalEpsilonAgreement) (hL : LocalCorrespondence.IsLocalLanglandsData a ε rec) (h : f ≤ k) (s : f ≃+* F) (σ : k ≃+* K) {l m : ℕ}
    {χ : Fam F l} {χ' : Fam K m} {χ₀ : TotallyRealAndCMFunctoriality.Fam f} {χ₀' : TotallyRealAndCMFunctoriality.Fam k} (hl : 0 < l) (hm : 0 < m) (fχ : FamPar s χ χ₀)
    (fχ' : FamPar σ χ' χ₀') (hF : IndFin h χ₀' χ₀) (hI : IndInf h χ₀' χ₀) (p : ∃ T, HasFunctionalEquationWithPoles χ₀ T) (p' : ∃ T, HasFunctionalEquationWithPoles χ₀' T)
    (e : HasBoundedInfiniteExponents χ₀ 1) (e' : HasBoundedInfiniteExponents χ₀' 1) (A : Aux F) (B : Aux K) : globalEpsilon ε A χ = globalEpsilon ε B χ' := by
  obtain ⟨T, p⟩ := p
  obtain ⟨T', p'⟩ := p'
  rw [(W a ε rec hL f F s l χ χ₀ T hl fχ p e).2 A, (W a ε rec hL k K σ m χ' χ₀' T' hm fχ' p' e').2 B]
  exact E f k h χ₀ χ₀' T T' p p' hF hI _ _
theorem core (kit : AutomorphicHypotheses) (G : InfiniteLFactorGammaRealProduct) (D : DuD) (C : IsobaricSumPairProperties) (DD : DDc) (W : WKc) (I1 : InducedFiniteFactors) (I2 : InducedParameterCompatibility) (CV : InducedFamilyParameterComparison)
    (BC : BelowC) (E : InducedGlobalEpsilonAgreement) (hL : LocalCorrespondence.IsLocalLanglandsData a ε rec) [Algebra F K] (h : f ≤ k) (s : f ≃+* F) (σ : k ≃+* K)
    (hs : ∀ a : f, σ (incl h a) = algebraMap F K (s a)) (P : Prop) (hJ : P → J1 h ∧ J6 h) : Formalism F ε rec K P := by
  have lc := AutomorphicRepComparison.cuspidalModelLifting_holds kit
  have S := kit.sch
  intro n π φ ψ hc hu hr hi
  obtain ⟨π₀, L⟩ := (lc a ε rec hL k K σ n).1 π hc
  have hn := hc.1
  have fφ : FamPar σ φ (famC π₀) := (L.rc φ).1 hr
  obtain ⟨ψ₀, fψ, hF, hI⟩ := (CV f k F K h s σ hs).1 n φ _ ψ fφ hi
  have hd : 0 < Module.finrank F K := by
    have : Module.Finite F K := Module.Finite.of_restrictScalars_finite ℚ F K
    exact Module.finrank_pos
  have U₀ := IsUnitaryCuspSum.cusp π₀ hn (L.uni.1 hu)
  have U1 : P → IsUnitaryCuspSum ψ₀ := fun p => by
    obtain ⟨ψ₁, N, Z, a1, b1⟩ := (hJ p).1 n π₀ 0 hn (AutomorphicRepComparison.TransferCuspidality₂.exp_zero L hu)
    rw [ind_unique h hF a1 hI b1]
    exact IsUnitaryCuspSum.of_sum Z
  refine ⟨fun A B => ?_, fun p A B => ?_, ?_⟩
  · exact BC a ε rec hL f k F K h s σ hs _ _ ψ φ ψ₀ _ fψ fφ hF hI A B
  · exact epsEq W E hL h s σ (Nat.mul_pos hn hd) hn fψ fφ hF hI ((U1 p).pre S C D) (U₀.pre S C D)
      (exp_one ((U1 p).exp G)) (exp_one (U₀.exp G)) A B
  intro n' π' φ' ψ' χ χ' hc' hu' hr' hres ht ht'
  obtain ⟨π₁, L'⟩ := (lc a ε rec hL f F s n').1 π' hc'
  have hn' := hc'.1
  have fφ' : FamPar s φ' (famC π₁) := (L'.rc φ').1 hr'
  obtain ⟨ψ₁, fψ', rF, rI⟩ := (CV f k F K h s σ hs).2 n' φ' _ ψ' fφ' hres
  have fχ : FamPar s χ (tenF ψ₀ (famC π₁)) := (DD f F s _ ψ ψ₀ fψ).2.2.2 n' φ' _ χ fφ' ht
  have fχ' : FamPar σ χ' (tenF (famC π₀) ψ₁) := (DD k K σ n φ _ fφ).2.2.2 n' ψ' ψ₁ χ' fψ' ht'
  have tF : IndFin h (tenF (famC π₀) ψ₁) (tenF ψ₀ (famC π₁)) := fun v => by
    change tenP (ψ₀.fin v) ((famC π₁).fin v) = _
    rw [hF v]
    exact (I1 f k h (famC π₀) v).2.2 (famC π₁) ψ₁ rF
  have tI : IndInf h (tenF (famC π₀) ψ₁) (tenF ψ₀ (famC π₁)) := ((I2.1 f k h).1 _ _ hI).2.1 _ _ rI
  have U₁ := IsUnitaryCuspSum.cusp π₁ hn' (L'.uni.1 hu')
  have U2 : P → IsUnitaryCuspSum ψ₁ := fun p => by
    obtain ⟨ψ₂, N, Z, a1, b1⟩ := (hJ p).2 n' π₁ 0 hn' (AutomorphicRepComparison.TransferCuspidality₂.exp_zero L' hu')
    rw [res_unique h rF a1 rI b1]
    exact IsUnitaryCuspSum.of_sum Z
  refine ⟨fun A B => BC a ε rec hL f k F K h s σ hs _ _ χ χ' _ _ fχ fχ' tF tI A B, fun p A B => ?_⟩
  exact epsEq W E hL h s σ (Nat.mul_pos (Nat.mul_pos hn hd) hn') (Nat.mul_pos hn hn') fχ fχ' tF tI
    ((U1 p).exists_functionalEquation_tensor_unitaryCuspSum C U₁) (U₀.exists_functionalEquation_tensor_unitaryCuspSum C (U2 p)) ((U1 p).infiniteExponents_lt_one_tensor_unitaryCuspSum G U₁) (U₀.infiniteExponents_lt_one_tensor_unitaryCuspSum G (U2 p)) A B
end
end InducedFamilyEpsilon
end CompletedLFunctionTheory
end
end
section
open NumberField IsDedekindDomain Complex Filter
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace CompletedLFunctionTheory
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk Langlands GaloisRepresentationFacts
open CharactersWithLocalConditions (Fld)
open CompletedLFunctionResults (pol)
theorem inducedGlobalEpsilonReduction_holds : InducedGlobalEpsilonReduction := by
  intro GX I1 I2 f k _ _ h χ χ' T T' hP hP' F J c c'
  obtain ⟨a, a', x, B, ha, ha', hx, hB, hc, fe⟩ := hP
  obtain ⟨b, b', y, C, hb, hb', hy, hC, hc', fe'⟩ := hP'
  have F' := InducedFamilyEpsilon.dualFin I1 h F
  have J' := ((I2.1 f k h).1 χ' χ J).1
  have c1 := InducedFamilyEpsilon.cross I1 h F ha hb
  have c2 := InducedFamilyEpsilon.cross I1 h F' ha' hb'
  have nD : InducedFamilyEpsilon.EntireNonzero fun s => LI (dualF χ') (1 - s) :=
    InducedFamilyEpsilon.EntireNonzero.comp ⟨(GX k (dualF χ') 0).2.2.1, (GX k (dualF χ') 0).2.2.2.1⟩
  have nN : InducedFamilyEpsilon.EntireNonzero (LI χ') := ⟨(GX k χ' 0).2.2.1, (GX k χ' 0).2.2.2.1⟩
  have nG : InducedFamilyEpsilon.EntireNonzero b := InducedFamilyEpsilon.nzOf hb.1 (s := 2) (hb.2.2.2 2 (by simp))
  have nF : InducedFamilyEpsilon.EntireNonzero fun s => a' (1 - s) := InducedFamilyEpsilon.EntireNonzero.comp (InducedFamilyEpsilon.nzOf ha'.1 (s := 2) (ha'.2.2.2 2 (by simp)))
  have nP : InducedFamilyEpsilon.EntireNonzero fun s => pol (T.map fun t => -(t * I)) (1 - s) := (InducedFamilyEpsilon.nzPol _).comp
  have nR : InducedFamilyEpsilon.EntireNonzero (pol (T'.map fun t => t * I)) := InducedFamilyEpsilon.nzPol _
  have dA : Differentiable ℂ fun s : ℂ => x * (B : ℂ) ^ s := by
    refine (differentiable_const _).mul fun s => (differentiableAt_id).const_cpow (Or.inl ?_)
    exact_mod_cast hB.ne'
  have dA' : Differentiable ℂ fun s : ℂ => y * (C : ℂ) ^ s := by
    refine (differentiable_const _).mul fun s => (differentiableAt_id).const_cpow (Or.inl ?_)
    exact_mod_cast hC.ne'
  have nZ := ((((nD.mul nN).mul nG).mul nP).mul nF).mul nR
  have z := InducedFamilyEpsilon.cancel (dA'.sub dA) nZ fun s => ?_
  · funext s
    rw [(hc c).2 s, (hc' c').2 s]
    have := congrFun z s
    simp only [Pi.sub_apply, Pi.zero_apply] at this
    exact (sub_eq_zero.1 this).symm
  have e1 := fe s
  have e2 := fe' s
  rw [InducedFamilyEpsilon.infiniteLFactor_eq_of_induced I2 h J s, InducedFamilyEpsilon.infiniteLFactor_eq_of_induced I2 h J' (1 - s)] at e1
  have q1 := c1 s
  have q2 := c2 (1 - s)
  rw [InducedFamilyEpsilon.polePolynomial_one_sub, InducedFamilyEpsilon.polePolynomial_one_sub] at q1
  rw [InducedFamilyEpsilon.pol2, InducedFamilyEpsilon.pol2] at q2
  have u1 : ((-1 : ℂ) ^ Multiset.card T) * (-1) ^ Multiset.card T = 1 := by rw [← mul_pow]; simp
  have u2 : ((-1 : ℂ) ^ Multiset.card T') * (-1) ^ Multiset.card T' = 1 := by rw [← mul_pow]; simp
  generalize ((-1 : ℂ) ^ Multiset.card T) = d at *
  generalize ((-1 : ℂ) ^ Multiset.card T') = d' at *
  simp only [Pi.sub_apply]
  generalize pol (T.map fun t => t * I) s = R at *
  generalize pol (T'.map fun t => t * I) s = R' at *
  generalize pol (T.map fun t => -(t * I)) (1 - s) = P at *
  generalize pol (T'.map fun t => -(t * I)) (1 - s) = P' at *
  generalize a' (1 - s) = A1 at *
  generalize b' (1 - s) = B1 at *
  generalize LI (dualF χ') (1 - s) = D at *
  generalize LI χ' s = N at *
  generalize y * (C : ℂ) ^ s = Y at *
  generalize x * (B : ℂ) ^ s = X at *
  generalize a s = A0 at *
  generalize b s = B0 at *
  have w1 : A0 * P' = d * d' * B0 * P := by linear_combination d' * q1 - A0 * P' * u2
  have w2 : B1 * R = d * d' * A1 * R' := by linear_combination -(d * q2) - B1 * R * u1
  have w3 : R * A0 * P' * B1 = B0 * P * A1 * R' := by
    linear_combination (B1 * R) * w1 + (d * d' * B0 * P) * w2 + B0 * P * A1 * R' * (d' * d' * u1 + u2)
  linear_combination (-(Y * D * N)) * w3 + (-(D * R * A0)) * e2 + (D * B0 * R') * e1
theorem lFunctionFormalismReduction_holds : LFunctionFormalismReduction := by
  intro kit G D C DD W I1 I2 CV BC E a ε rec hL F K _ _ _ _ _
  obtain ⟨f, k, _, _, h, s, σ, hs⟩ := AutomorphicRepComparison.models.2.1 F K
  refine ⟨InducedFamilyEpsilon.core kit G D C DD W I1 I2 CV BC E hL h s σ hs False False.elim, fun kd aF aK =>
    InducedFamilyEpsilon.core kit G D C DD W I1 I2 CV BC E hL h s σ hs True fun _ => ?_⟩
  have hf : SolubleTowers.Adm f := AutomorphicRepComparison.models.2.2.1 f F s aF
  have hk : SolubleTowers.Adm k := AutomorphicRepComparison.models.2.2.1 k K σ aK
  have J := (AutomorphicRepComparison.twJ kit.sch kit.df.dim f).2.2 k h
  exact ⟨J.1 (kd.c1 f k h hf hk), J.2 (kd.c6 f k h hf hk)⟩
end CompletedLFunctionTheory
end
end
