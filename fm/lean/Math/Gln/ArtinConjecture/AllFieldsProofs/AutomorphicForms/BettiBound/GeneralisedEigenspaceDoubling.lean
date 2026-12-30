import Gln.ArtinConjecture.AllFieldsProofs.AutomorphicForms.BettiBound.Lemmas
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ParabolicCohomology.Main
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.TotallyComplexCohomology.Parameters
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.TotallyComplexCohomology.EigenclassExistence
set_option autoImplicit false
open scoped NumberField Matrix Topology Classical Kronecker Matrix.Norms.Operator
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅)
open AutomorphicCohomology (GfN eN pulledBackGeneralLinearLevel coefficientCohomology latticeCoefficientCohomology standardParabolic matRep)
noncomputable section
namespace ArtinAllFieldsLemmas.BettiGenEigenspaceDoubling
open ThetaMeasures LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open scoped ArtinGalois.ArchimedeanStandardDatum
attribute [local instance] ArtinGalois.ArchimedeanStandardDatum.loI
attribute [-instance] AutomorphicCohomology.IntegralHermitianFactorization.dCP LocallySymmetricDeRham.AdelicUnitaryGroupFour.dCP

section lin
variable {T : Type} [CommRing T] [Algebra ℂ T]

theorem gEig_map {A B : Type} [AddCommGroup A] [Module T A] [AddCommGroup B] [Module T B] (g : A →ₗ[T] B)
    {θ : T →ₐ[ℂ] ℂ} {x : A} (h : x ∈ gEig A θ) : g x ∈ gEig B θ := fun t => by
  obtain ⟨n, hn⟩ := h t
  exact ⟨n, by rw [← map_smul, hn, map_zero]⟩

theorem indepC_map {A B : Type} [AddCommGroup A] [Module T A] [AddCommGroup B] [Module T B] (g : A →ₗ[T] B)
    (hg : Function.Injective g) {n : ℕ} {f : Fin n → A} (h : IndepC (T := T) f) :
    IndepC (T := T) (g ∘ f) := fun c hc => h c (hg (by simpa [map_sum] using hc))

theorem indepC_append {A B : Type} [AddCommGroup A] [Module T A] [AddCommGroup B] [Module T B]
    {p q : ℕ} {f : Fin p → A} {g : Fin q → B} (hf : IndepC (T := T) f) (hg : IndepC (T := T) g) :
    IndepC (T := T) (Fin.append (fun i => (f i, (0 : B))) fun j => ((0 : A), g j)) := by
  intro c hc
  rw [Fin.sum_univ_add] at hc
  simp only [Fin.append_left, Fin.append_right] at hc
  have h1 := congrArg Prod.fst hc
  have h2 := congrArg Prod.snd hc
  simp [Prod.fst_sum, Prod.snd_sum] at h1 h2
  intro i
  induction i using Fin.addCases with
  | left i => exact hf _ h1 i
  | right i => exact hg _ h2 i

theorem generalisedEigenspaceBound_of_double (H W : ℕ → Type) [∀ k, AddCommGroup (H k)] [∀ k, Module T (H k)] [∀ k, AddCommGroup (W k)]
    [∀ k, Module T (W k)] (e0 : H 0 ≃ₗ[T] W 0) (e : ∀ k, H (k + 1) ≃ₗ[T] W (k + 1) × W k) (θ : T →ₐ[ℂ] ℂ) (B : ℕ)
    (hB : GeneralisedEigenspaceBound H θ (2 * B)) : GeneralisedEigenspaceBound W θ B := by
  intro s nn f hf hi
  let M : ℕ → ℕ := fun k => if k ∈ s then nn k else 0
  have hM : ∀ k, M k ≤ nn k := fun k => by simp only [M]; split <;> omega
  let F : ∀ k, Fin (M k) → W k := fun k i => f k (Fin.castLE (hM k) i)
  have hF : ∀ k i, F k i ∈ gEig (W k) θ := fun k i => by
    by_cases hk : k ∈ s
    · exact hf k hk _
    · exact absurd i.2 (by simp [M, hk])
  have hI : ∀ k, IndepC (T := T) (F k) := fun k c hc i => by
    by_cases hk : k ∈ s
    · have he : M k = nn k := if_pos hk
      have := hi k hk (fun j => c (Fin.cast he.symm j)) (by
        rw [← hc]
        exact (Equiv.sum_comp (finCongr he) _).symm)
      simpa using this (Fin.cast he i)
    · exact absurd i.2 (by simp [M, hk])
  let mm : ℕ → ℕ := fun k => k.casesOn (M 0) fun j => M (j + 1) + M j
  let g : ∀ k, Fin (mm k) → H k := fun k => k.casesOn (e0.symm.toLinearMap ∘ F 0) fun j =>
    (e j).symm.toLinearMap ∘ Fin.append (fun i => (F (j + 1) i, (0 : W j))) fun i => ((0 : W (j + 1)), F j i)
  obtain ⟨K, hK⟩ : ∃ K, s ⊆ Finset.range K := ⟨s.sup id + 1, fun k hk => Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.le_sup (f := id) hk))⟩
  have := hB (Finset.range (K + 1)) mm g
    (fun k _ => by
      cases k with
      | zero => exact fun i => gEig_map _ (hF 0 i)
      | succ j =>
        intro i
        refine gEig_map _ ?_
        induction i using Fin.addCases with
        | left i => rw [Fin.append_left]; exact gEig_map (LinearMap.inl T (W (j + 1)) (W j)) (hF (j + 1) i)
        | right i => rw [Fin.append_right]; exact gEig_map (LinearMap.inr T (W (j + 1)) (W j)) (hF j i))
    (fun k _ => by
      cases k with
      | zero => exact indepC_map _ e0.symm.injective (hI 0)
      | succ j => exact indepC_map _ (e j).symm.injective (indepC_append (hI (j + 1)) (hI j)))
  have hs : ∑ k ∈ s, nn k = ∑ k ∈ Finset.range K, M k := by
    rw [← Finset.sum_subset hK (f := M) fun k _ hk => if_neg hk]
    exact Finset.sum_congr rfl fun k hk => (if_pos hk).symm
  have hKs : M K = 0 := if_neg fun h => Finset.notMem_range_self (hK h)
  have e1 := Finset.sum_range_succ M K
  have e2 := Finset.sum_range_succ' M K
  rw [Finset.sum_range_succ'] at this
  have m0 : mm 0 = M 0 := rfl
  have ms : ∑ k ∈ Finset.range K, mm (k + 1) = ∑ k ∈ Finset.range K, (M (k + 1) + M k) := rfl
  rw [m0, ms, Finset.sum_add_distrib] at this
  omega

end lin

set_option maxHeartbeats 800000 in
theorem core (E : CharactersWithLocalConditions.Fld) [NumberField E] [IsTotallyComplex E] (n : ℕ) [SimpleTraceFormula.LG (ArtinGalois.ArchimedeanStandardDatum.GiN E n)]
    [SimpleTraceFormula.LG (GfN E n)] (wt : (E →+* ℂ) → Fin (n + 1) → ℤ) (V : Type) [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (GLq E (n + 1)) V) (p : ℕ) (m : Pl E → ℕ) (S : Finset (Pl E)) (T : Type) [CommRing T]
    [Algebra ℂ T] (a : (principalCongruenceLevel₄ E (n + 1) m).Act T) (θ : T →ₐ[ℂ] ℂ) (Pi : AutomorphicRepresentationsGL.Cusp E (Fin (n + 1))) (v : AbsoluteValue ℂ ℝ)
    (x : Pl E → Fin (n + 1) → ℂˣ) (B : ℕ) (hb : BettiBoundHypotheses wt ρ p m S a θ Pi v x) (M : BModel wt ρ m a Pi)
    (h : GeneralisedEigenspaceBound (fun k => latticeCoefficientCohomology M.u.w M.u.Γ M.a' k) θ (2 * B)) :
    GeneralisedEigenspaceBound (fun k => coefficientCohomology a ρ (rationalToAdelicGL₅ E (n + 1)) k) θ B := by
  have hL : ArtinGalois.RCt.IsLevelOutsideGL (principalCongruenceLevel₄ E (n + 1) m) S := ArtinGaloisProofs.ParameterInduction.principalLevel_isLevel (N := n + 1) UnitaryTraceFormula.os0
    fun w hw => hb.mp w fun ha => hw (hb.pS w ha)
  obtain ⟨a', ha, coh⟩ := (ArtinGalois.ArchimedeanStandardDatum.cohN_holds AutomorphicCohomology.cohIso_holds AutomorphicCohomology.zSplit_holds AutomorphicCohomology.twChar_holds E n M.l M.u _ S hL).2.2.2 T a
  obtain rfl : a' = M.a' := AutomorphicCohomology.CohomologicalNormalization.act_ext fun t g => by rw [ha, M.ha']
  obtain ⟨-, ⟨e0⟩, e1⟩ := coh ∅ M.u.Γ M.W M.hW fun y => by simp [AutomorphicCohomology.standardParabolic]
  have tr (k : ℕ) : coefficientCohomology a (matRep (M.W.comp (standardParabolic E (n + 1) ∅).subtype)) ((rationalToAdelicGL₅ E (n + 1)).comp (standardParabolic E (n + 1) ∅).subtype) k ≃ₗ[T]
      coefficientCohomology a ρ (rationalToAdelicGL₅ E (n + 1)) k :=
    (ArtinGaloisProofs.t5_a2i.coh_top AutomorphicCohomology.cohIso_holds a M.W k).some.trans
      (AutomorphicCohomology.TranslationOperatorMap.coh_tr AutomorphicCohomology.cohIso_holds a ρ (AutomorphicCohomology.matRep M.W) (rationalToAdelicGL₅ E (n + 1)) M.e M.he k).some.symm
  exact generalisedEigenspaceBound_of_double _ _ (e0.trans (tr 0)) (fun k => (e1 k).some.trans ((tr (k + 1)).prodCongr (tr k))) θ B h

end ArtinAllFieldsLemmas.BettiGenEigenspaceDoubling

theorem ThetaMeasures.bettiEigenspaceDoubling_holds : ThetaMeasures.BettiEigenspaceDoubling := by
  unfold ThetaMeasures.BettiEigenspaceDoubling
  intro E _ _ n _ _ wt V _ _ ρ p m S T _ _ a θ Pi v x B hb M h
  exact ArtinAllFieldsLemmas.BettiGenEigenspaceDoubling.core E n wt V ρ p m S T a θ Pi v x B hb M h
