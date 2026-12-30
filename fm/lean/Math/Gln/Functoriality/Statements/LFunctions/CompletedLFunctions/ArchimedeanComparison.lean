import Gln.Functoriality.Statements.Statements.CompletedLFunctions.ComparisonStatements
import Gln.Functoriality.Statements.ArchimedeanWeilGroups.ClassDeterminesRepresentation
import Gln.Functoriality.Statements.ArchimedeanParameters.ExistenceUniquenessWeights
import Gln.Functoriality.Statements.AutomorphicForms.CuspidalRepresentations.TransferCuspidality
open NumberField IsDedekindDomain Complex Filter
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace CompletedLFunctionTheory
open CharactersWithLocalConditions (Fld)
open ArchimedeanWeilGroup (Cls trR trC)
open AdmissibleField.In (atEm cjC)
open AutomorphicRepComparison (FamPar InfPar)
open CompletedLFunctionResults
open AutomorphicRepresentation (Fam)
namespace ArchimedeanComparison
theorem complexCharacter_neg_eq_conj (l : ℤ) (u : ℂ) {z : ℂ} (hz : z ≠ 0) :
    AutomorphicRepresentationsGL.chC (-l) u z = AutomorphicRepresentationsGL.chC l u ((starRingEnd ℂ) z) := by
  unfold AutomorphicRepresentationsGL.chC
  have hn : ‖(starRingEnd ℂ) z‖ = ‖z‖ := Complex.norm_conj z
  rw [hn]
  congr 1
  rw [zpow_neg, ← inv_zpow]
  congr 1
  have h0 : (‖z‖ : ℂ) ≠ 0 := by simpa using hz
  have h1 : z * (starRingEnd ℂ) z = (‖z‖ : ℂ) ^ 2 := Complex.mul_conj' z
  rw [inv_div, div_eq_div_iff hz h0]
  rw [mul_comm _ z, h1]; ring
theorem complexLFactor_conj (X : ArchimedeanWeilGroup.ComplexParameter₄) (s : ℂ) : LC (cjC X) s = LC X s := by
  unfold LC cjC
  rw [Multiset.map_map]
  congr 1
  refine Multiset.map_congr rfl fun a _ => ?_
  simp [RankinSelbergTheory.iC]
theorem eC_cjC_eq_eC_conj (X : ArchimedeanWeilGroup.ComplexParameter₄) {c : ℂ} (hc : c ≠ 0) (s : ℂ) : eC c (cjC X) s = eC ((starRingEnd ℂ) c) X s := by
  unfold eC cjC
  rw [Multiset.map_map]
  congr 1
  refine Multiset.map_congr rfl fun a _ => ?_
  simp only [Function.comp, Int.natAbs_neg]
  rw [complexCharacter_neg_eq_conj _ _ hc]
variable {k : Fld} [NumberField k] {K : Type} [Field K] {n : ℕ}
theorem wtI (d : DAc) {τ : K →+* ℂ} {t : k →+* ℂ} (hr : ComplexEmbedding.IsReal τ ↔ (InfinitePlace.mk t).IsReal)
    {a : Representation ℂ (ArchimedeanLanglandsParameter.W τ) (Fin n → ℂ)} {φ : TotallyRealAndCMFunctoriality.Fam k} (hp : InfPar t a φ) (l : ℤ) (u : ℂ) :
    wt a l u ≠ ⊥ ↔ (l, u) ∈ atEm φ t := by
  by_cases h : (InfinitePlace.mk t).IsReal
  · have := ((d K τ n a).1 (hr.2 h) _ (hp.1 h)).2.2 l u
    rwa [atEm, dif_pos h]
  · exact ((d K τ n a).2 (mt hr.1 h) _ (hp.2 h)).2.2 l u
theorem cardI {τ : K →+* ℂ} {t : k →+* ℂ} (hr : ComplexEmbedding.IsReal τ ↔ (InfinitePlace.mk t).IsReal)
    {a : Representation ℂ (ArchimedeanLanglandsParameter.W τ) (Fin n → ℂ)} {φ : TotallyRealAndCMFunctoriality.Fam k} (hp : InfPar t a φ) : (atEm φ t).card = n := by
  have w5 := ArchimedeanWeilGroup.wAll.w5
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h1, h2, h3, -⟩ := w5
  by_cases h : (InfinitePlace.mk t).IsReal
  · have := (ArchimedeanWeilGroup.wAll.w4a K τ (Fin n → ℂ) a _ (hp.1 h)).2.1
    rw [h1] at this
    rw [atEm, dif_pos h, h3]
    simpa using this
  · have := (ArchimedeanWeilGroup.wAll.w4a K τ (Fin n → ℂ) a _ (hp.2 h)).2.1
    rw [h2] at this
    simpa using this
theorem atW (d : DAc) {τ : K →+* ℂ} {t : k →+* ℂ} (hr : ComplexEmbedding.IsReal τ ↔ (InfinitePlace.mk t).IsReal)
    {a : Representation ℂ (ArchimedeanLanglandsParameter.W τ) (Fin n → ℂ)} {φ : TotallyRealAndCMFunctoriality.Fam k} (hp : InfPar t a φ) (s : ℂ) :
    ArchLocalLFactorInv a (InfinitePlace.mk t).IsReal s = InfinitePlaceLFactor φ (InfinitePlace.mk t) s ∧
    ∀ (x : kˣ) (c : ℂ), t x = c → archimedeanEpsilon a (InfinitePlace.mk t).IsReal c s = eW x φ (InfinitePlace.mk t) s := by
  by_cases h : (InfinitePlace.mk t).IsReal
  · obtain ⟨d1, d2, -⟩ := (d K τ n a).1 (hr.2 h) _ (hp.1 h)
    rw [eq_true h, InfinitePlaceLFactor, dif_pos h]
    refine ⟨d1 s, fun x c hx => ?_⟩
    rw [eW, dif_pos h, d2 c s]
    congr 1
    rcases InfinitePlace.embedding_mk_eq t with e | e
    · rw [e, hx]
    · rw [e, ComplexEmbedding.conjugate_coe_eq, hx]; simp
  · obtain ⟨d1, d2, -⟩ := (d K τ n a).2 (mt hr.1 h) _ (hp.2 h)
    rw [eq_false h, InfinitePlaceLFactor, dif_neg h]
    by_cases ht : t = (InfinitePlace.mk t).embedding
    · have e : atEm φ t = φ.co ⟨_, InfinitePlace.not_isReal_iff_isComplex.1 h⟩ := by rw [atEm, dif_neg h, if_pos ht]
      rw [e] at d1 d2
      refine ⟨d1 s, fun x c hx => ?_⟩
      rw [eW, dif_neg h, d2 c s, ← hx]
      congr 1
      exact RingHom.congr_fun ht _
    · have e : atEm φ t = cjC (φ.co ⟨_, InfinitePlace.not_isReal_iff_isComplex.1 h⟩) := by
        rw [atEm, dif_neg h, if_neg ht]
      rw [e] at d1 d2
      refine ⟨(d1 s).trans (complexLFactor_conj _ s), fun x c hx => ?_⟩
      have hc : c ≠ 0 := by rw [← hx]; simp
      rw [eW, dif_neg h, d2 c s, eC_cjC_eq_eC_conj _ hc]
      congr 1
      rcases InfinitePlace.embedding_mk_eq t with e' | e'
      · exact absurd e'.symm ht
      · rw [e', ComplexEmbedding.conjugate_coe_eq, hx]
omit [NumberField k] in
theorem comap_bij {K : Type} [Field K] (σ : k ≃+* K) :
    Function.Bijective fun w : InfinitePlace K => w.comap σ.toRingHom := by
  refine Function.bijective_iff_has_inverse.2 ⟨fun w => w.comap σ.symm.toRingHom, fun w => ?_, fun w => ?_⟩
  · ext x; simp
  · ext x; simp
end ArchimedeanComparison
theorem dI : InfiniteComparisonReduction := by
  intro d k _ K _ _ σ n χ χ₀ hp
  have rc := AutomorphicRepComparison.TransferCuspidality₂.real_comp σ
  have wi := fun τ l u => ArchimedeanComparison.wtI d (rc τ) (hp.2 τ) l u
  have sur : ∀ t : k →+* ℂ, (t.comp σ.symm.toRingHom).comp σ.toRingHom = t := fun t => by ext x; simp
  refine ⟨⟨fun h t p hm => ?_, fun h τ l u hw => ?_⟩, fun hn => ?_, fun τ => ?_, fun A s => ?_⟩
  · have := h (t.comp σ.symm.toRingHom) p.1 p.2 ((wi _ _ _).2 (by rw [sur]; exact hm))
    exact this
  · exact h _ _ ((wi τ l u).1 hw)
  · let τ : K →+* ℂ := (Classical.arbitrary (InfinitePlace K)).embedding
    refine ⟨τ.comp σ.toRingHom, fun h0 => ?_⟩
    have := ArchimedeanComparison.cardI (rc τ) (hp.2 τ)
    rw [h0] at this
    simp at this
    omega
  · exact ((ArchimedeanWeilGroup.archimedeanDictionary_holds.ex k K τ (τ.comp σ.toRingHom) n χ₀ (rc τ)).2 (χ.inf τ) (hp.2 τ)).2.1 0
  · have hw : ∀ w : InfinitePlace K, InverseLocalLFactor₂ A χ (.inr w) s = InfinitePlaceLFactor χ₀ (w.comap σ.toRingHom) s ∧
        ∀ ε, epsAt ε A χ (.inr w) s = eW (cOf σ A) χ₀ (w.comap σ.toRingHom) s := fun w => by
      have e : w.comap σ.toRingHom = InfinitePlace.mk ((A.t w).comp σ.toRingHom) := by
        rw [← InfinitePlace.comap_mk, A.pl]
      have r : w.IsReal = (InfinitePlace.mk ((A.t w).comp σ.toRingHom)).IsReal :=
        (congrArg InfinitePlace.IsReal (A.pl w)).symm.trans (propext (InfinitePlace.isReal_mk_iff.trans (rc _)))
      have q := ArchimedeanComparison.atW d (rc (A.t w)) (hp.2 (A.t w)) s
      show ArchLocalLFactorInv _ w.IsReal s = _ ∧ ∀ ε, archimedeanEpsilon _ w.IsReal _ s = _
      rw [r, e]
      exact ⟨q.1, fun _ => q.2 _ _ (by simp [cOf])⟩
    refine ⟨fun w => (hw w).1, ?_, fun ε => ?_⟩
    · exact Fintype.prod_bijective _ (ArchimedeanComparison.comap_bij σ) _ _ fun w => (hw w).1
    · exact Fintype.prod_bijective _ (ArchimedeanComparison.comap_bij σ) _ _ fun w => (hw w).2 ε
end CompletedLFunctionTheory
