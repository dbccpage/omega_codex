import Gln.Functoriality.Statements.ArchimedeanExactness.WeakLifts
import Gln.Functoriality.Statements.ArchimedeanParameters.InductionLemmas
import Gln.Functoriality.Statements.ArchimedeanParameters.Restriction
import Gln.Functoriality.Statements.ArchimedeanExactness.TransportStatement
import Gln.Functoriality.Statements.AutomorphicForms.ModelComparison.Archimedean
import Gln.Functoriality.SmallRank.ClassFieldTheory.HeckeCharacters.Parameters
import Gln.Functoriality.SmallRank.Assembly.CuspForms.FunctionsAndRepresentations
section
open NumberField Complex Representation
open scoped Classical ComplexConjugate
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArchimedeanWeilGroup.ArchInductionEmbeddings
open AdmissibleField.In (atEm IndInf)
open AutomorphicRepresentationsGL (RP CP restrictRealParameterToComplex weilInductionComplexReal incl)
open AutomorphicRepComparison (InfPar)
open InfinitePlace (mk)
open ComplexEmbedding (conjugate)
open ArchimedeanWeilGroup.IndInfty
section reindex
variable {f k : CharactersWithLocalConditions.Fld} [NumberField f] [NumberField k] {F K : Type} [Field F] [NumberField F]
  [Field K] [NumberField K] [Algebra F K] (h : f ≤ k) (s : f ≃+* F) (σ : k ≃+* K)
  (hc : ∀ a : f, σ (incl h a) = algebraMap F K (s a)) (τ : F →+* ℂ)
  (t : {w : InfinitePlace K // w.comap (algebraMap F K) = mk τ} → K →+* ℂ)
  (ht : ∀ w, (t w).comp (algebraMap F K) = τ) (hm : ∀ w, mk (t w) = w.1)
include hc ht in
theorem comp_eq (w) : ((t w).comp σ.toRingHom).comp (incl h) = τ.comp s.toRingHom := by
  ext a
  change t w (σ (incl h a)) = τ (s a)
  rw [hc]
  exact congrArg (fun g : F →+* ℂ => g (s a)) (ht w)
include hm in
theorem mk_inj (a b) (e : mk ((t a).comp σ.toRingHom) = mk ((t b).comp σ.toRingHom)) : a = b := by
  refine Subtype.ext ?_
  rw [← hm a, ← hm b]
  refine DFunLike.ext _ _ fun x => ?_
  obtain ⟨y, rfl⟩ := σ.surjective x
  exact DFunLike.congr_fun e y
include hc ht hm in
theorem sum_real (φ : TotallyRealAndCMFunctoriality.Fam k) [Fintype {w : InfinitePlace K // w.comap (algebraMap F K) = mk τ}] :
    ∑ w, plR φ (mk ((t w).comp σ.toRingHom)) =
      ∑ w : InfinitePlace k with w.comap (incl h) = mk (τ.comp s.toRingHom), plR φ w := by
  refine Finset.sum_bij (fun w _ => mk ((t w).comp σ.toRingHom)) ?_ ?_ ?_ ?_
  · intro w _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [InfinitePlace.comap_mk, comp_eq h s σ hc τ t ht]
  · intro a _ b _ e
    exact mk_inj σ τ t hm a b e
  · intro w' hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
    have h0 : (w'.comap σ.symm.toRingHom).comap (algebraMap F K) = mk τ := by
      refine DFunLike.ext _ _ fun x => ?_
      obtain ⟨a, rfl⟩ := s.surjective x
      have e1 : σ.symm (algebraMap F K (s a)) = incl h a := by rw [← hc, σ.symm_apply_apply]
      have e2 := DFunLike.congr_fun hw a
      change w' (σ.symm (algebraMap F K (s a))) = ‖τ (s a)‖
      rw [e1]
      exact e2
    refine ⟨⟨_, h0⟩, Finset.mem_univ _, ?_⟩
    refine DFunLike.ext _ _ fun x => ?_
    have e3 := DFunLike.congr_fun (hm ⟨_, h0⟩) (σ x)
    change ‖t ⟨_, h0⟩ (σ x)‖ = w' x
    refine e3.trans ?_
    change w' (σ.symm (σ x)) = w' x
    rw [σ.symm_apply_apply]
  · intro w _
    rfl
include hc ht hm in
theorem sum_eq_sum_embeddings_over (φ : TotallyRealAndCMFunctoriality.Fam k) (hτ : ¬ ComplexEmbedding.IsReal τ)
    [Fintype {w : InfinitePlace K // w.comap (algebraMap F K) = mk τ}] :
    ∑ w, atEm φ ((t w).comp σ.toRingHom) =
      ∑ u : k →+* ℂ with u.comp (incl h) = τ.comp s.toRingHom, atEm φ u := by
  refine Finset.sum_bij (fun w _ => (t w).comp σ.toRingHom) ?_ ?_ ?_ ?_
  · intro w _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact comp_eq h s σ hc τ t ht w
  · intro a _ b _ e
    exact mk_inj σ τ t hm a b (congrArg InfinitePlace.mk e)
  · intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
    have hT : (u.comp σ.symm.toRingHom).comp (algebraMap F K) = τ := by
      ext x
      obtain ⟨a, rfl⟩ := s.surjective x
      have e1 : σ.symm (algebraMap F K (s a)) = incl h a := by rw [← hc, σ.symm_apply_apply]
      change u (σ.symm (algebraMap F K (s a))) = τ (s a)
      rw [e1]
      exact DFunLike.congr_fun hu a
    have h0 : (mk (u.comp σ.symm.toRingHom)).comap (algebraMap F K) = mk τ := by
      rw [InfinitePlace.comap_mk, hT]
    have e2 : t ⟨_, h0⟩ = u.comp σ.symm.toRingHom := by
      rcases InfinitePlace.mk_eq_iff.1 (hm ⟨_, h0⟩) with q | q
      · exact q
      · exfalso
        apply hτ
        rw [ComplexEmbedding.isReal_iff]
        ext x
        have e5 := DFunLike.congr_fun hT x
        have e6 := DFunLike.congr_fun (ht ⟨_, h0⟩) x
        have e7 := DFunLike.congr_fun q (algebraMap F K x)
        change t ⟨_, h0⟩ (algebraMap F K x) = τ x at e6
        change u (σ.symm (algebraMap F K x)) = τ x at e5
        change conj (t ⟨_, h0⟩ (algebraMap F K x)) = u (σ.symm (algebraMap F K x)) at e7
        change conj (τ x) = τ x
        rw [e6, e5] at e7
        exact e7
    refine ⟨⟨_, h0⟩, Finset.mem_univ _, ?_⟩
    change (t ⟨_, h0⟩).comp σ.toRingHom = u
    rw [e2]
    ext x
    change u (σ.symm (σ x)) = u x
    rw [σ.symm_apply_apply]
  · intro w _
    rfl
end reindex
section core
variable {f k : CharactersWithLocalConditions.Fld} [NumberField f] [NumberField k] {F K : Type} [Field F] [NumberField F]
  [Field K] [NumberField K] [Algebra F K]
theorem core_real (h : ArchimedeanWeilGroup.ArchimedeanWeilGroupFacts) (hfk : f ≤ k) (s : f ≃+* F) (σ : k ≃+* K)
    (hc : ∀ a : f, σ (incl hfk a) = algebraMap F K (s a)) (n : ℕ) (φ' : TotallyRealAndCMFunctoriality.Fam k) (ψ' : TotallyRealAndCMFunctoriality.Fam f)
    (hI : IndInf hfk φ' ψ') (τ : F →+* ℂ)
    (t : {w : InfinitePlace K // w.comap (algebraMap F K) = mk τ} → K →+* ℂ)
    (ht : ∀ w, (t w).comp (algebraMap F K) = τ) (hm : ∀ w, mk (t w) = w.1)
    (a : ∀ w, Representation ℂ (ArchimedeanLanglandsParameter.W (t w)) (Fin n → ℂ))
    (ha : ∀ w, InfPar ((t w).comp σ.toRingHom) (a w) φ') (hτ : ComplexEmbedding.IsReal τ)
    (hr : (mk (τ.comp s.toRingHom)).IsReal) :
    Cls (directSum fun w => coind (Subgroup.inclusion (ArchimedeanLanglandsParameter.W_le (ht w))) (a w)) (trR (ψ'.re ⟨_, hr⟩)) := by
  let _ : Fintype {w : InfinitePlace K // w.comap (algebraMap F K) = mk τ} := Fintype.ofFinite _
  have h5 := h.w5
  have hw : ∀ w, Cls (Representation.coind (Subgroup.inclusion (ArchimedeanLanglandsParameter.W_le (ht w))) (a w))
      (trR (plR φ' (mk ((t w).comp σ.toRingHom)))) := by
    intro w
    by_cases hw : ComplexEmbedding.IsReal (t w)
    · have hr' := (real_comp σ (t w)).2 hw
      have := (ha w).1 hr'
      have e : plR φ' (mk ((t w).comp σ.toRingHom)) = φ'.re ⟨_, hr'⟩ := dif_pos hr'
      rw [e]
      exact ((h.w4b F τ K (t w) _ n (a w)).1 _ this (Or.inl hw))
    · have hr' : ¬ (mk ((t w).comp σ.toRingHom)).IsReal := fun q => hw ((real_comp σ (t w)).1 q)
      have := (ha w).2 hr'
      rw [← weilInduction_atEmbedding h5 φ' _ hr']
      exact (h.w4b F τ K (t w) _ n (a w)).2 _ hτ hw this
  have hsum := h.w4s F τ _ _ _ _ hw
  have e : ∑ w, trR (plR φ' (mk ((t w).comp σ.toRingHom))) = trR (ψ'.re ⟨_, hr⟩) := by
    rw [hI.1 ⟨_, hr⟩, sum_real_add_sum_weilInduction_eq, ← sum_real hfk s σ hc τ t ht hm, realTrace_finset_sum h5]
  rw [e] at hsum
  exact hsum
theorem cls_directSum_coind_trC_atEm (h : ArchimedeanWeilGroup.ArchimedeanWeilGroupFacts) (hfk : f ≤ k) (s : f ≃+* F) (σ : k ≃+* K)
    (hc : ∀ a : f, σ (incl hfk a) = algebraMap F K (s a)) (n : ℕ) (φ' : TotallyRealAndCMFunctoriality.Fam k) (ψ' : TotallyRealAndCMFunctoriality.Fam f)
    (hI : IndInf hfk φ' ψ') (τ : F →+* ℂ)
    (t : {w : InfinitePlace K // w.comap (algebraMap F K) = mk τ} → K →+* ℂ)
    (ht : ∀ w, (t w).comp (algebraMap F K) = τ) (hm : ∀ w, mk (t w) = w.1)
    (a : ∀ w, Representation ℂ (ArchimedeanLanglandsParameter.W (t w)) (Fin n → ℂ))
    (ha : ∀ w, InfPar ((t w).comp σ.toRingHom) (a w) φ') (hτ : ¬ ComplexEmbedding.IsReal τ)
    (hr : ¬ (mk (τ.comp s.toRingHom)).IsReal) :
    Cls (directSum fun w => coind (Subgroup.inclusion (ArchimedeanLanglandsParameter.W_le (ht w))) (a w))
      (trC (atEm ψ' (τ.comp s.toRingHom))) := by
  let _ : Fintype {w : InfinitePlace K // w.comap (algebraMap F K) = mk τ} := Fintype.ofFinite _
  have h5 := h.w5
  have hw : ∀ w, Cls (Representation.coind (Subgroup.inclusion (ArchimedeanLanglandsParameter.W_le (ht w))) (a w))
      (trC (atEm φ' ((t w).comp σ.toRingHom))) := by
    intro w
    have hr' : ¬ (mk ((t w).comp σ.toRingHom)).IsReal := by
      intro q
      apply hτ
      have hq := (real_comp σ (t w)).1 q
      rw [← ht w]
      exact hq.comp _
    exact (h.w4b F τ K (t w) _ n (a w)).1 _ ((ha w).2 hr') (Or.inr hτ)
  have hsum := h.w4s F τ _ _ _ _ hw
  have e : ∑ w, trC (atEm φ' ((t w).comp σ.toRingHom)) = trC (atEm ψ' (τ.comp s.toRingHom)) := by
    rw [atEm_ind hfk φ' ψ' hI _ hr, ← sum_eq_sum_embeddings_over hfk s σ hc τ t ht hm φ' hτ, complexTrace_finset_sum h5]
  rw [e] at hsum
  exact hsum
end core
end ArchimedeanWeilGroup.ArchInductionEmbeddings
end
end
section
open NumberField IsDedekindDomain Complex Filter Representation
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArchimedeanWeilGroup.ArchInductionSingleFamily
open AdmissibleField.In (atEm IndInf ResInf isobaricFamily)
open AutomorphicRepresentationsGL (incl plE)
open AutomorphicTensorProduct (satI eulerPolynomial₂ cf)
open AutomorphicRepComparison (InfPar famC)
open InfinitePlace (mk)
section places
variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]
theorem fib_finite (v : RamanujanSelberg.Pl F) : {w : RamanujanSelberg.Pl K | w.under (𝓞 F) = v}.Finite := by
  have h := IsDedekindDomain.primesOver_finite v.asIdeal (𝓞 K)
  refine Set.Finite.of_injOn (f := fun w : RamanujanSelberg.Pl K => w.asIdeal) ?_ ?_ h
  · intro w hw
    have hl : w.asIdeal.LiesOver v.asIdeal := ⟨by rw [← (show w.under (𝓞 F) = v from hw)]; rfl⟩
    exact ⟨w.isPrime, hl⟩
  · intro w _ w' _ e
    exact HeightOneSpectrum.ext e
theorem up_ev (p : RamanujanSelberg.Pl F → Prop) (h : ∀ᶠ v in cofinite, p v) :
    ∀ᶠ w : RamanujanSelberg.Pl K in cofinite, p (w.under (𝓞 F)) := by
  rw [eventually_cofinite] at h ⊢
  have hs : {w : RamanujanSelberg.Pl K | ¬ p (w.under (𝓞 F))} ⊆ ⋃ v ∈ {v | ¬ p v}, {w : RamanujanSelberg.Pl K | w.under (𝓞 F) = v} := by
    intro w hw
    simp only [Set.mem_iUnion]
    exact ⟨_, hw, rfl⟩
  exact (h.biUnion fun v _ => fib_finite v).subset hs
theorem down_ev (p : RamanujanSelberg.Pl K → Prop) (h : ∀ᶠ w in cofinite, p w) :
    ∀ᶠ v : RamanujanSelberg.Pl F in cofinite, ∀ w : RamanujanSelberg.Pl K, w.under (𝓞 F) = v → p w := by
  rw [eventually_cofinite] at h ⊢
  refine (h.image fun w : RamanujanSelberg.Pl K => w.under (𝓞 F)).subset ?_
  intro v hv
  by_contra hn
  apply hv
  intro w e
  by_contra hp
  exact hn ⟨w, hp, e⟩
end places
section fam
variable {f k : CharactersWithLocalConditions.Fld} [NumberField f] [NumberField k]
theorem ind_congr (h : f ≤ k) {φ₁ φ₂ : TotallyRealAndCMFunctoriality.Fam k} {ψ : TotallyRealAndCMFunctoriality.Fam f} (e1 : φ₁.re = φ₂.re) (e2 : φ₁.co = φ₂.co)
    (hI : IndInf h φ₁ ψ) : IndInf h φ₂ ψ := by
  obtain ⟨a, b, c⟩ := φ₁
  obtain ⟨a', b', c'⟩ := φ₂
  dsimp only at e1 e2
  subst e1 e2
  exact hI
theorem res_congr (h : f ≤ k) {φ₁ φ₂ : TotallyRealAndCMFunctoriality.Fam f} {ψ : TotallyRealAndCMFunctoriality.Fam k} (e1 : φ₁.re = φ₂.re) (e2 : φ₁.co = φ₂.co)
    (hI : ResInf h φ₁ ψ) : ResInf h φ₂ ψ := by
  obtain ⟨a, b, c⟩ := φ₁
  obtain ⟨a', b', c'⟩ := φ₂
  dsimp only at e1 e2
  subst e1 e2
  exact hI
theorem re_one {n : ℕ} (π : AutomorphicRepresentationsGL.Cusp k (Fin n)) (hn : 0 < n) : (isobaricFamily {cf π hn}).re = (famC π).re := by
  funext w
  simp [isobaricFamily, famC, TotallyRealFunctoriality.realParameterOfSum]
theorem co_one {n : ℕ} (π : AutomorphicRepresentationsGL.Cusp k (Fin n)) (hn : 0 < n) : (isobaricFamily {cf π hn}).co = (famC π).co := by
  funext w
  simp [isobaricFamily, famC, TotallyRealFunctoriality.coI]
theorem sat_one {n : ℕ} (π : AutomorphicRepresentationsGL.Cusp k (Fin n)) (hn : 0 < n) (v) : satI {cf π hn} v = AutomorphicTensorProduct.sat (π.loc v) := by
  simp [satI]
theorem unit_one {n : ℕ} (π : AutomorphicRepresentationsGL.Cusp k (Fin n)) (hn : 0 < n) (u : π.Unitary) : AutomorphicTensorProduct.Unit {cf π hn} := by
  intro ρ hρ
  rw [Multiset.mem_singleton] at hρ
  subst hρ
  exact u
end fam
section eul
variable {f k : CharactersWithLocalConditions.Fld} [NumberField f] [NumberField k] {F K : Type} [Field F] [NumberField F]
  [Field K] [NumberField K] [Algebra F K]
theorem eul_of (s : f ≃+* F) (σ : k ≃+* K) (P : RamanujanSelberg.Pl F → Multiset ℂ → Prop) (A : AutomorphicTensorProduct.Isob f) (B : AutomorphicTensorProduct.Isob k)
    (b : RamanujanSelberg.Pl K → Multiset ℂ) (hg : ∀ᶠ w in cofinite, b w = satI B (plE σ w))
    (hS : ∀ᶠ v in cofinite, P v (∑ᶠ w ∈ {w : RamanujanSelberg.Pl K | w.under (𝓞 F) = v},
      (b w).bind (Polynomial.nthRoots (w.asIdeal.inertiaDeg (𝓞 F)))))
    (hA : ∀ᶠ v in cofinite, ∀ c, P v c ↔ c = satI A (plE s v)) :
    ∀ᶠ v : RamanujanSelberg.Pl F in cofinite, eulerPolynomial₂ (satI A (plE s v)) = eulerPolynomial₂ (∑ᶠ w ∈ {w : RamanujanSelberg.Pl K | w.under (𝓞 F) = v},
      (satI B (plE σ w)).bind (Polynomial.nthRoots (w.asIdeal.inertiaDeg (𝓞 F)))) := by
  filter_upwards [down_ev _ hg, hS, hA] with v h1 h2 h3
  rw [← (h3 _).1 h2]
  congr 1
  exact finsum_mem_congr rfl fun w hw => by rw [h1 w hw]
end eul
end ArchimedeanWeilGroup.ArchInductionSingleFamily
namespace ArchimedeanWeilGroup
open AdmissibleField.In (atEm IndInf ResInf isobaricFamily)
open ArchimedeanWeilGroup.ArchInductionSingleFamily ArchimedeanWeilGroup.ArchInductionEmbeddings ArchimedeanWeilGroup.IndInfty
open AutomorphicTensorProduct (satI eulerPolynomial₂ cf)
open InfinitePlace (mk)
open AutomorphicRepComparison (famC)
theorem exactInd (h : ArchimedeanWeilGroupFacts) (hd : AutomorphicRepComparison.ArchimedeanDictionary) (hm : FieldModelsExist) (hr : CuspidalRepOnModel) (hs : UnitarySumOnModel) (hw : TrW)
    (F K : Type) [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K] : ArchimedeanLanglandsParameter.ExactInd F K := by
  intro S n π hc hu hW τ t ht a ha
  obtain ⟨f, k, i1, i2, hfk, s, σ, hcomp⟩ := hm.2 F K
  have := i1
  have := i2
  obtain ⟨π', hn, hu', hsat, hrec⟩ := hr k K σ n π hc hu
  obtain ⟨A, hA, hsA, hRec⟩ := hs f F s S
  obtain ⟨b, hb, hS⟩ := hW
  have hg : ∀ᶠ w in cofinite, b w = satI {cf π' hn} (AutomorphicRepresentationsGL.plE σ w) := by
    filter_upwards [hb, hsat] with w h1 h2
    rw [sat_one]
    exact (h2 _).1 h1
  have hWA := (hw f k F K hfk s σ hcomp A {cf π' hn}).1.2 (eul_of s σ S.HasSumSatakeParameters A _ b hg hS hsA)
  have hI0 := ArchimedeanWeilGroup.infAll.1 f k hfk {cf π' hn} A (unit_one π' hn hu') hA hWA
  have hI := ind_congr hfk (re_one π' hn) (co_one π' hn) hI0
  have hta := fun w => (hrec _ _).1 (ha w).2
  refine (hRec τ _ _).2 ⟨fun hrr => ?_, fun hrr => ?_⟩
  · exact core_real h hfk s σ hcomp n _ _ hI τ t ht (fun w => (ha w).1) a hta ((real_comp s τ).1 hrr) hrr
  · exact cls_directSum_coind_trC_atEm h hfk s σ hcomp n _ _ hI τ t ht (fun w => (ha w).1) a hta
      (fun q => hrr ((real_comp s τ).2 q)) hrr
theorem exactRes (h : ArchimedeanWeilGroupFacts) (hd : AutomorphicRepComparison.ArchimedeanDictionary) (hm : FieldModelsExist) (hr : CuspidalRepOnModel) (hs : UnitarySumOnModel) (hb : UnitarySumFromIsobaric) (ht : TrS) (hw : TrW)
    (F K : Type) [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K] : ArchimedeanLanglandsParameter.ExactRes F K := by
  intro hχ S n π hc hu hW τ a ha
  obtain ⟨f, k, i1, i2, hfk, s, σ, hcomp⟩ := hm.2 F K
  have := i1
  have := i2
  obtain ⟨π', hn, hu', hsat, hrec⟩ := hr f F s n π hc hu
  obtain ⟨B, hB, hsB, hRec⟩ := hs k K σ S
  have hBC : AutomorphicTensorProduct.WBC hfk {cf π' hn} B := (hw f k F K hfk s σ hcomp {cf π' hn} B).2.2 (by
    filter_upwards [hW, hsB, up_ev _ hsat] with w h1 h2 h3
    obtain ⟨c, c1, c2⟩ := h1
    rw [sat_one, ← (h3 c).1 c1, ← (h2 _).1 c2])
  have hInf : ∀ χ : AutomorphicRepresentationsGL.Hecke k, BaseChangeAndInduction.UH χ → ∃ M : AutomorphicTensorProduct.Isob f, AutomorphicTensorProduct.Unit M ∧ AutomorphicTensorProduct.IsWeakAutomorphicInduction hfk (CMBaseChange.heckeCharIsobaric χ) M := by
    intro χ hχu
    have uc : χ.cusp.Unitary := AutomorphicRepresentationsGL.Hecke.unitary_of χ (hχu _)
    obtain ⟨-, h2, h3⟩ := ht k K σ 1
    obtain ⟨ρ0, hcj⟩ := h2 χ.cusp
    obtain ⟨hU, hL⟩ := h3 _ _ hcj
    have hE := RamanujanSelberg.AdelicModelIsomorphism.isAdelicModelComparison_productModelEquiv (K := K) (n := 1)
    obtain ⟨ρ, hρ⟩ := AutomorphicRepComparison.upR K 1 _ hE one_pos ρ0
    obtain ⟨cu, -, un, -, -, st, -⟩ := AutomorphicRepComparison.ofR K 1 _ hE one_pos ρ ρ0 hρ
    obtain ⟨M, b, hb', hMS⟩ := hχ ρ cu (un.2 (hU.1 uc))
    obtain ⟨A, hA, hsA, -⟩ := hs f F s M
    have hg : ∀ᶠ w in cofinite, b w = satI (CMBaseChange.heckeCharIsobaric χ) (AutomorphicRepresentationsGL.plE σ w) := by
      filter_upwards [hb'] with w h1
      obtain ⟨sp, e⟩ := (st w _).1 h1
      rw [CMBaseChange.heckeCharIsobaric, sat_one, (hL w).2 sp, e]
    exact ⟨A, hA, (hw f k F K hfk s σ hcomp A _).1.2 (eul_of s σ M.HasSumSatakeParameters A _ b hg hMS hsA)⟩
  have hR0 := ArchimedeanWeilGroup.infAll.2.1 f k hfk hInf {cf π' hn} B (unit_one π' hn hu') hB hBC
  have hR := res_congr hfk (re_one π' hn) (co_one π' hn) hR0
  have e : (τ.comp σ.toRingHom).comp (AutomorphicRepresentationsGL.incl hfk) = (τ.comp (algebraMap F K)).comp s.toRingHom := by
    ext x
    simp [hcomp]
  have ca := (ArchTensorSymmetricDictionary.inf_iff _ _).1 ((hrec _ _).1 ha)
  rw [← e] at ca
  have cc := (h.w4a F (τ.comp (algebraMap F K)) _ _ _ ca).2.2.2.1 K τ (ArchimedeanLanglandsParameter.W_le rfl)
  have cd := (h.w4a K τ _ _ _ cc).1 (ArchTensorSymmetricDictionary.cl (τ.comp σ.toRingHom) (isobaricFamily B)) fun x hx =>
    (ArchRestrictionDictionary.cl_res h.w5 hfk hR _ x (by
      by_cases hq : (InfinitePlace.mk (τ.comp σ.toRingHom)).IsReal
      · exact .inr hq
      · exact .inl (WeilGroupStructure.inC_of_not_isRealEmbedding (fun r => hq ((ArchTensorSymmetricDictionary.re_iff τ σ).2 r)) ⟨x, hx⟩))).symm
  refine (hRec τ _ _).2 ⟨fun hq => ?_, fun hq => ?_⟩
  · have e2 : ArchTensorSymmetricDictionary.cl (τ.comp σ.toRingHom) (isobaricFamily B) = trR (TotallyRealFunctoriality.realParameterOfSum B ⟨_, hq⟩) := by
      rw [ArchTensorSymmetricDictionary.cl, dif_pos hq]
      rfl
    rwa [e2] at cd
  · have e2 : ArchTensorSymmetricDictionary.cl (τ.comp σ.toRingHom) (isobaricFamily B) = trC (atEm (isobaricFamily B) (τ.comp σ.toRingHom)) := by
      rw [ArchTensorSymmetricDictionary.cl, dif_neg hq]
    rwa [e2] at cd
end ArchimedeanWeilGroup
end
end
