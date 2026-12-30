import Gln.Functoriality.Statements.Statements.AutomorphicRepresentations.FormalSumStatements
open NumberField IsDedekindDomain Matrix Complex Filter
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicRepComparison
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk Langlands
open AutomorphicRepresentation hiding rt HasVanishingConstantTerms
open RamanujanSelberg (GK GLFin Pl IsAdelicModelComparison satR)
open CharactersWithLocalConditions (Fld Gal)
open LocalCorrespondence (lf)
open WeilDeligneDictionary (FinPar ptOf ForAllNumberFieldModels IsGaloisRepTransport)
open AdmissibleField.In (atEm IndFin IndInf ResFin ResInf IsArtinInfiniteComponent)
open SymmetricPowerDeduction.Loc (parameterDim shift)
namespace FormalSumTransport
section
variable {k : Fld} [NumberField k] {K : Type} [Field K] [NumberField K]

theorem dim_sum {l : SymmetricPowerDeduction.Loc} {ι : Type} (S : Finset ι) (f : ι → l.Par) :
    parameterDim (∑ i ∈ S, f i) = ∑ i ∈ S, parameterDim (f i) := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, SymmetricPowerDeduction.Loc.parameterDim_add, ih]

theorem restrictRealComplex_sum {ι : Type} (S : Finset ι) (f : ι → Multiset (SymmetricPowerDeduction.RI × ℝ)) :
    restrictRealParameterToComplex (∑ i ∈ S, f i) = ∑ i ∈ S, restrictRealParameterToComplex (f i) := by
  induction S using Finset.induction_on with
  | empty => simp [restrictRealParameterToComplex]
  | insert a S ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]; simp [restrictRealParameterToComplex, Multiset.add_bind]

theorem conjComplexParameter_sum {ι : Type} (S : Finset ι) (f : ι → Multiset (ℤ × ℂ)) :
    AdmissibleField.In.cjC (∑ i ∈ S, f i) = ∑ i ∈ S, AdmissibleField.In.cjC (f i) := by
  induction S using Finset.induction_on with
  | empty => simp [AdmissibleField.In.cjC]
  | insert a S ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]; simp [AdmissibleField.In.cjC]

theorem atEmbedding_sumParameterFamily {r : ℕ} (φ : Fin r → TotallyRealAndCMFunctoriality.Fam k) (t : k →+* ℂ) :
    atEm (sumParameterFamily φ) t = ∑ i, atEm (φ i) t := by
  unfold atEm
  split_ifs with h h'
  · exact restrictRealComplex_sum Finset.univ fun i => (φ i).re ⟨_, h⟩
  · rfl
  · exact conjComplexParameter_sum Finset.univ fun i => (φ i).co ⟨_, InfinitePlace.not_isReal_iff_isComplex.1 h⟩

theorem card_sum {ι : Type} (S : Finset ι) (f : ι → Multiset (ℤ × ℂ)) :
    (∑ i ∈ S, f i).card = ∑ i ∈ S, (f i).card := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Multiset.card_add, ih]

theorem dim_sumParameterFamily_cusp (S : SupercuspidalCorrespondenceExists) (D : WeilDeligneDictionary.WeilDeligneDictionary₂) {r : ℕ} {m : Fin r → ℕ} (ρ : ∀ i, Cusp k (Fin (m i))) (v : Pl k) :
    parameterDim ((sumParameterFamily fun i => famC (ρ i)).fin v) = ∑ i, m i := by
  show parameterDim (∑ i, (ρ i).par (WeilDeligneTheory.ptV k v)) = _
  rw [dim_sum]
  exact Finset.sum_congr rfl fun i _ => (D.dim.1 S (WeilDeligneTheory.ptV k v) _ (ρ i)).1

theorem fin_iff (D : WeilDeligneDictionary.WeilDeligneDictionary₂) (σ : k ≃+* K) {r : ℕ} {m : Fin r → ℕ} (φ : ∀ i, Fam K (m i)) (π' : ∀ i, Cusp k (Fin (m i)))
    (v : Pl K) {N : ℕ} (U : LocalCorrespondence.WD (lf v) N)
    (h : ∀ i, FinPar σ v ((φ i).fin v) ((famC (π' i)).fin (plE σ v))) :
    FinPar σ v U ((sumParameterFamily fun i => famC (π' i)).fin (plE σ v)) ↔ LocalCorrespondence.WD.IsSum (fun i => (φ i).fin v) 0 U := by
  have := (D.lc k K σ v).1 (Fin r) m (fun i => (φ i).fin v) (fun _ => 0) (fun i => (famC (π' i)).fin (plE σ v)) N U h
  simp only [SymmetricPowerDeduction.Loc.shift_zero] at this
  exact this

omit [NumberField k] [NumberField K] in
theorem real_iff (σ : k ≃+* K) (τ : K →+* ℂ) :
    ComplexEmbedding.IsReal τ ↔ (InfinitePlace.mk (τ.comp σ.toRingHom)).IsReal := by
  rw [InfinitePlace.isReal_mk_iff, ComplexEmbedding.isReal_iff, ComplexEmbedding.isReal_iff]
  constructor
  · intro h
    ext x
    have := congrArg (fun f : K →+* ℂ => f (σ x)) h
    simpa using this
  · intro h
    ext y
    have := congrArg (fun f : k →+* ℂ => f (σ.symm y)) h
    simpa using this

theorem inf_iff (I : ArchimedeanDictionary) (σ : k ≃+* K) {r : ℕ} {m : Fin r → ℕ} (φ : ∀ i, Fam K (m i)) (π' : ∀ i, Cusp k (Fin (m i)))
    (τ : K →+* ℂ) {N : ℕ} (b : Representation ℂ (ArchimedeanLanglandsParameter.W τ) (Fin N → ℂ))
    (h : ∀ i, InfPar (τ.comp σ.toRingHom) ((φ i).inf τ) (famC (π' i))) :
    InfPar (τ.comp σ.toRingHom) b (sumParameterFamily fun i => famC (π' i)) ↔
      Nonempty (b.Equiv (Representation.directSum fun i => (φ i).inf τ)) :=
  (I.lc k K σ τ).1 r m N (fun i => (φ i).inf τ) b (fun i => famC (π' i)) h

theorem card_atEmbedding_cuspParameterFamily (I : ArchimedeanDictionary) {rec : LocalCorrespondence.Rec} (σ : k ≃+* K) {n : ℕ} {ρ : Rep K n} {π' : Cusp k (Fin n)}
    (h : IsRepresentationOfModelCuspForm rec σ ρ π') (t : k →+* ℂ) : (atEm (famC π') t).card = n := by
  obtain ⟨e, π, -, -, hc⟩ := h.of
  exact (I.tr k K σ n π' π hc).2 t

theorem ex_fam (S : SupercuspidalCorrespondenceExists) (D : WeilDeligneDictionary.WeilDeligneDictionary₂) (I : ArchimedeanDictionary) (σ : k ≃+* K) {r : ℕ} {m : Fin r → ℕ}
    (π' : ∀ i, Cusp k (Fin (m i))) (hT : ∀ i t, (atEm (famC (π' i)) t).card = m i) :
    ∃ ψ : Fam K (∑ i, m i), FamPar σ ψ (sumParameterFamily fun i => famC (π' i)) := by
  have hf : ∀ v : Pl K, ∃ V : LocalCorrespondence.WD (lf v) (∑ i, m i), FinPar σ v V ((sumParameterFamily fun i => famC (π' i)).fin (plE σ v)) :=
    fun v => (D.ex k K σ v _).1 _ (dim_sumParameterFamily_cusp S D π' _)
  have hi : ∀ τ : K →+* ℂ, ∃ a : Representation ℂ (ArchimedeanLanglandsParameter.W τ) (Fin (∑ i, m i) → ℂ),
      InfPar (τ.comp σ.toRingHom) a (sumParameterFamily fun i => famC (π' i)) := fun τ =>
    (I.ex k K τ (τ.comp σ.toRingHom) _ _ (real_iff σ τ)).1 (by
      rw [atEmbedding_sumParameterFamily, card_sum]
      exact Finset.sum_congr rfl fun i _ => hT i _)
  choose f hf using hf
  choose g hg using hi
  exact ⟨⟨f, g⟩, hf, hg⟩

theorem formal (D : WeilDeligneDictionary.WeilDeligneDictionary₂) (I : ArchimedeanDictionary) {rec : LocalCorrespondence.Rec} (σ : k ≃+* K) {r : ℕ} {m : Fin r → ℕ} (ρ : ∀ i, Rep K (m i))
    (π' : ∀ i, Cusp k (Fin (m i))) (y : Fin r → ℝ) (u : Set ℝ) (hl : ∀ i, IsRepresentationOfModelCuspForm rec σ (ρ i) (π' i))
    (hy : ∀ i, HasDeterminantExponent (π' i) (y i)) (hu : ∀ i, y i ∈ u) {N : ℕ} (ψ : Fam K N)
    (h : FamPar σ ψ (sumParameterFamily fun i => famC (π' i))) : Formal rec ψ u := by
  choose φ hφ using fun i => (hl i).ex
  refine ⟨r, m, ρ, y, ⟨⟨φ, fun i => ⟨(hl i).cusp, ((hl i).rc _).2 (hφ i)⟩, fun v => ?_, fun τ => ?_⟩,
    fun i => ((hl i).expo _).2 (hy i)⟩, hu⟩
  · exact (fin_iff D σ φ π' v _ fun i => (hφ i).1 v).1 (h.1 v)
  · exact (inf_iff I σ φ π' τ _ fun i => (hφ i).2 τ).1 (h.2 τ)

theorem sum_back (S : SupercuspidalCorrespondenceExists) (D : WeilDeligneDictionary.WeilDeligneDictionary₂) (I : ArchimedeanDictionary) {rec : LocalCorrespondence.Rec} (σ : k ≃+* K) {N r : ℕ} {m : Fin r → ℕ}
    (ψ : Fam K N) (ρ : ∀ i, Rep K (m i)) (π' : ∀ i, Cusp k (Fin (m i))) (hl : ∀ i, IsRepresentationOfModelCuspForm rec σ (ρ i) (π' i))
    (hs : ψ.Sum rec ρ) : N = ∑ i, m i ∧ FamPar σ ψ (sumParameterFamily fun i => famC (π' i)) := by
  obtain ⟨φ, hc, hf, hi⟩ := hs
  have hp : ∀ i, FamPar σ (φ i) (famC (π' i)) := fun i => ((hl i).rc _).1 (hc i).2
  have hF : FamPar σ ψ (sumParameterFamily fun i => famC (π' i)) :=
    ⟨fun v => (fin_iff D σ φ π' v _ fun i => (hp i).1 v).2 (hf v),
      fun τ => (inf_iff I σ φ π' τ _ fun i => (hp i).2 τ).2 (hi τ)⟩
  obtain ⟨v⟩ : Nonempty (Pl K) := inferInstance
  have h1 := (((D.ex k K σ v N).2 (ψ.fin v)).2 _ (hF.1 v)).1
  exact ⟨by rw [← h1, dim_sumParameterFamily_cusp S D π'], hF⟩

end
theorem main : TLs := by
  intro kit lc a ε rec hL k _ K _ _ σ
  have hC := lc a ε rec hL k K σ
  refine ⟨?_, ?_, ?_⟩
  · rintro ψ' N u ⟨r, m, π', y, rfl, hi, rfl⟩
    have hl : ∀ i, ∃ ρ : Rep K (m i), IsRepresentationOfModelCuspForm rec σ ρ (π' i) := fun i => (hC (m i)).2 (hi i).1 (π' i)
    choose ρ hρ using hl
    exact ⟨ex_fam kit.sch kit.df kit.di σ π' fun i t => card_atEmbedding_cuspParameterFamily kit.di σ (hρ i) t,
      fun ψ h => formal kit.df kit.di σ ρ π' y u hρ (fun i => (hi i).2.1) (fun i => (hi i).2.2) ψ h⟩
  · rintro ψ' N u ⟨r, m, π', y, rfl, hi, rfl⟩ v
    exact dim_sumParameterFamily_cusp kit.sch kit.df π' v
  · intro N ψ r m ρ π' hl hs
    exact sum_back kit.sch kit.df kit.di σ ψ ρ π' hl hs
end FormalSumTransport
end AutomorphicRepComparison
