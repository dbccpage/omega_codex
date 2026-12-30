import Gln.Functoriality.Statements.ArchimedeanParameters.LocalStatements
import Gln.Functoriality.Statements.ArchimedeanWeilGroups.Structure
open NumberField Complex Representation
open scoped Classical Quaternion
set_option linter.unusedVariables false
noncomputable section
namespace ArchimedeanWeilGroup.ArchTensorSymmetricDictionary
open ArchimedeanLanglandsParameter (W IsSym)
open AutomorphicRepresentationsGL (RP CP restrictRealParameterToComplex)
open AdmissibleField.In (atEm IsTensorFamily₂)
open AutomorphicRepComparison (sumParameterFamily InfPar IsSymmetricPowerFamily)
open ComplexEmbedding (conjugate)
theorem re_iff {k K : Type} [Field k] [Field K] (τ : K →+* ℂ) (σ : k ≃+* K) :
    (InfinitePlace.mk (τ.comp σ.toRingHom)).IsReal ↔ IsRealEmbedding τ := by
  rw [InfinitePlace.isReal_mk_iff, ComplexEmbedding.isReal_iff, show IsRealEmbedding τ ↔ conjugate τ = τ from ComplexEmbedding.isReal_iff]
  constructor
  · intro e
    ext1 x
    simpa using RingHom.congr_fun e (σ.symm x)
  · intro e
    ext1 x
    exact RingHom.congr_fun e (σ x)
theorem conjParameter_involutive_apply (φ : ComplexParameter₄) : cjC (cjC φ) = φ := by
  simp [cjC, Multiset.map_map]
theorem isSymmetricPower_conjParameter {j : ℕ} {φ ψ : ComplexParameter₄} (h : IsSymC j φ ψ) : IsSymC j (cjC φ) (cjC ψ) := by
  obtain ⟨a, b, rfl, rfl⟩ := h
  refine ⟨(-a.1, a.2), (-b.1, b.2), by simp [cjC], ?_⟩
  simp only [cjC, Multiset.map_map]
  refine Multiset.map_congr rfl fun i _ => ?_
  ext <;> simp [add_comm]
section
variable {k : CharactersWithLocalConditions.Fld} [NumberField k]
def cl (t : k →+* ℂ) (φ : TotallyRealAndCMFunctoriality.Fam k) : ℍˣ → ℂ :=
  if h : (InfinitePlace.mk t).IsReal then trR (φ.re ⟨_, h⟩) else trC (atEm φ t)
theorem inf_iff {t : k →+* ℂ} {Γ : Subgroup (Quaternion ℝ)ˣ} {n : ℕ} (a : Representation ℂ Γ (Fin n → ℂ)) (φ : TotallyRealAndCMFunctoriality.Fam k) :
    InfPar t a φ ↔ Cls a (cl t φ) := by
  by_cases h : (InfinitePlace.mk t).IsReal
  · simp [InfPar, cl, h]
  · simp [InfPar, cl, h]
theorem classFunction_eq_complexTrace (t : k →+* ℂ) (φ : TotallyRealAndCMFunctoriality.Fam k) {x : ℍˣ} (hx : InC x) : cl t φ x = trC (atEm φ t) x := by
  by_cases h : (InfinitePlace.mk t).IsReal
  · rw [cl, dif_pos h, trR, if_pos hx, atEm, dif_pos h]
  · rw [cl, dif_neg h]
theorem atEm_emb (φ : TotallyRealAndCMFunctoriality.Fam k) {w : InfinitePlace k} (hw : w.IsComplex) {u : k →+* ℂ} (hu : InfinitePlace.mk u = w)
    (e : u = w.embedding) : atEm φ u = φ.co ⟨w, hw⟩ := by
  subst hu
  rw [atEm, dif_neg (InfinitePlace.not_isReal_iff_isComplex.2 hw), if_pos e]
theorem atEmbedding_eq_conjParameter (φ : TotallyRealAndCMFunctoriality.Fam k) {w : InfinitePlace k} (hw : w.IsComplex) {u : k →+* ℂ} (hu : InfinitePlace.mk u = w)
    (e : u ≠ w.embedding) : atEm φ u = cjC (φ.co ⟨w, hw⟩) := by
  subst hu
  rw [atEm, dif_neg (InfinitePlace.not_isReal_iff_isComplex.2 hw), if_neg e]
  rfl
theorem res_sum {ι : Type} [Fintype ι] (f : ι → RealParameter₃) : restrictRealParameterToComplex (∑ i, f i) = ∑ i, restrictRealParameterToComplex (f i) := by
  classical
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty => simp [restrictRealParameterToComplex]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]; simp [restrictRealParameterToComplex, Multiset.add_bind]
theorem conjParameter_fintype_sum {ι : Type} [Fintype ι] (f : ι → ComplexParameter₄) : cjC (∑ i, f i) = ∑ i, cjC (f i) :=
  map_sum (Multiset.mapAddMonoidHom fun a : ℤ × ℂ => (-a.1, a.2)) f _
theorem atEm_sum {ι : Type} [Fintype ι] (φ : ι → TotallyRealAndCMFunctoriality.Fam k) {t : k →+* ℂ} (h : ¬ (InfinitePlace.mk t).IsReal) :
    atEm ⟨fun v => ∑ i, (φ i).fin v, fun w => ∑ i, (φ i).re w, fun w => ∑ i, (φ i).co w⟩ t = ∑ i, atEm (φ i) t := by
  have hw := InfinitePlace.not_isReal_iff_isComplex.1 h
  by_cases e : t = (InfinitePlace.mk t).embedding
  · rw [atEm_emb _ hw rfl e]
    exact Finset.sum_congr rfl fun i _ => (atEm_emb _ hw rfl e).symm
  · rw [atEmbedding_eq_conjParameter _ hw rfl e, conjParameter_fintype_sum]
    exact Finset.sum_congr rfl fun i _ => (atEmbedding_eq_conjParameter _ hw rfl e).symm
theorem realTrace_fintype_sum (h5 : W5) {ι : Type} [Fintype ι] (f : ι → RealParameter₃) : trR (∑ i, f i) = ∑ i, trR (f i) :=
  map_sum (⟨⟨trR, h5.2.2.2.2.2.2.1⟩, h5.2.2.2.2.1⟩ : RealParameter₃ →+ (ℍˣ → ℂ)) f _
theorem complexTrace_fintype_sum (h5 : W5) {ι : Type} [Fintype ι] (f : ι → ComplexParameter₄) : trC (∑ i, f i) = ∑ i, trC (f i) :=
  map_sum (⟨⟨trC, h5.2.2.2.2.2.2.2.1⟩, h5.2.2.2.2.2.1⟩ : ComplexParameter₄ →+ (ℍˣ → ℂ)) f _
theorem cl_sum (h5 : W5) {r : ℕ} (φ : Fin r → TotallyRealAndCMFunctoriality.Fam k) (t : k →+* ℂ) : cl t (sumParameterFamily φ) = ∑ i, cl t (φ i) := by
  by_cases h : (InfinitePlace.mk t).IsReal
  · simp only [cl, dif_pos h]
    exact realTrace_fintype_sum h5 (ι := Fin r) _
  · simp only [cl, dif_neg h]
    rw [sumParameterFamily, atEm_sum φ h]
    exact complexTrace_fintype_sum h5 (ι := Fin r) _
theorem atEm_eq_tenC_of_isTen (h5 : W5) {φ φ' ψ : TotallyRealAndCMFunctoriality.Fam k} (hT : IsTensorFamily₂ φ φ' ψ) {t : k →+* ℂ} (h : ¬ (InfinitePlace.mk t).IsReal) :
    atEm ψ t = tensorComplexParameter₂ (atEm φ t) (atEm φ' t) := by
  have hw := InfinitePlace.not_isReal_iff_isComplex.1 h
  by_cases e : t = (InfinitePlace.mk t).embedding
  · rw [atEm_emb _ hw rfl e, atEm_emb _ hw rfl e, atEm_emb _ hw rfl e]
    exact hT.2.2 _
  · rw [atEmbedding_eq_conjParameter _ hw rfl e, atEmbedding_eq_conjParameter _ hw rfl e, atEmbedding_eq_conjParameter _ hw rfl e, hT.2.2 _]
    exact h5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 _ _
theorem atEm_sym {j : ℕ} {φ ψ : TotallyRealAndCMFunctoriality.Fam k} (hS : IsSymmetricPowerFamily j φ ψ) {t : k →+* ℂ} (h : ¬ (InfinitePlace.mk t).IsReal) :
    IsSymC j (atEm φ t) (atEm ψ t) := by
  have hw := InfinitePlace.not_isReal_iff_isComplex.1 h
  by_cases e : t = (InfinitePlace.mk t).embedding
  · rw [atEm_emb _ hw rfl e, atEm_emb _ hw rfl e]
    exact hS.2.2 _
  · rw [atEmbedding_eq_conjParameter _ hw rfl e, atEmbedding_eq_conjParameter _ hw rfl e]
    exact isSymmetricPower_conjParameter (hS.2.2 _)
variable {F : Type} [Field F] (τ : F →+* ℂ) {t : k →+* ℂ}
theorem part1 (h : ArchimedeanWeilGroupFacts) {r : ℕ} {m : Fin r → ℕ} {n : ℕ} (a : ∀ i, Representation ℂ (W τ) (Fin (m i) → ℂ))
    (b : Representation ℂ (W τ) (Fin n → ℂ)) (φ : Fin r → TotallyRealAndCMFunctoriality.Fam k) (ha : ∀ i, InfPar t (a i) (φ i)) :
    InfPar t b (sumParameterFamily φ) ↔ Nonempty (b.Equiv (Representation.directSum a)) := by
  have hs : Cls (Representation.directSum a) (cl t (sumParameterFamily φ)) := by
    rw [cl_sum h.w5]
    convert h.w4s F τ (Fin r) _ a _ fun i => (inf_iff _ _).1 (ha i)
  rw [inf_iff]
  exact ⟨fun hb => h.w2 F τ _ b _ _ _ hb hs, fun ⟨e⟩ => ((h.w4a F τ _ _ _ hs).2.2.2.2 _ b).1 ⟨e.symm⟩⟩
theorem part2 (h : ArchimedeanWeilGroupFacts) (hR : (InfinitePlace.mk t).IsReal ↔ IsRealEmbedding τ) {n n' l : ℕ} (a : Representation ℂ (W τ) (Fin n → ℂ))
    (a' : Representation ℂ (W τ) (Fin n' → ℂ)) (b : Representation ℂ (W τ) (Fin l → ℂ)) (φ φ' ψ : TotallyRealAndCMFunctoriality.Fam k)
    (ha : InfPar t a φ) (ha' : InfPar t a' φ') (hb : InfPar t b ψ) (hT : IsTensorFamily₂ φ φ' ψ) : Nonempty (b.Equiv (a.tprod a')) := by
  have hp := ((h.w4a F τ _ a _ ((inf_iff _ _).1 ha)).2.2.2.2 _ a').2 _ ((inf_iff _ _).1 ha')
  refine h.w2 F τ _ b _ _ _ ((inf_iff _ _).1 hb) (((h.w4a F τ _ _ _ hp).1 _ fun x hx => ?_))
  by_cases hr : (InfinitePlace.mk t).IsReal
  · simp only [Pi.mul_apply, cl, dif_pos hr]
    rw [hT.2.1]
    exact (h.w5.1 _ _ x (WeilGroupStructure.cases τ ⟨x, hx⟩)).symm
  · have hc := WeilGroupStructure.inC_of_not_isRealEmbedding (fun e => hr (hR.2 e)) ⟨x, hx⟩
    rw [Pi.mul_apply, classFunction_eq_complexTrace _ _ hc, classFunction_eq_complexTrace _ _ hc, classFunction_eq_complexTrace _ _ hc, atEm_eq_tenC_of_isTen h.w5 hT hr]
    exact (h.w5.2.1 _ _ x hc).symm
theorem part3 (h : ArchimedeanWeilGroupFacts) (hR : (InfinitePlace.mk t).IsReal ↔ IsRealEmbedding τ) (j : ℕ) (a : Representation ℂ (W τ) (Fin 2 → ℂ))
    (b : Representation ℂ (W τ) (Fin (j + 1) → ℂ)) (φ ψ : TotallyRealAndCMFunctoriality.Fam k) (ha : InfPar t a φ) (hb : InfPar t b ψ)
    (hS : IsSymmetricPowerFamily j φ ψ) : IsSym j a b := by
  obtain ⟨R0, hR0⟩ := h.w6a (W τ) a j
  obtain ⟨c1, c2, c3⟩ := h.w4c F τ _ a _ R0 j hR0
  have hc : Cls R0 (cl t ψ) := by
    have ha' := (inf_iff _ _).1 ha
    by_cases hr : (InfinitePlace.mk t).IsReal
    · simp only [cl, dif_pos hr] at ha' ⊢
      exact c1 (hR.1 hr) _ _ ha' (hS.2.1 _)
    · simp only [cl, dif_neg hr] at ha' ⊢
      exact c2 (fun e => hr (hR.2 e)) _ _ ha' (atEm_sym hS hr)
  obtain ⟨e⟩ := h.w2 F τ _ R0 _ b _ hc ((inf_iff _ _).1 hb)
  exact c3 _ b ⟨e⟩
end
end ArchimedeanWeilGroup.ArchTensorSymmetricDictionary
namespace ArchimedeanWeilGroup
open ArchTensorSymmetricDictionary in
theorem iLoc (h : ArchimedeanWeilGroup.ArchimedeanWeilGroupFacts) : AutomorphicRepComparison.ArchimedeanLocalParameterCompat := by
  intro k _ K _ _ σ τ
  exact ⟨fun r m n a b φ ha => part1 τ h a b φ ha, fun n n' l a a' b φ φ' ψ ha ha' hb hT => part2 τ h (re_iff τ σ) a a' b φ φ' ψ ha ha' hb hT,
    fun j a b φ ψ ha hb hS => part3 τ h (re_iff τ σ) j a b φ ψ ha hb hS⟩
end ArchimedeanWeilGroup
end
