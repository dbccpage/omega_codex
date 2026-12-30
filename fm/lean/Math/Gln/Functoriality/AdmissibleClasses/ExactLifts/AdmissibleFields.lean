import Gln.Functoriality.AdmissibleClasses.ExactLifts.BaseChangeStatement
import Gln.Functoriality.AdmissibleClasses.Statements.AlternatingA5
open NumberField Filter Complex
open scoped Classical
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AdmissibleClasses.E
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
open SolubleTowers.N (wS IndS CharacterSystemRestriction IsExactInduction IsExactBaseChange₂ AIx BCx)
open AdmissibleField.In (isobaricFamily ResInf IndInf ResFin IndFin atEm cjC)
open TotallyRealFunctoriality (ofUnitaryCusp realParameterOfSum coI)
open InfinitePlace ComplexEmbedding
namespace AdmissibleFieldClauses
section
variable {k K : Fld} [NumberField k] [NumberField K]
theorem exists_isWeakInduction_character (H : AdmissibleField.Prerequisites₂) (h : k ≤ K) (a : AIx k K) (χ : Hecke K) (u : UH χ) :
    ∃ M : Isob k, AutomorphicTensorProduct.Unit M ∧ IsWeakAutomorphicInduction h (CMBaseChange.heckeCharIsobaric χ) M := by
  have uc : AutomorphicTensorProduct.Unit (CMBaseChange.heckeCharIsobaric χ) := fun π m => by
    rw [Multiset.mem_singleton.1 m]
    exact (Hecke.unitary_iff χ).2 u
  obtain ⟨M, x⟩ := a _ uc
  exact ⟨M, x.1, (H.xw k K h M _).1 uc x⟩
theorem resInf (H : AdmissibleField.Prerequisites₂) (h : k ≤ K) (a : AIx k K) {A : Isob k} {A' : Isob K} (u : AutomorphicTensorProduct.Unit A) (x : IsExactBaseChange₂ K A A') :
    ResInf h (isobaricFamily A) (isobaricFamily A') :=
  ArchimedeanWeilGroup.infAll.2.1 k K h (exists_isWeakInduction_character H h a) A A' u x.1 ((H.xw k K h A A').2.1 u x)
theorem indInf (H : AdmissibleField.Prerequisites₂) (h : k ≤ K) {A : Isob k} {B : Isob K} (u : AutomorphicTensorProduct.Unit B) (x : IsExactInduction k B A) :
    IndInf h (isobaricFamily B) (isobaricFamily A) :=
  ArchimedeanWeilGroup.infAll.1 k K h B A u x.1 ((H.xw k K h A B).1 u x)
theorem c6 (H : AdmissibleField.Prerequisites₂) (h : k ≤ K) (a : AIx k K) (b : BCx k K) : AutomorphicRepComparison.C6' h := by
  intro π
  have uπ : AutomorphicTensorProduct.Unit {ofUnitaryCusp π} := TotallyRealFunctoriality.unitary_singleton_unitaryCusp π
  obtain ⟨A', x⟩ := b _ uπ
  obtain ⟨S, -, us, e⟩ := AdmissibleField.WeakLiftExact.exists_isobaric_rec_eq_family H A'
  have f : ResFin h (isobaricFamily {ofUnitaryCusp π}) (isobaricFamily A') := fun v w o => AdmissibleField.UnitaryExactLifts.res_one H h uπ x.1 x.2 o
  have i := resInf H h a uπ x
  rw [AdmissibleField.WeakLiftExact.fam_one, ← e] at f i
  exact ⟨S, us x.1, f, i⟩
theorem c1 (H : AdmissibleField.Prerequisites₂) (h : k ≤ K) (a : AIx k K) : AutomorphicRepComparison.C1' h := by
  intro σ
  have uσ : AutomorphicTensorProduct.Unit {ofUnitaryCusp σ} := TotallyRealFunctoriality.unitary_singleton_unitaryCusp σ
  obtain ⟨A, x⟩ := a _ uσ
  obtain ⟨S, -, us, e⟩ := AdmissibleField.WeakLiftExact.exists_isobaric_rec_eq_family H A
  have f : IndFin h (TotallyRealAndCMFunctoriality.cuspidalLocalParameters σ) (isobaricFamily A) := fun v =>
    TotallyRealFunctoriality.x2.par_ind H.Z H.smf H.recS h σ A x.1 (AdmissibleField.UnitaryExactLifts.weilInduction_of_system_eq H h x.2) v
  have i := indInf H h uσ x
  rw [AdmissibleField.WeakLiftExact.fam_one] at i
  rw [← e] at f i
  exact ⟨S, us x.1, f, i⟩
theorem conjParameter_conjParameter₄ (X : Multiset (ℤ × ℂ)) : cjC (cjC X) = X := by simp [cjC, Multiset.map_map]
theorem conjParameter_restrictRealComplex (X : Multiset (SymmetricPowerDeduction.RI × ℝ)) : cjC (restrictRealParameterToComplex X) = restrictRealParameterToComplex X := by
  induction X using Multiset.induction_on with
  | empty => simp [restrictRealParameterToComplex, cjC]
  | cons a X ih =>
    have e : restrictRealParameterToComplex (a ::ₘ X) = restrictRealParameterToComplex {a} + restrictRealParameterToComplex X := by simp [restrictRealParameterToComplex, Multiset.cons_bind]
    have c : ∀ P Q, cjC (P + Q) = cjC P + cjC Q := fun P Q => Multiset.map_add ..
    rw [e, c, ih]
    congr 1
    obtain ⟨r, x⟩ := a
    rcases r with ⟨ε, t⟩ | ⟨n, t⟩
    · simp [restrictRealParameterToComplex, cjC]
    · simp [restrictRealParameterToComplex, cjC]
      exact Multiset.pair_comm ..
theorem at_real (φ : TotallyRealAndCMFunctoriality.Fam k) (t : k →+* ℂ) (w : RP k) (e : mk t = w.1) : atEm φ t = restrictRealParameterToComplex (φ.re w) := by
  have hh : (mk t).IsReal := e ▸ w.2
  rw [atEm, dif_pos hh]
  congr 2
  exact Subtype.ext e
theorem at_emb (φ : TotallyRealAndCMFunctoriality.Fam k) (w : CP k) : atEm φ w.1.embedding = φ.co w := by
  have e : mk w.1.embedding = w.1 := mk_embedding _
  have hh : ¬ (mk w.1.embedding).IsReal := by rw [e]; exact not_isReal_iff_isComplex.2 w.2
  rw [atEm, dif_neg hh, if_pos (by rw [e])]
  congr 1
  exact Subtype.ext e
theorem at_conj (φ : TotallyRealAndCMFunctoriality.Fam k) (t : k →+* ℂ) : atEm φ (conjugate t) = cjC (atEm φ t) := by
  have e : mk (conjugate t) = mk t := mk_conjugate_eq t
  by_cases r : (mk t).IsReal
  · rw [at_real φ t ⟨_, r⟩ rfl, at_real φ _ ⟨_, r⟩ e, conjParameter_restrictRealComplex]
  · have c := not_isReal_iff_isComplex.1 r
    have ne : conjugate t ≠ t := fun q => r (isReal_mk_iff.2 (ComplexEmbedding.isReal_iff.2 q))
    have key : ∀ u : k →+* ℂ, ∀ hu : ¬ (mk u).IsReal, u = (mk u).embedding → atEm φ (conjugate u) = cjC (atEm φ u) := fun u hu q => by
      have e' : mk (conjugate u) = mk u := mk_conjugate_eq u
      have ne' : conjugate u ≠ u := fun z => hu (isReal_mk_iff.2 (ComplexEmbedding.isReal_iff.2 z))
      rw [atEm, dif_neg (e' ▸ hu), if_neg (by rw [e', ← q]; exact ne'), atEm, dif_neg hu, if_pos q]
      congr 2
      exact Subtype.ext e'
    rcases embedding_mk_eq t with q | q
    · exact key t r q.symm
    · have := key (conjugate t) (e ▸ r) (by rw [e, q])
      rw [show conjugate (conjugate t) = t from star_star t] at this
      rw [this, conjParameter_conjParameter₄]
theorem at_res (h : k ≤ K) {φ : TotallyRealAndCMFunctoriality.Fam k} {ψ : TotallyRealAndCMFunctoriality.Fam K} (r : ResInf h φ ψ) (t : K →+* ℂ) :
    atEm ψ t = atEm φ (t.comp (incl h)) := by
  by_cases q : (mk t).IsReal
  · have q' : (mk (t.comp (incl h))).IsReal := isReal_mk_iff.2 ((isReal_mk_iff.1 q).comp _)
    rw [at_real ψ t ⟨_, q⟩ rfl, at_real φ _ ⟨_, q'⟩ rfl, r.1 ⟨_, q'⟩ ⟨_, q⟩ rfl]
  · have c := not_isReal_iff_isComplex.1 q
    have e0 : atEm ψ (mk t).embedding = atEm φ ((mk t).embedding.comp (incl h)) := (at_emb ψ ⟨_, c⟩).trans (r.2 ⟨_, c⟩)
    rcases embedding_mk_eq t with e | e
    · rwa [e] at e0
    · rw [e, show (conjugate t).comp (incl h) = conjugate (t.comp (incl h)) from rfl, at_conj, at_conj] at e0
      rw [← conjParameter_conjParameter₄ (atEm ψ t), e0, conjParameter_conjParameter₄]
theorem sum_emb {M : Type} [AddCommMonoid M] (f : (K →+* ℂ) → M) :
    ∑ t, f t = ∑ w : RP K, f w.1.embedding + ∑ w : CP K, (f w.1.embedding + f (conjugate w.1.embedding)) := by
  rw [← Finset.sum_fiberwise Finset.univ (fun t : K →+* ℂ => mk t) f,
    ← Fintype.sum_subtype_add_sum_subtype (fun w : InfinitePlace K => w.IsReal)]
  have mem : ∀ (w : InfinitePlace K) (t : K →+* ℂ), mk t = w ↔ t = w.embedding ∨ t = conjugate w.embedding := fun w t => by
    constructor
    · intro e
      rcases mk_eq_iff.1 (e.trans (mk_embedding w).symm) with e | e
      · exact .inl e
      · right
        rw [← e]
        exact (star_star t).symm
    · rintro (e | e)
      · rw [e, mk_embedding]
      · rw [e, mk_conjugate_eq, mk_embedding]
  refine congrArg₂ (· + ·) ?_ ?_
  · refine Finset.sum_congr (by ext; simp) fun w _ => ?_
    have c : conjugate w.1.embedding = w.1.embedding := ComplexEmbedding.isReal_iff.1 (InfinitePlace.isReal_iff.1 w.2)
    have : (Finset.univ.filter fun t : K →+* ℂ => mk t = w.1) = {w.1.embedding} := by
      ext t
      simp [mem, c]
    rw [this, Finset.sum_singleton]
  · refine Fintype.sum_equiv (Equiv.subtypeEquivRight fun w => not_isReal_iff_isComplex) _ _ fun w => ?_
    have ne : w.1.embedding ≠ conjugate w.1.embedding := fun e =>
      w.2 (InfinitePlace.isReal_iff.2 (ComplexEmbedding.isReal_iff.2 e.symm))
    have : (Finset.univ.filter fun t : K →+* ℂ => mk t = w.1) = {w.1.embedding, conjugate w.1.embedding} := by
      ext t
      simp [mem]
    rw [this, Finset.sum_pair ne]
    rfl
theorem at_ind (h : k ≤ K) {φ : TotallyRealAndCMFunctoriality.Fam K} {ψ : TotallyRealAndCMFunctoriality.Fam k} (i : IndInf h φ ψ) (e : k →+* ℂ) :
    atEm ψ e = ∑ t : K →+* ℂ with t.comp (incl h) = e, atEm φ t := by
  by_cases r : (mk e).IsReal
  swap
  · exact ArchimedeanWeilGroup.IndInfty.atEm_ind h φ ψ i e r
  have re : conjugate e = e := ComplexEmbedding.isReal_iff.1 (isReal_mk_iff.1 r)
  have ov : ∀ t : K →+* ℂ, t.comp (incl h) = e ↔ (mk t).comap (incl h) = mk e := fun t => by
    rw [comap_mk, mk_eq_iff]
    refine ⟨.inl, fun q => q.elim id fun q => ?_⟩
    rw [← re, ← q]
    exact (star_star _).symm
  rw [at_real ψ e ⟨_, r⟩ rfl, i.1, Finset.sum_filter, Finset.sum_filter, Finset.sum_filter, sum_emb]
  show CyclicBaseChange.C.InductionArchimedeanParameters.resRealComplexAddHom _ = _
  rw [map_add, map_sum, map_sum]
  congr 1
  · refine Finset.sum_congr rfl fun w _ => ?_
    rw [ov, mk_embedding]
    split_ifs
    · exact (at_real φ _ w (mk_embedding _)).symm
    · exact map_zero _
  · refine Finset.sum_congr rfl fun w _ => ?_
    rw [ov, ov, mk_conjugate_eq, mk_embedding]
    split_ifs
    · rw [at_conj, at_emb]
      exact CyclicBaseChange.C.InductionArchimedeanParameters.res_ind _
    · rw [map_zero, add_zero]
theorem infinitesimalCharacter_isobaric_eq (A : Isob k) (t : k →+* ℂ) : isobaricInfinitesimalCharacter A t = pz (atEm (isobaricFamily A) t) := by
  rw [BaseChangeAndInduction.Ar.isobaricInfChar_eq_pPart, ArchimedeanWeilGroup.WeakInductionArchExactness.atEm_eq]
theorem ewA (H : AdmissibleField.Prerequisites₂) (h : k ≤ K) (a : AIx k K) (B : Isob K) (u : AutomorphicTensorProduct.Unit B) : ∃ A : Isob k, AutomorphicTensorProduct.Unit A ∧ IsWeakAutomorphicInduction h B A ∧
    ∀ φ, isobaricInfinitesimalCharacter A φ = ∑ φ' ∈ Finset.univ.filter (fun φ' : K →+* ℂ => φ'.comp (incl h) = φ), isobaricInfinitesimalCharacter B φ' := by
  obtain ⟨A, x⟩ := a B u
  refine ⟨A, x.1, (H.xw k K h A B).1 u x, fun φ => ?_⟩
  rw [infinitesimalCharacter_isobaric_eq, at_ind h (indInf H h u x)]
  show CyclicBaseChange.C.InductionArchimedeanParameters.pzAddHom _ = _
  rw [map_sum]
  exact Finset.sum_congr rfl fun t _ => (infinitesimalCharacter_isobaric_eq B t).symm
theorem ewB (H : AdmissibleField.Prerequisites₂) (h : k ≤ K) (a : AIx k K) (b : BCx k K) (A : Isob k) (u : AutomorphicTensorProduct.Unit A) : ∃ A' : Isob K, AutomorphicTensorProduct.Unit A' ∧
    rank A' = rank A ∧ (∀ φ, isobaricInfinitesimalCharacter A' φ = isobaricInfinitesimalCharacter A (φ.comp (incl h))) ∧
    ∀ w, SphI A (und h w) → SphI A' w ∧ satI A' w = (satI A (und h w)).map (· ^ fd h w) := by
  obtain ⟨A', x⟩ := b A u
  have w := (H.xw k K h A A').2.1 u x
  refine ⟨A', x.1, BaseChangeAndInduction.rank_eq_of_weakBaseChange H.I.glob w, fun φ => ?_, fun v s => SolubleTowers.MixedArtinSystems.spherical_and_satake_baseChange H.I H.Z h u x.1 x.2 v s⟩
  rw [infinitesimalCharacter_isobaric_eq, infinitesimalCharacter_isobaric_eq, at_res h (resInf H h a u x)]
end
end AdmissibleFieldClauses
end AdmissibleClasses.E
