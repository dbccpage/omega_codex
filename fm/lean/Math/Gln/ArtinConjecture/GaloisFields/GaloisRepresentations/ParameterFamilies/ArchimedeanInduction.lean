import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.ParameterFamilies.ClassFromParameter
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField
open NumberField.ComplexEmbedding (conjugate)
open scoped Classical Quaternion
noncomputable section
namespace ArtinGaloisProofs.ParameterInductionRestriction
open ArtinGalois.Par ArtinGalois.Aut ArtinGalois.AutomorphicParameterComparison
open ArchimedeanLanglandsParameter (W)
open ArchimedeanWeilGroup (InC Cls trR trC cjC)

section place
variable {F : Type} [Field F] [NumberField F]

def rd (t : F →+* ℂ) (w : InfinitePlace F) (P : Multiset (ℤ × ℂ)) : Multiset (ℤ × ℂ) :=
  if t = w.embedding then P else cjC P

theorem rd_injective (t : F →+* ℂ) (w : InfinitePlace F) : Function.Injective (rd t w) := fun P Q e => by
  unfold rd at e
  split_ifs at e
  · exact e
  · rw [← cjC_involutive P, e, cjC_involutive]

theorem cls_re {φ : Fam F} {ψ : AutomorphicRepresentation.Fam F φ.n} (hF : IsSameParameterFamily φ ψ) {t : F →+* ℂ} {w : InfinitePlace F}
    (ht : InfinitePlace.mk t = w) (hw : w.IsReal) : Cls (ψ.inf t) (trR (φ.re w hw)) := by
  subst ht
  exact class_traceReal_of_isR (hF.2.1 t hw)

theorem re_of {t : F →+* ℂ} {w : InfinitePlace F} (ht : InfinitePlace.mk t = w) (hw : w.IsReal) : ArchimedeanWeilGroup.IsRealEmbedding t := by
  subst ht
  exact InfinitePlace.isReal_mk_iff.1 hw

theorem not_re_of {t : F →+* ℂ} {w : InfinitePlace F} (ht : InfinitePlace.mk t = w) (hw : w.IsComplex) : ¬ ArchimedeanWeilGroup.IsRealEmbedding t := by
  subst ht
  exact InfinitePlace.isComplex_mk_iff.1 hw

theorem cls_co {φ : Fam F} {ψ : AutomorphicRepresentation.Fam F φ.n} (hF : IsSameParameterFamily φ ψ) {t : F →+* ℂ} {w : InfinitePlace F}
    (ht : InfinitePlace.mk t = w) (hw : w.IsComplex) : Cls (ψ.inf t) (trC (rd t w (φ.co w hw))) := by
  have hr := not_re_of ht hw
  subst ht
  exact class_traceComplex_of_isC hr (hF.2.2 t hw)

end place

variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]

theorem cjC_sum₂ {ι : Type} [Fintype ι] (f : ι → Multiset (ℤ × ℂ)) : cjC (∑ i, f i) = ∑ i, cjC (f i) :=
  map_sum (Multiset.mapAddMonoidHom fun a : ℤ × ℂ => (-a.1, a.2)) f Finset.univ

theorem traceReal_sum {ι : Type} [Fintype ι] (f : ι → Multiset (SymmetricPowerDeduction.RI × ℝ)) : trR (∑ i, f i) = ∑ i, trR (f i) :=
  map_sum (AddMonoidHom.mk' trR w5.2.2.2.2.1) f Finset.univ

theorem traceComplex_sum {ι : Type} [Fintype ι] (f : ι → Multiset (ℤ × ℂ)) : trC (∑ i, f i) = ∑ i, trC (f i) :=
  map_sum (AddMonoidHom.mk' trC w5.2.2.2.2.2.1) f Finset.univ

theorem comap_of {t : K →+* ℂ} {w : InfinitePlace K} (ht : InfinitePlace.mk t = w) {τ : F →+* ℂ}
    (h : t.comp (algebraMap F K) = τ) : w.comap (algebraMap F K) = InfinitePlace.mk τ := by
  subst ht h
  exact InfinitePlace.comap_mk _ _

theorem lift_ex (τ : F →+* ℂ) (w : InfinitePlace K) (hw : w.comap (algebraMap F K) = InfinitePlace.mk τ) :
    ∃ t : K →+* ℂ, t.comp (algebraMap F K) = τ ∧ InfinitePlace.mk t = w := by
  rw [← InfinitePlace.mk_embedding w, InfinitePlace.comap_mk, InfinitePlace.mk_eq_iff] at hw
  rcases hw with e | e
  · exact ⟨_, e, InfinitePlace.mk_embedding w⟩
  · exact ⟨conjugate w.embedding, e, by rw [InfinitePlace.mk_conjugate_eq, InfinitePlace.mk_embedding]⟩

theorem orient_iff {t : K →+* ℂ} {w : InfinitePlace K} (ht : InfinitePlace.mk t = w) {τ : F →+* ℂ}
    (h : t.comp (algebraMap F K) = τ) {v : InfinitePlace F} (hv : InfinitePlace.mk τ = v) (hτ : ¬ ArchimedeanWeilGroup.IsRealEmbedding τ) :
    w.embedding.comp (algebraMap F K) = v.embedding ↔ (t = w.embedding ↔ τ = v.embedding) := by
  subst ht hv
  have ne : conjugate τ ≠ τ := fun e => hτ (ComplexEmbedding.isReal_iff.2 e)
  rcases InfinitePlace.embedding_mk_eq t with e | e
  · simp [e, h]
  · have ht' : t ≠ conjugate t := fun q => ne <| by
      rw [← h]; exact congrArg (fun s => RingHom.comp s (algebraMap F K)) q.symm
    have hc : (conjugate t).comp (algebraMap F K) = conjugate τ := by rw [← h]; rfl
    rw [e, hc]
    rcases InfinitePlace.embedding_mk_eq τ with q | q <;> simp [q, ht', ne, ne.symm]

theorem rd_orient_eq_of_not_real {t : K →+* ℂ} {w : InfinitePlace K} (ht : InfinitePlace.mk t = w) {τ : F →+* ℂ}
    (h : t.comp (algebraMap F K) = τ) {v : InfinitePlace F} (hv : InfinitePlace.mk τ = v) (hτ : ¬ ArchimedeanWeilGroup.IsRealEmbedding τ)
    (P : Multiset (ℤ × ℂ)) : rd τ v (orient v w P) = rd t w P ∧ rd t w (orient v w P) = rd τ v P := by
  have o := orient_iff ht h hv hτ
  have hor : orient v w P = if w.embedding.comp (algebraMap F K) = v.embedding then P else cjC P := rfl
  rw [hor]
  unfold rd
  by_cases a : t = w.embedding <;> by_cases b : τ = v.embedding <;> simp [a, b, o, cjC_involutive]

section ind
variable {φ' : Fam K} {φ : Fam F} {ψ' : AutomorphicRepresentation.Fam K φ'.n} {ψ : AutomorphicRepresentation.Fam F φ.n}

theorem equiv_iff {τ : F →+* ℂ} {V V' : Type} [AddCommMonoid V] [Module ℂ V] [AddCommMonoid V'] [Module ℂ V']
    {ρ : Representation ℂ (W τ) V} {ρ' : Representation ℂ (W τ) V'} {c c' : ℍˣ → ℂ} (h : Cls ρ c) (h' : Cls ρ' c') :
    Nonempty (ρ.Equiv ρ') ↔ ∀ x ∈ W τ, c x = c' x := by
  constructor
  · rintro ⟨e⟩ x hx
    exact ((ArchimedeanWeilGroup.WeilRepClassProperties.cls_equiv h e).2 ⟨x, hx⟩).symm.trans (h'.2 ⟨x, hx⟩)
  · intro e
    exact ArchimedeanWeilGroup.w2 F τ V ρ V' ρ' c' ((ArchimedeanWeilGroup.w4a F τ V ρ c h).1 c' e) h'

theorem equiv_iff_R {τ : F →+* ℂ} (hτ : ArchimedeanWeilGroup.IsRealEmbedding τ) {V V' : Type} [AddCommMonoid V] [Module ℂ V] [AddCommMonoid V']
    [Module ℂ V'] {ρ : Representation ℂ (W τ) V} {ρ' : Representation ℂ (W τ) V'} {P Q : Multiset (SymmetricPowerDeduction.RI × ℝ)}
    (h : Cls ρ (trR P)) (h' : Cls ρ' (trR Q)) : Nonempty (ρ.Equiv ρ') ↔ P = Q := by
  refine ⟨fun ⟨e⟩ => eq_of_class_traceReal (hτ := hτ) (ArchimedeanWeilGroup.WeilRepClassProperties.cls_equiv h e) h', ?_⟩
  rintro rfl
  exact (equiv_iff h h').2 fun x hx => rfl

theorem equiv_iff_C {τ : F →+* ℂ} {V V' : Type} [AddCommMonoid V] [Module ℂ V] [AddCommMonoid V']
    [Module ℂ V'] {ρ : Representation ℂ (W τ) V} {ρ' : Representation ℂ (W τ) V'} {P Q : Multiset (ℤ × ℂ)}
    (h : Cls ρ (trC P)) (h' : Cls ρ' (trC Q)) : Nonempty (ρ.Equiv ρ') ↔ P = Q := by
  refine ⟨fun ⟨e⟩ => eq_of_class_traceComplex (ArchimedeanWeilGroup.WeilRepClassProperties.cls_equiv h e) h', ?_⟩
  rintro rfl
  exact (equiv_iff h h').2 fun x hx => rfl

variable (τ : F →+* ℂ) (t : {w : InfinitePlace K // w.comap (algebraMap F K) = .mk τ} → K →+* ℂ)
  (h : ∀ w, (t w).comp (algebraMap F K) = τ) (ht : ∀ w, InfinitePlace.mk (t w) = w.1)

include ht in
theorem ind_real (hF' : IsSameParameterFamily φ' ψ') (hF : IsSameParameterFamily φ ψ) (hv : (InfinitePlace.mk τ).IsReal) :
    Nonempty ((ψ.inf τ).Equiv (Representation.directSum fun w =>
      Representation.coind (Subgroup.inclusion (ArchimedeanLanglandsParameter.W_le (h w))) (ψ'.inf (t w)))) ↔
    φ.re _ hv = ∑ w : {w : InfinitePlace K // w.comap (algebraMap F K) = InfinitePlace.mk τ},
      if h : w.1.IsReal then φ'.re w.1 h else AutomorphicRepresentationsGL.weilInductionComplexReal (φ'.co w.1 (InfinitePlace.not_isReal_iff_isComplex.1 h)) := by
  have hτ : ArchimedeanWeilGroup.IsRealEmbedding τ := re_of rfl hv
  refine equiv_iff_R hτ (cls_re hF rfl hv) ?_
  rw [traceReal_sum]
  refine ArchimedeanWeilGroup.WeilRepClassProperties.cls_sum _ _ fun w => ?_
  obtain ⟨hsame, htwo⟩ := ArchimedeanWeilGroup.w4b w5 F τ K (t w) (ArchimedeanLanglandsParameter.W_le (h w)) _ (ψ'.inf (t w))
  by_cases hw : w.1.IsReal
  · rw [dif_pos hw]
    exact hsame _ (cls_re hF' (ht w) hw) (.inl (re_of (ht w) hw))
  · rw [dif_neg hw]
    have hc := InfinitePlace.not_isReal_iff_isComplex.1 hw
    have := htwo _ hτ (not_re_of (ht w) hc) (cls_co hF' (ht w) hc)
    rwa [show AutomorphicRepresentationsGL.weilInductionComplexReal (rd (t w) w.1 (φ'.co w.1 hc)) = AutomorphicRepresentationsGL.weilInductionComplexReal (φ'.co w.1 hc) by
      unfold rd; split_ifs <;> simp [w5.2.2.2.2.2.2.2.2.2.2.2.1]] at this

include ht in
theorem induction_complex_place_eq_sum_orient (hF' : IsSameParameterFamily φ' ψ') (hF : IsSameParameterFamily φ ψ) (hv : (InfinitePlace.mk τ).IsComplex) :
    Nonempty ((ψ.inf τ).Equiv (Representation.directSum fun w =>
      Representation.coind (Subgroup.inclusion (ArchimedeanLanglandsParameter.W_le (h w))) (ψ'.inf (t w)))) ↔
    φ.co _ hv = ∑ w : {w // w.comap (algebraMap F K) = InfinitePlace.mk τ},
      if h : w.1.IsComplex then orient (InfinitePlace.mk τ) w.1 (φ'.co w.1 h) else 0 := by
  have hτ : ¬ ArchimedeanWeilGroup.IsRealEmbedding τ := not_re_of rfl hv
  rw [← (rd_injective τ (InfinitePlace.mk τ)).eq_iff]
  refine equiv_iff_C (cls_co hF rfl hv) ?_
  have hr : ∀ f : {w : InfinitePlace K // w.comap (algebraMap F K) = InfinitePlace.mk τ} → Multiset (ℤ × ℂ),
      rd τ (InfinitePlace.mk τ) (∑ w, f w) = ∑ w, rd τ (InfinitePlace.mk τ) (f w) := fun f => by
    unfold rd; split_ifs
    · rfl
    · exact cjC_sum₂ f
  rw [hr, traceComplex_sum]
  refine ArchimedeanWeilGroup.WeilRepClassProperties.cls_sum _ _ fun w => ?_
  have hw : w.1.IsComplex := InfinitePlace.not_isReal_iff_isComplex.1 fun q =>
    InfinitePlace.not_isReal_iff_isComplex.2 hv (w.2 ▸ InfinitePlace.IsReal.comap (algebraMap F K) q)
  rw [dif_pos hw, (rd_orient_eq_of_not_real (ht w) (h w) rfl hτ _).1]
  exact (ArchimedeanWeilGroup.w4b w5 F τ K (t w) (ArchimedeanLanglandsParameter.W_le (h w)) _ (ψ'.inf (t w))).1 _ (cls_co hF' (ht w) hw) (.inr hτ)

end ind

theorem ind_inf {φ' : Fam K} {φ : Fam F} {ψ' : AutomorphicRepresentation.Fam K φ'.n} {ψ : AutomorphicRepresentation.Fam F φ.n} (hF' : IsSameParameterFamily φ' ψ') (hF : IsSameParameterFamily φ ψ) :
    ((∀ v hv, φ.re v hv = ∑ w : {w : InfinitePlace K // w.comap (algebraMap F K) = v},
      if h : w.1.IsReal then φ'.re w.1 h else AutomorphicRepresentationsGL.weilInductionComplexReal (φ'.co w.1 (InfinitePlace.not_isReal_iff_isComplex.1 h))) ∧
    ∀ v hv, φ.co v hv = ∑ w : {w // w.comap (algebraMap F K) = v},
      if h : w.1.IsComplex then orient v w.1 (φ'.co w.1 h) else 0) ↔
    ∀ (τ : F →+* ℂ) (t : {w : InfinitePlace K // w.comap (algebraMap F K) = .mk τ} → K →+* ℂ)
      (h : ∀ w, (t w).comp (algebraMap F K) = τ), (∀ w, InfinitePlace.mk (t w) = w.1) → Nonempty ((ψ.inf τ).Equiv
        (Representation.directSum fun w => Representation.coind (Subgroup.inclusion (ArchimedeanLanglandsParameter.W_le (h w))) (ψ'.inf (t w)))) := by
  constructor
  · rintro ⟨hr, hc⟩ τ t h ht
    rcases (InfinitePlace.mk τ).isReal_or_isComplex with hv | hv
    · exact (ind_real τ t h ht hF' hF hv).2 (hr _ hv)
    · exact (induction_complex_place_eq_sum_orient τ t h ht hF' hF hv).2 (hc _ hv)
  · intro H
    refine ⟨fun v hv => ?_, fun v hv => ?_⟩ <;>
    · obtain ⟨τ, rfl⟩ : ∃ τ, InfinitePlace.mk τ = v := ⟨_, InfinitePlace.mk_embedding v⟩
      choose t h ht using fun w : {w : InfinitePlace K // w.comap (algebraMap F K) = .mk τ} => lift_ex τ w.1 w.2
      first
      | exact (ind_real τ t h ht hF' hF hv).1 (H τ t h ht)
      | exact (induction_complex_place_eq_sum_orient τ t h ht hF' hF hv).1 (H τ t h ht)

section res
variable {n : ℕ} {ψ : AutomorphicRepresentation.Fam F n} {ψ' : AutomorphicRepresentation.Fam K n}

theorem cls_res (t : K →+* ℂ) {c : ℍˣ → ℂ} (h : Cls (ψ.inf (t.comp (algebraMap F K))) c) :
    Cls ((ψ.inf (t.comp (algebraMap F K))).comp (Subgroup.inclusion (ArchimedeanLanglandsParameter.W_le rfl) : W t →* W (t.comp (algebraMap F K)))) c :=
  (ArchimedeanWeilGroup.w4a F _ _ _ c h).2.2.2.1 K t (ArchimedeanLanglandsParameter.W_le rfl)

end res

theorem res_inf {φ : Fam F} {φ' : Fam K} {ψ : AutomorphicRepresentation.Fam F φ.n} {ψ' : AutomorphicRepresentation.Fam K φ'.n} (hF : IsSameParameterFamily φ ψ) (hF' : IsSameParameterFamily φ' ψ')
    (hn : φ.n = φ'.n) :
    ((∀ w hw hv, φ'.re w hw = φ.re (w.comap (algebraMap F K)) hv) ∧
    (∀ w hw hv, φ'.co w hw = AutomorphicRepresentationsGL.restrictRealParameterToComplex (φ.re (w.comap (algebraMap F K)) hv)) ∧
    ∀ w hw hv, φ'.co w hw = orient (w.comap (algebraMap F K)) w (φ.co (w.comap (algebraMap F K)) hv)) ↔
    ∀ t : K →+* ℂ, Nonempty ((ψ'.inf t).Equiv
      ((ψ.inf (t.comp (algebraMap F K))).comp (Subgroup.inclusion (ArchimedeanLanglandsParameter.W_le rfl)))) := by
  constructor
  · rintro ⟨h1, h2, h3⟩ t
    have hv0 : InfinitePlace.mk (t.comp (algebraMap F K)) = (InfinitePlace.mk t).comap (algebraMap F K) :=
      (InfinitePlace.comap_mk _ _).symm
    rcases (InfinitePlace.mk t).isReal_or_isComplex with hw | hw
    · have hv := InfinitePlace.IsReal.comap (algebraMap F K) hw
      exact (equiv_iff_R (re_of rfl hw) (cls_re hF' rfl hw) (cls_res t (cls_re hF hv0 hv))).2 (h1 _ hw hv)
    · rcases ((InfinitePlace.mk t).comap (algebraMap F K)).isReal_or_isComplex with hv | hv
      · refine (equiv_iff (cls_co hF' rfl hw) (cls_res t (cls_re hF hv0 hv))).2 fun x hx => ?_
        have hx' : InC x := ArchimedeanWeilGroup.WeilGroupStructure.inC_of_not_isRealEmbedding (not_re_of rfl hw) ⟨x, hx⟩
        have hP : rd t (InfinitePlace.mk t) (AutomorphicRepresentationsGL.restrictRealParameterToComplex (φ.re _ hv)) = AutomorphicRepresentationsGL.restrictRealParameterToComplex (φ.re _ hv) := by
          unfold rd; split_ifs <;> simp [w5.2.2.2.2.2.2.2.2.2.2.2.2.1]
        rw [h2 _ hw hv, hP, ArchimedeanWeilGroup.trR, if_pos hx']
      · refine (equiv_iff_C (cls_co hF' rfl hw) (cls_res t (cls_co hF hv0 hv))).2 ?_
        rw [h3 _ hw hv]
        exact (rd_orient_eq_of_not_real rfl rfl hv0 (not_re_of hv0 hv) _).2
  · intro H
    refine ⟨fun w hw hv => ?_, fun w hw hv => ?_, fun w hw hv => ?_⟩ <;>
    obtain ⟨t, rfl⟩ : ∃ t, InfinitePlace.mk t = w := ⟨_, InfinitePlace.mk_embedding w⟩ <;>
    have hv0 : InfinitePlace.mk (t.comp (algebraMap F K)) = (InfinitePlace.mk t).comap (algebraMap F K) :=
      (InfinitePlace.comap_mk _ _).symm
    · exact (equiv_iff_R (re_of rfl hw) (cls_re hF' rfl hw) (cls_res t (cls_re hF hv0 hv))).1 (H t)
    · have e := (equiv_iff (cls_co hF' rfl hw) (cls_res t (cls_re hF hv0 hv))).1 (H t)
      have hP : rd t (InfinitePlace.mk t) (AutomorphicRepresentationsGL.restrictRealParameterToComplex (φ.re _ hv)) = AutomorphicRepresentationsGL.restrictRealParameterToComplex (φ.re _ hv) := by
        unfold rd; split_ifs <;> simp [w5.2.2.2.2.2.2.2.2.2.2.2.2.1]
      refine rd_injective t (InfinitePlace.mk t) ?_
      rw [hP]
      refine w5.2.2.1 _ _ fun x hx => ?_
      rw [e x (ArchimedeanWeilGroup.WeilGroupStructure.mem_weilGroup_of_inC t hx), ArchimedeanWeilGroup.trR, if_pos hx]
    · have e := (equiv_iff_C (cls_co hF' rfl hw) (cls_res t (cls_co hF hv0 hv))).1 (H t)
      refine rd_injective t (InfinitePlace.mk t) ?_
      rw [e]
      exact ((rd_orient_eq_of_not_real rfl rfl hv0 (not_re_of hv0 hv) _).2).symm

end ArtinGaloisProofs.ParameterInductionRestriction
