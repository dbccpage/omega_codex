import Gln.Functoriality.Statements.ArchimedeanParameters.SumsTensorsSymmetricPowers
import Gln.Functoriality.Statements.ArchimedeanExactness.WeakLifts
import Gln.Functoriality.Statements.ArchimedeanExactness.TransportStatement
open NumberField Complex Filter Representation
open scoped Classical Quaternion
set_option linter.unusedVariables false
noncomputable section
namespace ArchimedeanWeilGroup.WeakTensorSymmetricRepExactness
open ArchimedeanLanglandsParameter (W IsSym)
open AutomorphicRepresentationsGL (RP CP restrictRealParameterToComplex Cusp plE)
open AutomorphicTensorProduct (cf)
open AdmissibleField.In (atEm isobaricFamily)
open AutomorphicRepComparison (famC InfPar)
open TotallyRealFunctoriality (realParameterOfSum coI)
open AutomorphicRepresentation (HasExponentRealPart)
open ArchTensorSymmetricDictionary (re_iff cl inf_iff classFunction_eq_complexTrace atEm_emb atEmbedding_eq_conjParameter isSymmetricPower_conjParameter)
theorem eventually_cofinite_of_equiv {α β : Type} (e : α ≃ β) {P : β → Prop} (h : ∀ᶠ v in cofinite, P (e v)) : ∀ᶠ w in cofinite, P w := by
  have := e.symm.injective.tendsto_cofinite.eventually h
  simpa using this
theorem res_ex {φ : RealParameter₃} {a : SymmetricPowerDeduction.RI × ℝ} (ha : a ∈ φ) : ∃ q ∈ restrictRealParameterToComplex φ, q.2.re = a.2 := by
  obtain ⟨c, x⟩ := a
  rcases c with c | c
  · exact ⟨(0, x + c.2 * I), Multiset.mem_bind.2 ⟨_, ha, by simp⟩, by simp⟩
  · exact ⟨(((c.1 : ℕ) : ℤ), x + c.2 * I), Multiset.mem_bind.2 ⟨_, ha, by simp⟩, by simp⟩
section
variable {k : CharactersWithLocalConditions.Fld} [NumberField k] {n n' : ℕ}
theorem satake_singleton_cusp (p : Cusp k (Fin n)) (hn : 0 < n) (v) : AutomorphicTensorProduct.satI {cf p hn} v = AutomorphicTensorProduct.sat (p.loc v) := Multiset.singleton_bind ..
theorem realParameterOfSum_singleton (p : Cusp k (Fin n)) (hn : 0 < n) (w) : realParameterOfSum {cf p hn} w = p.parR w := Multiset.singleton_bind ..
theorem complexParameterOfSum_singleton (p : Cusp k (Fin n)) (hn : 0 < n) (w) : coI {cf p hn} w = p.parC w := Multiset.singleton_bind ..
theorem unitary_singleton_cusp₃ {p : Cusp k (Fin n)} (hn : 0 < n) (u : p.Unitary) : AutomorphicTensorProduct.Unit {cf p hn} := by
  intro π m
  rw [Multiset.mem_singleton] at m
  subst m
  exact u
variable {F : Type} [Field F] {τ : F →+* ℂ} {t : k →+* ℂ}
theorem exps (hd : AutomorphicRepComparison.ArchimedeanDictionary) (hR : (InfinitePlace.mk t).IsReal ↔ IsRealEmbedding τ) (p : Cusp k (Fin n))
    (a : Representation ℂ (W τ) (Fin n → ℂ)) (ha : InfPar t a (famC p)) (hp : HasExponentRealPart a 0) : ∀ q ∈ atEm (famC p) t, q.2.re = 0 :=
  (((hd.ex k F τ t n (famC p) hR.symm).2 a ha).2.1 0).1 hp
theorem re0 (h : (InfinitePlace.mk t).IsReal) {p : Cusp k (Fin n)} (hx : ∀ q ∈ atEm (famC p) t, q.2.re = 0) :
    ∀ a ∈ p.parR ⟨_, h⟩, a.2 = 0 := fun a m => by
  obtain ⟨q, hq, e⟩ := res_ex m
  rw [← e]
  exact hx q (by rw [atEm, dif_pos h]; exact hq)
theorem co0 (h : ¬ (InfinitePlace.mk t).IsReal) {p : Cusp k (Fin n)} (hx : ∀ q ∈ atEm (famC p) t, q.2.re = 0) :
    ∀ a ∈ p.parC ⟨_, InfinitePlace.not_isReal_iff_isComplex.1 h⟩, a.2.re = 0 := by
  have hw := InfinitePlace.not_isReal_iff_isComplex.1 h
  by_cases e : t = (InfinitePlace.mk t).embedding
  · rw [atEm_emb _ hw rfl e] at hx
    exact hx
  · rw [atEmbedding_eq_conjParameter _ hw rfl e] at hx
    exact fun a m => hx (-a.1, a.2) (Multiset.mem_map.2 ⟨a, m, rfl⟩)
theorem cl_weak_tensor_eq_mul (h : ArchimedeanWeilGroupFacts) (hR : (InfinitePlace.mk t).IsReal ↔ IsRealEmbedding τ) (p : Cusp k (Fin n)) (p' : Cusp k (Fin n')) (hn : 0 < n)
    (hn' : 0 < n') (up : p.Unitary) (up' : p'.Unitary) {A : AutomorphicTensorProduct.Isob k} (uA : AutomorphicTensorProduct.Unit A) (hT : AutomorphicTensorProduct.IsWeakTensorProduct₂ {cf p hn} {cf p' hn'} A)
    (hx : ∀ q ∈ atEm (famC p) t, q.2.re = 0) {x : ℍˣ} (hW : x ∈ W τ) :
    cl t (isobaricFamily A) x = cl t (famC p) x * cl t (famC p') x := by
  obtain ⟨T1, T2⟩ := ArchimedeanWeilGroup.infAll.2.2.1 k _ _ A (unitary_singleton_cusp₃ hn up) (unitary_singleton_cusp₃ hn' up') uA hT
  by_cases hr : (InfinitePlace.mk t).IsReal
  · simp only [cl, dif_pos hr]
    have E := T1 ⟨_, hr⟩ (by rw [realParameterOfSum_singleton]; exact re0 hr hx)
    rw [realParameterOfSum_singleton, realParameterOfSum_singleton] at E
    show trR (realParameterOfSum A _) x = trR (p.parR _) x * trR (p'.parR _) x
    rw [E]
    exact h.w5.1 _ _ x (WeilGroupStructure.cases τ ⟨x, hW⟩)
  · have hc := WeilGroupStructure.inC_of_not_isRealEmbedding (fun e => hr (hR.2 e)) ⟨x, hW⟩
    have hc' : InC x := hc
    rw [classFunction_eq_complexTrace _ _ hc', classFunction_eq_complexTrace _ _ hc', classFunction_eq_complexTrace _ _ hc']
    have hw := InfinitePlace.not_isReal_iff_isComplex.1 hr
    have E := T2 ⟨_, hw⟩ (by rw [complexParameterOfSum_singleton]; exact co0 hr hx)
    rw [complexParameterOfSum_singleton, complexParameterOfSum_singleton] at E
    have : atEm (isobaricFamily A) t = tensorComplexParameter₂ (atEm (famC p) t) (atEm (famC p') t) := by
      by_cases e : t = (InfinitePlace.mk t).embedding
      · rw [atEm_emb _ hw rfl e, atEm_emb _ hw rfl e, atEm_emb _ hw rfl e]
        exact E
      · rw [atEmbedding_eq_conjParameter _ hw rfl e, atEmbedding_eq_conjParameter _ hw rfl e, atEmbedding_eq_conjParameter _ hw rfl e]
        show cjC (coI A _) = _
        rw [E]
        exact h.w5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 _ _
    rw [this]
    exact h.w5.2.1 _ _ x hc'
theorem clsOf {V : Type} [AddCommMonoid V] [Module ℂ V] {R : Representation ℂ (W τ) V} {A : AutomorphicTensorProduct.Isob k}
    (hc : Cls R (cl t (isobaricFamily A))) : (∀ hh : (InfinitePlace.mk t).IsReal, Cls R (trR (realParameterOfSum A ⟨_, hh⟩))) ∧
      (¬ (InfinitePlace.mk t).IsReal → Cls R (trC (atEm (isobaricFamily A) t))) := by
  refine ⟨fun hh => ?_, fun hh => ?_⟩
  · have e : cl t (isobaricFamily A) = trR (realParameterOfSum A ⟨_, hh⟩) := dif_pos hh
    rwa [e] at hc
  · have e : cl t (isobaricFamily A) = trC (atEm (isobaricFamily A) t) := dif_neg hh
    rwa [e] at hc
theorem symAt {m : ℕ} {p : Cusp k (Fin n)} {A : AutomorphicTensorProduct.Isob k} (hh : ¬ (InfinitePlace.mk t).IsReal)
    (hS : IsSymC m (p.parC ⟨_, InfinitePlace.not_isReal_iff_isComplex.1 hh⟩)
      (coI A ⟨_, InfinitePlace.not_isReal_iff_isComplex.1 hh⟩)) : IsSymC m (atEm (famC p) t) (atEm (isobaricFamily A) t) := by
  have hw := InfinitePlace.not_isReal_iff_isComplex.1 hh
  by_cases e : t = (InfinitePlace.mk t).embedding
  · rw [atEm_emb _ hw rfl e, atEm_emb _ hw rfl e]
    exact hS
  · rw [atEmbedding_eq_conjParameter _ hw rfl e, atEmbedding_eq_conjParameter _ hw rfl e]
    exact isSymmetricPower_conjParameter hS
end
section
variable {k : CharactersWithLocalConditions.Fld} [NumberField k] {F : Type} [Field F] [NumberField F]
theorem tensorExactAtInfinity_of_dictionary (h : ArchimedeanWeilGroupFacts) (hd : AutomorphicRepComparison.ArchimedeanDictionary) (hr : CuspidalRepOnModel) (hs : UnitarySumOnModel) (σ : k ≃+* F) : ArchimedeanLanglandsParameter.TensorExactAtInfinity F := by
  intro S n n' π π' τ a a' c1 c2 u1 u2 hW r1 r2 hP
  obtain ⟨p, hn, up, sp, rp⟩ := hr k F σ n π c1 u1
  obtain ⟨p', hn', up', sp', rp'⟩ := hr k F σ n' π' c2 u2
  obtain ⟨A, uA, sA, rA⟩ := hs k F σ S
  have hR := re_iff τ σ
  have i1 := (rp τ a).1 r1
  have i2 := (rp' τ a').1 r2
  have hT : AutomorphicTensorProduct.IsWeakTensorProduct₂ {cf p hn} {cf p' hn'} A := by
    refine eventually_cofinite_of_equiv (plE σ) ?_
    filter_upwards [hW, sp, sp', sA] with v hv s1 s2 s3
    obtain ⟨c, c', h1, h2, h3⟩ := hv
    obtain rfl := (s1 c).1 h1
    obtain rfl := (s2 c').1 h2
    rw [satake_singleton_cusp, satake_singleton_cusp]
    exact ((s3 _).1 h3).symm
  have key : ∀ x ∈ W τ, cl (τ.comp σ.toRingHom) (isobaricFamily A) x =
      cl (τ.comp σ.toRingHom) (famC p) x * cl (τ.comp σ.toRingHom) (famC p') x := by
    rcases hP with hP | hP
    · exact fun x hx => cl_weak_tensor_eq_mul h hR p p' hn hn' up up' uA hT (exps hd hR p a i1 hP) hx
    · intro x hx
      rw [mul_comm]
      exact cl_weak_tensor_eq_mul h hR p' p hn' hn up' up uA (AutomorphicTensorProduct.IsWeakTensorProduct₂.symm hT) (exps hd hR p' a' i2 hP) hx
  have d1 := (inf_iff _ _).1 i1
  have d2 := (inf_iff _ _).1 i2
  have hp := ((h.w4a F τ _ a _ d1).2.2.2.2 _ a').2 _ d2
  have hc := (h.w4a F τ _ _ _ hp).1 _ fun x hx => (key x hx).symm
  exact (rA τ _ _).2 (clsOf hc)
theorem eventually_satake_eq_symmetric_power (σ : k ≃+* F) {π : AutomorphicRepresentation.Rep F 2} {p : Cusp k (Fin 2)} {S : ArchimedeanLanglandsParameter.UnitaryCuspidalSum F} {B : AutomorphicTensorProduct.Isob k} {j : ℕ}
    (sp : ∀ᶠ v in cofinite, ∀ c, π.HasSatakeParameters v c ↔ c = AutomorphicTensorProduct.sat (p.loc (plE σ v)))
    (sB : ∀ᶠ v in cofinite, ∀ c, S.HasSumSatakeParameters v c ↔ c = AutomorphicTensorProduct.satI B (plE σ v)) (hW : S.IsWeakSymPowerOfRep j π) :
    ∀ᶠ v in cofinite, ∃ a b, AutomorphicTensorProduct.sat (p.loc v) = {a, b} ∧ AutomorphicTensorProduct.satI B v = TensorProductLocalParameters.hsym a b j := by
  refine eventually_cofinite_of_equiv (plE σ) ?_
  filter_upwards [hW, sp, sB] with v hv s1 s3
  obtain ⟨α, β, h1, h2⟩ := hv
  exact ⟨α, β, ((s1 _).1 h1).symm, ((s3 _).1 h2).symm⟩
theorem symM (h : ArchimedeanWeilGroupFacts) (hd : AutomorphicRepComparison.ArchimedeanDictionary) (hr : CuspidalRepOnModel) (hs : UnitarySumOnModel) (h4 : InfSym) (σ : k ≃+* F) : ArchimedeanLanglandsParameter.ExactSym F := by
  intro S m π τ a R c1 u1 hj hW r1 hP hS
  obtain ⟨p, hn, up, sp, rp⟩ := hr k F σ 2 π c1 u1
  obtain ⟨A, uA, sA, rA⟩ := hs k F σ S
  have hR := re_iff τ σ
  have i1 := (rp τ a).1 r1
  have hx := exps hd hR p a i1 hP
  have hQ : ∀ j < m, ∃ B : AutomorphicTensorProduct.Isob k, AutomorphicTensorProduct.Unit B ∧ ∀ᶠ v in cofinite, ∃ a b, AutomorphicTensorProduct.sat (p.loc v) = {a, b} ∧
      AutomorphicTensorProduct.satI B v = TensorProductLocalParameters.hsym a b j := fun j hlt => by
    obtain ⟨S', hS'⟩ := hj j hlt
    obtain ⟨B, uB, sB, -⟩ := hs k F σ S'
    exact ⟨B, uB, eventually_satake_eq_symmetric_power σ sp sB hS'⟩
  choose! f hf using hQ
  obtain ⟨S1, S2⟩ := h4 k p m (fun j => if j = m then A else f j) up fun j hle => by
    by_cases e : j = m
    · subst e
      simp only [if_true]
      exact ⟨uA, eventually_satake_eq_symmetric_power σ sp sA hW⟩
    · simp only [if_neg e]
      exact hf j (lt_of_le_of_ne hle e)
  simp only [if_true] at S1 S2
  obtain ⟨q1, q2, -⟩ := h.w4c F τ _ a _ R m hS
  exact (rA τ _ R).2 ⟨fun hh => q1 (hR.1 hh) _ _ (i1.1 hh) (S1 ⟨_, hh⟩ (re0 hh hx)),
    fun hh => q2 (fun e => hh (hR.2 e)) _ _ (i1.2 hh) (symAt hh (S2 ⟨_, _⟩ (co0 hh hx)))⟩
end
end ArchimedeanWeilGroup.WeakTensorSymmetricRepExactness
namespace ArchimedeanWeilGroup
theorem exactTen (h : ArchimedeanWeilGroupFacts) (hd : AutomorphicRepComparison.ArchimedeanDictionary) (hm : FieldModelsExist) (hr : CuspidalRepOnModel) (hs : UnitarySumOnModel) (F : Type) [Field F] [NumberField F] :
    ArchimedeanLanglandsParameter.TensorExactAtInfinity F := by
  obtain ⟨k, _, ⟨σ⟩⟩ := hm.1 F
  exact WeakTensorSymmetricRepExactness.tensorExactAtInfinity_of_dictionary h hd hr hs σ
theorem exactSym (h : ArchimedeanWeilGroupFacts) (hd : AutomorphicRepComparison.ArchimedeanDictionary) (hm : FieldModelsExist) (hr : CuspidalRepOnModel) (hs : UnitarySumOnModel) (h4 : InfSym) (F : Type) [Field F]
    [NumberField F] : ArchimedeanLanglandsParameter.ExactSym F := by
  obtain ⟨k, _, ⟨σ⟩⟩ := hm.1 F
  exact WeakTensorSymmetricRepExactness.symM h hd hr hs h4 σ
end ArchimedeanWeilGroup
end
