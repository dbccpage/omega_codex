import Gln.Functoriality.SmallRank.GaloisRepresentations.HarrisTrick.Statement
import Gln.Functoriality.SmallRank.GaloisRepresentations.AttachedRepresentations.Frobenius
import Gln.Functoriality.SmallRank.NumberFields.Towers.CMFields
import Gln.Functoriality.SmallRank.Statements.BaseChangeAndInduction.LocalBaseChange
import Gln.Functoriality.SmallRank.PadicGroups.TransportOfStructure.WhittakerModels
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.IsobaricSums
import Gln.Functoriality.SmallRank.Statements.BaseChangeAndInduction.ConverseTheorem
import Gln.Functoriality.SmallRank.NumberFields.PlacesInExtensions.ResidueDegrees
section
open scoped Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField Filter
open AutomorphicRepresentationsGL (Cusp Hecke CycExt incl)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm)
open AutomorphicTensorProduct (Isob WBC IsWeakAutomorphicInduction isobaricSupport satI SphI und fd cf)
open BaseChangeAndInduction (cjI orb pull tw IsSplitCompletionIso)
open WeilDeligneTheory (ptV)
noncomputable section
namespace PolarisedDeformation.da
structure Sp : Prop where
  smo : BaseChangeAndInduction.UnitaryIsobaricStrongMultiplicityOne
  glob : BaseChangeAndInduction.Glob
  exp : BaseChangeAndInduction.LocalExponentBounds
  wops : BaseChangeAndInduction.WeakLiftFormalProperties
  p1 : BaseChangeAndInduction.P1
  locN : BaseChangeAndInduction.WeakLiftNonSplitProperties
  bc : BaseChangeAndInduction.BCw
  ai : BaseChangeAndInduction.AIw
  locS : BaseChangeAndInduction.WeakLiftSplitExactness
  locBC : BaseChangeAndInduction.LocalBaseChangeOfSupports
  inf : BaseChangeAndInduction.InfinitesimalCharacterOfLifts
variable {K K' a a' : Fld}
def Nor (a K' : Fld) : Prop := ∀ g ∈ Gal a, ∀ h ∈ Gal K', g * h * g⁻¹ ∈ Gal K'
lemma Nor.tr (N : Nor a K') {g : G} (hg : g ∈ Gal a) : AutomorphicRepresentationsGL.GaloisRepresentationBasics.Tr g K' K' := fun h =>
  ⟨N g hg h, fun e => by simpa [mul_assoc] using N _ (inv_mem hg) _ e⟩
lemma Nor.mono (N : Nor a K') (h : a ≤ a') : Nor a' K' := fun g hg => N g (Gal_anti h hg)
lemma Nor.comm (N : Nor a K') {x y : G} (hx : x ∈ Gal a) (h : x * y ∈ Gal K') : y * x ∈ Gal K' := by
  simpa [mul_assoc] using N _ (inv_mem hx) _ h
def rs (K' : Fld) (g : G) : K' ≃+* K' := if h : AutomorphicRepresentationsGL.GaloisRepresentationBasics.Tr g K' K' then h.e else 1
lemma coe_rs_apply (N : Nor a K') {g : G} (hg : g ∈ Gal a) (x : K') : (rs K' g x : Qb) = g x := by
  rw [rs, dif_pos (N.tr hg)]; rfl
lemma restrictAut_mul₂ (N : Nor a K') {g h : G} (hg : g ∈ Gal a) (hh : h ∈ Gal a) : rs K' (g * h) = rs K' g * rs K' h :=
  RingEquiv.ext fun x => Subtype.ext (by
    rw [coe_rs_apply N (mul_mem hg hh), RingAut.mul_apply, coe_rs_apply N hg, coe_rs_apply N hh]; rfl)
lemma restrictAut_eq_one {g : G} (hg : g ∈ Gal K') : rs K' g = 1 :=
  RingEquiv.ext fun x => Subtype.ext (by
    rw [coe_rs_apply (a := K') (fun g hg h hh => mul_mem (mul_mem hg hh) (inv_mem hg)) hg]; exact mem_Gal.1 hg _ x.2)
lemma restrictAut_eq_of_mul_inv_mem (N : Nor a K') (le : a ≤ K') {g h : G} (hg : g ∈ Gal a) (e : h * g⁻¹ ∈ Gal K') : rs K' h = rs K' g := by
  have := restrictAut_mul₂ N (Gal_anti le e) hg
  rwa [restrictAut_eq_one e, one_mul, inv_mul_cancel_right] at this
def Reps {ι : Type} (a K' : Fld) (t : ι → G) : Prop :=
  (∀ i, t i ∈ Gal a) ∧ ∀ g ∈ Gal a, ∃! i, g * (t i)⁻¹ ∈ Gal K'
lemma Reps.sum {ι ι' M : Type} [Fintype ι] [Fintype ι'] [AddCommMonoid M] {t : ι → G} {t' : ι' → G} (h : Reps a K' t)
    (h' : Reps a K' t') (F : G → M) (hF : ∀ g ∈ Gal a, ∀ g', g' * g⁻¹ ∈ Gal K' → F g' = F g) :
    ∑ i, F (t i) = ∑ i, F (t' i) := by
  choose f f1 f2 using fun i => h'.2 _ (h.1 i)
  refine Fintype.sum_bijective f ⟨fun i j e => ?_, fun j => ?_⟩ _ _ fun i => hF _ (h'.1 _) _ (f1 i)
  · refine (h.2 _ (h.1 i)).unique (by simp) ?_
    have := mul_mem (f1 i) (inv_mem (f1 j))
    simpa [e, mul_assoc] using this
  · obtain ⟨i, hi, -⟩ := h.2 _ (h'.1 j)
    exact ⟨i, (f2 i j (by simpa using inv_mem hi)).symm⟩
lemma nor_of_step {d : ℕ} (s : Step d K K') : Nor K K' := fun g hg h hh => by
  obtain ⟨-, -, -, le, ⟨ξ, hξ, k, -⟩, -⟩ := s
  have h' := Gal_anti le hh
  refine (k _ (mul_mem (mul_mem hg h') (inv_mem hg))).1 ?_
  rw [hξ _ (mul_mem hg h') _ (inv_mem hg), hξ _ hg _ h', (k _ h').2 hh, mul_one, ← hξ _ hg _ (inv_mem hg),
    mul_inv_cancel, (k _ (one_mem _)).2 (one_mem _)]
lemma nf (h : Fd K) : NumberField K := { to_finiteDimensional := h.1.fd }
variable [NumberField K] [NumberField K']
lemma pt_smul (P : Ideal Zb) (hP : P.IsMaximal) {g : G} (hg : g ∈ Gal K) (hQ : (g • P).IsMaximal) :
    (pt K (g • P) hQ).v = (pt K P hP).v := IsDedekindDomain.HeightOneSpectrum.ext (Ideal.ext fun x =>
  ((AutomorphicRepresentationsGL.GaloisRepresentationBasics.under_tr (P := P) (s := g) (RingEquiv.refl K) (fun b => (mem_Gal.1 hg _ b.2).symm) x).symm :))
lemma below_restrictAut_smul_place (N : Nor a K') {g : G} (hg : g ∈ Gal a) (P : Ideal Zb) (hP : P.IsMaximal) (hQ : (g • P).IsMaximal) :
    AutomorphicTensorProduct.below (rs K' g).toRingHom (pt K' (g • P) hQ).v = (pt K' P hP).v :=
  BaseChangeAndInduction.below_eq.2 (Ideal.ext fun x => AutomorphicRepresentationsGL.GaloisRepresentationBasics.under_tr (P := P) _ (coe_rs_apply N hg) x)
lemma weakBaseChange_refl (h : K ≤ K) (A : Isob K) : WBC h A A := Eventually.of_forall fun w => by
  rw [BaseChangeAndInduction.LocalBaseChange₃.placeUnder_refl₅, BaseChangeAndInduction.LocalBaseChange₃.fd_refl]; simp
lemma weakBaseChange_unique₃ (S : Sp) {h : K ≤ K'} {A : Isob K} {B B' : Isob K'} (u : AutomorphicTensorProduct.Unit B) (u' : AutomorphicTensorProduct.Unit B') (b : WBC h A B)
    (b' : WBC h A B') : B = B' := S.smo _ _ _ u u' (by filter_upwards [b, b'] with w e e'; rw [e, e'])
lemma weakBaseChange_trans (S : Sp) {K'' : Fld} [NumberField K''] {h : K ≤ K'} {h' : K' ≤ K''} {A A' A''} (b : WBC h A A')
    (b' : WBC h' A' A'') : WBC (h.trans h') A A'' := ((S.wops K K' h A A A' A').2 b).2.2.2.2.2 K'' h' A'' b'
lemma weakBaseChange_sum (S : Sp) {ι : Type} (s : Finset ι) {h : K ≤ K'} {A : ι → Isob K} {A' : ι → Isob K'}
    (b : ∀ i ∈ s, WBC h (A i) (A' i)) : WBC h (∑ i ∈ s, A i) (∑ i ∈ s, A' i) := by
  induction s using Finset.induction_on with
  | empty => exact Eventually.of_forall fun w => by simp [satI]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact ((S.wops K K' h _ _ _ _).2 (b i (by simp))).1 (ih fun j hj => b j (by simp [hj]))
lemma unit_sum {ι : Type} (s : Finset ι) {A : ι → Isob K} (u : ∀ i ∈ s, AutomorphicTensorProduct.Unit (A i)) : AutomorphicTensorProduct.Unit (∑ i ∈ s, A i) :=
  fun π h => let ⟨i, hi, m⟩ := Multiset.mem_sum.1 h; u i hi π m
lemma unitary_isobaricConj (τ : K ≃+* K) {A : Isob K} (u : AutomorphicTensorProduct.Unit A) : AutomorphicTensorProduct.Unit (cjI τ A) := fun π h => by
  obtain ⟨π', m, rfl⟩ := Multiset.mem_map.1 h
  exact AutomorphicRepresentationsGL.ArthurClozelStrongLifting.unitary_cj_of_unitary (u π' m) τ
lemma isobaricConj_isobaricConj (σ τ : K ≃+* K) (A : Isob K) : cjI σ (cjI τ A) = cjI (τ * σ) A := by
  simp only [cjI, Multiset.map_map]
  exact Multiset.map_congr rfl fun π _ => congrArg (cf · π.2) (BaseChangeAndInduction.TwistActionPoleCount.cusp_conj_conj π.f σ τ)
lemma isobaricConj_one (A : Isob K) : cjI 1 A = A := by
  conv_rhs => rw [← Multiset.map_id A]
  exact Multiset.map_congr rfl fun π _ => congrArg (cf · π.2) (BaseChangeAndInduction.TwistActionPoleCount.cusp_conj_one π.f)
lemma isobaricConj_sum {ι : Type} (s : Finset ι) (τ : K ≃+* K) (A : ι → Isob K) : cjI τ (∑ i ∈ s, A i) = ∑ i ∈ s, cjI τ (A i) :=
  map_sum (Multiset.mapAddMonoidHom _) _ _
theorem fieldTower_induction_bottom {K' : Fld} [NumberField K'] {Q : ∀ (a : Fld) [NumberField a], a ≤ K' → Prop} (h0 : Q K' le_rfl)
    (h1 : ∀ (a a' : Fld) [NumberField a] [NumberField a'] [IsCMField a] [IsCMField a'] (d s σ η)
      (C : CycExt a a' d s σ η) (h : a' ≤ K'), Step d a a' → AutomorphicTensorProduct.IsUnramifiedCMField a → AutomorphicTensorProduct.IsUnramifiedCMField a' → FieldTower₃ a' K' → Q a' h →
      Q a (C.le.trans h)) {a : Fld} (t : FieldTower₃ a K') : ∀ [NumberField a] (h : a ≤ K'), Q a h := by
  induction t using Relation.ReflTransGen.head_induction_on with
  | refl => exact fun _ => h0
  | @head a a' st t ih =>
    intro _ _
    obtain ⟨d, st⟩ := st
    have := nf st.2.1
    obtain ⟨⟨⟨_, u⟩, _, u'⟩, s, σ, η, C⟩ := step_cyc st
    exact h1 a a' d s σ η C (ke.fieldTower_isUnramifiedCMField_and_le t st.2.1).2 st u u' t (ih _)
theorem exists_weakBaseChange_of_fieldTower (S : Sp) (t : FieldTower₃ K K') (h : K ≤ K') : ∀ A : Isob K, AutomorphicTensorProduct.Unit A → ∃ A', AutomorphicTensorProduct.Unit A' ∧ WBC h A A' := by
  refine fieldTower_induction_bottom (Q := fun a _ h => ∀ A : Isob a, AutomorphicTensorProduct.Unit A → ∃ A', AutomorphicTensorProduct.Unit A' ∧ WBC h A A')
    (fun A u => ⟨A, u, weakBaseChange_refl _ A⟩) (fun a a' _ _ _ _ d s σ η C h st u u' _ ih A uA => ?_) t h
  obtain ⟨A', uA', b, -⟩ := S.bc a a' d s σ η C st.2.2.1 u u' A uA
  obtain ⟨A'', uA'', b'⟩ := ih A' uA'
  exact ⟨A'', uA'', weakBaseChange_trans S b b'⟩
end PolarisedDeformation.da
end
end
section
open scoped Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField
noncomputable section
namespace PolarisedDeformation.kb3
def cF (g : G) (K : Fld) : Fld := K.map (g : Qb →ₐ[ℚ] Qb)
variable {g : G} {K K' : Fld}
lemma mem_conjugateField_iff {x : Qb} : x ∈ cF g K ↔ g⁻¹ x ∈ K := by
  refine ⟨?_, fun h => ⟨_, h, by simp⟩⟩
  rintro ⟨y, hy, rfl⟩
  simpa using hy
lemma mem_gal_conjugateField_iff {y : G} : y ∈ Gal (cF g K) ↔ g⁻¹ * y * g ∈ Gal K := by
  rw [mem_Gal, mem_Gal]
  refine ⟨fun h x hx => ?_, fun h x hx => ?_⟩
  · have := h (g x) (mem_conjugateField_iff.2 (by simpa using hx))
    simp [AlgEquiv.mul_apply, this]
  · have := h _ (mem_conjugateField_iff.1 hx)
    have e : g⁻¹ (y (g (g⁻¹ x))) = g⁻¹ x := this
    have : y x = x := by
      simpa using congrArg g e
    exact this
lemma cF_monotone (h : K ≤ K') : cF g K ≤ cF g K' := fun _ m => mem_conjugateField_iff.2 (h (mem_conjugateField_iff.1 m))
lemma complexConj_conj {c : G} (h : GreenbergWilesCohomology.Conj c) (g : G) : GreenbergWilesCohomology.Conj (g * c * g⁻¹) := by
  obtain ⟨φ, e⟩ := h
  refine ⟨φ.comp (g⁻¹ : G).toRingEquiv.toRingHom, fun x => ?_⟩
  simpa using e (g⁻¹ x)
lemma mem_maximalRealSubfield_iff_conj_fixed {x : Qb} : x ∈ kp K ↔ x ∈ K ∧ ∀ c, GreenbergWilesCohomology.Conj c → c x = x := by
  refine IntermediateField.mem_inf.trans (and_congr_right fun _ => ?_)
  rw [IntermediateField.mem_fixedField_iff]
  refine ⟨fun h c hc => h c (Subgroup.subset_closure hc), fun h f hf => ?_⟩
  have : Subgroup.closure {c : G | GreenbergWilesCohomology.Conj c} ≤ MulAction.stabilizer G x :=
    (Subgroup.closure_le _).2 fun c hc => MulAction.mem_stabilizer_iff.2 (h c hc)
  exact MulAction.mem_stabilizer_iff.1 (this hf)
lemma kp_cF_comm : kp (cF g K) = cF g (kp K) := by
  ext x
  rw [mem_conjugateField_iff, mem_maximalRealSubfield_iff_conj_fixed, mem_maximalRealSubfield_iff_conj_fixed, mem_conjugateField_iff]
  refine and_congr_right fun _ => ⟨fun h c hc => ?_, fun h c hc => ?_⟩
  · have := h _ (complexConj_conj hc g)
    simpa [AlgEquiv.mul_apply] using congrArg (g⁻¹ : G) this
  · have := h _ (complexConj_conj hc g⁻¹)
    simpa [AlgEquiv.mul_apply] using congrArg g this
theorem isUnramifiedCMField_conjugateField (h : Fd K) : Fd (cF g K) := by
  obtain ⟨cm, ⟨E₀, ⟨d₀, δ₀, p0, q0, rfl⟩, hle, d, δ, h7, hδ, h2⟩, ⟨m, x, hm, hx, hx2⟩⟩ := h
  have := cm.fd
  have := cm.tr.1
  have : FiniteDimensional ℚ (cF g K) := IntermediateField.finiteDimensional_map _
  have : FiniteDimensional ℚ (cF g (kp K)) := IntermediateField.finiteDimensional_map _
  refine ⟨?_, ⟨cF g _, ⟨d₀, g δ₀, p0, ?_, ?_⟩, cF_monotone hle, d, g δ, h7, mem_conjugateField_iff.2 (by simpa using hδ), ?_⟩,
    ⟨m, g x, hm, mem_conjugateField_iff.2 (by simpa using hx), ?_⟩⟩
  · rw [kp_cF_comm]
    refine ⟨ke.tr_of_conj inferInstance fun c hc => mem_gal_conjugateField_iff.2 (kb.conj_mem (complexConj_conj hc _)), cF_monotone cm.le, inferInstance,
      fun a ha b hb na nb => mem_gal_conjugateField_iff.2 ?_, fun c hc m => cm.cx _ (complexConj_conj hc g⁻¹) (by simpa using mem_gal_conjugateField_iff.1 m),
      fun P hP x hx => mem_gal_conjugateField_iff.2 (cm.unr (g⁻¹ • P) (WeilDeligneTheory.smul_max hP _) ?_)⟩
    · have := cm.two _ (mem_gal_conjugateField_iff.1 ha) _ (mem_gal_conjugateField_iff.1 hb) (mt mem_gal_conjugateField_iff.2 na) (mt mem_gal_conjugateField_iff.2 nb)
      simpa [mul_assoc] using this
    · obtain ⟨i, y⟩ := Subgroup.mem_inf.1 hx
      exact Subgroup.mem_inf.2 ⟨AutomorphicRepresentationsGL.GaloisRepresentationBasics.mem_inertia_smul_iff.2 (by simpa [mul_assoc] using i), mem_gal_conjugateField_iff.1 y⟩
  · rw [← map_pow, q0, map_neg, map_natCast]
  · rw [cF, IntermediateField.adjoin_map, Set.image_singleton]; rfl
  · rw [← map_pow, h2, map_neg, map_natCast]
  · rw [← map_pow, hx2, map_natCast]
lemma split_conjugateField {P : Ideal Zb} (h : Spl K (g⁻¹ • P)) : Spl (cF g K) P := fun x hx => by
  obtain ⟨a, b⟩ := Subgroup.mem_inf.1 hx
  rw [kp_cF_comm] at b
  refine mem_gal_conjugateField_iff.2 (h (Subgroup.mem_inf.2 ⟨?_, mem_gal_conjugateField_iff.1 b⟩))
  have e : x • P = P := a
  show (g⁻¹ * x * g) • g⁻¹ • P = g⁻¹ • P
  simp [mul_smul, e]
theorem step_conjugateField {d : ℕ} (h : Step d K K') : Step d (cF g K) (cF g K') := by
  obtain ⟨f1, f2, hd, le, ⟨ξ, hξ, hk, s, hs, e⟩, r⟩ := h
  refine ⟨isUnramifiedCMField_conjugateField f1, isUnramifiedCMField_conjugateField f2, hd, cF_monotone le, ⟨fun y => ξ (g⁻¹ * y * g), fun a ha b hb => ?_, fun a ha => ?_,
    g * s * g⁻¹, mem_gal_conjugateField_iff.2 (by simpa [mul_assoc] using hs), by simpa [mul_assoc] using e⟩, fun P hP => ?_⟩
  · rw [← hξ _ (mem_gal_conjugateField_iff.1 ha) _ (mem_gal_conjugateField_iff.1 hb)]
    group
  · rw [hk _ (mem_gal_conjugateField_iff.1 ha), mem_gal_conjugateField_iff]
  · rcases r _ (WeilDeligneTheory.smul_max hP g⁻¹) with h | h
    · exact Or.inl (split_conjugateField h)
    · refine Or.inr fun x hx => mem_gal_conjugateField_iff.2 (h ?_)
      obtain ⟨i, y⟩ := Subgroup.mem_inf.1 hx
      exact Subgroup.mem_inf.2 ⟨AutomorphicRepresentationsGL.GaloisRepresentationBasics.mem_inertia_smul_iff.2 (by simpa [mul_assoc] using i), mem_gal_conjugateField_iff.1 y⟩
theorem tower_cF (h : FieldTower₃ K K') : FieldTower₃ (cF g K) (cF g K') := by
  induction h with
  | refl => exact .refl
  | tail _ hs ih =>
    obtain ⟨d, s⟩ := hs
    exact ih.tail ⟨d, step_conjugateField s⟩
lemma gal_maximalRealSubfield_normalizes {L : Fld} (cm : CM (kp L) L) : ∀ a ∈ Gal (kp L), ∀ h ∈ Gal L, a * h * a⁻¹ ∈ Gal L := by
  intro a ha h hh
  by_cases aL : a ∈ Gal L
  · exact mul_mem (mul_mem aL hh) (inv_mem aL)
  · have h1 : a * h ∉ Gal L := fun e => aL (by simpa using mul_mem e (inv_mem hh))
    have h2 : a⁻¹ ∉ Gal L := fun e => aL (by simpa using inv_mem e)
    exact cm.two _ (mul_mem ha (Gal_anti cm.le hh)) _ (inv_mem ha) h1 h2
lemma conjugateField_le (hK : Fd K) (hg : g ∈ Gal (kp K)) : cF g K ≤ K := fun x hx => mem_of_fixed fun y hy => by
  have := mem_Gal.1 (gal_maximalRealSubfield_normalizes hK.1 _ (inv_mem hg) y hy) _ (mem_conjugateField_iff.1 hx)
  simpa [AlgEquiv.mul_apply] using congrArg g this
lemma cF_eq_self_of_mem_gal_kp (hK : Fd K) (hg : g ∈ Gal (kp K)) : cF g K = K :=
  le_antisymm (conjugateField_le hK hg) fun x hx => mem_conjugateField_iff.2 (conjugateField_le hK (inv_mem hg) (mem_conjugateField_iff.2 (by simpa using hx)))
theorem fieldTower_sup_sSup (hK : Fd K) {C : Set Fld} (fC : C.Finite) (hC : ∀ c ∈ C, FieldTower₃ K c) : FieldTower₃ K (K ⊔ sSup C) := by
  induction C, fC using Set.Finite.induction_on with
  | empty =>
    rw [sSup_empty, sup_bot_eq]
    exact .refl
  | @insert c C _ _ ih =>
    have t := ih fun x m => hC x (Set.mem_insert_of_mem _ m)
    have := t.trans (ke.fieldTower_sup_of_towers hK (hC c (Set.mem_insert _ _)) t)
    rwa [sSup_insert, sup_left_comm, sup_comm c]
def clo (K K₂ : Fld) : Fld := K ⊔ sSup {C | ∃ g ∈ Gal (kp K), C = cF g K₂}
lemma finite_conjugate_fields [FiniteDimensional ℚ K'] : {C | ∃ g ∈ Gal (kp K), C = cF g K'}.Finite := by
  refine (Set.finite_range fun φ : K' →ₐ[ℚ] Qb => φ.fieldRange).subset ?_
  rintro _ ⟨g, -, rfl⟩
  refine ⟨(g : Qb →ₐ[ℚ] Qb).comp K'.val, ?_⟩
  ext x
  exact ⟨fun ⟨y, e⟩ => ⟨y, y.2, e⟩, fun ⟨y, m, e⟩ => ⟨⟨y, m⟩, e⟩⟩
theorem tower_clo (hK : Fd K) (t : FieldTower₃ K K') [FiniteDimensional ℚ K'] : FieldTower₃ K (clo K K') :=
  fieldTower_sup_sSup hK finite_conjugate_fields fun _ ⟨g, hg, e⟩ => e ▸ cF_eq_self_of_mem_gal_kp hK hg ▸ tower_cF t
lemma le_clo_right : K' ≤ clo K K' := le_sup_of_le_right (le_sSup ⟨1, one_mem _, by ext x; simp [mem_conjugateField_iff]⟩)
lemma apply_mem_clo_of_mem_gal_kp (hK : Fd K) {a : G} (ha : a ∈ Gal (kp K)) : ∀ x ∈ clo K K', a x ∈ clo K K' := by
  have : clo K K' ≤ cF a⁻¹ (clo K K') := sup_le (fun x hx => mem_conjugateField_iff.2 (by
    rw [inv_inv]
    exact (le_sup_left : K ≤ clo K K') (conjugateField_le hK ha (mem_conjugateField_iff.2 (by simpa using hx)) : a x ∈ K)))
    (sSup_le fun C ⟨g, hg, e⟩ x hx => mem_conjugateField_iff.2 ?_)
  · exact fun x hx => by simpa using mem_conjugateField_iff.1 (this hx)
  · refine (le_sup_of_le_right (le_sSup ⟨a * g, mul_mem ha hg, rfl⟩) : _ ≤ clo K K') (mem_conjugateField_iff.2 ?_)
    subst e
    simpa [AlgEquiv.mul_apply] using mem_conjugateField_iff.1 hx
theorem nor_kp_clo (hK : Fd K) : da.Nor (kp K) (clo K K') := fun a ha h hh => mem_Gal.2 fun x hx => by
  have := mem_Gal.1 hh _ (apply_mem_clo_of_mem_gal_kp hK (inv_mem ha) x hx)
  simpa [AlgEquiv.mul_apply] using congrArg a this
theorem mem_gal_clo_of_forall_cF {x : G} (h : x ∈ Gal K) (h' : ∀ g ∈ Gal (kp K), x ∈ Gal (cF g K')) : x ∈ Gal (clo K K') := by
  have : clo K K' ≤ IntermediateField.fixedField (Subgroup.zpowers x) := sup_le
    (fun y hy => (IntermediateField.mem_fixedField_iff _ _).2 fun f hf => by
      obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 hf
      exact mem_Gal.1 (zpow_mem h k) y hy)
    (sSup_le fun C ⟨g, hg, e⟩ y hy => (IntermediateField.mem_fixedField_iff _ _).2 fun f hf => by
      obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 hf
      exact mem_Gal.1 (zpow_mem (h' g hg) k) y (e ▸ hy))
  exact mem_Gal.2 fun y hy => (IntermediateField.mem_fixedField_iff _ _).1 (this hy) x (Subgroup.mem_zpowers x)
end PolarisedDeformation.kb3
end
end
