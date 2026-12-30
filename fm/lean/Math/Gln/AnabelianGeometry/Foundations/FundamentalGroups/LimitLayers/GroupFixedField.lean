import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LimitQuotientMap.FixedField

noncomputable section

namespace PadicSections
namespace G
namespace UltralimitFunctionField

open IntermediateField

section
variable {U : Ultrafilter ℕ} {k L A : ℕ → Type} [∀ i, Field (k i)] [∀ i, Field (L i)]
  [∀ i, Algebra (k i) (L i)] [∀ i, Field (A i)] [∀ i, Algebra (L i) (A i)]
  {T : ∀ i, IntermediateField (L i) (A i)} {Hs : ∀ i, Subgroup Gal(T i/L i)}
  {Sf As : Type} [Field Sf] [Field As] [Algebra Sf As] {Ts : IntermediateField Sf As}
  {Hst : Subgroup Gal(Ts/Sf)} {J : As →+* UP U A}
  (hI : FixedFieldImageEqGerms (k := k) T Hs Ts Hst J) {Q : Type} [Group Q]
  (rho : ∀ i, Q →* Gal(fixedField (Hs i)/L i)) {io : Sf → UP U L}
  (hJ : ∀ x, J (algebraMap Sf As x) = algebraMap (UP U L) (UP U A) (io x))

theorem germ_action_fixed_of_eventually_surjective [Finite Q] [∀ i, IsGalois (L i) (fixedField (Hs i))]
    (hrs : ∀ᶠ i in (U : Filter ℕ), Function.Surjective (rho i)) (hio : Set.range io = BoundedDegreeClasses (k := k) U)
    (hfin : ∀ᶠ i in (U : Filter ℕ), FiniteDimensional (L i) (fixedField (Hs i)))
    (y : fixedField Hst) (hy : ∀ q, FixedFieldGermActionHom hI rho hJ q y = y) :
    ∃ x : Sf, y = algebraMap Sf (fixedField Hst) x := by
  obtain ⟨w, ⟨N, hN⟩, hw⟩ := fixedFieldGerm_fwd hI y
  have h1 : ∀ q, ∀ᶠ i in (U : Filter ℕ), rho i q (w i) = w i := by
    intro q
    have := fixedFieldGermAction_spec hI rho q y w hw
    rw [← fixedFieldGermActionHom_apply hI rho hJ, hy q, hw] at this
    exact coe_ae this.symm
  have h2 : ∀ᶠ i in (U : Filter ℕ), ∀ q, rho i q (w i) = w i := Filter.eventually_all.2 h1
  have h3 : ∀ᶠ i in (U : Filter ℕ), w i ∈ Set.range (algebraMap (L i) (fixedField (Hs i))) := by
    filter_upwards [h2, hrs] with i hi hri
    rw [InfiniteGalois.mem_range_algebraMap_iff_fixed]
    intro σ
    obtain ⟨q, rfl⟩ := hri σ
    exact hi q
  classical
  let f : ∀ i, L i := fun i => if h : w i ∈ Set.range (algebraMap (L i) (fixedField (Hs i))) then h.choose else 0
  have hf : ∀ᶠ i in (U : Filter ℕ), algebraMap (L i) (fixedField (Hs i)) (f i) = w i := by
    filter_upwards [h3] with i hi
    simp only [f, dif_pos hi]
    exact hi.choose_spec
  have hb : ∃ N : ℕ, ∀ᶠ i in (U : Filter ℕ), functionDegree₂ (k i) (L i) (f i) ≤ N := by
    refine ⟨N, ?_⟩
    filter_upwards [hN, hf, hfin] with i hi hfi hfd
    unfold SubfieldElementDegree at hi
    rw [dif_pos (w i).2] at hi
    letI : Algebra (k i) (fixedField (Hs i)) :=
      ((algebraMap (L i) (fixedField (Hs i))).comp (algebraMap (k i) (L i))).toAlgebra
    haveI : IsScalarTower (k i) (L i) (fixedField (Hs i)) := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    have e : (⟨((w i : fixedField (Hs i)) : T i), (w i).2⟩ : fixedField (Hs i)) =
        algebraMap (L i) (fixedField (Hs i)) (f i) := by rw [hfi]
    rw [e, fdeg_algebraMap_eq_finrank_mul_fdeg] at hi
    have hpos : 0 < Module.finrank (L i) (fixedField (Hs i)) := Module.finrank_pos
    calc functionDegree₂ (k i) (L i) (f i) ≤ Module.finrank (L i) (fixedField (Hs i)) * functionDegree₂ (k i) (L i) (f i) :=
          Nat.le_mul_of_pos_left _ hpos
      _ ≤ N := hi
  have hmem : mk U f ∈ BoundedDegreeClasses (k := k) U := ⟨f, rfl, hb⟩
  rw [← hio] at hmem
  obtain ⟨s, hs⟩ := hmem
  refine ⟨s, fixedField_eq_of_embedding_eq (A := A) (J := J) ?_⟩
  have : (((algebraMap Sf (fixedField Hst) s : fixedField Hst) : Ts) : As) = algebraMap Sf As s := rfl
  rw [this, hJ, hs, hw]
  show _ = mk U (fun i => algebraMap (L i) (A i) (f i))
  rw [ultraproduct_field_mk_eq_iff_eventually_eq]
  filter_upwards [hf] with i hi
  rw [← hi]; rfl

end

end UltralimitFunctionField
end G
end PadicSections

namespace PadicSections
namespace G
namespace UltralimitFunctionField

open IntermediateField

theorem limit_layer_group_of_closed_normal_subgroup {U : Ultrafilter ℕ} {k L A : ℕ → Type} [∀ i, Field (k i)] [∀ i, Field (L i)]
    [∀ i, Algebra (k i) (L i)] [∀ i, Field (A i)] [∀ i, Algebra (L i) (A i)]
    {T : ∀ i, IntermediateField (L i) (A i)} [∀ i, IsGalois (L i) (T i)]
    {Hs : ∀ i, Subgroup Gal(T i/L i)} [∀ i, (Hs i).Normal] (hHc : ∀ i, IsClosed (Hs i : Set Gal(T i/L i)))
    {Q : Type} [Group Q] (nu : ∀ i, Gal(T i/L i) →* Q)
    (hnu : ∀ᶠ i in (U : Filter ℕ), Function.Surjective (nu i) ∧ (nu i).ker = Hs i)
    {Sf As : Type} [Field Sf] [Field As] [Algebra Sf As] {Ts : IntermediateField Sf As} [IsGalois Sf Ts]
    {Hst : Subgroup Gal(Ts/Sf)} [Hst.Normal] (hHst : IsClosed (Hst : Set Gal(Ts/Sf))) {J : As →+* UP U A}
    (hI : FixedFieldImageEqGerms (k := k) T Hs Ts Hst J) {io : Sf → UP U L}
    (hJ : ∀ x, J (algebraMap Sf As x) = algebraMap (UP U L) (UP U A) (io x))
    (hio : Set.range io = BoundedDegreeClasses (k := k) U)
    (hdim : ∃ d : ℕ, (∀ᶠ i in (U : Filter ℕ), FiniteDimensional (L i) (fixedField (Hs i)) ∧
      Module.finrank (L i) (fixedField (Hs i)) = d) ∧ Module.finrank Sf (fixedField Hst) = d) :
    ∃ nuL : Gal(Ts/Sf) →* Q, Function.Surjective nuL ∧ nuL.ker = Hst ∧
      ∀ (gL : Gal(Ts/Sf)) (gi : ∀ i, Gal(T i/L i)), (∀ᶠ i in (U : Filter ℕ), nu i (gi i) = nuL gL) →
      ∀ (y : Ts) (yi : ∀ i, T i), y ∈ fixedField Hst →
        (∀ᶠ i in (U : Filter ℕ), yi i ∈ fixedField (Hs i)) →
        J (y : As) = mk U (fun i => (yi i : A i)) →
        J ((gL y : Ts) : As) = mk U (fun i => ((gi i (yi i) : T i) : A i)) := by
  classical
  have hex : ∀ i, (Function.Surjective (nu i) ∧ (nu i).ker = Hs i) →
      ∃ rho : Q ≃* Gal(fixedField (Hs i)/L i), ∀ s, rho (nu i s) = AlgEquiv.restrictNormalHom (fixedField (Hs i)) s :=
    fun i h => exists_mulEquiv_gal_fixedField_of_ker_eq (Hs i) (hHc i) (nu i) h.1 h.2
  let rhoM : ∀ i, Q →* Gal(fixedField (Hs i)/L i) := fun i =>
    if h : Function.Surjective (nu i) ∧ (nu i).ker = Hs i then (hex i h).choose.toMonoidHom else 1
  have hrhoM : ∀ᶠ i in (U : Filter ℕ), Function.Bijective (rhoM i) ∧
      ∀ s, rhoM i (nu i s) = AlgEquiv.restrictNormalHom (fixedField (Hs i)) s := by
    filter_upwards [hnu] with i h
    simp only [rhoM, dif_pos h]
    exact ⟨(hex i h).choose.bijective, (hex i h).choose_spec⟩
  obtain ⟨d, hd1, hd2⟩ := hdim
  obtain ⟨i0, ⟨hi0, hi0d⟩, hr0⟩ := (hd1.and hrhoM).exists
  let r0 : Q ≃* Gal(fixedField (Hs i0)/L i0) := MulEquiv.ofBijective (rhoM i0) hr0.1
  have hQd : Nat.card Q = d := by
    rw [Nat.card_congr r0.toEquiv, IsGalois.card_aut_eq_finrank, hi0d]
  haveI : Finite Q := Finite.of_equiv _ r0.symm.toEquiv
  have hdpos : 0 < d := by rw [← hi0d]; exact Module.finrank_pos
  haveI : FiniteDimensional Sf (fixedField Hst) := Module.finite_of_finrank_pos (by rw [hd2]; exact hdpos)
  let psi := FixedFieldGermActionHom hI rhoM hJ
  have hfix : fixedField psi.range = ⊥ := by
    refine le_antisymm (fun y hy => ?_) bot_le
    obtain ⟨x, hx⟩ := germ_action_fixed_of_eventually_surjective hI rhoM hJ (hrhoM.mono fun i h => h.1.2) hio
      (hd1.mono fun i h => h.1) y (fun q => hy ⟨psi q, q, rfl⟩)
    rw [hx]; exact IntermediateField.algebraMap_mem _ x
  have hsurj : Function.Surjective psi := by
    have := IntermediateField.fixingSubgroup_fixedField psi.range
    rw [hfix, IntermediateField.fixingSubgroup_bot] at this
    exact MonoidHom.range_eq_top.1 this.symm
  have hbij : Function.Bijective psi := by
    refine (Nat.bijective_iff_surjective_and_card psi).2 ⟨hsurj, ?_⟩
    rw [hQd, IsGalois.card_aut_eq_finrank, hd2]
  let pe : Q ≃* Gal(fixedField Hst/Sf) := MulEquiv.ofBijective psi hbij
  let r := AlgEquiv.restrictNormalHom (F := Sf) (K₁ := Ts) (fixedField Hst)
  refine ⟨pe.symm.toMonoidHom.comp r, ?_, ?_, ?_⟩
  · exact pe.symm.surjective.comp (AlgEquiv.restrictNormalHom_surjective Ts)
  · ext x
    rw [MonoidHom.mem_ker, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.map_eq_one_iff,
      ← MonoidHom.mem_ker, IntermediateField.restrictNormalHom_ker]
    rw [InfiniteGalois.fixingSubgroup_fixedField ⟨Hst, hHst⟩]
  · intro gL gi hgi y yi hy hyi hJy
    set q := (pe.symm.toMonoidHom.comp r) gL with hq
    have hpq : psi q = r gL := by
      show pe q = r gL
      simp [q, pe.apply_symm_apply]
    let ym : fixedField Hst := ⟨y, hy⟩
    have hg : ((gL y : Ts) : As) = (((psi q ym : fixedField Hst) : Ts) : As) := by
      rw [hpq]
      show _ = ((algebraMap (fixedField Hst) Ts (AlgEquiv.restrictNormal gL (fixedField Hst) ym)) : As)
      rw [AlgEquiv.restrictNormal_commutes]; rfl
    let v : ∀ i, fixedField (Hs i) := fun i => if h : yi i ∈ fixedField (Hs i) then ⟨yi i, h⟩ else 0
    have hv : J ((ym : Ts) : As) = mk U (fun i => (((v i : T i)) : A i)) := by
      show J (y : As) = _
      rw [hJy, ultraproduct_field_mk_eq_iff_eventually_eq]
      filter_upwards [hyi] with i hi
      simp only [v, dif_pos hi]
    rw [hg, fixedFieldGermActionHom_apply, fixedFieldGermAction_spec hI rhoM q ym v hv, ultraproduct_field_mk_eq_iff_eventually_eq]
    filter_upwards [hgi, hyi, hrhoM] with i h1 h2 h3
    rw [← h1, h3.2]
    show ((algebraMap (fixedField (Hs i)) (T i) (AlgEquiv.restrictNormal (gi i) (fixedField (Hs i)) (v i)) : T i) : A i) = _
    rw [AlgEquiv.restrictNormal_commutes]
    simp only [v, dif_pos h2]
    rfl

end UltralimitFunctionField
end G
end PadicSections
