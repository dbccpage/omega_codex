import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.GlobalInducedFamily
import Gln.Functoriality.SmallRank.LFunctions.EpsilonFactors.RelationTheorem
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglandsRankOne.GaloisSide
import Gln.Functoriality.SmallRank.GaloisRepresentations.RankOne.LocalGlobalCompatibility
import Gln.Functoriality.SmallRank.GaloisRepresentations.Basics.FrobeniusEigenvalues
import Gln.Functoriality.SmallRank.GaloisRepresentations.Automorphy.QuadraticDescent
import Gln.Functoriality.SmallRank.LocalFields.WeilGroup.ChangeOfField
import Gln.Functoriality.SmallRank.LFunctions.EpsilonFactors.DeligneGlobalArgument
import Gln.Functoriality.SmallRank.GaloisRepresentations.RankOne.LiftingTheorems
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglandsRankOne.ScholzeTheorem
section
open NumberField Filter
open scoped Classical Pointwise
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace LocalLanglandsCorrespondence
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement
namespace mr
variable {K L : Fld} [NumberField K] [NumberField L]

theorem mem_WW_of_hq_ne_zero (χ : Hecke K) {P : Ideal Zb} {g : G} (h : hq χ P g ≠ 0) : g ∈ WW K P := by
  unfold hq at h
  split_ifs at h with hP
  · by_contra hg
    exact h (subgroupExtendByZero_of_not_mem _ hg)
  · exact (h rfl).elim
theorem heckeLocalChar_eq_zero_of_not_mem (χ : Hecke K) {P : Ideal Zb} {g : G} (h : g ∉ WW K P) : hq χ P g = 0 := by
  by_contra e; exact h (mem_WW_of_hq_ne_zero χ e)
theorem loc_rec_v (χ : Hecke K) {v v' : AdelicSymplecticBasics.Pl K} (e : v = v') (Q : Ideal Zb) (hQ : Q.IsMaximal) (ho ho')
    (w : WW K Q) : χ.loc v (weilReciprocityMap ⟨K, inferInstance, v, Q, hQ, ho⟩ w) = χ.loc v' (weilReciprocityMap ⟨K, inferInstance, v', Q, hQ, ho'⟩ w) := by
  subst e; rfl
theorem hq_smul_conj (χ : Hecke K) {s : G} (hs : s ∈ Gal K) (P : Ideal Zb) (g : G) :
    hq χ (s • P) (s * g * s⁻¹) = hq χ P g := by
  by_cases hP : P.IsMaximal
  swap
  · have hQ : ¬ (s • P).IsMaximal := fun h => hP (by simpa using LocalLiftingRing.smul_max s⁻¹ h)
    unfold hq; rw [dif_neg hQ, dif_neg hP]; rfl
  have hQ := LocalLiftingRing.smul_max s hP
  unfold hq; rw [dif_pos hQ, dif_pos hP]
  set x := PolarisedDeformation.pt K P hP
  have c := (LocalCoefficients.Loc.WeilGroupRankOne.weil.conj x s (s * g * s⁻¹) hs).1
  simp only [show s⁻¹ * (s * g * s⁻¹) * s = g by group] at c
  by_cases hg : g ∈ WW K P
  · have hg' : s * g * s⁻¹ ∈ WW K (s • P) := c.2 hg
    unfold chQ
    rw [subgroupExtendByZero_of_mem₂ _ hg, subgroupExtendByZero_of_mem₂ _ hg']
    have ho' : (s • P).under (𝓞 K) = x.v.asIdeal := (Same.under ⟨s, hs, rfl⟩).symm.trans x.ov
    have r := LocalCoefficients.Loc.WeilGroupRankOne.rc.conj x (s • P) hQ ho' ⟨g, hg⟩ ⟨s * g * s⁻¹, hg'⟩ s hs rfl rfl
    congr 1
    refine (loc_rec_v χ (IsDedekindDomain.HeightOneSpectrum.ext ?_) (s • P) hQ rfl ho' _).trans (congrArg _ r)
    exact ho'
  · unfold chQ
    rw [subgroupExtendByZero_of_not_mem _ hg, subgroupExtendByZero_of_not_mem _ (mt c.1 hg)]

theorem restrict_heckeLocalChar_eq_compNorm (A : GaloisWeilCharacterProperties) (h : K ≤ L) (χ : Hecke K) (P : Ideal Zb) :
    restrictConjCharacter (WW L P) 1 (hq χ P) = hq (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm h χ) P := by
  by_cases hP : P.IsMaximal
  · have := ((A (PolarisedDeformation.pt K P hP) 0 0 0 0).2.2.2.2.2.2.2 (PolarisedDeformation.pt L P hP) ⟨h, rfl⟩).2.1 (χ.loc _) h
    unfold hq; rw [dif_pos hP, dif_pos hP, LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm_loc]; exact this
  · funext g
    by_cases hg : g ∈ WW L P
    · rw [restrictConjCharacter_of_mem hg]; simp [hq, hP]
    · rw [restrictConjCharacter_of_not_mem hg]; simp [hq, hP]
def cf (t : G) (K : Fld) : Fld := K.map (t : Qb →ₐ[ℚ] Qb)
instance (t : G) : NumberField (cf t K) :=
  { to_finiteDimensional := LinearEquiv.finiteDimensional (IntermediateField.equivMap K (t : Qb →ₐ[ℚ] Qb)).toLinearEquiv }
def cfe (t : G) (K : Fld) : K ≃+* cf t K := (IntermediateField.equivMap K (t : Qb →ₐ[ℚ] Qb)).toRingEquiv
theorem coe_conjFieldEquiv_apply (t : G) (a : K) : ((cfe t K a : cf t K) : Qb) = t a := rfl
theorem mem_gal_conjField_iff (t : G) (g : G) : g ∈ Gal (cf t K) ↔ t⁻¹ * g * t ∈ Gal K := by
  have := (AutomorphicRepresentationsGL.GaloisRepresentationBasics.Tr.of (cfe t K) (coe_conjFieldEquiv_apply t)) (t⁻¹ * g * t)
  rw [this]; simp [mul_assoc]
def trH (σ : K ≃+* L) (χ : Hecke K) : Hecke L :=
  ⟨χ.χ.comp (ideleConjHom σ.symm), χ.cont.comp (continuous_ideleConj σ.symm), fun a => (congrArg χ.χ (ideleConj_principal σ.symm a)).trans (χ.triv _)⟩
theorem unitary_transportHecke {σ : K ≃+* L} {χ : Hecke K} (u : BaseChangeAndInduction.UH χ) : BaseChangeAndInduction.UH (trH σ χ) := fun a => u _
section
open WeilDeligneTheory.F WeilDeligneTheory.A in
theorem conjIdele_localEmbedding {σ : K ≃+* L} {v v'} (h : Over σ v v') {F : FinitePlaceCompletion v →+* FinitePlaceCompletion v'} (hF : Ex σ.toRingHom F) (b) :
    cjI σ (localIdeleEmbedding₂ v b) = localIdeleEmbedding₂ v' (un F b) := by
  obtain rfl := h.eq
  obtain rfl : F = (completionTransportEquiv σ v').toRingHom := hF.uniq ⟨continuous_completionTransportEquiv _, completionTransportEquiv_toV _⟩
  refine Prod.ext (Prod.ext rfl (funext fun w => map_one _)) (Units.ext (ext_ev fun w => ?_))
  change completionTransportEquiv σ w (ev _ (upd _ 1 b.val)) = ev w (upd _ 1 _)
  by_cases e : w = v'
  · subst e; rw [ev_update_self, ev_update_self]; rfl
  · rw [ev_update_ne e, ev_update_ne fun a => e ((plE σ).injective a)]; simp
end
theorem hq_trH_smul (σ : K ≃+* L) {t : G} (hσ : ∀ a, (σ a : Qb) = t a) (χ : Hecke K) (Q : Ideal Zb) (g : G) :
    hq (trH σ χ) (t • Q) g = hq χ Q (t⁻¹ * g * t) := by
  by_cases hQ : Q.IsMaximal
  swap
  · have hQ' : ¬ (t • Q).IsMaximal := fun h => hQ (by simpa using LocalLiftingRing.smul_max t⁻¹ h)
    unfold hq; rw [dif_neg hQ, dif_neg hQ']; rfl
  have hQ' := LocalLiftingRing.smul_max t hQ
  obtain ⟨F, T⟩ := WeilDeligneTheory.A.exists_localTransport (x := PolarisedDeformation.pt K Q hQ) (x' := PolarisedDeformation.pt L (t • Q) hQ') (σ := σ) hσ rfl
  have W := ClassFieldsTheory.X.mem_weilGroup_transport_iff ClassFieldsTheory.classFieldTheory_of_reciprocity T g
  by_cases hg : g ∈ WW L (t • Q)
  · have e := congrFun (ClassFieldsTheory.X.weilCharacter_transport ClassFieldsTheory.classFieldTheory_of_reciprocity T (χ.loc (PolarisedDeformation.pt K Q hQ).v)) g
    rw [restrictConjCharacter_of_mem (show g ∈ (PolarisedDeformation.pt L (t • Q) hQ').W from hg)] at e
    have T' := ClassFieldsTheory.X.transport_symm₂ T
    have eloc : (trH σ χ).loc (PolarisedDeformation.pt L (t • Q) hQ').v = (χ.loc (PolarisedDeformation.pt K Q hQ).v).comp (WeilDeligneTheory.A.un F.symm.toRingHom) :=
      MonoidHom.ext fun b => by
        rw [Hecke.loc_apply, MonoidHom.comp_apply, Hecke.loc_apply]
        show χ.χ (cjI σ.symm (localIdeleEmbedding₂ _ b)) = _
        rw [conjIdele_localEmbedding (fun a => (Ideal.ext_iff.1 T'.ov a).symm) T'.ex]; rfl
    unfold hq; rw [dif_pos hQ', dif_pos hQ, eloc, ← e]
  · rw [heckeLocalChar_eq_zero_of_not_mem _ hg]; exact (heckeLocalChar_eq_zero_of_not_mem χ (show t⁻¹ * g * t ∉ WW K Q from mt W.2 hg)).symm
end mr
end LocalLanglandsCorrespondence
end
end
section
open NumberField Filter
open scoped Classical Pointwise
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace LocalLanglandsCorrespondence
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement
namespace mr
instance nf_sup (a b : Fld) [NumberField a] [NumberField b] : NumberField (a ⊔ b : Fld) :=
  { to_finiteDimensional := inferInstance }
theorem R_eq {k : Fld} [NumberField k] (c : UnitaryHeckeCharacterOver k) (P : Ideal Zb) (g : G) : c.R P g = ind (Gal k) (Gal c.K) (hq c.χ) P g := rfl
theorem unitary_heckeCharCompNorm₂ {K L : Fld} [NumberField K] [NumberField L] (h : K ≤ L) {χ : Hecke K} (u : BaseChangeAndInduction.UH χ) :
    BaseChangeAndInduction.UH (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm h χ) := fun a => u _
theorem mem_weilGroup_sup_iff {k' L : Fld} [NumberField k'] [NumberField L] {Q : Ideal Zb} (hQ : Q.IsMaximal) {x : G}
    (hx : x ∈ WW L Q) : x ∈ WW (k' ⊔ L) Q ↔ x ∈ WW k' Q := by
  haveI := hQ
  rw [WeilDeligneTheory.weilGroup_eq_inf_gal (P := Q) (le_sup_left : k' ≤ k' ⊔ L)]
  refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
  rw [Gal_sup]
  exact ⟨(WeilDeligneTheory.weilGroup_le_loc.trans loc_le) h, (WeilDeligneTheory.weilGroup_le_loc.trans loc_le) hx⟩

theorem term (A : GaloisWeilCharacterProperties) {K k' : Fld} [NumberField K] [NumberField k'] (χ : Hecke K) (s : G) {h : G} (hh : h ∈ Gal k')
    {P : Ideal Zb} (hP : P.IsMaximal) (g : G) :
    hq (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm (le_sup_right : cf s K ≤ k' ⊔ cf s K) (trH (cfe s K) χ)) (h⁻¹ • P) (h⁻¹ * g * h) =
      if g ∈ WW k' P then hq χ (s⁻¹ • h⁻¹ • P) (s⁻¹ * (h⁻¹ * g * h) * s) else 0 := by
  have hQ : (h⁻¹ • P).IsMaximal := LocalLiftingRing.smul_max _ hP
  have e1 : ∀ y, hq (trH (cfe s K) χ) (h⁻¹ • P) y = hq χ (s⁻¹ • h⁻¹ • P) (s⁻¹ * y * s) := fun y => by
    have := hq_trH_smul (cfe s K) (coe_conjFieldEquiv_apply s) χ (s⁻¹ • h⁻¹ • P) y
    rwa [smul_inv_smul] at this
  have hc : g ∈ WW k' P ↔ h⁻¹ * g * h ∈ WW k' (h⁻¹ • P) := by
    have := (LocalCoefficients.Loc.WeilGroupRankOne.weil.conj (PolarisedDeformation.pt k' (h⁻¹ • P) hQ) h g hh).1
    rwa [show h • (PolarisedDeformation.pt k' (h⁻¹ • P) hQ).P = P from smul_inv_smul h P] at this
  rw [← restrict_heckeLocalChar_eq_compNorm A, ← e1]
  by_cases h0 : hq (trH (cfe s K) χ) (h⁻¹ • P) (h⁻¹ * g * h) = 0
  · rw [h0]
    by_cases hx : h⁻¹ * g * h ∈ WW (k' ⊔ cf s K) (h⁻¹ • P)
    · rw [restrictConjCharacter_of_mem hx]; simp [h0]
    · rw [restrictConjCharacter_of_not_mem hx]; simp
  · have hs := mem_WW_of_hq_ne_zero _ h0
    have iff := (mem_weilGroup_sup_iff (k' := k') hQ hs).trans hc.symm
    by_cases hg : g ∈ WW k' P
    · rw [restrictConjCharacter_of_mem (iff.2 hg), if_pos hg]; simp
    · rw [restrictConjCharacter_of_not_mem (mt iff.1 hg), if_neg hg]
theorem mRes (A : GaloisWeilCharacterProperties) : MackeyRestriction := by
  intro k _ c k' _ hk
  have e : Eqv (Gal c.K) (hq c.χ) := fun h hh P g => hq_smul_conj c.χ hh P g
  obtain ⟨D, _, s, -, M⟩ := mackey (H := Gal k) (H' := Gal k') (H₀ := Gal c.K) (Gal_anti hk) e
  let cd : D → UnitaryHeckeCharacterOver k' := fun d => ⟨k' ⊔ cf (s d) c.K, le_sup_left,
    LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm le_sup_right (trH (cfe (s d) c.K) c.χ), unitary_heckeCharCompNorm₂ _ (unitary_transportHecke c.u)⟩
  refine ⟨(Finset.univ : Finset D).val.map cd, fun P hP => ?_⟩
  have hC : ∀ d x, x ∈ Gal (k' ⊔ cf (s d) c.K) ↔ x ∈ Gal k' ∧ (s d)⁻¹ * x * s d ∈ Gal c.K := fun d x => by
    rw [Gal_sup, Subgroup.mem_inf, mem_gal_conjField_iff]
  have M' := M (fun d => Gal (k' ⊔ cf (s d) c.K)) hC P
  have hR : RR ((Finset.univ : Finset D).val.map cd) P = ∑ d, (cd d).R P := by
    simp only [RR, Multiset.map_map, Function.comp_def, Finset.sum_eq_multiset_sum]
  funext g
  rw [hR, Finset.sum_apply]
  by_cases hg : g ∈ WW k' P
  · rw [restrictConjCharacter_of_mem (show g ∈ (PolarisedDeformation.pt k' P hP).W from hg)]; simp only [inv_one, one_mul, mul_one]
    rw [R_eq, M']
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [R_eq, ind, ind]; refine finsum_congr fun q => ?_
    rw [fr, term A c.χ (s d) (Quotient.out q).2 hP g, if_pos hg]; rfl
  · rw [restrictConjCharacter_of_not_mem (show g ∉ (PolarisedDeformation.pt k' P hP).W from hg)]
    refine Finset.sum_eq_zero fun d _ => ?_
    rw [R_eq, ind]; refine (finsum_congr fun q => ?_).trans finsum_zero
    rw [fr, term A c.χ (s d) (Quotient.out q).2 hP g, if_neg hg]
end mr
theorem mRes (A : GaloisWeilCharacterProperties) : MackeyRestriction := mr.mRes A
end LocalLanglandsCorrespondence
end
end
section
open NumberField Filter
open scoped Classical Pointwise
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace LocalLanglandsCorrespondence
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement
namespace mr
variable {K L : Fld} [NumberField K] [NumberField L]
theorem heckeLocalChar_mul_apply (χ₁ χ₂ : Hecke K) (Q : Ideal Zb) (y : G) : hq (χ₁.mul χ₂) Q y = hq χ₁ Q y * hq χ₂ Q y := by
  unfold hq; split_ifs with hQ
  · have : (χ₁.mul χ₂).loc (PolarisedDeformation.pt K Q hQ).v = χ₁.loc _ * χ₂.loc _ := MonoidHom.ext fun b => by
      rw [LocalCoefficients.Lift.mul_loc]; rfl
    rw [this, LocalCoefficients.Loc.chQ_mul]; rfl
  · simp
theorem heckeLocalChar_inv_apply (A : GaloisWeilCharacterProperties) (χ : Hecke K) (Q : Ideal Zb) (y : G) : hq (χ.pow (-1)) Q y = hq χ Q y⁻¹ := by
  unfold hq; split_ifs with hQ
  · have : (χ.pow (-1)).loc (PolarisedDeformation.pt K Q hQ).v = (χ.loc _)⁻¹ := MonoidHom.ext fun b => by
      rw [LocalCoefficients.Lift.pow_loc, zpow_neg_one]; rfl
    rw [this, ← ((A (PolarisedDeformation.pt K Q hQ) 0 0 0 0).2.2.2.2.1 (χ.loc (PolarisedDeformation.pt K Q hQ).v) 1 (Hecke.loc_cont χ _)).2.2]; rfl
  · simp
theorem heckeLocalChar_one {Q : Ideal Zb} (hQ : Q.IsMaximal) : hq (Hecke.one K) Q = chQ (PolarisedDeformation.pt K Q hQ) 1 := by
  unfold hq; rw [dif_pos hQ]; congr 1
  exact MonoidHom.ext fun b => by rw [Hecke.loc_apply]; rfl
theorem unitary_hecke_inv {χ : Hecke K} (u : BaseChangeAndInduction.UH χ) : BaseChangeAndInduction.UH (χ.pow (-1)) := fun a => by
  show ‖(((χ.χ ^ (-1 : ℤ)) a : ℂˣ) : ℂ)‖ = 1
  rw [MonoidHom.zpow_apply, zpow_neg_one, Units.val_inv_eq_inv_val, norm_inv, u a, inv_one]
theorem unitary_hecke_mul {χ₁ χ₂ : Hecke K} (u₁ : BaseChangeAndInduction.UH χ₁) (u₂ : BaseChangeAndInduction.UH χ₂) : BaseChangeAndInduction.UH (χ₁.mul χ₂) := fun a => by
  show ‖(((χ₁.χ * χ₂.χ) a : ℂˣ) : ℂ)‖ = 1
  rw [MonoidHom.mul_apply, Units.val_mul, norm_mul, u₁ a, u₂ a, one_mul]
theorem unitary_hecke_one : BaseChangeAndInduction.UH (Hecke.one K) := fun a => by
  show ‖(((1 : _ →* ℂˣ) a : ℂˣ) : ℂ)‖ = 1
  simp
theorem inducedCharSum_apply {k : Fld} [NumberField k] (F : Multiset (UnitaryHeckeCharacterOver k)) (P : Ideal Zb) (x : G) :
    RR F P x = (F.map fun c => c.R P x).sum := by
  induction F using Multiset.induction_on with
  | empty => simp [RR]
  | cons a F ih => simp only [RR, Multiset.map_cons, Multiset.sum_cons, Pi.add_apply] at ih ⊢; rw [ih]
theorem eqv_R {k : Fld} [NumberField k] (c : UnitaryHeckeCharacterOver k) : Eqv (Gal k) fun Q x => c.R Q x :=
  ind_eqv (H₀ := Gal c.K) fun h hh P g => hq_smul_conj c.χ hh P g

theorem prod_term (A : GaloisWeilCharacterProperties) {K : Fld} [NumberField K] (χ : Hecke K) (c : UnitaryHeckeCharacterOver K) (Q : Ideal Zb) (x : G) :
    hq χ Q x * c.R Q x = ind (Gal K) (Gal c.K) (hq ((LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm c.le χ).mul c.χ)) Q x := by
  haveI := fin_q (Gal K) (Gal c.K)
  rw [mul_comm, R_eq, ind_mul (Φ := hq χ) fun r hr => by
    have := hq_smul_conj χ (inv_mem hr) Q x; rwa [inv_inv] at this]
  congr 1; funext Q' y
  rw [heckeLocalChar_mul_apply]
  by_cases hy : y ∈ WW c.K Q'
  · rw [← restrict_heckeLocalChar_eq_compNorm A c.le χ Q', restrictConjCharacter_of_mem hy, mul_comm]; simp
  · rw [heckeLocalChar_eq_zero_of_not_mem _ hy, heckeLocalChar_eq_zero_of_not_mem _ hy]; simp
theorem mMul (A : GaloisWeilCharacterProperties) : InducedCharClosure := by
  intro k _ c
  refine ⟨⟨⟨c.K, c.le, c.χ.pow (-1), unitary_hecke_inv c.u⟩, fun P => funext fun g => ?_⟩,
    ⟨⟨k, le_rfl, Hecke.one k, unitary_hecke_one⟩, fun P hP => funext fun g => ?_⟩, fun c' => ?_⟩
  · rw [show dv (c.R P) g = c.R P g⁻¹ from rfl, R_eq, R_eq, ind, ind]; refine finsum_congr fun t => ?_
    unfold fr; rw [heckeLocalChar_inv_apply A]; simp only [mul_inv_rev, inv_inv, mul_assoc]
  · rw [R_eq, ind_self (fun h hh P g => hq_smul_conj _ hh P g), heckeLocalChar_one hP]
  · obtain ⟨F', hF'⟩ := mRes A k c' c.K c.le
    let up : UnitaryHeckeCharacterOver c.K → UnitaryHeckeCharacterOver k := fun d => ⟨d.K, c.le.trans d.le, (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm d.le c.χ).mul d.χ, unitary_hecke_mul (unitary_heckeCharCompNorm₂ _ c.u) d.u⟩
    refine ⟨F'.map up, fun P hP => funext fun g => ?_⟩
    haveI := fin_q (Gal k) (Gal c.K)
    have integ : ∀ Q : Ideal Zb, Q.IsMaximal → ∀ x, hq c.χ Q x * c'.R Q x =
        (F'.map fun d => ind (Gal c.K) (Gal d.K) (hq (up d).χ) Q x).sum := fun Q hQ x => by
      have hm : (F'.map fun d => ind (Gal c.K) (Gal d.K) (hq (up d).χ) Q x) = F'.map fun d => hq c.χ Q x * d.R Q x :=
        Multiset.map_congr rfl fun d _ => (prod_term A c.χ d Q x).symm
      rw [hm]
      rw [Multiset.sum_map_mul_left, ← inducedCharSum_apply]
      by_cases h0 : hq c.χ Q x = 0
      · rw [h0, zero_mul, zero_mul]
      · rw [hF' Q hQ, restrictConjCharacter_of_mem (show x ∈ (PolarisedDeformation.pt c.K Q hQ).W from mem_WW_of_hq_ne_zero _ h0)]; simp
    rw [Pi.mul_apply, R_eq c, ind_mul (Φ := fun Q x => c'.R Q x) fun r hr => by
      have := eqv_R c' r⁻¹ (inv_mem hr) P g; rwa [inv_inv] at this]
    have e1 : ind (Gal k) (Gal c.K) (fun Q x => hq c.χ Q x * c'.R Q x) P g =
        ind (Gal k) (Gal c.K) (fun Q x => (F'.map fun d => ind (Gal c.K) (Gal d.K) (hq (up d).χ) Q x).sum) P g := by
      rw [ind, ind]; refine finsum_congr fun t => ?_
      exact integ _ (LocalLiftingRing.smul_max _ hP) _
    rw [e1, ind_sum, inducedCharSum_apply, Multiset.map_map]
    refine congrArg Multiset.sum (Multiset.map_congr rfl fun d _ => ?_)
    rw [Function.comp_apply, R_eq, ind_trans (Gal_anti c.le) (Gal_anti d.le) fun h hh Q x => hq_smul_conj _ hh Q x]
end mr
theorem mMul (A : GaloisWeilCharacterProperties) : InducedCharClosure := mr.mMul A
end LocalLanglandsCorrespondence
end
end
