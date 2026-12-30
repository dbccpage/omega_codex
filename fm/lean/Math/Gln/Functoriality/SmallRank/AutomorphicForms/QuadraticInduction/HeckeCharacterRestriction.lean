import Gln.Functoriality.SmallRank.ClassFieldTheory.HeckeCharacters.IdeleNorm
import Gln.Functoriality.SmallRank.ClassFieldTheory.ArtinMap.StandardAdditiveCharacter
section
open NumberField IsDedekindDomain Matrix Filter Topology
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace BaseChangeAndInduction.QuadraticCharacterInduction
open AutomorphicRepresentationsGL
open AdelicSymplecticBasics (Pl Fv)
open WeilDeligneTheory.F (Ex)
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
theorem mem_under (w : Pl L) : w ∈ placesOver₃ L (w.under (𝓞 K)) := mem_placesOver_iff₃.2 rfl
def iL (w : Pl L) : Fv K (w.under (𝓞 K)) →+* Fv L w := (exists_completion_hom_of_mem_plOv (mem_under (K := K) w)).choose
theorem Ex_algebraMap_iL (w : Pl L) : Ex (algebraMap K L) (iL (K := K) w) := (exists_completion_hom_of_mem_plOv (mem_under (K := K) w)).choose_spec
theorem norm_iL_le_one (w : Pl L) {b : Fv K (w.under (𝓞 K))} (hb : ‖b‖ ≤ 1) : ‖iL w b‖ ≤ 1 := by
  obtain ⟨e, -, he⟩ := (Ex_algebraMap_iL (K := K) w).val (mem_placesOver_iff₃.1 (mem_under (K := K) w))
  rw [WeilDeligneTheory.F.nle, he]; exact pow_le_one₀ (by simp) (WeilDeligneTheory.F.nle.1 hb)
theorem continuous_iL₃ (w : Pl L) : Continuous (iL (K := K) w) := (Ex_algebraMap_iL w).1
variable (K L) in
def finiteAdeleInclusion : FiniteAdeles₄ K →* FiniteAdeles₄ L where
  toFun x := FiniteAdeles₄.mk' (fun w => iL w (ev (w.under (𝓞 K)) x)) (by
    have hS := Filter.eventually_cofinite.1 (ev_int x)
    refine ((Set.Finite.biUnion hS fun v _ => (placesOver₃ L v).finite_toSet)).subset fun w hw => ?_
    refine Set.mem_biUnion (x := w.under (𝓞 K)) (fun h => hw (norm_iL_le_one w h)) (mem_under w))
  map_one' := ext_ev fun w => by show iL w (ev _ 1) = ev w 1; simp
  map_mul' x y := ext_ev fun w => by
    show iL w (ev _ (x * y)) = iL w (ev _ x) * iL w (ev _ y); rw [map_mul, map_mul]
theorem eval_finiteAdeleInclusion (x : FiniteAdeles₄ K) (w : Pl L) : ev w (finiteAdeleInclusion K L x) = iL w (ev (w.under (𝓞 K)) x) := rfl
theorem continuous_finiteAdeleInclusion_units : Continuous (Units.map (finiteAdeleInclusion K L) : (FiniteAdeles₄ K)ˣ → _) := by
  have a : ∀ {X : Type} [TopologicalSpace X] (g : X → FiniteAdeles₄ K), Continuous g → (∀ x, g x ∈ IntegralFiniteAdeles₃ K) →
      Continuous fun x => finiteAdeleInclusion K L (g x) := fun g hg h => continuous_finiteAdeles_of_components₃ ∅ (fun x w _ => norm_iL_le_one w (h x _))
    fun w => (continuous_iL₃ w).comp ((ev_cont _).comp hg)
  refine continuous_of_continuousAt_one _ (ContinuousOn.continuousAt ?_ (isOpen_integralFiniteAdeleUnits.mem_nhds (one_mem _)))
  rw [continuousOn_iff_continuous_domRestrict]
  exact Units.continuous_iff.2 ⟨a _ (Units.continuous_val.comp continuous_subtype_val) fun x => x.2.1,
    a _ (Units.continuous_coe_inv.comp continuous_subtype_val) fun x => x.2.2⟩
theorem finiteAdeleInclusion_algebraMap (a : K) : finiteAdeleInclusion K L (algebraMap K (FiniteAdeles₄ K) a) = algebraMap L (FiniteAdeles₄ L) (algebraMap K L a) :=
  ext_ev fun w => by rw [eval_finiteAdeleInclusion, ev_alg, ev_alg]; exact (Ex_algebraMap_iL w).2 a
variable (K) in
theorem exists_ideleInclusion (x : IdeleGroup₃ K) : ∃ y : IdeleGroup₃ L, (∀ σ : L →+* ℂ, embeddingComponent y σ = embeddingComponent x (σ.comp (algebraMap K L))) ∧
    y.2 = Units.map (finiteAdeleInclusion K L) x.2 :=
  exists_idele_embeddingComponent_eq _ (fun σ => by rw [show (conjugation₂ σ).comp (algebraMap K L) = conjugation₂ (σ.comp (algebraMap K L)) from rfl, embeddingComponent_conj]) _
variable (K L) in
def iI : IdeleGroup₃ K →* IdeleGroup₃ L := MonoidHom.mk' (fun x => (exists_ideleInclusion K x).choose) fun x y => idele_ext_embeddingComponent (fun σ => by
  rw [embeddingComponent_mul, (exists_ideleInclusion K (x * y)).choose_spec.1, (exists_ideleInclusion K x).choose_spec.1,
    (exists_ideleInclusion K y).choose_spec.1, embeddingComponent_mul]) (by
  rw [(exists_ideleInclusion K (x * y)).choose_spec.2, Prod.snd_mul, Prod.snd_mul, (exists_ideleInclusion K x).choose_spec.2,
    (exists_ideleInclusion K y).choose_spec.2, map_mul])
theorem ecp_iI_eq_ecp_comp (x : IdeleGroup₃ K) (σ : L →+* ℂ) : embeddingComponent (iI K L x) σ = embeddingComponent x (σ.comp (algebraMap K L)) :=
  (exists_ideleInclusion K x).choose_spec.1 σ
theorem iI_snd_eq_map_incF (x : IdeleGroup₃ K) : (iI K L x).2 = Units.map (finiteAdeleInclusion K L) x.2 := (exists_ideleInclusion K x).choose_spec.2
theorem continuous_iI : Continuous (iI K L) := continuous_idele_of_embeddingComponent (fun σ => by
  simp only [ecp_iI_eq_ecp_comp]; exact continuous_embeddingComponent _) (by simp only [iI_snd_eq_map_incF]; exact continuous_finiteAdeleInclusion_units.comp continuous_snd)
theorem iI_ratI_eq_ratI_map (a : Kˣ) : iI K L (principalIdele₂ K a) = principalIdele₂ L (Units.map (algebraMap K L).toMonoidHom a) := by
  refine idele_ext_embeddingComponent (fun σ => Units.ext ?_) (by rw [iI_snd_eq_map_incF]; exact Units.ext (finiteAdeleInclusion_algebraMap a.val))
  rw [ecp_iI_eq_ecp_comp, embeddingComponent_ratI, embeddingComponent_ratI]; rfl
def res (χ : Hecke L) : Hecke K := ⟨χ.χ.comp (iI K L), χ.cont.comp continuous_iI, fun a => by
  rw [MonoidHom.comp_apply, iI_ratI_eq_ratI_map, χ.triv]⟩
theorem res_apply (χ : Hecke L) (x : IdeleGroup₃ K) : (res χ).χ x = χ.χ (iI K L x) := rfl
theorem under_iff {v : Pl K} {w : Pl L} : w.under (𝓞 K) = v ↔ WeilDeligneTheory.F.PlaceLiesOverAlong₂ (algebraMap K L) v w :=
  ⟨fun h => h ▸ rfl, fun h => HeightOneSpectrum.ext h⟩
theorem iI_jI_eq_prod_jI (v : Pl K) (b : (Fv K v)ˣ) : iI K L (localIdeleEmbedding₂ v b) =
    ∏ w : WeilDeligneTheory.F.PlacesOverHom (algebraMap K L) v, localIdeleEmbedding₂ w.1 (Units.map (WeilDeligneTheory.F.exT w).toMonoidHom b) := by
  refine idele_ext_embeddingComponent (fun σ => ?_) ?_
  · rw [ecp_iI_eq_ecp_comp, embeddingComponent_eq_one_of_fst_eq_one rfl, embeddingComponent_eq_one_of_fst_eq_one]
    rw [Prod.fst_prod]; exact Finset.prod_eq_one fun _ _ => rfl
  · rw [iI_snd_eq_map_incF, Prod.snd_prod]
    refine Units.ext (ext_ev fun w' => ?_)
    rw [Units.coe_map, Units.coe_prod, map_prod, eval_finiteAdeleInclusion]
    by_cases e : w'.under (𝓞 K) = v
    · subst e
      have hT : w' ∈ WeilDeligneTheory.F.PlacesOverHom (algebraMap K L) (w'.under (𝓞 K)) := WeilDeligneTheory.F.mem_placesOverHom.2 (under_iff.1 rfl)
      rw [Finset.prod_eq_single ⟨w', hT⟩ (fun w _ hw => ?_) (by simp)]
      · show iL w' (ev _ (upd _ 1 b.val)) = ev w' (upd w' 1 _)
        rw [ev_update_self, ev_update_self, (Ex_algebraMap_iL w').uniq (WeilDeligneTheory.F.isContinuousExtension_placesOverHom ⟨w', hT⟩)]; rfl
      · show ev w' (upd w.1 1 _) = 1
        rw [ev_update_ne (fun h => hw (Subtype.ext h.symm)), map_one]
    · show iL w' (ev _ (upd v 1 b.val)) = _
      rw [ev_update_ne e, map_one, map_one]
      refine (Finset.prod_eq_one fun w _ => ?_).symm
      show ev w' (upd w.1 1 _) = 1
      have hne : w' ≠ w.1 := fun h => e (by rw [h]; exact under_iff.2 (WeilDeligneTheory.F.mem_placesOverHom.1 w.2))
      rw [ev_update_ne hne, map_one]
theorem res_loc (χ : Hecke L) (v : Pl K) (b : (Fv K v)ˣ) : (res χ).loc v b =
    ∏ w : WeilDeligneTheory.F.PlacesOverHom (algebraMap K L) v, χ.loc w.1 (Units.map (WeilDeligneTheory.F.exT w).toMonoidHom b) := by
  rw [Hecke.loc_apply, res_apply, iI_jI_eq_prod_jI, map_prod]
  exact Finset.prod_congr rfl fun w _ => (Hecke.loc_apply _ _ _).symm
end BaseChangeAndInduction.QuadraticCharacterInduction
end
end
section
open NumberField IsDedekindDomain Matrix Filter Topology
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace BaseChangeAndInduction.QuadraticCharacterInduction
open AutomorphicRepresentationsGL
open AdelicSymplecticBasics (Pl Fv)
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
variable (L) in
def ovE (τ : K →+* ℂ) : Finset (L →+* ℂ) :=
  Finset.univ.filter fun σ => σ.comp (algebraMap K L) = τ
theorem mem_embeddingsAbove {τ : K →+* ℂ} {σ : L →+* ℂ} : σ ∈ ovE L τ ↔ σ.comp (algebraMap K L) = τ := by
  simp [ovE]
theorem card_embeddingsAbove (h2 : Module.finrank K L = 2) (τ : K →+* ℂ) : (ovE L τ).card = 2 := by
  let _ := τ.toAlgebra
  have e : {σ : L →+* ℂ // σ.comp (algebraMap K L) = τ} ≃ (L →ₐ[K] ℂ) :=
    { toFun σ := { σ.1 with commutes' := fun a => congrArg (fun f : K →+* ℂ => f a) σ.2 }
      invFun f := ⟨f.toRingHom, RingHom.ext f.commutes⟩
      left_inv σ := rfl
      right_inv f := rfl }
  rw [← h2, ← AlgHom.card K L ℂ, ← Fintype.card_congr e, Fintype.card_subtype]
  unfold ovE; convert rfl
theorem conj_mem_embeddingsAbove {τ : K →+* ℂ} {σ : L →+* ℂ} (h : σ ∈ ovE L τ) : conjugation₂ σ ∈ ovE L (conjugation₂ τ) := by
  rw [mem_embeddingsAbove] at h ⊢; rw [← h]; rfl
theorem conj_ne_of_isTotallyComplex [IsTotallyComplex L] (σ : L →+* ℂ) : conjugation₂ σ ≠ σ := fun e =>
  InfinitePlace.not_isReal_iff_isComplex.2 (IsTotallyComplex.isComplex _)
    (InfinitePlace.isReal_mk_iff.2 (ComplexEmbedding.isReal_iff.2 e))
theorem embeddingsAbove_real [IsTotallyComplex L] (h2 : Module.finrank K L = 2) {τ : K →+* ℂ} (hτ : conjugation₂ τ = τ) :
    ∃ σ, ovE L τ = {σ, conjugation₂ σ} := by
  obtain ⟨σ, hσ⟩ : (ovE L τ).Nonempty := Finset.card_pos.1 (by rw [card_embeddingsAbove h2]; norm_num)
  have h' : conjugation₂ σ ∈ ovE L τ := hτ ▸ conj_mem_embeddingsAbove hσ
  refine ⟨σ, (Finset.eq_of_subset_of_card_le (Finset.insert_subset hσ (Finset.singleton_subset_iff.2 h'))
    (by rw [card_embeddingsAbove h2, Finset.card_pair (conj_ne_of_isTotallyComplex σ).symm])).symm⟩
theorem res_re [IsTotallyComplex L] (h2 : Module.finrank K L = 2) (χ : Hecke L) (u : RP K) :
    ∃ σ : L →+* ℂ, ∀ y, (res χ).re u y = χ.χ (iE σ (uR y)) := by
  obtain ⟨σ, hσ⟩ := embeddingsAbove_real (L := L) h2 (embeddingConj_real u)
  refine ⟨σ, fun y => ?_⟩
  rw [re_eq, res_apply]
  congr 1
  refine idele_ext_embeddingComponent (fun σ' => ?_) (by rw [iI_snd_eq_map_incF, iE_snd_eq_one]; exact map_one _)
  rw [ecp_iI_eq_ecp_comp, embeddingComponent_iR, embeddingComponent_iE]
  have hne := conj_ne_of_isTotallyComplex σ
  by_cases h : σ'.comp (algebraMap K L) = u.1.embedding
  · rw [if_pos h]
    have : σ' ∈ ovE L u.1.embedding := mem_embeddingsAbove.2 h
    rw [hσ, Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with rfl | rfl
    · rw [if_pos rfl, if_neg hne.symm, mul_one]
    · rw [if_neg hne, if_pos rfl, one_mul, uC_uR_eq_uR]
  · rw [if_neg h]
    have : σ' ∉ ovE L u.1.embedding := fun m => h (mem_embeddingsAbove.1 m)
    rw [hσ, Finset.mem_insert, Finset.mem_singleton, not_or] at this
    rw [if_neg this.1, if_neg this.2, one_mul]
theorem res_co (h2 : Module.finrank K L = 2) (χ : Hecke L) (u : CP K) :
    ∃ σ₁ σ₂ : L →+* ℂ, ∀ z, (res χ).co u z = χ.χ (iE σ₁ z) * χ.χ (iE σ₂ z) := by
  set τ := u.1.embedding
  have hτ : conjugation₂ τ ≠ τ := embeddingConj_complex_ne u
  obtain ⟨σ₁, σ₂, h12, hσ⟩ := Finset.card_eq_two.1 (card_embeddingsAbove (L := L) h2 τ)
  refine ⟨σ₁, σ₂, fun z => ?_⟩
  rw [co_eq, res_apply, ← map_mul]
  congr 1
  refine idele_ext_embeddingComponent (fun σ' => ?_) (by rw [iI_snd_eq_map_incF, Prod.snd_mul, iE_snd_eq_one, iE_snd_eq_one]; exact (map_one _).trans (mul_one 1).symm)
  rw [ecp_iI_eq_ecp_comp, embeddingComponent_iC, embeddingComponent_mul, embeddingComponent_iE, embeddingComponent_iE]
  have m1 : σ₁ ∈ ovE L τ := hσ ▸ Finset.mem_insert_self _ _
  have m2 : σ₂ ∈ ovE L τ := hσ ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have c1 := mem_embeddingsAbove.1 (conj_mem_embeddingsAbove m1)
  have c2 := mem_embeddingsAbove.1 (conj_mem_embeddingsAbove m2)
  rw [mem_embeddingsAbove] at m1 m2
  by_cases hA : σ'.comp (algebraMap K L) = τ
  · have : σ' ∈ ovE L τ := mem_embeddingsAbove.2 hA
    rw [hσ, Finset.mem_insert, Finset.mem_singleton] at this
    have hC : σ'.comp (algebraMap K L) ≠ conjugation₂ τ := fun h => hτ (h.symm.trans hA)
    have n1 : σ' ≠ conjugation₂ σ₁ := fun h => hτ (c1.symm.trans (by rw [← h]; exact hA))
    have n2 : σ' ≠ conjugation₂ σ₂ := fun h => hτ (c2.symm.trans (by rw [← h]; exact hA))
    rw [if_pos hA, if_neg hC, mul_one, if_neg n1, if_neg n2, mul_one, mul_one]
    rcases this with e | e
    · rw [if_pos e, if_neg (fun h : σ' = σ₂ => h12 (e.symm.trans h)), mul_one]
    · rw [if_neg (fun h : σ' = σ₁ => h12 (h.symm.trans e)), if_pos e, one_mul]
  · have n1 : σ' ≠ σ₁ := fun h => hA (by rw [h]; exact m1)
    have n2 : σ' ≠ σ₂ := fun h => hA (by rw [h]; exact m2)
    by_cases hC : σ'.comp (algebraMap K L) = conjugation₂ τ
    · have : conjugation₂ σ' ∈ ovE L τ := by
        have := conj_mem_embeddingsAbove (mem_embeddingsAbove.2 hC); rwa [embeddingConj_embeddingConj] at this
      rw [hσ, Finset.mem_insert, Finset.mem_singleton] at this
      rw [if_neg hA, if_pos hC, one_mul, if_neg n1, if_neg n2, one_mul, one_mul]
      rcases this with e | e
      · have e' : σ' = conjugation₂ σ₁ := by rw [← e, embeddingConj_embeddingConj]
        rw [if_pos e', if_neg (fun h : σ' = conjugation₂ σ₂ => h12 (by rw [← embeddingConj_embeddingConj σ₁, ← e', h, embeddingConj_embeddingConj])), mul_one]
      · have e' : σ' = conjugation₂ σ₂ := by rw [← e, embeddingConj_embeddingConj]
        rw [if_neg (fun h : σ' = conjugation₂ σ₁ => h12 (by rw [← embeddingConj_embeddingConj σ₁, ← h, e', embeddingConj_embeddingConj])), if_pos e', one_mul]
    · have n3 : σ' ≠ conjugation₂ σ₁ := fun h => hC (by rw [h]; exact c1)
      have n4 : σ' ≠ conjugation₂ σ₂ := fun h => hC (by rw [h]; exact c2)
      rw [if_neg hA, if_neg hC, if_neg n1, if_neg n2, if_neg n3, if_neg n4]; simp
end BaseChangeAndInduction.QuadraticCharacterInduction
end
end
