import Gln.Functoriality.SmallRank.AutomorphicForms.CyclicBaseChange.Statement02
import Gln.Functoriality.SmallRank.AutomorphicForms.QuadraticInduction.ArchimedeanConstants
import Gln.Functoriality.SmallRank.RealGroups.ArchimedeanWhittaker.RealComplexStatement
section
open NumberField Filter
open scoped Classical
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace UnitaryConverseTheorem.SolubleBaseChangeInduction.InducedCentralCharacter₂
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct BaseChangeAndInduction
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
open AutomorphicRepresentationsGL.Ld (IsNormPreservingLocalIso)
open BaseChangeAndInduction.LocalBaseChange₃ (om1 localChar_globalCentralChar)
open BaseChangeAndInduction.CharacterGammaInduction (rs restriction_local_component norm_f)
open TotallyRealFunctoriality.InductionCentralCharacter (ccM_sum_bind_supp_eq_prod prod_ap centralChar_map_unramifiedChar cc_sph cU_prod_map_nu cont_pow')
variable {k k' : Fld} [NumberField k] [NumberField k'] {s : G} {σ : k' ≃+* k'} {η : Hecke k} {d : ℕ}
def ex (d r : ℕ) : ℕ := r * ∑ j ∈ Finset.range d, j
def datumCentralCharacter₃ (h : k ≤ k') (η : Hecke k) (d : ℕ) (b : CF k') : Hecke k := (rs h (om1 b)).mul (η.pow (ex d b.rk))
theorem centralCharacter_segment {x : Pt} (z : ℂ) (e : Chr x) (ce : Continuous e) (y : x.Kˣ) :
    ccM ((Finset.range d).val.map fun j => BaseChangeAndInduction.ch (nu x z * e ^ j)) y = nu x z y ^ d * e y ^ ∑ j ∈ Finset.range d, j := by
  have r : ccM ((Finset.range d).val.map fun j => BaseChangeAndInduction.ch (nu x z * e ^ j)) = ∏ j ∈ Finset.range d, (nu x z * e ^ j) := by
    simp only [ccM, Multiset.map_map, Function.comp_def, centralChar_charClass (BaseChangeAndInduction.QuadraticCharacterInduction.cont_mul (nu_cont z) (cont_pow' ce _))]
    rfl
  rw [r, MonoidHom.finsetProd_apply]
  simp only [MonoidHom.mul_apply, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
  congr 1
  simp only [MonoidHom.pow_apply]
  exact Finset.prod_pow_eq_pow_sum _ _ _
theorem centralCharacter_bind_segments {x : Pt} (Z : Multiset ℂ) (e : Chr x) (ce : Continuous e) (y : x.Kˣ) :
    ccM (Z.bind fun z => (Finset.range d).val.map fun j => BaseChangeAndInduction.ch (nu x z * e ^ j)) y =
      (Z.map fun z => nu x z y).prod ^ d * e y ^ ex d (Multiset.card Z) := by
  induction Z using Multiset.induction_on with
  | empty => simp [ex]
  | cons z Z ih =>
    rw [Multiset.cons_bind, multisetCentralChar_add, MonoidHom.mul_apply, ih, centralCharacter_segment z e ce]
    have h : ex d (Multiset.card Z + 1) = (∑ j ∈ Finset.range d, j) + ex d (Multiset.card Z) := by simp only [ex]; ring
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, h, mul_pow, pow_add]
    exact mul_mul_mul_comm _ _ _ _
theorem local_norm_formula_of_extension (h : k ≤ k') {v : AutomorphicTensorProduct.Pl k} {w : AutomorphicTensorProduct.Pl k'} {f : (ptV k v).K →+* (ptV k' w).K} (hf : WeilDeligneTheory.F.Ex (incl h) f)
    (hr : (letI := f.toAlgebra; Module.finrank (ptV k v).K (ptV k' w).K) = d) (b : (ptV k v).Kˣ) :
    LocalCoefficients.BaseChangeRankOne.nmP (ptV k v) (ptV k' w) h (Units.map f.toMonoidHom b) = b ^ d := by
  let _ := (incl h).toAlgebra
  refine Units.ext ?_
  refine (DFunLike.congr_fun (AutomorphicRepresentationsGL.localNorm_eq (K := k) (L := k') (v := v) (w := w) (f := f) hf) (f b)).trans ?_
  exact norm_f f _ hr
theorem key_split (gl : Glob) (P : AutomorphicTensorProduct.Places) (C : CycExt k k' d s σ η) (hd : d.Prime) {v : AutomorphicTensorProduct.Pl k} {w : AutomorphicTensorProduct.Pl k'} (hu : und C.le w = v)
    (hs : SplitIn C.le v) (b : CF k') : ∃ e, IsSplitCompletionIso (incl C.le) v w e ∧
      ccM ((Ai.InductionLocalDatum C.le η d b v w).bind supp) = cU e (lch (om1 b) w) := by
  obtain ⟨hf, e, he⟩ := ((P k k' d s σ η C hd v).2.2.2.2.2.1 w hu).2.2.2 hs
  by_cases sp : (b.f.loc w).Sph
  · refine ⟨e, he, ?_⟩
    rw [Ai.InductionLocalDatum, if_pos hs, if_pos sp, Ai.bind_supp_chars, centralChar_map_unramifiedChar, cc_sph gl b w sp, cU_prod_map_nu (splE_incl he hf)]
  · have hx : ∃ e, IsSplitCompletionIso (incl C.le) v w e := ⟨e, he⟩
    refine ⟨hx.choose, hx.choose_spec, ?_⟩
    have tp := splE_incl hx.choose_spec hf
    have p := (BaseChangeAndInduction.LocalBaseChange₃.gl_pos gl b w).1
    rw [Ai.InductionLocalDatum, if_pos hs, if_neg sp, dif_pos hx, Multiset.singleton_bind, multisetCentralChar_support (by rw [rank_pull_class tp]; exact p), cc_pull tp p, localChar_globalCentralChar]
theorem cc_good (gl : Glob) (P : AutomorphicTensorProduct.Places) (C : CycExt k k' d s σ η) (hd : d.Prime) (b : CF k') (v : AutomorphicTensorProduct.Pl k) (hv : TotallyRealFunctoriality.GoodAt C.le b v) :
    ccM ((Ai.Dat C.le η d b v).bind supp) = lch (datumCentralCharacter₃ C.le η d b) v := by
  have e0 : ∀ x, lch (datumCentralCharacter₃ C.le η d b) v x = lch (rs C.le (om1 b)) v x * lch η v x ^ ex d b.rk := fun x => by
    have h1 := DFunLike.congr_fun (localCharacter_mul (rs C.le (om1 b)) (η.pow (ex d b.rk)) v) x
    have h2 := DFunLike.congr_fun (localCharacter_zpow η (ex d b.rk) v) x
    refine h1.trans ?_
    rw [MonoidHom.mul_apply, h2]
    simp
  rw [Ai.Dat, ccM_sum_bind_supp_eq_prod]
  refine MonoidHom.ext fun x => ?_
  rw [e0]
  have Pv := P k k' d s σ η C hd v
  by_cases hs : SplitIn C.le v
  · have η1 : lch η v = 1 := Pv.2.1.1 hs
    rw [η1, MonoidHom.one_apply, one_pow, mul_one]
    rw [MonoidHom.finsetProd_apply]
    refine (restriction_local_component C.le (om1 b) v x _ fun w hw => ?_).symm
    have wm : w ∈ ov C.le v := by rw [← AutomorphicTensorProduct.Tv_incl_eq_ov]; exact hw
    obtain ⟨e, he, h⟩ := key_split gl P C hd ((Pv.1 w).1 wm) hs b
    rw [h]
    have u := (WeilDeligneTheory.F.isContinuousExtension_placesOverHom (c := incl C.le) ⟨w, hw⟩).uniq he
    rw [u]; rfl
  · obtain ⟨w, hw⟩ := Pv.2.2.1.1 hs
    have wm : w ∈ ov C.le v := by rw [hw]; exact Finset.mem_singleton_self w
    have sp := hv.resolve_left hs w wm
    have hcard := AutomorphicTensorProduct.card_mul C hd v
    rw [hw, Finset.card_singleton, one_mul] at hcard
    set Z := Ai.Zs (localComponentClass b.f w) with hZ
    have zc : Z.card = b.rk := InductionLocalClassLemmas.card_inductionExponents gl b w sp
    have cη : Continuous (lch η v) := Hecke.loc_cont η v
    have d1 : (Ai.InductionLocalDatum C.le η d b v w).bind supp = Z.bind fun z => (Finset.range d).val.map fun j => BaseChangeAndInduction.ch (nu _ z * lch η v ^ j) := by
      rw [Ai.InductionLocalDatum, if_neg hs, if_pos sp]
      refine BaseChangeAndInduction.QuadraticCharacterInduction.bind_support_of_characters fun a m => ?_
      obtain ⟨z, -, m⟩ := Multiset.mem_bind.1 m
      obtain ⟨j, -, rfl⟩ := Multiset.mem_map.1 m
      exact ⟨_, BaseChangeAndInduction.QuadraticCharacterInduction.cont_mul (nu_cont z) (cont_pow' cη j), rfl⟩
    have d2 : lch (rs C.le (om1 b)) v x = (Z.map fun z => nu _ z x).prod ^ d := by
      have := restriction_local_component C.le (om1 b) v x (fun _ => (Z.map fun z => nu _ z x).prod ^ d) fun w' hw' => by
        have wm' : w' ∈ ov C.le v := by rw [← AutomorphicTensorProduct.Tv_incl_eq_ov]; exact hw'
        rw [hw, Finset.mem_singleton] at wm'
        subst wm'
        have nn := local_norm_formula_of_extension C.le (f := WeilDeligneTheory.F.exT (c := incl C.le) ⟨w', hw'⟩) (WeilDeligneTheory.F.isContinuousExtension_placesOverHom ⟨w', hw'⟩)
          ((AutomorphicTensorProduct.local_degree_eq_index_ker C hd v w' ((Pv.1 w').1 wm) _ (WeilDeligneTheory.F.isContinuousExtension_placesOverHom ⟨w', hw'⟩)).trans hcard) x
        show lch (om1 b) w' _ = _
        have hu := (Pv.1 w').1 wm
        rw [cc_sph gl b w' sp, prod_ap, ← Multiset.prod_map_pow]
        refine congrArg _ (Multiset.map_congr rfl fun z _ => ?_)
        rw [← (Pv.2.2.2.2.2.1 w' hu).2.2.1 z, characterCompNorm_apply]
        exact (congrArg (nu _ z) nn).trans (map_pow _ _ _)
      rw [this, hw, Finset.prod_singleton]
    rw [hw, Finset.prod_singleton, d1, centralCharacter_bind_segments _ _ cη, d2, zc]
end UnitaryConverseTheorem.SolubleBaseChangeInduction.InducedCentralCharacter₂
end
end
section
open NumberField Filter
open scoped Classical
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace UnitaryConverseTheorem.SolubleBaseChangeInduction.InducedCentralCharacter₂
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct BaseChangeAndInduction
open BaseChangeAndInduction.QuadraticCharacterInduction (ovE mem_embeddingsAbove conj_mem_embeddingsAbove res)
open BaseChangeAndInduction.LocalBaseChange₃ (om1)
open BaseChangeAndInduction.CharacterGammaInduction (rs)
open TotallyRealFunctoriality.InductionCentralCharacter (pl place_embedding pl_cnj_eq_pl eq_or_eq_conj_of_place_eq conj_comp_algebraMap sg chi_iE_eq_chC_sum centralCharacter_unitary_of_unitary)
section ix
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] {d : ℕ}
theorem card_embeddingsOver₂ (h2 : Module.finrank K L = d) (τ : K →+* ℂ) : (ovE L τ).card = d := by
  let _ := τ.toAlgebra
  have e : {σ : L →+* ℂ // σ.comp (algebraMap K L) = τ} ≃ (L →ₐ[K] ℂ) :=
    { toFun σ := { σ.1 with commutes' := fun a => congrArg (fun f : K →+* ℂ => f a) σ.2 }
      invFun f := ⟨f.toRingHom, RingHom.ext f.commutes⟩
      left_inv σ := rfl
      right_inv f := rfl }
  rw [← h2, ← AlgHom.card K L ℂ, ← Fintype.card_congr e, Fintype.card_subtype]
  unfold ovE; convert rfl
theorem exists_indexing_complex_places [IsTotallyComplex K] [IsTotallyComplex L] (h2 : Module.finrank K L = d) :
    ∃ σ : CP K → Fin d → (L →+* ℂ), (∀ u, Function.Injective (σ u)) ∧ (∀ u, ovE L u.1.embedding = Finset.univ.image (σ u)) ∧
      Function.Bijective fun p : CP K × Fin d => pl (σ p.1 p.2) := by
  have ex : ∀ u : CP K, ∃ σ : Fin d → (L →+* ℂ), Function.Injective σ ∧ ovE L u.1.embedding = Finset.univ.image σ := fun u => by
    let e := (ovE L u.1.embedding).equivFinOfCardEq (card_embeddingsOver₂ (L := L) h2 u.1.embedding)
    refine ⟨fun t => (e.symm t).1, fun a b q => e.symm.injective (Subtype.ext q), ?_⟩
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun m => ⟨e ⟨x, m⟩, by simp⟩, fun ⟨t, q⟩ => q ▸ (e.symm t).2⟩
  choose σ inj hσ using ex
  have mem : ∀ u t, σ u t ∈ ovE L u.1.embedding := fun u t => by
    rw [hσ]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have sur : ∀ u φ, φ ∈ ovE L u.1.embedding → ∃ t, σ u t = φ := fun u φ m => by
    rw [hσ] at m
    obtain ⟨t, -, q⟩ := Finset.mem_image.1 m
    exact ⟨t, q⟩
  refine ⟨σ, inj, hσ, fun ⟨u, t⟩ ⟨u', t'⟩ e => ?_, fun w => ?_⟩
  · have c := mem_embeddingsAbove.1 (mem u t)
    have c' := mem_embeddingsAbove.1 (mem u' t')
    rcases eq_or_eq_conj_of_place_eq (show pl (σ u t) = pl (σ u' t') from e) with q | q
    · have eu : u = u' := Subtype.ext (emb_inj (.inl (by rw [← c, ← c', q])))
      subst eu
      exact Prod.ext rfl (inj u q.symm)
    · have a : u'.1.embedding = conjugation₂ u.1.embedding := by rw [← c, ← c', q]; rfl
      have eu : u' = u := Subtype.ext (emb_inj (.inr (.inl a)))
      subst eu
      exact absurd a.symm (embeddingConj_complex_ne u')
  · set φ := w.1.embedding
    rcases emb_tri (φ.comp (algebraMap K L)) with ⟨u, e⟩ | ⟨u, e⟩ | ⟨u, e⟩
    · exact absurd u.2 (InfinitePlace.not_isReal_iff_isComplex.2 (IsTotallyComplex.isComplex _))
    · obtain ⟨t, q⟩ := sur u φ (mem_embeddingsAbove.2 e)
      exact ⟨(u, t), by show pl (σ u t) = w; rw [q]; exact place_embedding w⟩
    · obtain ⟨t, q⟩ := sur u (conjugation₂ φ) (mem_embeddingsAbove.2 (by rw [conj_comp_algebraMap, e, embeddingConj_embeddingConj]))
      exact ⟨(u, t), by show pl (σ u t) = w; rw [q, pl_cnj_eq_pl]; exact place_embedding w⟩
theorem embeddingComponent_prod₂ {ι : Type} (S : Finset ι) (f : ι → IdeleGroup₃ L) (φ) : embeddingComponent (∏ i ∈ S, f i) φ = ∏ i ∈ S, embeddingComponent (f i) φ := by
  induction S using Finset.induction_on with
  | empty => exact embeddingComponent_eq_one_of_fst_eq_one rfl φ
  | insert i S hi ih => rw [Finset.prod_insert hi, Finset.prod_insert hi, embeddingComponent_mul, ih]
theorem fin_prod {ι : Type} (S : Finset ι) (f : ι → IdeleGroup₃ L) (h : ∀ i, (f i).2 = 1) : (∏ i ∈ S, f i).2 = 1 := by
  induction S using Finset.induction_on with
  | empty => rfl
  | insert i S hi ih => rw [Finset.prod_insert hi, Prod.snd_mul, h, ih, one_mul]
theorem res_co (χ : Hecke L) (u : CP K) (z : ℂˣ) : (res χ).co u z = ∏ φ ∈ ovE L u.1.embedding, χ.χ (iE φ z) := by
  set τ := u.1.embedding
  rw [co_eq, BaseChangeAndInduction.QuadraticCharacterInduction.res_apply, ← map_prod]
  congr 1
  refine idele_ext_embeddingComponent (fun σ' => ?_) (by rw [BaseChangeAndInduction.QuadraticCharacterInduction.iI_snd_eq_map_incF, fin_prod _ _ fun φ => iE_snd_eq_one φ z]; exact map_one _)
  rw [BaseChangeAndInduction.QuadraticCharacterInduction.ecp_iI_eq_ecp_comp, embeddingComponent_iC, embeddingComponent_prod₂]
  simp only [embeddingComponent_iE, Finset.prod_mul_distrib]
  have c1 : (∏ φ ∈ ovE L τ, if σ' = φ then z else 1) = if σ'.comp (algebraMap K L) = τ then z else 1 := by
    rw [Finset.prod_ite_eq]
    simp only [mem_embeddingsAbove]
  have c2 : (∏ φ ∈ ovE L τ, if σ' = conjugation₂ φ then uC z else 1) = if σ'.comp (algebraMap K L) = conjugation₂ τ then uC z else 1 := by
    have : ∀ φ : L →+* ℂ, (σ' = conjugation₂ φ) = (conjugation₂ σ' = φ) := fun φ => propext
      ⟨fun h => by rw [h, embeddingConj_embeddingConj], fun h => by rw [← h, embeddingConj_embeddingConj]⟩
    simp only [this]
    rw [Finset.prod_ite_eq]
    refine if_congr ?_ rfl rfl
    rw [mem_embeddingsAbove, conj_comp_algebraMap]
    exact ⟨fun h => by rw [← h, embeddingConj_embeddingConj], fun h => by rw [h, embeddingConj_embeddingConj]⟩
  rw [c1, c2]
theorem prod_embeddings_eq_prod_index {M : Type} [CommMonoid M] {S : Finset (L →+* ℂ)} {d : ℕ} {τ : Fin d → (L →+* ℂ)} (hi : Function.Injective τ)
    (h : S = Finset.univ.image τ) (f : (L →+* ℂ) → M) : ∏ φ ∈ S, f φ = ∏ t, f (τ t) := by
  rw [h, Finset.prod_image fun a _ b _ q => hi q]
end ix
section
variable {k k' : Fld} [NumberField k] [NumberField k'] {s : G} {σ : k' ≃+* k'} {η : Hecke k} {d : ℕ}
theorem eta_pow (C : CycExt k k' d s σ η) (hd : d.Prime) (x) : η.χ x ^ d = 1 := by
  obtain ⟨χ, hker, ha⟩ := C.eta
  have hc : Continuous χ := cont_fin (N := k') inferInstance fun g hg => (hker g).2 hg
  obtain ⟨ξ, hξ, -⟩ := C.hom
  refine ha.pow hc d (fun g => ?_) x
  have e : ξ (g ^ d) = 1 := by
    rw [map_pow]
    have hc : Nat.card (Multiplicative (ZMod d)) = d := (Nat.card_congr Multiplicative.toAdd).trans (Nat.card_zmod d)
    have := pow_card_eq_one' (x := ξ g)
    rwa [hc] at this
  rw [← map_pow]
  exact (hker _).2 ((hξ _).1 e)
theorem unitary_cyclicExtension_character (C : CycExt k k' d s σ η) (hd : d.Prime) : UH η := fun x => by
  have := congrArg (fun u : ℂˣ => ‖(u : ℂ)‖) (eta_pow C hd x)
  simp only [Units.val_pow_eq_pow_val, norm_pow, Units.val_one, norm_one] at this
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hd.ne_zero).1 this
theorem eta_co (C : CycExt k k' d s σ η) (hd : d.Prime) (u : CP k) (y : ℂˣ) : η.co u y = 1 := by
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (y : ℂ) (n := d) hd.pos
  have r0 : r ≠ 0 := fun e => y.ne_zero (by rw [← hr, e]; simp [hd.ne_zero])
  have e : y = (Units.mk0 r r0) ^ d := Units.ext (by simp [hr])
  rw [e, map_pow, co_eq]
  exact eta_pow C hd _
theorem unitary_datumCentralCharacter (C : CycExt k k' d s σ η) (hd : d.Prime) (b : CF k') (hb : b.f.Unitary) : UH (datumCentralCharacter₃ C.le η d b) := fun x => by
  have e : (datumCentralCharacter₃ C.le η d b).χ x = (om1 b).χ (letI := (incl C.le).toAlgebra; BaseChangeAndInduction.QuadraticCharacterInduction.iI k k' x) * η.χ x ^ (ex d b.rk : ℤ) := rfl
  rw [e, Units.val_mul, norm_mul, centralCharacter_unitary_of_unitary b hb, one_mul, Units.val_zpow_eq_zpow_val, norm_zpow, unitary_cyclicExtension_character C hd, one_zpow]
theorem prod_complexCharacter {ι : Type} (S : Finset ι) (L : ι → ℤ) (Z : ι → ℂ) {x : ℂ} (h : x ≠ 0) :
    ∏ i ∈ S, chC (L i) (Z i) x = chC (∑ i ∈ S, L i) (∑ i ∈ S, Z i) x := by
  induction S using Finset.induction_on with
  | empty => simp [chC]
  | insert i S hi ih => rw [Finset.prod_insert hi, Finset.sum_insert hi, Finset.sum_insert hi, ih, Loc.chC_mul _ _ _ _ h]
theorem datumCentralCharacter_complex_component (C : CycExt k k' d s σ η) (hd : d.Prime) [IsTotallyComplex k'] (b : CF k') (A : CP k' → Fin b.rk → ℤ × ℂ)
    (hA : ∀ w, b.f.parC w = Finset.univ.val.map (A w)) (u : CP k) (τ : Fin d → (k' →+* ℂ)) (hi : Function.Injective τ)
    (hτ : (letI := (incl C.le).toAlgebra; ovE k' u.1.embedding) = Finset.univ.image τ) {N : ℕ} (e : Fin N ≃ Fin d × Fin b.rk) (y : ℂˣ) :
    ((datumCentralCharacter₃ C.le η d b).co u y : ℂ) = chC (∑ a, sg (τ (e a).1) (pl (τ (e a).1)) * (A (pl (τ (e a).1)) (e a).2).1)
      (∑ a, (A (pl (τ (e a).1)) (e a).2).2) y := by
  letI := (incl C.le).toAlgebra
  have cc : b.f.IsCC (om1 b) := b.f.exists_cc.choose_spec
  have s1 := Equiv.sum_comp e fun p : Fin d × Fin b.rk => sg (τ p.1) (pl (τ p.1)) * (A (pl (τ p.1)) p.2).1
  have s2 := Equiv.sum_comp e fun p : Fin d × Fin b.rk => (A (pl (τ p.1)) p.2).2
  have e0 : (datumCentralCharacter₃ C.le η d b).co u y = (res (om1 b)).co u y * η.co u y ^ (ex d b.rk : ℤ) := rfl
  rw [s1, s2, e0, eta_co C hd, one_zpow, mul_one, res_co, prod_embeddings_eq_prod_index hi hτ, Units.coe_prod]
  simp only [fun t => chi_iE_eq_chC_sum b.f cc (w := pl (τ t)) rfl _ (hA _) y]
  rw [prod_complexCharacter _ _ _ y.ne_zero, Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [Finset.mul_sum]
end
end UnitaryConverseTheorem.SolubleBaseChangeInduction.InducedCentralCharacter₂
end
end
section
open NumberField Filter Complex
open scoped Classical Topology
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace UnitaryConverseTheorem.SolubleBaseChangeInduction.InducedCentralCharacter₂
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct BaseChangeAndInduction
open AutomorphicTensorProduct.ComplexGammaQuotient (heckeCharCompNorm_one)
open RankinSelbergTheory.CuspFormTwists (ind_tw)
open TotallyRealFunctoriality (MbX)
open TotallyRealFunctoriality.InductionCentralCharacter (pl nz_ev ind_triv rel_c complexGamma_sign_mul embeddingSign_eq_one_or_neg_one rel_F meromorphic_complexGammaFactor)
theorem const_eq {d : ℕ} {P κ : ℂ} {x y GT G0 : ℂ → ℂ} {x' y' : ℕ → ℂ → ℂ} (dy : Differentiable ℂ y) (y0 : y ≠ 0)
    (dy' : ∀ j, Differentiable ℂ (y' j)) (y0' : ∀ j, y' j ≠ 0) (e : MeromorphicEq (x / y) GT) (e0 : ∀ j, MeromorphicEq (x' j / y' j) G0)
    (m : BaseChangeAndInduction.IsMeromorphicNowhereLocallyZero GT) (ek : MeromorphicEq (fun s => G0 s ^ d) fun s => κ * GT s)
    (H : ∀ s, P * x s * ∏ j ∈ Finset.range d, y' j s = (∏ j ∈ Finset.range d, x' j s) * y s) : P = κ := by
  have all : ∀ᶠ s in codiscrete ℂ, ∀ j ∈ Finset.range d, y' j s ≠ 0 ∧ (x' j / y' j) s = G0 s :=
    (Finset.eventually_all _).2 fun j _ => by
      filter_upwards [nz_ev (dy' j) (y0' j), e0 j] with s a b using ⟨a, b⟩
  have ev : ∀ᶠ s in codiscrete ℂ, y s ≠ 0 ∧ GT s ≠ 0 ∧ (x / y) s = GT s ∧ G0 s ^ d = κ * GT s ∧
      ∀ j ∈ Finset.range d, y' j s ≠ 0 ∧ (x' j / y' j) s = G0 s := by
    filter_upwards [nz_ev dy y0, m.ne, e, ek, all] with s a b c f g
    exact ⟨a, b, c, f, g⟩
  obtain ⟨s, a, b, c, f, g⟩ := (BaseChangeAndInduction.ev_cod.1 ev 0).exists
  have hs := H s
  rw [Pi.div_apply, div_eq_iff a] at c
  have hx : ∏ j ∈ Finset.range d, x' j s = G0 s ^ d * ∏ j ∈ Finset.range d, y' j s := by
    have : ∀ j ∈ Finset.range d, x' j s = G0 s * y' j s := fun j hj => by
      have q := (g j hj).2
      rwa [Pi.div_apply, div_eq_iff (g j hj).1] at q
    rw [Finset.prod_congr rfl this, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
  have Y : ∏ j ∈ Finset.range d, y' j s ≠ 0 := Finset.prod_ne_zero_iff.2 fun j hj => (g j hj).1
  rw [hx, f, c] at hs
  have : (P - κ) * (GT s * y s * ∏ j ∈ Finset.range d, y' j s) = 0 := by linear_combination hs
  rcases mul_eq_zero.1 this with t | t
  · exact sub_eq_zero.1 t
  · exact absurd t (mul_ne_zero (mul_ne_zero b a) Y)
section
variable {k k' : Fld} [NumberField k] [NumberField k'] {s : G} {σ : k' ≃+* k'} {η : Hecke k} {d n : ℕ}
theorem gam_data (C : CycExt k k' d s σ η) (hd : d.Prime) {hn : 0 < n} {ρ : Cusp k (Fin n)} {T : Cusp k' (Fin n)} {c} (h : IsCyclicBaseChangePair C.le η d hn ρ T c) :
    ∃ (x y : ℂ → ℂ) (x' y' : ℕ → ℂ → ℂ), (∀ j : ℕ, (ρ.tw (η.pow j)).Unitary) ∧ RankinSelbergTheory.Gam T (Hecke.one k').cusp x y ∧ (∀ j : ℕ, RankinSelbergTheory.Gam (ρ.tw (η.pow j)) (Hecke.one k).cusp (x' j) (y' j)) ∧
      ∀ s, (∏ᶠ v, c v) * x s * ∏ j ∈ Finset.range d, y' j s = (∏ j ∈ Finset.range d, x' j s) * y s := by
  have uρ := h.1
  have uT := h.2.1
  have FE := RankinSelbergTheory.Main.fe
  obtain ⟨x, y, hab⟩ := FE k' n 1 T (Hecke.one k').cusp hn one_pos uT BaseChangeAndInduction.Ar.one_unitary
  have hxy := hab T (Hecke.one k').cusp uT BaseChangeAndInduction.Ar.one_unitary (RankinSelbergTheory.WhittakerModels.same_self _) (RankinSelbergTheory.WhittakerModels.same_self _)
  have ut : ∀ j : ℕ, (ρ.tw (η.pow j)).Unitary := fun j => uρ.tw ((Hecke.unitary_iff _).2 fun a => by
    show ‖((η.χ a ^ (j : ℤ) : ℂˣ) : ℂ)‖ = 1
    rw [Units.val_zpow_eq_zpow_val, norm_zpow, unitary_cyclicExtension_character C hd, one_zpow])
  have ex : ∀ j : ℕ, ∃ x' y' : ℂ → ℂ, RankinSelbergTheory.Gam (ρ.tw (η.pow j)) (Hecke.one k).cusp x' y' := fun j => by
    obtain ⟨a₀, b₀, h'⟩ := FE k n 1 (ρ.tw (η.pow j)) (Hecke.one k).cusp hn one_pos (ut j) BaseChangeAndInduction.Ar.one_unitary
    exact ⟨a₀, b₀, h' _ _ (ut j) BaseChangeAndInduction.Ar.one_unitary (RankinSelbergTheory.WhittakerModels.same_self _) (RankinSelbergTheory.WhittakerModels.same_self _)⟩
  choose x' y' hG using ex
  refine ⟨x, y, x', y', ut, hxy, hG, h.2.2.2.2.2.2.2 x y x' y' (by rw [heckeCharCompNorm_one, Hecke.one_cusp_twist]; exact hxy) fun j _ => ?_⟩
  rw [Hecke.one_cusp_twist]; exact hG j
theorem inf_eq (hi : WeakBaseChangeInfinitesimalCharacter) (C : CycExt k k' d s σ η) (hd : d.Prime) (hk : IsTotallyComplex k) {hn : 0 < n} {ρ : Cusp k (Fin n)} {T : Cusp k' (Fin n)}
    (uρ : ρ.Unitary) (uT : T.Unitary) (hW : WBC C.le {cf ρ hn} {cf T hn}) (φ : k' →+* ℂ) : T.inf φ = ρ.inf (φ.comp (incl C.le)) := by
  have uA : AutomorphicTensorProduct.Unit {cf ρ hn} := fun x hx => by rw [Multiset.mem_singleton.1 hx]; exact uρ
  have uB : AutomorphicTensorProduct.Unit {cf T hn} := fun x hx => by rw [Multiset.mem_singleton.1 hx]; exact uT
  have := (hi k k' d s σ η C hd (.inl hk) {cf ρ hn} {cf T hn} uA uB).1 hW φ
  simpa [isobaricInfinitesimalCharacter] using this
theorem prodc_cplx (hx : MbX) (hi : WeakBaseChangeInfinitesimalCharacter) [IsTotallyComplex k] [IsTotallyComplex k'] (C : CycExt k k' d s σ η) (hd : d.Prime) {hn : 0 < n} {ρ : Cusp k (Fin n)}
    {T : Cusp k' (Fin n)} {c} (h : IsCyclicBaseChangePair C.le η d hn ρ T c) : ∏ᶠ v, c v = 1 := by
  letI := (incl C.le).toAlgebra
  have uρ := h.1
  have uT := h.2.1
  have hW := h.2.2.1
  haveI : IsEmpty (RP k) := ⟨fun w => InfinitePlace.not_isReal_iff_isComplex.2 (IsTotallyComplex.isComplex w.1) w.2⟩
  haveI : IsEmpty (RP k') := ⟨fun w => InfinitePlace.not_isReal_iff_isComplex.2 (IsTotallyComplex.isComplex w.1) w.2⟩
  obtain ⟨Aρ, iρ, pρ⟩ := BaseChangeAndInduction.Ar.ex_ind LocalHarmonicAnalysis.locAll.2.1 ρ
  obtain ⟨AT, iT, pT⟩ := BaseChangeAndInduction.Ar.ex_ind LocalHarmonicAnalysis.locAll.2.1 T
  obtain ⟨τ, -, hτ, bij⟩ := exists_indexing_complex_places (K := k) (L := k') (AutomorphicTensorProduct.finrank_cyc C hd)
  obtain ⟨x, y, x', y', ut, hxy, hG, H⟩ := gam_data C hd h
  have i1' : RankinSelbergTheory.Ind (Hecke.one k').cusp _ _ _ _ := AutomorphicTensorProduct.Ar.sgn_one (k := k')
  have i1 : RankinSelbergTheory.Ind (Hecke.one k).cusp _ _ _ _ := AutomorphicTensorProduct.Ar.sgn_one (k := k)
  have iη : ∀ j : ℕ, RankinSelbergTheory.Ind (η.pow j).cusp 0 0 0 0 := fun j => ind_triv _ fun w z => by
    show η.co w z ^ (j : ℤ) = 1
    rw [eta_co C hd, one_zpow]
  have ET := hx k' n 1 T (Hecke.one k').cusp _ _ _ _ _ _ _ _ x y hn one_pos uT BaseChangeAndInduction.Ar.one_unitary iT i1' hxy
  have E : ∀ j : ℕ, _ := fun j => hx k n 1 _ (Hecke.one k).cusp _ _ _ _ _ _ _ _ (x' j) (y' j) hn one_pos (ut j) BaseChangeAndInduction.Ar.one_unitary
    (ind_tw iρ (iη j)) i1 (hG j)
  let lT : CP k' → Fin n → ℤ := fun w i => (AT w i).1
  let zT : CP k' → Fin n → ℂ := fun w i => (AT w i).2
  let l : CP k → Fin n → ℤ := fun w i => (Aρ w i).1
  let z : CP k → Fin n → ℂ := fun w i => (Aρ w i).2
  have E' : ∀ j : ℕ, MeromorphicEq (x' j / y' j) fun s => ∏ w, ∏ i, gC (l w i) (z w i) s := fun j => (E j).trans (MeromorphicEq.of_eq fun s => by simp [TotallyRealFunctoriality.gP, l, z])
  have key := const_eq (d := d) (P := ∏ᶠ v, c v) (κ := 1) (GT := fun s => ∏ w, ∏ i, gC (lT w i) (zT w i) s) hxy.2.1 hxy.2.2.2.1 (fun j => (hG j).2.1)
    (fun j => (hG j).2.2.2.1) (ET.trans (MeromorphicEq.of_eq fun s => ?_)) E'
    (IsMeromorphicNowhereLocallyZero.prod _ fun w _ => IsMeromorphicNowhereLocallyZero.prod _ fun i _ => meromorphic_complexGammaFactor _ _) ?_ H
  · exact key
  · simp [TotallyRealFunctoriality.gP, lT, zT]
  · have s1 : ∀ s, (∏ w, ∏ i, gC (l w i) (z w i) s) ^ d = ∏ w, ∏ t : Fin d, ∏ i, gC (l w i) (z w i) s := fun s => by
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Finset.prod_pow]
    have s2 : ∀ s, ∏ w, ∏ t : Fin d, ∏ i, gC (lT (pl (τ w t)) i) (zT (pl (τ w t)) i) s = 1 * ∏ w, ∏ i, gC (lT w i) (zT w i) s := fun s => by
      rw [one_mul, ← bij.prod_comp fun w => ∏ i, gC (lT w i) (zT w i) s, Fintype.prod_prod_type]
    refine (MeromorphicEq.of_eq s1).trans (MeromorphicEq.trans ?_ (MeromorphicEq.of_eq s2))
    refine MeromorphicEq.prod _ fun u _ => MeromorphicEq.prod _ fun t _ => ?_
    have m : τ u t ∈ BaseChangeAndInduction.QuadraticCharacterInduction.ovE k' u.1.embedding := by
      rw [hτ]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
    obtain ⟨p, q⟩ := rel_c (inf_eq hi C hd inferInstance uρ uT hW) u (τ u t) (BaseChangeAndInduction.QuadraticCharacterInduction.mem_embeddingsAbove.1 m) _ _ (pT _) (pρ u)
    refine (MeromorphicEq.of_eq fun s => Finset.prod_congr rfl fun i _ => (complexGamma_sign_mul (embeddingSign_eq_one_or_neg_one (τ u t) (pl (τ u t))) _ _ s).symm).trans ?_
    exact rel_F p.symm q.symm
end
end UnitaryConverseTheorem.SolubleBaseChangeInduction.InducedCentralCharacter₂
end
end
