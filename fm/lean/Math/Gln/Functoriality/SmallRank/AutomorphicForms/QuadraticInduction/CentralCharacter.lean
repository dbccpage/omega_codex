import Gln.Functoriality.SmallRank.Statements.CMFields.InductionDescent
import Gln.Functoriality.SmallRank.AutomorphicForms.QuadraticInduction.CentralCharacter02
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalBaseChange.SupportCounting
import Gln.Functoriality.SmallRank.AutomorphicForms.AutomorphicInduction.SplitPlaceIdentity
import Gln.Functoriality.SmallRank.PadicGroups.TransportOfStructure.WhittakerModels
import Gln.Functoriality.SmallRank.AutomorphicForms.AutomorphicInduction.GenericClasses
import Gln.Functoriality.SmallRank.AutomorphicForms.QuadraticInduction.HeckeCharacterRestriction
import Gln.Functoriality.SmallRank.AutomorphicForms.QuadraticInduction.QuadraticCharacterSign
section
open NumberField Filter
open scoped Classical
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace TotallyRealFunctoriality.InductionCentralCharacter
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct BaseChangeAndInduction
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
open AutomorphicRepresentationsGL.Ld (IsNormPreservingLocalIso)
open BaseChangeAndInduction.LocalBaseChange₃ (om1 localChar_globalCentralChar)
open BaseChangeAndInduction.CharacterGammaInduction (rs restriction_local_component norm_square_aux)
variable {k k' : Fld} [NumberField k] [NumberField k'] {s : G} {σ : k' ≃+* k'} {η : Hecke k}
def datumCentralCharacter₂ (h : k ≤ k') (η : Hecke k) (b : CF k') : Hecke k := (rs h (om1 b)).mul (η.pow b.rk)
theorem ccM_sum_bind_supp_eq_prod {x : Pt} {ι : Type} (t : Finset ι) (F : ι → Multiset (Cl x)) :
    ccM ((∑ i ∈ t, F i).bind supp) = ∏ i ∈ t, ccM ((F i).bind supp) := by
  induction t using Finset.induction_on with
  | empty => simp
  | insert i t hi ih => rw [Finset.sum_insert hi, Finset.prod_insert hi, Multiset.add_bind, multisetCentralChar_add, ih]
theorem prod_ap {x : Pt} {y : x.Kˣ} {ι : Type} (Z : Multiset ι) (F : ι → Chr x) :
    (Z.map F).prod y = (Z.map fun z => F z y).prod := by
  induction Z using Multiset.induction_on with
  | empty => simp
  | cons z Z ih => simp [ih]
theorem centralChar_nonsplit_induction {x : Pt} (Z : Multiset ℂ) (e : Chr x) (ce : Continuous e) (y : x.Kˣ) :
    ccM (Z.bind fun z => (Finset.range 2).val.map fun j => BaseChangeAndInduction.ch (nu x z * e ^ j)) y =
      (Z.map fun z => nu x z y).prod ^ 2 * e y ^ Multiset.card Z := by
  induction Z using Multiset.induction_on with
  | empty => simp
  | cons z Z ih =>
    have r : ((Finset.range 2).val.map fun j => BaseChangeAndInduction.ch (nu x z * e ^ j)) = BaseChangeAndInduction.ch (nu x z * e) ::ₘ {BaseChangeAndInduction.ch (nu x z)} := by
      have p0 : e ^ 0 = 1 := MonoidHom.ext fun y => by simp
      have p1 : e ^ 1 = e := MonoidHom.ext fun y => by simp
      have p2 : nu x z * (1 : Chr x) = nu x z := MonoidHom.ext fun y => by simp
      simp [Multiset.range_succ, p0, p1, p2]
    rw [Multiset.cons_bind, multisetCentralChar_add, MonoidHom.mul_apply, ih, r, multisetCentralChar_cons, multisetCentralChar_singleton,
      centralChar_charClass (nu_cont z), centralChar_charClass (BaseChangeAndInduction.QuadraticCharacterInduction.cont_mul (nu_cont z) ce)]
    refine Units.ext ?_
    simp only [MonoidHom.mul_apply, Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, Units.val_mul, Units.val_pow_eq_pow_val]
    ring
theorem cont_pow' {x : Pt} {e : Chr x} (ce : Continuous e) (j : ℕ) : Continuous (e ^ j) := by
  have : ⇑(e ^ j) = fun y => e y ^ j := funext fun y => by simp
  rw [this]
  exact ce.pow j
theorem centralChar_map_unramifiedChar {x : Pt} (Z : Multiset ℂ) : ccM (Z.map fun z => ch (nu x z)) = (Z.map (nu x)).prod := by
  simp only [ccM, Multiset.map_map, Function.comp_def, centralChar_charClass (nu_cont _)]
theorem cc_sph (gl : Glob) (b : CF k') (w : AutomorphicTensorProduct.Pl k') (hs : (b.f.loc w).Sph) :
    lch (om1 b) w = ((Ai.Zs (localComponentClass b.f w)).map (nu (ptV k' w))).prod := by
  rw [localChar_globalCentralChar, ← multisetCentralChar_support (BaseChangeAndInduction.LocalBaseChange₃.gl_pos gl b w).1, InductionLocalClassLemmas.support_eq_map_inductionExponents gl b w hs, centralChar_map_unramifiedChar]
theorem cU_prod_map_nu {x y : Pt} {c : y.K ≃+* x.K} (h : IsNormPreservingLocalIso c) (Z : Multiset ℂ) :
    cU c ((Z.map (nu x)).prod) = (Z.map (nu y)).prod := by
  induction Z using Multiset.induction_on with
  | empty => ext; simp
  | cons z Z ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons]
    rw [← ih, ← nu_pull h z]
    ext; simp
theorem key_split (gl : Glob) (P : AutomorphicTensorProduct.Places) (C : CycExt k k' 2 s σ η) {v : AutomorphicTensorProduct.Pl k} {w : AutomorphicTensorProduct.Pl k'} (hu : und C.le w = v)
    (hs : SplitIn C.le v) (b : CF k') : ∃ e, IsSplitCompletionIso (incl C.le) v w e ∧
      ccM ((Ai.InductionLocalDatum C.le η 2 b v w).bind supp) = cU e (lch (om1 b) w) := by
  obtain ⟨hf, e, he⟩ := ((P k k' 2 s σ η C Nat.prime_two v).2.2.2.2.2.1 w hu).2.2.2 hs
  by_cases sp : (b.f.loc w).Sph
  · refine ⟨e, he, ?_⟩
    rw [Ai.InductionLocalDatum, if_pos hs, if_pos sp, Ai.bind_supp_chars, centralChar_map_unramifiedChar, cc_sph gl b w sp, cU_prod_map_nu (splE_incl he hf)]
  · have hx : ∃ e, IsSplitCompletionIso (incl C.le) v w e := ⟨e, he⟩
    refine ⟨hx.choose, hx.choose_spec, ?_⟩
    have tp := splE_incl hx.choose_spec hf
    have p := (BaseChangeAndInduction.LocalBaseChange₃.gl_pos gl b w).1
    rw [Ai.InductionLocalDatum, if_pos hs, if_neg sp, dif_pos hx, Multiset.singleton_bind, multisetCentralChar_support (by rw [rank_pull_class tp]; exact p), cc_pull tp p, localChar_globalCentralChar]
theorem cc_good (gl : Glob) (P : AutomorphicTensorProduct.Places) (C : CycExt k k' 2 s σ η) (b : CF k') (v : AutomorphicTensorProduct.Pl k) (hv : GoodAt C.le b v) :
    ccM ((Ai.Dat C.le η 2 b v).bind supp) = lch (datumCentralCharacter₂ C.le η b) v := by
  have e0 : ∀ x, lch (datumCentralCharacter₂ C.le η b) v x = lch (rs C.le (om1 b)) v x * lch η v x ^ b.rk := fun x => by
    have h1 := DFunLike.congr_fun (localCharacter_mul (rs C.le (om1 b)) (η.pow b.rk) v) x
    have h2 := DFunLike.congr_fun (localCharacter_zpow η b.rk v) x
    refine h1.trans ?_
    rw [MonoidHom.mul_apply, h2]
    simp
  rw [Ai.Dat, ccM_sum_bind_supp_eq_prod]
  refine MonoidHom.ext fun x => ?_
  rw [e0]
  by_cases hs : SplitIn C.le v
  · have η1 : lch η v = 1 := (BaseChangeAndInduction.QuadraticCharacterInduction.splitIn_iff_loc_eq_one P C v).1 hs
    rw [η1, MonoidHom.one_apply, one_pow, mul_one]
    rw [MonoidHom.finsetProd_apply]
    refine (restriction_local_component C.le (om1 b) v x _ fun w hw => ?_).symm
    have wm : w ∈ ov C.le v := by rw [← AutomorphicTensorProduct.Tv_incl_eq_ov]; exact hw
    obtain ⟨e, he, h⟩ := key_split gl P C ((P k k' 2 s σ η C Nat.prime_two v).1 w |>.1 wm) hs b
    rw [h]
    have u := (WeilDeligneTheory.F.isContinuousExtension_placesOverHom (c := incl C.le) ⟨w, hw⟩).uniq he
    rw [u]; rfl
  · obtain ⟨w, hw⟩ := (BaseChangeAndInduction.QuadraticCharacterInduction.not_splitIn_iff_exists_ov_eq_singleton P C v).1 hs
    have wm : w ∈ ov C.le v := by rw [hw]; exact Finset.mem_singleton_self w
    have sp := hv.resolve_left hs w wm
    have hcard := AutomorphicTensorProduct.card_mul C Nat.prime_two v
    rw [hw, Finset.card_singleton, one_mul] at hcard
    set Z := Ai.Zs (localComponentClass b.f w) with hZ
    have zc : Z.card = b.rk := InductionLocalClassLemmas.card_inductionExponents gl b w sp
    have cη : Continuous (lch η v) := Hecke.loc_cont η v
    have d1 : (Ai.InductionLocalDatum C.le η 2 b v w).bind supp = Z.bind fun z => (Finset.range 2).val.map fun j => BaseChangeAndInduction.ch (nu _ z * lch η v ^ j) := by
      rw [Ai.InductionLocalDatum, if_neg hs, if_pos sp]
      refine BaseChangeAndInduction.QuadraticCharacterInduction.bind_support_of_characters fun a m => ?_
      obtain ⟨z, -, m⟩ := Multiset.mem_bind.1 m
      obtain ⟨j, -, rfl⟩ := Multiset.mem_map.1 m
      exact ⟨_, BaseChangeAndInduction.QuadraticCharacterInduction.cont_mul (nu_cont z) (cont_pow' cη j), rfl⟩
    have d2 : lch (rs C.le (om1 b)) v x = (Z.map fun z => nu _ z x).prod ^ 2 := by
      have := restriction_local_component C.le (om1 b) v x (fun _ => (Z.map fun z => nu _ z x).prod ^ 2) fun w' hw' => by
        have wm' : w' ∈ ov C.le v := by rw [← AutomorphicTensorProduct.Tv_incl_eq_ov]; exact hw'
        rw [hw, Finset.mem_singleton] at wm'
        subst wm'
        have nn := norm_square_aux C.le (f := WeilDeligneTheory.F.exT (c := incl C.le) ⟨w', hw'⟩) (WeilDeligneTheory.F.isContinuousExtension_placesOverHom ⟨w', hw'⟩)
          ((AutomorphicTensorProduct.local_degree_eq_index_ker C Nat.prime_two v w' ((P k k' 2 s σ η C Nat.prime_two v).1 w' |>.1 wm) _ (WeilDeligneTheory.F.isContinuousExtension_placesOverHom ⟨w', hw'⟩)).trans hcard) x
        show lch (om1 b) w' _ = _
        have hu := (P k k' 2 s σ η C Nat.prime_two v).1 w' |>.1 wm
        rw [cc_sph gl b w' sp, prod_ap, ← Multiset.prod_map_pow]
        refine congrArg _ (Multiset.map_congr rfl fun z _ => ?_)
        rw [← ((P k k' 2 s σ η C Nat.prime_two v).2.2.2.2.2.1 w' hu).2.2.1 z, characterCompNorm_apply]
        exact (congrArg (nu _ z) nn).trans (map_pow _ _ _)
      rw [this, hw, Finset.prod_singleton]
    rw [hw, Finset.prod_singleton, d1, centralChar_nonsplit_induction _ _ cη, d2, zc]
end TotallyRealFunctoriality.InductionCentralCharacter
end
end
section
open NumberField Filter
open scoped Classical
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace TotallyRealFunctoriality.InductionCentralCharacter
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct BaseChangeAndInduction
open BaseChangeAndInduction.QuadraticCharacterInduction (ovE mem_embeddingsAbove card_embeddingsAbove conj_mem_embeddingsAbove conj_ne_of_isTotallyComplex res)
section gen
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
theorem res_co' (χ : Hecke L) (u : CP K) {σ₁ σ₂ : L →+* ℂ} (h12 : σ₁ ≠ σ₂) (hσ : ovE L u.1.embedding = {σ₁, σ₂}) (z : ℂˣ) :
    (res χ).co u z = χ.χ (iE σ₁ z) * χ.χ (iE σ₂ z) := by
  set τ := u.1.embedding
  have hτ : conjugation₂ τ ≠ τ := embeddingConj_complex_ne u
  rw [co_eq, BaseChangeAndInduction.QuadraticCharacterInduction.res_apply, ← map_mul]
  congr 1
  refine idele_ext_embeddingComponent (fun σ' => ?_) (by rw [BaseChangeAndInduction.QuadraticCharacterInduction.iI_snd_eq_map_incF, Prod.snd_mul, iE_snd_eq_one, iE_snd_eq_one]; exact (map_one _).trans (mul_one 1).symm)
  rw [BaseChangeAndInduction.QuadraticCharacterInduction.ecp_iI_eq_ecp_comp, embeddingComponent_iC, embeddingComponent_mul, embeddingComponent_iE, embeddingComponent_iE]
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
theorem res_re' [IsTotallyComplex L] (χ : Hecke L) (u : RP K) {σ : L →+* ℂ} (hσ : ovE L u.1.embedding = {σ, conjugation₂ σ}) (y : ℝˣ) :
    (res χ).re u y = χ.χ (iE σ (uR y)) := by
  rw [re_eq, BaseChangeAndInduction.QuadraticCharacterInduction.res_apply]
  congr 1
  refine idele_ext_embeddingComponent (fun σ' => ?_) (by rw [BaseChangeAndInduction.QuadraticCharacterInduction.iI_snd_eq_map_incF, iE_snd_eq_one]; exact map_one _)
  rw [BaseChangeAndInduction.QuadraticCharacterInduction.ecp_iI_eq_ecp_comp, embeddingComponent_iR, embeddingComponent_iE]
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
theorem heckeChar_embedding_eq_complexComponent (χ : Hecke L) (w : CP L) (z : ℂˣ) : χ.χ (iE w.1.embedding z) = χ.co w z := by
  rw [co_eq, iE, embeddingCases_complex]
theorem chi_iE_cnj_eq_co_uC (χ : Hecke L) (w : CP L) (z : ℂˣ) : χ.χ (iE (conjugation₂ w.1.embedding) z) = χ.co w (uC z) := by
  rw [co_eq, iE, embeddingCases_conj]
theorem ex_co {n : ℕ} (π : Cusp L (Fin n)) {ω : Hecke L} (h : π.IsCC ω) (w : CP L) (A : Fin n → ℤ × ℂ)
    (hA : π.parC w = Finset.univ.val.map A) (y : ℂˣ) : (ω.co w y : ℂ) = chC (∑ i, (A i).1) (∑ i, (A i).2) y := by
  have := ((LocalHarmonicAnalysis.locAll.2.1 L n π).2 w).2.2.2 ω h y
  rw [hecke_det_complexInclusion, hA] at this
  simpa [Finset.sum_eq_multiset_sum, Multiset.map_map, Function.comp_def] using this
def sg (σ : L →+* ℂ) (w : CP L) : ℤ := if σ = w.1.embedding then 1 else -1
theorem mk_or {σ : L →+* ℂ} {w : CP L} (h : InfinitePlace.mk σ = w.1) : σ = w.1.embedding ∨ σ = conjugation₂ w.1.embedding := by
  have := InfinitePlace.mk_eq_iff.1 ((InfinitePlace.mk_embedding w.1).trans h.symm)
  rcases this with e | e
  · exact .inl e.symm
  · exact .inr (by rw [← e]; rfl)
theorem chi_iE_eq_chC_sum {n : ℕ} (π : Cusp L (Fin n)) {ω : Hecke L} (h : π.IsCC ω) {σ : L →+* ℂ} {w : CP L} (e : InfinitePlace.mk σ = w.1)
    (A : Fin n → ℤ × ℂ) (hA : π.parC w = Finset.univ.val.map A) (y : ℂˣ) :
    (ω.χ (iE σ y) : ℂ) = chC (sg σ w * ∑ i, (A i).1) (∑ i, (A i).2) y := by
  rcases mk_or e with r | r
  · rw [sg, if_pos r, r, heckeChar_embedding_eq_complexComponent, ex_co π h w A hA, one_mul]
  · have ne : σ ≠ w.1.embedding := fun q => embeddingConj_complex_ne w (by rw [← r, q])
    rw [sg, if_neg ne, r, chi_iE_cnj_eq_co_uC, ex_co π h w A hA, unitsConj_val, Loc.chC_conj _ _ y.ne_zero]
    simp
end gen
section arith
theorem complexChar_ofReal (L : ℤ) (Z : ℂ) (y : ℝˣ) : chC L Z ((y : ℝ) : ℂ) =
    ((SignType.sign (y : ℝ) : ℝ) : ℂ) ^ L * (|(y : ℝ)| : ℝ) ^ (2 * Z) := by
  have h : ((y : ℝ) : ℂ) / ‖((y : ℝ) : ℂ)‖ = ((SignType.sign (y : ℝ) : ℝ) : ℂ) := by
    rcases lt_or_gt_of_ne y.ne_zero with h | h
    · rw [sign_neg h, Complex.norm_real, Real.norm_eq_abs, abs_of_neg h]
      have : ((y : ℝ) : ℂ) ≠ 0 := by exact_mod_cast y.ne_zero
      push_cast; field_simp; simp
    · rw [sign_pos h, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h]
      have : ((y : ℝ) : ℂ) ≠ 0 := by exact_mod_cast y.ne_zero
      push_cast; field_simp; simp
  rw [chC, h, Complex.norm_real, Real.norm_eq_abs]
theorem sign_sq (y : ℝˣ) : (((SignType.sign (y : ℝ) : ℝ) : ℂ)) ^ 2 = 1 := by
  rcases lt_or_gt_of_ne y.ne_zero with h | h
  · rw [sign_neg h]; norm_num
  · rw [sign_pos h]; norm_num
theorem re_val (L : ℤ) (Z : ℂ) (E r : ℕ) (y : ℝˣ) (hE : Even ((E : ℤ) - L - r)) :
    chC L Z ((y : ℝ) : ℂ) * chR 1 0 y ^ r = chR E (2 * Z) y := by
  set ε := (((SignType.sign (y : ℝ) : ℝ) : ℂ)) with hε
  have e0 : ε ≠ 0 := fun q => by have := sign_sq y; rw [← hε, q] at this; norm_num at this
  have e1 : ε ^ L * ε ^ r = ε ^ E := by
    obtain ⟨m, hm⟩ := hE
    have : (E : ℤ) = L + r + 2 * m := by linarith
    have h2 : ε ^ (2 * m) = 1 := by rw [zpow_mul, show (ε ^ (2 : ℤ)) = 1 from by rw [zpow_ofNat]; exact sign_sq y, one_zpow]
    rw [← zpow_natCast ε E, this, zpow_add₀ e0, zpow_add₀ e0, h2, mul_one, zpow_natCast]
  rw [complexChar_ofReal, chR, chR, ← hε, Complex.cpow_zero, pow_one, mul_one]
  linear_combination ((|(y : ℝ)| : ℝ) : ℂ) ^ (2 * Z) * e1
theorem par_sum {r : ℕ} (l : Fin r → ℤ) : Even (((∑ i, ((l i).natAbs + 1) : ℕ) : ℤ) - (∑ i, l i) - r) := by
  have : (((∑ i, ((l i).natAbs + 1) : ℕ) : ℤ) - (∑ i, l i) - r) = ∑ i, (((l i).natAbs : ℤ) - l i) := by
    push_cast
    simp [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    ring
  rw [this]
  refine Finset.even_sum _ fun i _ => ?_
  rcases Int.natAbs_eq (l i) with e | e
  · rw [← e]; simp
  · refine ⟨((l i).natAbs : ℤ), ?_⟩
    nth_rw 2 [e]; ring
end arith
end TotallyRealFunctoriality.InductionCentralCharacter
end
end
section
open NumberField Filter
open scoped Classical
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace TotallyRealFunctoriality.InductionCentralCharacter
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct BaseChangeAndInduction
open BaseChangeAndInduction.QuadraticCharacterInduction (ovE mem_embeddingsAbove card_embeddingsAbove conj_mem_embeddingsAbove conj_ne_of_isTotallyComplex res embeddingsAbove_real)
open BaseChangeAndInduction.LocalBaseChange₃ (om1)
open BaseChangeAndInduction.CharacterGammaInduction (rs)
section ix
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
def pl [IsTotallyComplex L] (σ : L →+* ℂ) : CP L := ⟨InfinitePlace.mk σ, IsTotallyComplex.isComplex _⟩
theorem place_embedding [IsTotallyComplex L] (w : CP L) : pl w.1.embedding = w := Subtype.ext (InfinitePlace.mk_embedding w.1)
theorem pl_cnj_eq_pl [IsTotallyComplex L] (σ : L →+* ℂ) : pl (conjugation₂ σ) = pl σ := Subtype.ext (mk_embeddingConj σ)
theorem eq_or_eq_conj_of_place_eq [IsTotallyComplex L] {σ σ' : L →+* ℂ} (h : pl σ = pl σ') : σ' = σ ∨ σ' = conjugation₂ σ := by
  rcases InfinitePlace.mk_eq_iff.1 (congrArg Subtype.val h) with e | e
  · exact .inl e.symm
  · exact .inr e.symm
theorem conj_comp_algebraMap (σ : L →+* ℂ) : (conjugation₂ σ).comp (algebraMap K L) = conjugation₂ (σ.comp (algebraMap K L)) := rfl
theorem exists_embeddings_over_real_places [IsTotallyReal K] [IsTotallyComplex L] (h2 : Module.finrank K L = 2) :
    ∃ σ : RP K → (L →+* ℂ), (∀ u, ovE L u.1.embedding = {σ u, conjugation₂ (σ u)}) ∧ Function.Bijective fun u => pl (σ u) := by
  choose σ hσ using fun u : RP K => embeddingsAbove_real (L := L) h2 (embeddingConj_real u)
  have mem : ∀ u, σ u ∈ ovE L u.1.embedding := fun u => by rw [hσ]; exact Finset.mem_insert_self _ _
  refine ⟨σ, hσ, fun u u' e => ?_, fun w => ?_⟩
  · have c := mem_embeddingsAbove.1 (mem u)
    have c' := mem_embeddingsAbove.1 (mem u')
    rcases eq_or_eq_conj_of_place_eq e with q | q
    · exact Subtype.ext (emb_inj (.inl (by rw [← c, ← c', q])))
    · refine Subtype.ext (emb_inj (.inl ?_))
      rw [← embeddingConj_real u, ← c, ← c', q]; rfl
  · set φ := w.1.embedding
    have hr : (InfinitePlace.mk (φ.comp (algebraMap K L))).IsReal := IsTotallyReal.isReal _
    let u : RP K := ⟨_, hr⟩
    have eu : u.1.embedding = φ.comp (algebraMap K L) :=
      InfinitePlace.embedding_mk_eq_of_isReal (InfinitePlace.isReal_mk_iff.1 hr)
    have m : φ ∈ ovE L u.1.embedding := mem_embeddingsAbove.2 eu.symm
    rw [hσ, Finset.mem_insert, Finset.mem_singleton] at m
    refine ⟨u, ?_⟩
    rcases m with m | m
    · show pl (σ u) = w
      rw [← m]; exact place_embedding w
    · show pl (σ u) = w
      rw [← pl_cnj_eq_pl, ← m]; exact place_embedding w
theorem exists_embeddings_over_complex_places [IsTotallyComplex K] [IsTotallyComplex L] (h2 : Module.finrank K L = 2) :
    ∃ σ : CP K → Fin 2 → (L →+* ℂ), (∀ u, σ u 0 ≠ σ u 1) ∧ (∀ u, ovE L u.1.embedding = {σ u 0, σ u 1}) ∧
      Function.Bijective fun p : CP K × Fin 2 => pl (σ p.1 p.2) := by
  have ex : ∀ u : CP K, ∃ σ : Fin 2 → (L →+* ℂ), σ 0 ≠ σ 1 ∧ ovE L u.1.embedding = {σ 0, σ 1} := fun u => by
    obtain ⟨a, b, ab, e⟩ := Finset.card_eq_two.1 (card_embeddingsAbove (L := L) h2 u.1.embedding)
    exact ⟨![a, b], ab, e⟩
  choose σ hne hσ using ex
  have mem : ∀ u t, σ u t ∈ ovE L u.1.embedding := fun u t => by
    rw [hσ]; fin_cases t <;> simp
  have inj : ∀ u, Function.Injective (σ u) := fun u t t' e => by
    fin_cases t <;> fin_cases t' <;> first | rfl | exact absurd e (hne u) | exact absurd e.symm (hne u)
  refine ⟨σ, hne, hσ, fun ⟨u, t⟩ ⟨u', t'⟩ e => ?_, fun w => ?_⟩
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
    · have m : φ ∈ ovE L u.1.embedding := mem_embeddingsAbove.2 e
      rw [hσ, Finset.mem_insert, Finset.mem_singleton] at m
      rcases m with m | m
      · exact ⟨(u, 0), by show pl (σ u 0) = w; rw [← m]; exact place_embedding w⟩
      · exact ⟨(u, 1), by show pl (σ u 1) = w; rw [← m]; exact place_embedding w⟩
    · have m : conjugation₂ φ ∈ ovE L u.1.embedding := mem_embeddingsAbove.2 (by rw [conj_comp_algebraMap, e, embeddingConj_embeddingConj])
      rw [hσ, Finset.mem_insert, Finset.mem_singleton] at m
      rcases m with m | m
      · exact ⟨(u, 0), by show pl (σ u 0) = w; rw [← m, pl_cnj_eq_pl]; exact place_embedding w⟩
      · exact ⟨(u, 1), by show pl (σ u 1) = w; rw [← m, pl_cnj_eq_pl]; exact place_embedding w⟩
end ix
end TotallyRealFunctoriality.InductionCentralCharacter
end
end
section
open NumberField Filter
open scoped Classical
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace TotallyRealFunctoriality.InductionCentralCharacter
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct BaseChangeAndInduction
open BaseChangeAndInduction.QuadraticCharacterInduction (ovE mem_embeddingsAbove res)
open BaseChangeAndInduction.LocalBaseChange₃ (om1)
open BaseChangeAndInduction.CharacterGammaInduction (rs)
variable {k k' : Fld} [NumberField k] [NumberField k'] {s : G} {σ : k' ≃+* k'} {η : Hecke k}
theorem eta_sq (C : CycExt k k' 2 s σ η) (x) : η.χ x ^ 2 = 1 := by
  obtain ⟨χ, hker, ha⟩ := C.eta
  have hc : Continuous χ := cont_fin (N := k') inferInstance fun g hg => (hker g).2 hg
  obtain ⟨ξ, hξ, -⟩ := C.hom
  refine ha.pow hc 2 (fun g => ?_) x
  have e : ξ (g ^ 2) = 1 := by
    rw [map_pow]
    generalize ξ g = a
    revert a
    decide
  rw [← map_pow]
  exact (hker _).2 ((hξ _).1 e)
theorem quadraticChar_unitary (C : CycExt k k' 2 s σ η) : UH η := fun x => by
  have := congrArg (fun u : ℂˣ => ‖(u : ℂ)‖) (eta_sq C x)
  simp only [Units.val_pow_eq_pow_val, norm_pow, Units.val_one, norm_one] at this
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 this
theorem eta_co (C : CycExt k k' 2 s σ η) (u : CP k) (y : ℂˣ) : η.co u y = 1 := by
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (y : ℂ) (n := 2) two_pos
  have r0 : r ≠ 0 := fun e => y.ne_zero (by rw [← hr, e]; simp)
  have e : y = (Units.mk0 r r0) ^ 2 := Units.ext (by simp [hr])
  rw [e, map_pow, co_eq]
  exact eta_sq C _
theorem centralCharacter_unitary_of_unitary (b : CF k') (hb : b.f.Unitary) : UH (om1 b) := by
  have cc : b.f.IsCC (om1 b) := b.f.exists_cc.choose_spec
  obtain ⟨z, hz, hc⟩ := hb
  obtain ⟨⟨t, ht⟩, -⟩ := (heckeAbs k').2 (om1 b)
  obtain ⟨φ, p, g, q⟩ := b.f.exists_ne
  have a := mul_left_injective₀ q ((cc φ p _ g).symm.trans (hc φ p 1 g))
  have r0 : t = 0 := by
    have := ht (aI 1)
    rw [a, ideleNorm_archimedeanScalar, ← Real.exp_mul, Complex.norm_exp] at this
    simpa [hz, dK_pos.ne'] using this.symm
  intro x
  rw [ht, r0, Real.rpow_zero]
theorem datumCentralCharacter_unitary (C : CycExt k k' 2 s σ η) (b : CF k') (hb : b.f.Unitary) : UH (datumCentralCharacter₂ C.le η b) := fun x => by
  have e : (datumCentralCharacter₂ C.le η b).χ x = (om1 b).χ (letI := (incl C.le).toAlgebra; BaseChangeAndInduction.QuadraticCharacterInduction.iI k k' x) * η.χ x ^ (b.rk : ℤ) := rfl
  rw [e, Units.val_mul, norm_mul, centralCharacter_unitary_of_unitary b hb, one_mul, Units.val_zpow_eq_zpow_val, norm_zpow, quadraticChar_unitary C, one_zpow]
theorem datumCentralCharacter_complexComponent (C : CycExt k k' 2 s σ η) (b : CF k') (u : CP k) {σ₁ σ₂ : k' →+* ℂ} (h12 : σ₁ ≠ σ₂)
    (hσ : (letI := (incl C.le).toAlgebra; ovE k' u.1.embedding) = {σ₁, σ₂}) (y : ℂˣ) :
    (datumCentralCharacter₂ C.le η b).co u y = (om1 b).χ (iE σ₁ y) * (om1 b).χ (iE σ₂ y) := by
  letI := (incl C.le).toAlgebra
  have e : (datumCentralCharacter₂ C.le η b).co u y = (res (om1 b)).co u y * η.co u y ^ (b.rk : ℤ) := rfl
  rw [e, eta_co C, one_zpow, mul_one, res_co' (om1 b) u h12 hσ]
theorem datumCentralCharacter_realComponent (C : CycExt k k' 2 s σ η) [IsTotallyComplex k'] (b : CF k') (u : RP k) {σ₁ : k' →+* ℂ}
    (hσ : (letI := (incl C.le).toAlgebra; ovE k' u.1.embedding) = {σ₁, conjugation₂ σ₁}) (y : ℝˣ) :
    ((datumCentralCharacter₂ C.le η b).re u y : ℂ) = ((om1 b).χ (iE σ₁ (uR y)) : ℂ) * chR 1 0 y ^ b.rk := by
  letI := (incl C.le).toAlgebra
  have e : (datumCentralCharacter₂ C.le η b).re u y = (res (om1 b)).re u y * η.re u y ^ (b.rk : ℤ) := rfl
  rw [e, res_re' (om1 b) u hσ, Units.val_mul, Units.val_zpow_eq_zpow_val, BaseChangeAndInduction.QuadraticCharacterInduction.eta_re C, zpow_natCast]
theorem datumCentralCharacter_complexComponent_of_parC (C : CycExt k k' 2 s σ η) [IsTotallyComplex k'] (b : CF k') (A : CP k' → Fin b.rk → ℤ × ℂ)
    (hA : ∀ w, b.f.parC w = Finset.univ.val.map (A w)) (u : CP k) (τ : Fin 2 → (k' →+* ℂ)) (h01 : τ 0 ≠ τ 1)
    (hτ : (letI := (incl C.le).toAlgebra; ovE k' u.1.embedding) = {τ 0, τ 1}) {N : ℕ} (e : Fin N ≃ Fin 2 × Fin b.rk) (y : ℂˣ) :
    ((datumCentralCharacter₂ C.le η b).co u y : ℂ) = chC (∑ a, sg (τ (e a).1) (pl (τ (e a).1)) * (A (pl (τ (e a).1)) (e a).2).1)
      (∑ a, (A (pl (τ (e a).1)) (e a).2).2) y := by
  have cc : b.f.IsCC (om1 b) := b.f.exists_cc.choose_spec
  have s1 := Equiv.sum_comp e fun p : Fin 2 × Fin b.rk => sg (τ p.1) (pl (τ p.1)) * (A (pl (τ p.1)) p.2).1
  have s2 := Equiv.sum_comp e fun p : Fin 2 × Fin b.rk => (A (pl (τ p.1)) p.2).2
  have t1 : ∑ p : Fin 2 × Fin b.rk, sg (τ p.1) (pl (τ p.1)) * (A (pl (τ p.1)) p.2).1 =
      sg (τ 0) (pl (τ 0)) * ∑ i, (A (pl (τ 0)) i).1 + sg (τ 1) (pl (τ 1)) * ∑ i, (A (pl (τ 1)) i).1 := by
    rw [Fintype.sum_prod_type, Fin.sum_univ_two, Finset.mul_sum, Finset.mul_sum]
  have t2 : ∑ p : Fin 2 × Fin b.rk, (A (pl (τ p.1)) p.2).2 = ∑ i, (A (pl (τ 0)) i).2 + ∑ i, (A (pl (τ 1)) i).2 := by
    rw [Fintype.sum_prod_type, Fin.sum_univ_two]
  rw [s1, s2, t1, t2, datumCentralCharacter_complexComponent C b u h01 hτ y, Units.val_mul, chi_iE_eq_chC_sum b.f cc (w := pl (τ 0)) rfl _ (hA _),
    chi_iE_eq_chC_sum b.f cc (w := pl (τ 1)) rfl _ (hA _), Loc.chC_mul _ _ _ _ y.ne_zero]
theorem datumCentralCharacter_realComponent_of_parC (C : CycExt k k' 2 s σ η) [IsTotallyComplex k'] (b : CF k') (A : CP k' → Fin b.rk → ℤ × ℂ)
    (hA : ∀ w, b.f.parC w = Finset.univ.val.map (A w)) (u : RP k) (τ : k' →+* ℂ)
    (hτ : (letI := (incl C.le).toAlgebra; ovE k' u.1.embedding) = {τ, conjugation₂ τ}) (y : ℝˣ) :
    ((datumCentralCharacter₂ C.le η b).re u y : ℂ) = chR (∑ i, (((A (pl τ) i).1).natAbs + 1)) (2 * ∑ i, (A (pl τ) i).2) y := by
  have cc : b.f.IsCC (om1 b) := b.f.exists_cc.choose_spec
  rw [datumCentralCharacter_realComponent C b u hτ y, chi_iE_eq_chC_sum b.f cc (w := pl τ) rfl _ (hA _), coe_uR]
  refine re_val _ _ _ _ y ?_
  have p := par_sum fun i => (A (pl τ) i).1
  rw [sg]
  split_ifs
  · simpa using p
  · have : (((∑ i, (((A (pl τ) i).1).natAbs + 1) : ℕ) : ℤ) - (-1 * ∑ i, (A (pl τ) i).1) - (b.rk : ℤ)) =
        (((∑ i, (((A (pl τ) i).1).natAbs + 1) : ℕ) : ℤ) - (∑ i, (A (pl τ) i).1) - (b.rk : ℤ)) + 2 * ∑ i, (A (pl τ) i).1 := by ring
    rw [this]
    exact p.add (even_two_mul _)
end TotallyRealFunctoriality.InductionCentralCharacter
end
end
