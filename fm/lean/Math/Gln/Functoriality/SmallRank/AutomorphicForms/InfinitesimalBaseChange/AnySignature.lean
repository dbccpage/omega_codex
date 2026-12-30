import Gln.Functoriality.SmallRank.AutomorphicForms.TotallyRealFunctoriality.SignCharacter
import Gln.Functoriality.SmallRank.AutomorphicForms.InfinitesimalBaseChange.CMExtension
import Gln.Functoriality.SmallRank.AutomorphicForms.InfinitesimalBaseChange.Statement
section
open NumberField Filter Complex Polynomial
open scoped Classical
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace UnitaryWhittaker.Im
open AutomorphicRepresentationsGL hiding WBC
open CharactersWithLocalConditions AutomorphicTensorProduct BaseChangeAndInduction BaseChangeAndInduction.Ar AutomorphicTensorProduct.ComplexGammaQuotient UnitaryWhittaker.GammaQuotientDivisor TotallyRealFunctoriality.T3 InfinitePlace
open ComplexEmbedding (conjugate)
variable {k k' : Fld} [NumberField k] [NumberField k']
theorem ind_all {n : ℕ} (π : Cusp k (Fin n)) : ∃ d : TotallyRealFunctoriality.Ba.InducedArchimedeanData k n, RankinSelbergTheory.Ind π d.e d.u d.l d.z ∧
    (∀ w : RP k, Finset.univ.val.map (d.u w) = π.inf w.1.embedding) ∧ ∀ w : CP k, CharacterMultisetAt d.l d.z w = π.parC w := by
  have hr : ∀ w : RP k, ∃ (e : Fin n → ℕ) (u : Fin n → ℂ), (∃ P ≤ Submodule.span ℂ (principalSeriesKFinite fun i => chR (e i) (u i)),
      IsGK P ∧ Maps (jR w) P π.1) ∧ Finset.univ.val.map u = π.inf w.1.embedding := fun w => by
    obtain ⟨β, a, ε, a0, -, he, m⟩ := (LocalHarmonicAnalysis.parR_iff π w _).2 rfl
    have hs : ∀ i, ∃ e : ℕ, realInducingCharacter β a ε i = chR e ((fun x : ℤ × ℂ => x.2 + (x.1 : ℂ) / 2) (ArchimedeanBaseChange.WW β a (fun _ => true) i)) := fun i => by
      rcases hh : a (β.blk i) with ⟨c | c, x⟩
      · exact ⟨c.1.toNat, by simp [realInducingCharacter, ArchimedeanBaseChange.WW, hh]⟩
      · by_cases hb : ∃ b, i < b ∧ β.blk b = β.blk i
        · exact ⟨(c.1 : ℕ) + 1 + ε (β.blk i), by simp [realInducingCharacter, ArchimedeanBaseChange.WW, hh, hb]⟩
        · refine ⟨ε (β.blk i), ?_⟩
          simp only [realInducingCharacter, ArchimedeanBaseChange.WW, hh, if_neg hb]
          simp [hb, sub_eq_add_neg, neg_div]
    choose e h using hs
    set u : Fin n → ℂ := fun i => (fun x : ℤ × ℂ => x.2 + (x.1 : ℂ) / 2) (ArchimedeanBaseChange.WW β a (fun _ => true) i) with hu
    have t : (fun i => chR (e i) (u i)) = realInducingCharacter β a ε := funext fun i => (h i).symm
    refine ⟨e, u, ⟨realStandardModule β a ε, ?_, Loc.realStandardModule_eq_span β a ε ▸ Loc.isLieKModule_span_standard, m⟩, ?_⟩
    · rw [t]
      exact Submodule.span_mono fun f hf => hf.1
    · have e1 : π.inf w.1.embedding = pz (restrictRealParameterToComplex (π.parR w)) := by
        rw [infChar_eq_pPart_param, embeddingParam_eq_embeddingCases, embeddingCases_real]
      rw [e1, he, ← ArchimedeanBaseChange.map_WW_eq_resRC (fun _ => true) a0, pz, Multiset.map_map]
      rfl
  choose e u hr hm using hr
  have LI := LocalHarmonicAnalysis.locAll.2.1
  have h := fun w => (((LI k n π).2 w).1 (π.parC w)).2 rfl
  choose A _ hA hM using h
  exact ⟨⟨e, u, fun w i => (A w i).1, fun w i => (A w i).2⟩, ⟨hr, fun w => ⟨_, le_rfl, Loc.isGK_span_prin, hM w⟩⟩, hm,
    fun w => by rw [hA w]; rfl⟩
theorem ind_heckeCharacter (χ : Hecke k) (b : RP k → Bool) (t : RP k → ℝ) (L : CP k → ℤ) (z : CP k → ℂ)
    (h : ∀ w (y : ℝˣ), (χ.re w y : ℂ) = chR (b w).toNat (t w * Complex.I) y)
    (hc : ∀ w (y : ℂˣ), (χ.co w y : ℂ) = chC (L w) (z w) y) :
    RankinSelbergTheory.Ind χ.cusp (fun w _ => (b w).toNat) (fun w _ => t w * Complex.I) (fun w _ => L w) (fun w _ => z w) := by
  have LI := LocalHarmonicAnalysis.locAll.2.1
  refine ⟨fun w => ?_, fun w => ?_⟩
  · obtain ⟨β, a, ε, -, -, he, hM⟩ := (((LI k 1 χ.cusp).1 w).1 _).2 rfl
    have p := Hecke.parR_cusp LI χ w (b w) (t w) 0 fun y => by simpa using h w y
    rw [p] at he
    have ha : ∀ i, a i = (.inl (b w, t w), 0) := fun i => by
      have : a i ∈ Finset.univ.val.map a := Multiset.mem_map_of_mem _ (Finset.mem_univ i)
      rw [← he] at this
      exact Multiset.mem_singleton.1 this
    have hs : realInducingCharacter β a ε = fun _ => chR (b w).toNat (t w * Complex.I) := by
      funext i; simp [realInducingCharacter, ha]
    have hst : realStandardModule β a ε = Submodule.span ℂ (principalSeriesKFinite fun _ : Fin 1 => chR (b w).toNat (t w * Complex.I)) := by
      unfold realStandardModule
      rw [hs]
      congr 1
      ext f
      exact ⟨(·.1), fun hf => ⟨hf, fun x y _ _ l => absurd l (by simp [Subsingleton.elim x y])⟩⟩
    exact ⟨_, le_rfl, Loc.isGK_span_prin, hst ▸ hM⟩
  · obtain ⟨A, -, hA, hM⟩ := (((LI k 1 χ.cusp).2 w).1 _).2 rfl
    have e1 : χ.cusp.parC w = {(L w, z w)} := Hecke.complexParam_cusp_eq LI χ w _ _ (hc w)
    have e2 : A 0 = (L w, z w) := by
      have : (Finset.univ.val.map A : Multiset (ℤ × ℂ)) = {A 0} := by simp [Finset.univ_unique]
      rw [e1, this] at hA
      exact (Multiset.singleton_inj.1 hA).symm
    have eA : (fun i => chC (A i).1 (A i).2) = fun _ : Fin 1 => chC (L w) (z w) := funext fun i => by
      rw [Subsingleton.elim i 0, e2]
    exact ⟨_, le_rfl, Loc.isGK_span_prin, eA ▸ hM⟩
theorem co_of_inf {K : Type} [Field K] [NumberField K] (χ : Hecke K) (e : RP K → ℕ) (u : RP K → ℂ) (l : CP K → ℤ) (z : CP K → ℂ)
    (h : ArchimedeanWhittakerTheory.HasHeckeInfinityType χ e u l z) (w : CP K) (y : ℂˣ) : (χ.co w y : ℂ) = chC (l w) (z w) y := by
  have := h (1, Pi.mulSingle w y)
  have e1 : (χ.co w y : ℂ) = (χ.χ ((1, Pi.mulSingle w y), 1) : ℂ) := rfl
  rw [e1, this, Finset.prod_eq_single w (fun w' _ hw => by simp [Pi.mulSingle_eq_of_ne hw, chC]) (by simp)]
  simp [chR]
theorem co_hmul (a b : Hecke k) (w : CP k) (y : ℂˣ) : ((a.hmul b).co w y : ℂ) = a.co w y * b.co w y := by
  simp [Hecke.co, Hecke.hmul]
theorem eta_co {s : G} {σ : k' ≃+* k'} {η : Hecke k} (C : CycExt k k' 2 s σ η) (j : ℕ) (w : CP k) (y : ℂˣ) :
    ((η.pow j).co w y : ℂ) = 1 := by
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (y : ℂ) (n := 2) two_pos
  have r0 : r ≠ 0 := fun h => y.ne_zero (by rw [← hr, h]; simp)
  have e : y = Units.mk0 r r0 ^ 2 := Units.ext (by simpa using hr.symm)
  have h2 : (η.co w (Units.mk0 r r0)) ^ 2 = 1 := BaseChangeAndInduction.Ar.eta_pow C Nat.prime_two _
  have e2 : (η.pow j).co w y = (η.co w y) ^ (j : ℤ) := by simp [Hecke.co, Hecke.pow]
  rw [e2, e, map_pow, h2]
  simp
theorem complexComponent_heckeCharCompNorm_refl (χ : Hecke k) (v : CP k) (l : ℤ) (t : ℂ) (h : ∀ y : ℂˣ, (χ.co v y : ℂ) = chC l t y) (y : ℂˣ) :
    ((LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm (le_refl k) χ).co v y : ℂ) = chC l t y := by
  have LI := LocalHarmonicAnalysis.locAll.2.1
  obtain ⟨l', t', e, hx⟩ := (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm (le_refl k) χ).exists_complexParam_cusp LI v
  have p1 : χ.cusp.parC v = {(l, t)} := Hecke.complexParam_cusp_eq LI χ v _ _ h
  have p2 : (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm (le_refl k) χ).cusp.parC v = χ.cusp.parC v := by
    rw [← embeddingParam_embedding₂, ← embeddingParam_embedding₂]
    let _ := (incl (le_refl k)).toAlgebra
    show (χ.nm k).cusp.parameterAtEmbedding _ = _
    rw [Hecke.hecke_norm_embeddingParam LI]
    rfl
  rw [p2, p1] at e
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Multiset.singleton_inj.1 e)
  exact hx y
def vp (h : k ≤ k') (w : CP k') : RP k ⊕ CP k :=
  if hh : (w.1.comap (incl h)).IsReal then .inl ⟨_, hh⟩ else .inr ⟨_, not_isReal_iff_isComplex.1 hh⟩
theorem mk_res (h : k ≤ k') (w : CP k') : InfinitePlace.mk (w.1.embedding.comp (incl h)) = w.1.comap (incl h) := by
  conv_rhs => rw [← w.1.mk_embedding, InfinitePlace.comap_mk]
theorem comap_eq_of_vp_eq_inl {h : k ≤ k'} {w : CP k'} {v : RP k} (e : vp h w = .inl v) : w.1.comap (incl h) = v.1 := by
  unfold vp at e
  split_ifs at e with hh
  exact congrArg Subtype.val (Sum.inl.inj e)
theorem comap_eq_of_vp_eq_inr {h : k ≤ k'} {w : CP k'} {v : CP k} (e : vp h w = .inr v) : w.1.comap (incl h) = v.1 := by
  unfold vp at e
  split_ifs at e with hh
  exact congrArg Subtype.val (Sum.inr.inj e)
def aw (h : k ≤ k') (L : ℤ) (w : CP k') : ℤ :=
  match vp h w with
  | .inl _ => 0
  | .inr v => if w.1.embedding.comp (incl h) = v.1.embedding then L else -L
theorem parE_heckeCharacter_of_complexPlace (χ : Hecke k) (v : CP k) (ψ : k →+* ℂ) (hm : InfinitePlace.mk ψ = v.1) (l : ℤ) (t : ℂ)
    (h : ∀ y : ℂˣ, (χ.co v y : ℂ) = chC l t y) :
    χ.cusp.parameterAtEmbedding ψ = {(if ψ = v.1.embedding then l else -l, t)} := by
  have LI := LocalHarmonicAnalysis.locAll.2.1
  rw [embeddingParam_eq_ite₂ _ _ v hm, Hecke.complexParam_cusp_eq LI χ v _ _ h]
  split_ifs <;> simp [negateWeights₃]
theorem parE_eq_resRC_parR {n : ℕ} (π : Cusp k (Fin n)) (ψ : k →+* ℂ) (v : RP k) (hm : InfinitePlace.mk ψ = v.1) :
    π.parameterAtEmbedding ψ = restrictRealParameterToComplex (π.parR v) := by
  have hr : (InfinitePlace.mk ψ).IsReal := hm ▸ v.2
  unfold Cusp.parameterAtEmbedding
  rw [dif_pos hr]
  congr 2
  exact Subtype.ext hm
theorem parC_heckeCharCompNorm (h : k ≤ k') (χ : Hecke k) (L : ℤ) (t : RP k ⊕ CP k → ℝ)
    (hr : ∀ v (y : ℝˣ), (χ.re v y : ℂ) = chR 0 (t (.inl v) * Complex.I) y)
    (hc : ∀ v (y : ℂˣ), (χ.co v y : ℂ) = chC (2 * L) (t (.inr v) * Complex.I) y) (w : CP k') :
    (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm h χ).cusp.parC w = {(2 * aw h L w, t (vp h w) * Complex.I)} := by
  have LI := LocalHarmonicAnalysis.locAll.2.1
  rw [← embeddingParam_embedding₂]
  let _ := (incl h).toAlgebra
  show (χ.nm k').cusp.parameterAtEmbedding _ = _
  rw [Hecke.hecke_norm_embeddingParam LI]
  show χ.cusp.parameterAtEmbedding (w.1.embedding.comp (incl h)) = _
  rcases e : vp h w with v | v
  · rw [parE_eq_resRC_parR _ _ v ((mk_res h w).trans (comap_eq_of_vp_eq_inl e)), Hecke.parR_cusp LI χ v false (t (.inl v)) 0 fun y => by simpa using hr v y]
    simp [restrictRealParameterToComplex, aw, e]
  · rw [parE_heckeCharacter_of_complexPlace χ v _ ((mk_res h w).trans (comap_eq_of_vp_eq_inr e)) _ _ (hc v)]
    simp only [aw, e]
    split_ifs <;> simp
end UnitaryWhittaker.Im
end
end
section
open NumberField Filter Complex Polynomial
open scoped Classical
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace UnitaryWhittaker.Im
open AutomorphicRepresentationsGL hiding WBC
open CharactersWithLocalConditions AutomorphicTensorProduct BaseChangeAndInduction BaseChangeAndInduction.Ar AutomorphicTensorProduct.ComplexGammaQuotient UnitaryWhittaker.GammaQuotientDivisor TotallyRealFunctoriality.T3 InfinitePlace
variable {k k' : Fld} [NumberField k] [NumberField k']
theorem euler2 (gl : Glob) (h : k ≤ k') (η : Hecke k) {A : Isob k} {A' : Isob k'} (uA' : AutomorphicTensorProduct.Unit A')
    (ut : ∀ j : A × Bool, (j.1.1.f.tw (η.pow j.2.toNat)).Unitary) (hW : IsWeakAutomorphicInduction h A' (twistOrbitSum η 2 A)) :
    ∀ᶠ v in cofinite, ∏ i : A', (pr1 h i.1 (uA' _ (Multiset.coe_mem))).eul v =
      ∏ j : A × Bool, (pr1 (le_refl k) (cf (j.1.1.f.tw (η.pow j.2.toNat)) j.1.1.2) (ut j)).eul v := by
  filter_upwards [hW] with v hv
  have e2 : ∀ X Z : Multiset ℂ, eulerPolynomial₂ (X + Z) = eulerPolynomial₂ X * eulerPolynomial₂ Z := fun X Z => by
    simp only [eulerPolynomial₂, Multiset.map_add, Multiset.prod_add]
  have R : ∏ j : A × Bool, (pr1 (le_refl k) (cf (j.1.1.f.tw (η.pow j.2.toNat)) j.1.1.2) (ut j)).eul v =
      (A.map fun a => ∏ b : Bool, eulerPolynomial₂ (sat ((a.f.tw (η.pow b.toNat)).loc v))).prod := by
    rw [← prod_tt, Fintype.prod_prod_type]
    exact Finset.prod_congr rfl fun a _ => Finset.prod_congr rfl fun b _ => pair_one_euler_refl gl _ _ _
  have R' : ∏ i : A', (pr1 h i.1 (uA' _ (Multiset.coe_mem))).eul v =
      (A'.map fun a => ∏ w ∈ ov h v, expand ℂ (fd h w) (eulerPolynomial₂ (sat (a.f.loc w)))).prod := by
    rw [← prod_tt]
    exact Finset.prod_congr rfl fun a _ => pair_one_euler_eq_prod_expand gl _ _ _ _
  rw [R, R', mprod_comm]
  have L : ∀ x ∈ ov h v, (A'.map fun a => expand ℂ (fd h x) (eulerPolynomial₂ (sat (a.f.loc x)))).prod =
      expand ℂ (fd h x) (eulerPolynomial₂ (satI A' x)) := fun x _ => by
    rw [satI, eul_b, map_multiset_prod, Multiset.map_map]
    rfl
  rw [Finset.prod_congr rfl L, ← finprod_mem_coe_finset]
  simp only [Finset.mem_coe, BaseChangeAndInduction.mem_placesOver₆]
  have o : satI (twistOrbitSum η 2 A) v = (A.bind fun a => sat ((a.f.tw (η.pow (0 : ℕ))).loc v)) +
      A.bind fun a => sat ((a.f.tw (η.pow (1 : ℕ))).loc v) := by
    simp [twistOrbitSum, twI, Finset.sum_range_succ, satI, Multiset.bind_map]
  refine hv.symm.trans ?_
  rw [o, e2, eul_b, eul_b, ← Multiset.prod_map_mul]
  refine congrArg Multiset.prod (Multiset.map_congr rfl fun a _ => ?_)
  simp [mul_comm]
theorem gammaQuotient_eq_prod_real_mul_prod_complex (M : TotallyRealFunctoriality.MbX) {K : Fld} [NumberField K] {n : ℕ} (π : Cusp K (Fin n)) (hn : 0 < n)
    (u : π.Unitary) {e : RP K → Fin n → ℕ} {uu : RP K → Fin n → ℂ} {l : CP K → Fin n → ℤ} {z : CP K → Fin n → ℂ}
    (hI : RankinSelbergTheory.Ind π e uu l z) (χ : Cusp K (Fin 1)) (uχ : χ.Unitary) (e0 : RP K → ℕ) (t : RP K → ℂ) (l0 : CP K → ℤ) (z0 : CP K → ℂ)
    (hχ : RankinSelbergTheory.Ind χ (fun w _ => e0 w) (fun w _ => t w) (fun w _ => l0 w) (fun w _ => z0 w)) {x y : ℂ → ℂ} (h : RankinSelbergTheory.Gam π χ x y) :
    MeromorphicEq (fun s => x s / y s) fun s => (∏ w, ∏ i, BaseChangeAndInduction.gR (e w i + e0 w) (uu w i + t w) s) *
      ∏ w, ∏ i, BaseChangeAndInduction.gC (l w i + l0 w) (z w i + z0 w) s := by
  have hs := M K n 1 π χ e uu l z _ _ _ _ x y hn one_pos u uχ hI hχ h
  refine hs.trans (MeromorphicEq.of_eq fun s => ?_)
  simp only [TotallyRealFunctoriality.gP, Fin.prod_univ_one]
def ShiftedComplexParameters₂ (h : k ≤ k') (L : ℤ) (t : RP k ⊕ CP k → ℝ) (a : CF k') : Multiset (ℤ × ℂ) :=
  ∑ w, (a.f.parC w).map fun c => (c.1 + 2 * aw h L w, c.2 + t (vp h w) * Complex.I)
def ShiftedRealExponents₂ {n : ℕ} (u : RP k → Fin n → ℂ) (t : RP k ⊕ CP k → ℝ) : Multiset (ℤ × ℂ) :=
  ∑ v, Finset.univ.val.map fun i => ((0 : ℤ), u v i + t (.inl v) * Complex.I)
def ShiftedComplexParameters₃ (X : CP k → Multiset (ℤ × ℂ)) (L : ℤ) (t : RP k ⊕ CP k → ℝ) : Multiset (ℤ × ℂ) :=
  ∑ v, (X v).map fun c => (c.1 + 2 * L, c.2 + t (.inr v) * Complex.I)
def GammaFactorConstant {n : ℕ} (l : CP k → Fin n → ℤ) (L : ℤ) : ℂ :=
  (∏ _w : RP k, ∏ _i : Fin n, Complex.I) * (∏ w, ∏ i, Complex.I ^ (l w i + 2 * L).natAbs) ^ 2
theorem Kc_ne_zero {n : ℕ} (l : CP k → Fin n → ℤ) (L : ℤ) : GammaFactorConstant l L ≠ 0 :=
  mul_ne_zero (Finset.prod_ne_zero_iff.2 fun _ _ => Finset.prod_ne_zero_iff.2 fun _ _ => Complex.I_ne_zero)
    (pow_ne_zero _ (Finset.prod_ne_zero_iff.2 fun _ _ => Finset.prod_ne_zero_iff.2 fun _ _ => pow_ne_zero _ Complex.I_ne_zero))
theorem prod_gC_eq_mul_gR {n : ℕ} (l : CP k → Fin n → ℤ) (z : CP k → Fin n → ℂ) (L : ℤ) (t : RP k ⊕ CP k → ℝ) (s : ℂ) :
    (∏ w, ∏ i, BaseChangeAndInduction.gC (l w i + 2 * L) (z w i + t (.inr w) * Complex.I) s) =
      (∏ w, ∏ i, Complex.I ^ (l w i + 2 * L).natAbs) * Ar.gR (ShiftedComplexParameters₃ (CharacterMultisetAt l z) L t) s := by
  rw [ShiftedComplexParameters₃, gR_sum]
  simp only [CharacterMultisetAt, Multiset.map_map, Function.comp, gR_map_eq_prod]
  simp only [BaseChangeAndInduction.gC, mul_div_assoc, Finset.prod_mul_distrib]
theorem rho_prod {n : ℕ} (e : RP k → Fin n → ℕ) (u : RP k → Fin n → ℂ) (l : CP k → Fin n → ℤ) (z : CP k → Fin n → ℂ)
    (L : ℤ) (t : RP k ⊕ CP k → ℝ) (s : ℂ) :
    (∏ b : Bool, ((∏ w, ∏ i, BaseChangeAndInduction.gR (e w i + b.toNat) (u w i + t (.inl w) * Complex.I) s) *
      ∏ w, ∏ i, BaseChangeAndInduction.gC (l w i + 2 * L) (z w i + t (.inr w) * Complex.I) s)) =
      GammaFactorConstant l L * Ar.gR (ShiftedRealExponents₂ u t + ShiftedComplexParameters₃ (CharacterMultisetAt l z) L t + ShiftedComplexParameters₃ (CharacterMultisetAt l z) L t) s := by
  rw [Finset.prod_mul_distrib, prod_gR_duplication e (fun w i => u w i + t (.inl w) * Complex.I) s, prod_gC_eq_mul_gR, gammaQuotient_add, gammaQuotient_add]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_bool, GammaFactorConstant, ShiftedRealExponents₂]
  ring
end UnitaryWhittaker.Im
end
end
section
open NumberField Filter Complex Polynomial
open scoped Classical
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace UnitaryWhittaker.Im
open AutomorphicRepresentationsGL hiding WBC
open CharactersWithLocalConditions AutomorphicTensorProduct BaseChangeAndInduction BaseChangeAndInduction.Ar AutomorphicTensorProduct.ComplexGammaQuotient UnitaryWhittaker.GammaQuotientDivisor TotallyRealFunctoriality.T3 InfinitePlace
variable {k k' : Fld} [NumberField k] [NumberField k']
def GammaDataOverBase (d : ∀ ρ : CF k, TotallyRealFunctoriality.Ba.InducedArchimedeanData k ρ.rk) (L : ℤ) (t : RP k ⊕ CP k → ℝ) (ρ : CF k) : Multiset (ℤ × ℂ) :=
  ShiftedRealExponents₂ (d ρ).u t + ShiftedComplexParameters₃ (CharacterMultisetAt (d ρ).l (d ρ).z) L t + ShiftedComplexParameters₃ (CharacterMultisetAt (d ρ).l (d ρ).z) L t
theorem id2 (M : TotallyRealFunctoriality.MbX) [IsTotallyComplex k'] {s : G} {σ : k' ≃+* k'} {η : Hecke k} (C : CycExt k k' 2 s σ η)
    {A : Isob k} {A' : Isob k'} (uA : AutomorphicTensorProduct.Unit A) (uA' : AutomorphicTensorProduct.Unit A') (W : WBC C.le A A')
    (d : ∀ ρ : CF k, TotallyRealFunctoriality.Ba.InducedArchimedeanData k ρ.rk) (hd : ∀ ρ : CF k, RankinSelbergTheory.Ind ρ.f (d ρ).e (d ρ).u (d ρ).l (d ρ).z) (L : ℤ)
    (t : RP k ⊕ CP k → ℝ) (χ : Hecke k) (hU : UH χ)
    (hr : ∀ v (y : ℝˣ), (χ.re v y : ℂ) = chR 0 (t (.inl v) * Complex.I) y)
    (hc : ∀ v (y : ℂˣ), (χ.co v y : ℂ) = chC (2 * L) (t (.inr v) * Complex.I) y) :
    ∃ D : ℂ, D ≠ 0 ∧ MeromorphicEq (Ar.gR (A'.bind (ShiftedComplexParameters₂ C.le L t))) fun s => D * Ar.gR (A.bind (GammaDataOverBase d L t)) s := by
  have gl := BaseChangeAndInduction.Main.glob
  have FE := RankinSelbergTheory.Main.fe
  have LI := LocalHarmonicAnalysis.locAll.2.1
  obtain ⟨-, -, -, -, hwai⟩ := (BaseChangeAndInduction.Main.p1 k k' 2 s σ η C Nat.prime_two _ _ _ _ uA uA uA' uA').1 W
  have uH : ∀ b : Bool, (η.pow b.toNat).cusp.Unitary := fun b => BaseChangeAndInduction.Ar.unitary_cyclicChar_pow C Nat.prime_two b.toNat
  have ut : ∀ j : A.ToType × Bool, (j.1.1.f.tw (η.pow j.2.toNat)).Unitary := fun j => (uA _ Multiset.coe_mem).tw (uH j.2)
  obtain ⟨c, hc0, -, -, hinf⟩ := BaseChangeAndInduction.Main.gammaComparisonOverExtensions_holds k A'.ToType (A.ToType × Bool) (fun i => pr1 C.le i.1 (uA' _ Multiset.coe_mem))
    (fun j => pr1 (le_refl k) (cf (j.1.1.f.tw (η.pow j.2.toNat)) j.1.1.2) (ut j)) (euler2 gl C.le η uA' ut hwai)
  have uχ : χ.cusp.Unitary := (Hecke.unitary_iff χ).2 hU
  have exT := fun i : A'.ToType => gam_ex FE i.1 (uA' _ Multiset.coe_mem) (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm C.le χ) (LocalCoefficients.BaseChangeRankOne.unitary_heckeCharCompNorm C.le uχ)
  choose x y hxy using exT
  set χ₀ := LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm (le_refl k) χ with hχ₀
  have u0 : χ₀.cusp.Unitary := LocalCoefficients.BaseChangeRankOne.unitary_heckeCharCompNorm (le_refl k) uχ
  have u1 : ∀ b : Bool, (χ₀.hmul (η.pow b.toNat)).cusp.Unitary := fun b => by rw [← Hecke.cusp_tw]; exact u0.tw (uH b)
  have ex : ∀ j : A.ToType × Bool, ∃ x' y' : ℂ → ℂ, RankinSelbergTheory.Gam j.1.1.f (χ₀.hmul (η.pow j.2.toNat)).cusp x' y' := fun j => by
    have uρ := uA _ (Multiset.coe_mem (x := j.1))
    obtain ⟨a₀, b₀, h⟩ := FE k _ 1 j.1.1.f _ j.1.1.2 one_pos uρ (u1 j.2)
    exact ⟨a₀, b₀, h _ _ uρ (u1 j.2) (RankinSelbergTheory.WhittakerModels.same_self _) (RankinSelbergTheory.WhittakerModels.same_self _)⟩
  choose x' y' hxy' using ex
  have idn := hinf χ x y x' y' hU (fun i => hxy i) (fun j => by
    show RankinSelbergTheory.Gam (j.1.1.f.tw (η.pow j.2.toNat)) ((Hecke.one k).cusp.tw χ₀) (x' j) (y' j)
    rw [Hecke.one_cusp_twist]
    exact gam_tw' gl j.1.1.2 one_pos _ (by rw [Hecke.cusp_tw]; exact hxy' j))
  have gT : ∀ i : A'.ToType, ∃ D : ℂ, D ≠ 0 ∧ MeromorphicEq (fun s => x i s / y i s) fun s => D * Ar.gR (ShiftedComplexParameters₂ C.le L t i.1) s := fun i => by
    obtain ⟨Aa, hAa, eAa⟩ := ex_ind LI i.1.f
    have hX : CharacterMultisetAt (fun w j => (Aa w j).1) (fun w j => (Aa w j).2) = fun w => i.1.f.parC w := funext fun w => by rw [eAa w]; rfl
    obtain ⟨D, hD, e⟩ := exists_gammaQuotient_eq_mul_gR M i.1.f i.1.2 (uA' _ Multiset.coe_mem) hAa (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm C.le χ).cusp (LocalCoefficients.BaseChangeRankOne.unitary_heckeCharCompNorm C.le uχ)
      (fun w => (2 * aw C.le L w, t (vp C.le w) * Complex.I)) (parC_heckeCharCompNorm C.le χ L t hr hc)
      (by have := hxy i; rwa [Hecke.one_cusp_twist] at this)
    simp only [hX] at e
    exact ⟨D, hD, e⟩
  choose D1 hD1 e1 using gT
  have hInd : ∀ b : Bool, RankinSelbergTheory.Ind (χ₀.hmul (η.pow b.toNat)).cusp (fun _ _ => b.toNat) (fun w _ => t (.inl w) * Complex.I)
      (fun _ _ => 2 * L) (fun w _ => t (.inr w) * Complex.I) := fun b =>
    ind_heckeCharacter _ (fun _ => b) (fun w => t (.inl w)) (fun _ => 2 * L) (fun w => t (.inr w) * Complex.I)
      (fun w y => by rw [re_hmul, realComponent_heckeCharCompNorm_refl χ w _ (hr w) y, re_eta C b w y, chR_mul])
      (fun w y => by rw [co_hmul, complexComponent_heckeCharCompNorm_refl χ w _ _ (hc w) y, eta_co C _ w y, mul_one])
  have e2 := fun j : A.ToType × Bool => gammaQuotient_eq_prod_real_mul_prod_complex M j.1.1.f j.1.1.2 (uA _ Multiset.coe_mem) (hd j.1.1) _ (u1 j.2)
    (fun _ => j.2.toNat) (fun w => t (.inl w) * Complex.I) (fun _ => 2 * L) (fun w => t (.inr w) * Complex.I) (hInd j.2) (hxy' j)
  have E1 := MeromorphicEq.prod Finset.univ fun i _ => e1 i
  have E2 := MeromorphicEq.prod Finset.univ fun j _ => e2 j
  have mX : IsMeromorphicNowhereLocallyZero fun s => ∏ i, y i s := IsMeromorphicNowhereLocallyZero.prod _ fun i _ => meromorphic_of_gammaFactor₂ (hxy i)
  have mY : IsMeromorphicNowhereLocallyZero fun s => ∏ j, y' j s := IsMeromorphicNowhereLocallyZero.prod _ fun j _ => meromorphic_of_gammaFactor₂ (hxy' j)
  have cf0 := finprod_ne hc0
  have key : MeromorphicEq (fun s => ∏ i, x i s / y i s) fun s => (∏ᶠ v, c v)⁻¹ * ∏ j, x' j s / y' j s := by
    show ∀ᶠ s in codiscrete ℂ, _ = _
    filter_upwards [mX.ne, mY.ne] with s h3 h4
    have := idn s
    rw [Finset.prod_div_distrib, Finset.prod_div_distrib, div_eq_iff h3]
    field_simp
    linear_combination this
  have dD : (∏ i, D1 i) ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => hD1 i
  set Kk : ℂ := (A.map fun ρ => GammaFactorConstant (d ρ).l L).prod with hKc
  have K0 : Kk ≠ 0 := Multiset.prod_ne_zero fun h => by
    obtain ⟨ρ, -, e⟩ := Multiset.mem_map.1 h
    exact Kc_ne_zero _ _ e
  have hP : ∀ s, (∏ j : A.ToType × Bool, ((∏ w, ∏ i, BaseChangeAndInduction.gR ((d j.1.1).e w i + j.2.toNat) ((d j.1.1).u w i + t (.inl w) * Complex.I) s) *
      ∏ w, ∏ i, BaseChangeAndInduction.gC ((d j.1.1).l w i + 2 * L) ((d j.1.1).z w i + t (.inr w) * Complex.I) s)) =
      Kk * Ar.gR (A.bind (GammaDataOverBase d L t)) s := fun s => by
    rw [Fintype.prod_prod_type]
    simp only [rho_prod]
    refine (prod_tt A fun ρ => GammaFactorConstant (d ρ).l L * Ar.gR (GammaDataOverBase d L t ρ) s).trans ?_
    rw [hKc, Multiset.prod_map_mul, gammaQuotient_bind]
  refine ⟨(∏ i, D1 i)⁻¹ * ((∏ᶠ v, c v)⁻¹ * Kk), mul_ne_zero (inv_ne_zero dD) (mul_ne_zero (inv_ne_zero cf0) K0), ?_⟩
  have h5 := E1.symm.trans (key.trans (MeromorphicEq.mul (MeromorphicEq.rfl (f := fun _ => (∏ᶠ v, c v)⁻¹)) E2))
  have h6 := MeromorphicEq.mul (MeromorphicEq.rfl (f := fun _ => (∏ i, D1 i)⁻¹)) h5
  refine (MeromorphicEq.of_eq fun s => ?_).trans (h6.trans (MeromorphicEq.of_eq fun s => ?_))
  · rw [gammaQuotient_bind, ← prod_tt A' fun a => Ar.gR (ShiftedComplexParameters₂ C.le L t a) s, Finset.prod_mul_distrib]
    exact (inv_mul_cancel_left₀ dD _).symm
  · rw [hP s]; ring
end UnitaryWhittaker.Im
end
end
section
open NumberField Filter Complex Polynomial
open scoped Classical
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace UnitaryWhittaker.Im
open AutomorphicRepresentationsGL hiding WBC
open CharactersWithLocalConditions AutomorphicTensorProduct BaseChangeAndInduction BaseChangeAndInduction.Ar AutomorphicTensorProduct.ComplexGammaQuotient UnitaryWhittaker.GammaQuotientDivisor TotallyRealFunctoriality.T3 InfinitePlace
variable {k k' : Fld} [NumberField k] [NumberField k']
def sa (X : Multiset (ℤ × ℂ)) (a : ℤ) : Multiset ℂ := (pz X).map (· + (a : ℂ)) + (antiholomorphicExponents X).map (· + (-(a) : ℂ))
def sp (X : Multiset (ℤ × ℂ)) : Multiset ℂ := pz X + antiholomorphicExponents X
theorem parameterSpread_add (X Y : Multiset (ℤ × ℂ)) : sp (X + Y) = sp X + sp Y := by
  simp only [sp, pz, antiholomorphicExponents, Multiset.map_add]; abel
theorem parameterSpread_sum {ι : Type} [Fintype ι] (X : ι → Multiset (ℤ × ℂ)) : sp (∑ w, X w) = ∑ w, sp (X w) := by
  simp only [sp, pPart_sum₂, qPart_sum₂, Finset.sum_add_distrib]
theorem parameterSpread_bind {α : Type} (A : Multiset α) (f : α → Multiset (ℤ × ℂ)) : sp (A.bind f) = A.bind fun a => sp (f a) := by
  induction A using Multiset.induction_on with
  | empty => simp [sp, pz, antiholomorphicExponents]
  | cons a A ih => simp only [Multiset.cons_bind, parameterSpread_add, ih]
theorem sp_map_shift (X : Multiset (ℤ × ℂ)) (a : ℤ) (τ : ℂ) :
    sp (X.map fun c => (c.1 + 2 * a, c.2 + τ)) = (sa X a).map (· + τ) := by
  simp only [sp, sa, pz, antiholomorphicExponents, Multiset.map_add, Multiset.map_map, Function.comp]
  congr 1 <;> refine Multiset.map_congr rfl fun x _ => ?_ <;> push_cast <;> ring
theorem sa_add (X Y : Multiset (ℤ × ℂ)) (a : ℤ) : sa (X + Y) a = sa X a + sa Y a := by
  simp only [sa, pz, antiholomorphicExponents, Multiset.map_add]; abel
theorem sa_bind {α : Type} (A : Multiset α) (f : α → Multiset (ℤ × ℂ)) (a : ℤ) :
    (A.bind fun x => sa (f x) a) = sa (A.bind f) a := by
  induction A using Multiset.induction_on with
  | empty => simp [sa, pz, antiholomorphicExponents]
  | cons x A ih => rw [Multiset.cons_bind, ih, Multiset.cons_bind, sa_add]
theorem sp_map_zero_weight {n : ℕ} (a : Fin n → ℂ) (c : ℂ) : sp (Finset.univ.val.map fun i => ((0 : ℤ), a i + c)) =
    (Finset.univ.val.map a + Finset.univ.val.map a).map (· + c) := by
  simp [sp, pz, antiholomorphicExponents, Function.comp_def]
theorem sp_bind_Zf_eq_sum (h : k ≤ k') (L : ℤ) (t : RP k ⊕ CP k → ℝ) (A' : Isob k') :
    sp (A'.bind (ShiftedComplexParameters₂ h L t)) = ∑ w, (sa (complexPlaceParameters A' w) (aw h L w)).map (· + (t (vp h w) : ℂ) * Complex.I) := by
  rw [parameterSpread_bind]
  simp only [ShiftedComplexParameters₂, parameterSpread_sum, sp_map_shift]
  rw [bs]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [sa_bind, complexPlaceParameters]
theorem sp_Xf_eq_sum {n : ℕ} (u : RP k → Fin n → ℂ) (t : RP k ⊕ CP k → ℝ) :
    sp (ShiftedRealExponents₂ u t) = ∑ v, (Finset.univ.val.map (u v) + Finset.univ.val.map (u v)).map (· + (t (.inl v) : ℂ) * Complex.I) := by
  simp only [ShiftedRealExponents₂, parameterSpread_sum, sp_map_zero_weight]
theorem sp_Cf_eq_sum (X : CP k → Multiset (ℤ × ℂ)) (L : ℤ) (t : RP k ⊕ CP k → ℝ) :
    sp (ShiftedComplexParameters₃ X L t) = ∑ v, (sa (X v) L).map (· + (t (.inr v) : ℂ) * Complex.I) := by
  simp only [ShiftedComplexParameters₃, parameterSpread_sum, sp_map_shift]
def ArchimedeanExponents (A : Isob k) (d : ∀ ρ : CF k, TotallyRealFunctoriality.Ba.InducedArchimedeanData k ρ.rk) (L : ℤ) : RP k ⊕ CP k → Multiset ℂ :=
  Sum.elim (fun v => (A.bind fun ρ => Finset.univ.val.map ((d ρ).u v)) + A.bind fun ρ => Finset.univ.val.map ((d ρ).u v))
    fun v => sa (complexPlaceParameters A v) L + sa (complexPlaceParameters A v) L
theorem bs2 {α ι : Type} [Fintype ι] (A : Multiset α) (f g : α → ι → Multiset ℂ) (c : ι → ℂ) :
    A.bind (fun a => ∑ w, (f a w + g a w).map (· + c w)) =
      ∑ w, ((A.bind fun a => f a w) + A.bind fun a => g a w).map (· + c w) := by
  induction A using Multiset.induction_on with
  | empty => simp
  | cons a A ih =>
    rw [Multiset.cons_bind, ih]
    simp only [Multiset.cons_bind, Multiset.map_add, Finset.sum_add_distrib]; abel
theorem sp_bind_Rf_eq_sum (A : Isob k) (d : ∀ ρ : CF k, TotallyRealFunctoriality.Ba.InducedArchimedeanData k ρ.rk) (hX : ∀ ρ w, CharacterMultisetAt (d ρ).l (d ρ).z w = ρ.f.parC w) (L : ℤ)
    (t : RP k ⊕ CP k → ℝ) : sp (A.bind (GammaDataOverBase d L t)) = ∑ i, (ArchimedeanExponents A d L i).map (· + (t i : ℂ) * Complex.I) := by
  rw [parameterSpread_bind, Fintype.sum_sum_type]
  have e : ∀ ρ : CF k, sp (GammaDataOverBase d L t ρ) = (∑ v, (Finset.univ.val.map ((d ρ).u v) + Finset.univ.val.map ((d ρ).u v)).map
      (· + (t (.inl v) : ℂ) * Complex.I)) + ∑ v, (sa (ρ.f.parC v) L + sa (ρ.f.parC v) L).map (· + (t (.inr v) : ℂ) * Complex.I) := fun ρ => by
    simp only [GammaDataOverBase, parameterSpread_add, sp_Xf_eq_sum, sp_Cf_eq_sum, hX, Multiset.map_add, Finset.sum_add_distrib]
    abel
  simp only [e]
  rw [Multiset.bind_add, bs2, bs2]
  congr 1
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [ArchimedeanExponents, Sum.elim_inr, sa_bind, complexPlaceParameters]
theorem sum_id2 (M : TotallyRealFunctoriality.MbX) [IsTotallyComplex k'] {s : G} {σ : k' ≃+* k'} {η : Hecke k} (C : CycExt k k' 2 s σ η)
    {A : Isob k} {A' : Isob k'} (uA : AutomorphicTensorProduct.Unit A) (uA' : AutomorphicTensorProduct.Unit A') (W : WBC C.le A A')
    (d : ∀ ρ : CF k, TotallyRealFunctoriality.Ba.InducedArchimedeanData k ρ.rk) (hd : ∀ ρ : CF k, RankinSelbergTheory.Ind ρ.f (d ρ).e (d ρ).u (d ρ).l (d ρ).z)
    (hX : ∀ ρ w, CharacterMultisetAt (d ρ).l (d ρ).z w = ρ.f.parC w) (L : ℤ)
    (t : RP k ⊕ CP k → ℝ) (χ : Hecke k) (hU : UH χ)
    (hr : ∀ v (y : ℝˣ), (χ.re v y : ℂ) = chR 0 (t (.inl v) * Complex.I) y)
    (hc : ∀ v (y : ℂˣ), (χ.co v y : ℂ) = chC (2 * L) (t (.inr v) * Complex.I) y) :
    ∑ w, (sa (complexPlaceParameters A' w) (aw C.le L w)).map (· + (t (vp C.le w) : ℂ) * Complex.I) =
      ∑ i, (ArchimedeanExponents A d L i).map (· + (t i : ℂ) * Complex.I) := by
  obtain ⟨D, hD, e⟩ := id2 M C uA uA' W d hd L t χ hU hr hc
  rw [← sp_bind_Zf_eq_sum, ← sp_bind_Rf_eq_sum A d hX]
  exact pz_add_qz_eq_of_gammaQuotient_eq hD e
end UnitaryWhittaker.Im
end
end
section
open NumberField Filter Complex Polynomial
open scoped Classical
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace UnitaryWhittaker.Im
open AutomorphicRepresentationsGL hiding WBC
open CharactersWithLocalConditions AutomorphicTensorProduct BaseChangeAndInduction BaseChangeAndInduction.Ar AutomorphicTensorProduct.ComplexGammaQuotient UnitaryWhittaker.GammaQuotientDivisor TotallyRealFunctoriality.T3 InfinitePlace
open ComplexEmbedding (conjugate)
variable {k k' : Fld} [NumberField k] [NumberField k']
theorem ex_ext (h : k ≤ k') (ψ : k →+* ℂ) : ∃ φ : k' →+* ℂ, φ.comp (incl h) = ψ := by
  obtain ⟨w, hw⟩ : ∃ w : InfinitePlace k', w.comap (incl h) = InfinitePlace.mk ψ := by
    let _ := (incl h).toAlgebra
    exact InfinitePlace.comap_surjective (k := k) (K := k') (InfinitePlace.mk ψ)
  have e : InfinitePlace.mk (w.embedding.comp (incl h)) = InfinitePlace.mk ψ := by
    rw [← hw]
    conv_rhs => rw [← w.mk_embedding, InfinitePlace.comap_mk]
  rcases InfinitePlace.mk_eq_iff.1 e with h1 | h1
  · exact ⟨_, h1⟩
  · exact ⟨conjugate w.embedding, h1⟩
theorem pE_eq_of_comp_incl_eq [IsTotallyComplex k'] {s : G} {σ : k' ≃+* k'} {η : Hecke k} (C : CycExt k k' 2 s σ η) {A' : Isob k'} (hcj : cjI σ A' = A')
    {φ φ' : k' →+* ℂ} (h : φ.comp (incl C.le) = φ'.comp (incl C.le)) : pE A' φ = pE A' φ' := by
  by_cases h1 : φ' = φ
  · rw [h1]
  have := ext2 C φ φ' (φ.comp σ.toRingHom) h.symm (RingHom.ext fun a => congrArg φ (cyc_fix C a)) h1 (sig_ne C φ)
  rw [this, pE_comp_eq_of_cjI_eq LocalHarmonicAnalysis.locAll.2.1 A' σ hcj]
def ee (h : k ≤ k') (ψ : k →+* ℂ) : k' →+* ℂ := (ex_ext h ψ).choose
theorem ee_comp_incl (h : k ≤ k') (ψ : k →+* ℂ) : (ee h ψ).comp (incl h) = ψ := (ex_ext h ψ).choose_spec
def ParameterOverPlace (h : k ≤ k') (A' : Isob k') (L : ℤ) : RP k ⊕ CP k → Multiset ℂ :=
  Sum.elim (fun v => sa (pE A' (ee h v.1.embedding)) 0) fun v => sa (pE A' (ee h v.1.embedding)) L
theorem sa_ngm_neg (X : Multiset (ℤ × ℂ)) (a : ℤ) : sa (negateWeights₃ X) (-a) = sa X a := by
  simp only [sa, pPart_negWeight, qPart_negWeight]
  rw [add_comm]
  simp
theorem sa_over [IsTotallyComplex k'] {s : G} {σ : k' ≃+* k'} {η : Hecke k} (C : CycExt k k' 2 s σ η) {A' : Isob k'} (hcj : cjI σ A' = A')
    (L : ℤ) (w : CP k') : sa (complexPlaceParameters A' w) (aw C.le L w) = ParameterOverPlace C.le A' L (vp C.le w) := by
  rw [← isobaricEmbeddingParam_embedding]
  rcases e : vp C.le w with v | v
  · have hm := (mk_res C.le w).trans (comap_eq_of_vp_eq_inl e)
    have ev : v.1.embedding = w.1.embedding.comp (incl C.le) := by
      rw [← hm]
      exact embedding_mk_eq_of_isReal (isReal_mk_iff.1 (hm ▸ v.2))
    simp only [aw, e, ParameterOverPlace, Sum.elim_inl]
    rw [pE_eq_of_comp_incl_eq C hcj (φ := w.1.embedding) (φ' := ee C.le v.1.embedding) (by rw [ee_comp_incl, ev])]
  · have hm := (mk_res C.le w).trans (comap_eq_of_vp_eq_inr e)
    simp only [aw, e, ParameterOverPlace, Sum.elim_inr]
    split_ifs with h1
    · rw [pE_eq_of_comp_incl_eq C hcj (φ := w.1.embedding) (φ' := ee C.le v.1.embedding) (by rw [ee_comp_incl, h1])]
    · have h2 : conjugate (w.1.embedding.comp (incl C.le)) = v.1.embedding := by
        have := InfinitePlace.mk_eq_iff.1 (hm.trans v.1.mk_embedding.symm)
        exact this.resolve_left h1
      have h3 := pE_eq_of_comp_incl_eq C hcj (φ := conjugate w.1.embedding) (φ' := ee C.le v.1.embedding) (by rw [ee_comp_incl, conj_comp, h2])
      rw [isobaricEmbeddingParam_conjugate] at h3
      rw [← h3, ← sa_ngm_neg _ (-L), neg_neg]
theorem card_inf {n : ℕ} (π : Cusp k (Fin n)) (ψ : k →+* ℂ) : (π.inf ψ).card = n := by
  obtain ⟨d, -, h1, h2⟩ := ind_all π
  by_cases hr : (InfinitePlace.mk ψ).IsReal
  · have e : (⟨_, hr⟩ : RP k).1.embedding = ψ := embedding_mk_eq_of_isReal (isReal_mk_iff.1 hr)
    have := h1 ⟨_, hr⟩
    rw [e] at this
    simp [← this]
  · have c := not_isReal_iff_isComplex.1 hr
    have := h2 ⟨_, c⟩
    rw [infChar_eq_pPart_param, embeddingParam_eq_ite₂ _ _ ⟨_, c⟩ rfl]
    split_ifs <;> simp [pz, negateWeights₃, ← this, CharacterMultisetAt]
theorem card_infI_eq_rank (A : Isob k) (ψ : k →+* ℂ) : (isobaricInfinitesimalCharacter A ψ).card = rank A := by
  rw [isobaricInfinitesimalCharacter, Multiset.card_bind, rank]
  refine congrArg Multiset.sum (Multiset.map_congr rfl fun a _ => ?_)
  exact card_inf a.f ψ
theorem card_sa (X : Multiset (ℤ × ℂ)) (a : ℤ) : (sa X a).card = 2 * (pz X).card := by
  simp [sa, pz, antiholomorphicExponents]; ring
theorem pE_eq_ngm_of_ne_embedding (A : Isob k) (ψ : k →+* ℂ) (v : CP k) (hm : InfinitePlace.mk ψ = v.1) (hn : ψ ≠ v.1.embedding) :
    pE A ψ = negateWeights₃ (complexPlaceParameters A v) := by
  unfold pE complexPlaceParameters
  simp only [embeddingParam_eq_ite₂ _ _ v hm, if_neg hn]
  rw [negateWeights₃, Multiset.map_bind]
  rfl
theorem multiset_eq_of_card_eq_of_nsmul_eq {n m : ℕ} {X Y : Multiset ℂ} (hm : 0 < m) (c : X.card = Y.card) (h : n • X = m • Y) : X = Y := by
  by_cases c0 : X.card = 0
  · have cy : Y.card = 0 := c ▸ c0
    rw [Multiset.card_eq_zero.1 c0, Multiset.card_eq_zero.1 cy]
  have e := congrArg Multiset.card h
  simp only [Multiset.card_nsmul, c] at e
  have nm : n = m := Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero (c ▸ c0)) e
  subst nm
  ext y
  have := congrArg (Multiset.count y) h
  simp only [Multiset.count_nsmul] at this
  exact Nat.eq_of_mul_eq_mul_left hm this
end UnitaryWhittaker.Im
end
end
section
open NumberField Filter Complex Polynomial
open scoped Classical
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace UnitaryWhittaker.Im
open AutomorphicRepresentationsGL hiding WBC
open CharactersWithLocalConditions AutomorphicTensorProduct BaseChangeAndInduction BaseChangeAndInduction.Ar AutomorphicTensorProduct.ComplexGammaQuotient UnitaryWhittaker.GammaQuotientDivisor TotallyRealFunctoriality.T3 InfinitePlace
open ComplexEmbedding (conjugate)
variable {k k' : Fld} [NumberField k] [NumberField k']
theorem place_id (M : TotallyRealFunctoriality.MbX) [IsTotallyComplex k'] {s : G} {σ : k' ≃+* k'} {η : Hecke k} (C : CycExt k k' 2 s σ η)
    {A : Isob k} {A' : Isob k'} (uA : AutomorphicTensorProduct.Unit A) (uA' : AutomorphicTensorProduct.Unit A') (W : WBC C.le A A') (hcj : cjI σ A' = A')
    (d : ∀ ρ : CF k, TotallyRealFunctoriality.Ba.InducedArchimedeanData k ρ.rk) (hd : ∀ ρ : CF k, RankinSelbergTheory.Ind ρ.f (d ρ).e (d ρ).u (d ρ).l (d ρ).z)
    (hX : ∀ ρ w, CharacterMultisetAt (d ρ).l (d ρ).z w = ρ.f.parC w) (L : ℤ) (i : RP k ⊕ CP k) :
    ∃ m : ℕ, m • ParameterOverPlace C.le A' L i = ArchimedeanExponents A d L i := by
  have hdn := ArchimedeanWhittakerTheory.HeckeCharacterDensity.heckeInfinityTypeDensity_holds k (fun _ => 0) (fun _ => 2 * L)
  have hcont : Continuous fun t : (RP k → ℝ) × (CP k → ℝ) => (Sum.elim t.1 t.2 : RP k ⊕ CP k → ℝ) :=
    continuous_pi fun i => by
      rcases i with v | v
      · exact (continuous_apply v).comp continuous_fst
      · exact (continuous_apply v).comp continuous_snd
  have hsur : Function.Surjective fun t : (RP k → ℝ) × (CP k → ℝ) => (Sum.elim t.1 t.2 : RP k ⊕ CP k → ℝ) := fun f =>
    ⟨(fun v => f (.inl v), fun v => f (.inr v)), funext fun i => by rcases i with v | v <;> rfl⟩
  have hD := hsur.denseRange.dense_image hcont hdn
  have key := eq_of_sum_map_imaginary_shift_eq (fun i => ∑ w ∈ Finset.univ.filter (fun w => vp C.le w = i), sa (complexPlaceParameters A' w) (aw C.le L w))
    (ArchimedeanExponents A d L) _ hD (fun t ht => by
      obtain ⟨t₀, ⟨χ, hU, hI⟩, rfl⟩ := ht
      have hr := re_of_inf χ _ _ _ _ hI
      have hc := co_of_inf χ _ _ _ _ hI
      have S := sum_id2 M C uA uA' W d hd hX L (Sum.elim t₀.1 t₀.2) χ hU hr hc
      refine Eq.trans ?_ S
      rw [← Finset.sum_fiberwise Finset.univ (vp C.le) fun w => (sa (complexPlaceParameters A' w) (aw C.le L w)).map
        (· + ((Sum.elim t₀.1 t₀.2 (vp C.le w) : ℝ) : ℂ) * Complex.I)]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [← Multiset.coe_mapAddMonoidHom, map_sum]
      refine Finset.sum_congr rfl fun w hw => ?_
      rw [(Finset.mem_filter.1 hw).2]
      rfl) i
  refine ⟨(Finset.univ.filter fun w => vp C.le w = i).card, ?_⟩
  rw [← key, ← Finset.sum_const]
  refine Finset.sum_congr rfl fun w hw => ?_
  rw [sa_over C hcj, (Finset.mem_filter.1 hw).2]
theorem sa_zero (X : Multiset (ℤ × ℂ)) : sa X 0 = pz X + antiholomorphicExponents X := by simp [sa]
theorem pz_eq_and_qz_eq_of_sa_eq {X Y : Multiset (ℤ × ℂ)} (H : ∀ a : ℤ, sa X a = sa Y a) : pz X = pz Y ∧ antiholomorphicExponents X = antiholomorphicExponents Y := by
  refine pz_eq_and_qz_eq_of_weight_twists (fun _ : _root_.Unit => X) (fun _ => Y) (fun a => ?_) ()
  rw [pz_sh_eq_sum_map_add, qz_sh_eq_sum_map_add_neg, pz_sh_eq_sum_map_add, qz_sh_eq_sum_map_add_neg]
  simpa [sa] using H (a ())
end UnitaryWhittaker.Im
namespace UnitaryWhittaker
open AutomorphicRepresentationsGL hiding WBC
open CharactersWithLocalConditions AutomorphicTensorProduct BaseChangeAndInduction BaseChangeAndInduction.Ar AutomorphicTensorProduct.ComplexGammaQuotient GammaQuotientDivisor Im TotallyRealFunctoriality.T3 InfinitePlace
open ComplexEmbedding (conjugate)
theorem infinitesimalCharacter_baseChange_totallyComplex (M : TotallyRealFunctoriality.MbX) : InfinitesimalCharacterBaseChange := by
  intro k k' _ _ d s σ η C hp hd2 hTC A A' uA uA' W φ
  subst hd2
  have : IsTotallyComplex k' := hTC
  obtain ⟨hcj, -⟩ := (BaseChangeAndInduction.Main.p1 k k' 2 s σ η C Nat.prime_two _ _ _ _ uA uA uA' uA').1 W
  choose D hD hDr hDc using fun ρ : CF k => ind_all ρ.f
  have rk : rank A' = rank A := BaseChangeAndInduction.rank_eq_of_weakBaseChange BaseChangeAndInduction.Main.glob W
  have PI := fun (L : ℤ) (i : RP k ⊕ CP k) => place_id M C uA uA' W hcj D hD hDc L i
  have Ub : ∀ v : RP k, (A.bind fun ρ => Finset.univ.val.map ((D ρ).u v)) = isobaricInfinitesimalCharacter A v.1.embedding := fun v =>
    Multiset.bind_congr fun ρ _ => hDr ρ v
  set ψ := φ.comp (incl C.le) with hψ
  by_cases hr : (InfinitePlace.mk ψ).IsReal
  · let v : RP k := ⟨_, hr⟩
    have ev : v.1.embedding = ψ := embedding_mk_eq_of_isReal (isReal_mk_iff.1 hr)
    have eφ : pE A' (ee C.le ψ) = pE A' φ := pE_eq_of_comp_incl_eq C hcj (by rw [ee_comp_incl])
    have ec : pE A' (conjugate φ) = pE A' φ := pE_eq_of_comp_incl_eq C hcj (by
      rw [conj_comp, ← hψ]
      exact ComplexEmbedding.isReal_iff.1 (isReal_mk_iff.1 hr))
    have q : antiholomorphicExponents (pE A' φ) = pz (pE A' φ) := by rw [← pPart_negWeight, ← isobaricEmbeddingParam_conjugate, ec]
    obtain ⟨m, hm⟩ := PI 0 (.inl v)
    simp only [ParameterOverPlace, ArchimedeanExponents, Sum.elim_inl, Ub, ev, eφ, sa_zero, q] at hm
    rw [← TotallyRealFunctoriality.T3.infinitesimalChar_eq_embeddingParam] at hm
    have c : (isobaricInfinitesimalCharacter A' φ + isobaricInfinitesimalCharacter A' φ).card = (isobaricInfinitesimalCharacter A ψ + isobaricInfinitesimalCharacter A ψ).card := by
      simp only [Multiset.card_add, card_infI_eq_rank, rk]
    exact half_eq (multiset_eq_of_card_eq_of_nsmul_eq (m := 1) one_pos c (by simpa using hm))
  · have hc := not_isReal_iff_isComplex.1 hr
    let v : CP k := ⟨_, hc⟩
    set X := pE A' (ee C.le v.1.embedding) with hXd
    have H : ∀ L : ℤ, sa X L = sa (complexPlaceParameters A v) L := fun L => by
      obtain ⟨m, hm⟩ := PI L (.inr v)
      simp only [ParameterOverPlace, ArchimedeanExponents, Sum.elim_inr] at hm
      rw [← two_nsmul] at hm
      refine multiset_eq_of_card_eq_of_nsmul_eq two_pos ?_ hm
      rw [card_sa, card_sa, ← isobaricEmbeddingParam_embedding, ← TotallyRealFunctoriality.T3.infinitesimalChar_eq_embeddingParam, ← TotallyRealFunctoriality.T3.infinitesimalChar_eq_embeddingParam, card_infI_eq_rank, card_infI_eq_rank, rk]
    obtain ⟨hp, hq⟩ := pz_eq_and_qz_eq_of_sa_eq H
    by_cases he : ψ = v.1.embedding
    · have e1 : pE A' φ = X := pE_eq_of_comp_incl_eq C hcj (by rw [ee_comp_incl, ← he])
      rw [TotallyRealFunctoriality.T3.infinitesimalChar_eq_embeddingParam, e1, hp, TotallyRealFunctoriality.T3.infinitesimalChar_eq_embeddingParam, he, isobaricEmbeddingParam_embedding]
    · have h2 : conjugate ψ = v.1.embedding :=
        (InfinitePlace.mk_eq_iff.1 ((rfl : InfinitePlace.mk ψ = v.1).trans v.1.mk_embedding.symm)).resolve_left he
      have e1 : pE A' (conjugate φ) = X := pE_eq_of_comp_incl_eq C hcj (by rw [ee_comp_incl, conj_comp, ← hψ, h2])
      have e2 : pE A' φ = negateWeights₃ X := by
        have cc : conjugate (conjugate φ) = φ := RingHom.ext fun x => by simp [ComplexEmbedding.conjugate_coe_eq]
        rw [← e1, ← isobaricEmbeddingParam_conjugate, cc]
      rw [TotallyRealFunctoriality.T3.infinitesimalChar_eq_embeddingParam, e2, pPart_negWeight, hq, TotallyRealFunctoriality.T3.infinitesimalChar_eq_embeddingParam, pE_eq_ngm_of_ne_embedding A ψ v rfl he, pPart_negWeight]
end UnitaryWhittaker
end
end
