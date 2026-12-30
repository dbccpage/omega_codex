import Gln.Functoriality.SmallRank.AutomorphicForms.TotallyRealFunctoriality.TensorSupports
import Gln.Functoriality.SmallRank.AutomorphicForms.InfinitesimalBaseChange.CMExtension
import Gln.Functoriality.SmallRank.AutomorphicForms.TotallyRealBaseChange.ArchimedeanFactors
import Gln.Functoriality.SmallRank.AutomorphicForms.QuadraticInduction.NonunitarySums
import Gln.Functoriality.SmallRank.LFunctions.TensorProduct.StrongMultiplicityOne
import Gln.Functoriality.SmallRank.AutomorphicForms.ArthurClozel.InfinitesimalCharacters
section
open NumberField Filter Complex
open scoped Classical
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace TotallyRealFunctoriality.T3
open AutomorphicRepresentationsGL hiding WBC
open CharactersWithLocalConditions AutomorphicTensorProduct BaseChangeAndInduction BaseChangeAndInduction.Ar UnitaryWhittaker.GammaQuotientDivisor InfinitePlace
open ComplexEmbedding (conjugate)
variable {F : Fld} [NumberField F] [IsTotallyReal F]
theorem u_zero (u : ℂ) (h : ∀ s : ℝ, Complex.exp (2 * s * u) = 1) : u = 0 := by
  have h1 : HasDerivAt (fun s : ℂ => 2 * s * u) (2 * u) ((0 : ℝ) : ℂ) := by
    simpa using ((hasDerivAt_id ((0 : ℝ) : ℂ)).const_mul (2 : ℂ)).mul_const u
  have h2 := h1.cexp.comp_ofReal
  have e : (fun y : ℝ => Complex.exp (2 * (y : ℂ) * u)) = fun _ => (1 : ℂ) := funext h
  rw [e] at h2
  have := h2.unique (hasDerivAt_const _ _)
  simpa using this
theorem re_sq (Q : QuadraticTowerSquare F) (v : RP F) (r : ℝˣ) (hr : 0 < (r : ℝ)) : Q.χ₂.re v r ^ 2 = 1 := by
  let _ := (incl Q.C₁.le).toAlgebra
  obtain ⟨w, hw⟩ := (vb_bijective Q.C₁).2 v
  have s0 : Real.sqrt r ≠ 0 := (Real.sqrt_pos.2 hr).ne'
  let z : ℂˣ := Units.mk0 ((Real.sqrt r : ℝ) : ℂ) (by exact_mod_cast s0)
  have e1 := relativeIdeleNorm_embeddingInclusion (K := F) (L := Q.E) w.1.embedding z
  have e2 : iE (w.1.embedding.comp (incl Q.C₁.le)) z = iR v r := by
    rw [emb_comp, hw]
    unfold iE
    rw [embeddingCases_real]
    congr 1
    refine Units.ext ?_
    simp [z, Complex.normSq_ofReal, Real.mul_self_sqrt hr.le]
  have e3 := BaseChangeAndInduction.eta_val_pow Q.C₂ (iE w.1.embedding z)
  have e4 : (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm Q.C₁.le Q.χ₂).χ (iE w.1.embedding z) = Q.χ₂.re v r := by
    rw [re_eq, ← e2]
    exact congrArg Q.χ₂.χ e1
  rwa [e4] at e3
theorem re_sgn (Q : QuadraticTowerSquare F) (v : RP F) : ∃ e : Bool, ∀ y : ℝˣ, (Q.χ₂.re v y : ℂ) = chR e.toNat 0 y := by
  obtain ⟨e, t, x, hx⟩ := char_real _ (Q.χ₂.re_cont v)
  refine ⟨e, ?_⟩
  have h0 : (x : ℂ) + t * Complex.I = 0 := u_zero _ fun s => by
    let r : ℝˣ := Units.mk0 (Real.exp s) (Real.exp_ne_zero s)
    have a := re_sq Q v r (Real.exp_pos s)
    have b := hx r
    have c : chR e.toNat ((x : ℂ) + t * Complex.I) (r : ℝ) = Complex.exp (s * (x + t * Complex.I)) := by
      have hp : (r : ℝ) = Real.exp s := rfl
      have hne : (((Real.exp s : ℝ)) : ℂ) ≠ 0 := by exact_mod_cast (Real.exp_ne_zero s)
      simp only [chR, hp, sign_pos (Real.exp_pos s), abs_of_pos (Real.exp_pos s)]
      rw [Complex.cpow_def_of_ne_zero hne, ← Complex.ofReal_log (Real.exp_pos s).le, Real.log_exp]
      simp
    have d := congrArg (fun u : ℂˣ => (u : ℂ)) a
    simp only [Units.val_pow_eq_pow_val, Units.val_one] at d
    rw [b, c, ← Complex.exp_nat_mul] at d
    rw [← d]; congr 1; push_cast; ring
  intro y
  rw [hx y, h0]
theorem uh2 (Q : QuadraticTowerSquare F) : UH Q.χ₂ := by
  have hE : IsEmpty (CP F) := ⟨fun w => not_isReal_iff_isComplex.2 w.2 (IsTotallyReal.isReal w.1)⟩
  refine (Hecke.unitary_iff _).1 (Hecke.unitary_of _ ?_)
  let c : ℝˣ := Units.mk0 (Real.exp 1) (Real.exp_ne_zero 1)
  have e : (aI 1 : IdeleGroup₃ F) = ∏ v : RP F, iR v c := by
    have : (aI 1 : IdeleGroup₃ F) = MonoidHom.inl _ _ (MonoidHom.inl _ _ (∏ v : RP F, Pi.mulSingle v c)) := by
      rw [Finset.univ_prod_mulSingle]
      refine Prod.ext (Prod.ext ?_ (Subsingleton.elim _ _)) rfl
      funext w
      exact Units.ext (by simp [aI, c])
    rw [this, map_prod, map_prod]; rfl
  rw [e, map_prod]
  simp only [Units.coe_prod, norm_prod]
  refine Finset.prod_eq_one fun v _ => ?_
  have a := re_sq Q v c (Real.exp_pos 1)
  have d := congrArg (fun u : ℂˣ => (u : ℂ)) a
  simp only [Units.val_pow_eq_pow_val, Units.val_one] at d
  exact Complex.norm_eq_one_of_pow_eq_one d two_ne_zero
end TotallyRealFunctoriality.T3
end
end
section
open NumberField Filter Complex
open scoped Classical
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace TotallyRealFunctoriality.T3
open AutomorphicRepresentationsGL hiding WBC
open CharactersWithLocalConditions AutomorphicTensorProduct BaseChangeAndInduction BaseChangeAndInduction.Ar UnitaryWhittaker.GammaQuotientDivisor InfinitePlace
open ComplexEmbedding (conjugate)
variable {F : Fld} [NumberField F] [IsTotallyReal F]
theorem second_generator_fixes_base (Q : QuadraticTowerSquare F) : IsAutomorphismOver Q.le Q.σ₂ := RingHom.ext fun a => cyc_fix Q.C₂ (incl Q.C₁.le a)
theorem complexConj_fixes_baseField (Q : QuadraticTowerSquare F) : IsAutomorphismOver Q.le (IsCMField.complexConj Q.k).toRingEquiv := RingHom.ext fun a => conj_real Q.le a
theorem comp_c (Q : QuadraticTowerSquare F) (φ : Q.k →+* ℂ) : φ.comp (IsCMField.complexConj Q.k).toRingEquiv.toRingHom = conjugate φ :=
  RingHom.ext fun a => IsCMField.complexEmbedding_complexConj _ φ a
theorem embeddingParam_eq_of_comp_incl_eq (I : In) (Q : QuadraticTowerSquare F) {A : Isob F} {A' : Isob Q.k} (W : WBC Q.le A A') {φ φ' : Q.k →+* ℂ}
    (h : φ.comp (incl Q.le) = φ'.comp (incl Q.le)) : pE A' φ = pE A' φ' := by
  have LI := LocalHarmonicAnalysis.locAll.2.1
  have s2 : ∀ ψ : Q.k →+* ℂ, pE A' (ψ.comp Q.σ₂.toRingHom) = pE A' ψ := fun ψ =>
    pE_comp_eq_of_cjI_eq LI A' Q.σ₂ (conj_eq_self_of_satake_from_base I (AutomorphicTensorProduct.strongMultiplicityOneNonunitary_holds I) (second_generator_fixes_base Q) (satI A) W) ψ
  have sc : ∀ ψ : Q.k →+* ℂ, pE A' (conjugate ψ) = pE A' ψ := fun ψ => by
    rw [← comp_c Q ψ]
    exact pE_comp_eq_of_cjI_eq LI A' _ (conj_eq_self_of_satake_from_base I (AutomorphicTensorProduct.strongMultiplicityOneNonunitary_holds I) (complexConj_fixes_baseField Q) (satI A) W) ψ
  have one : ∀ φ₁ φ₂ : Q.k →+* ℂ, φ₁.comp (incl Q.C₂.le) = φ₂.comp (incl Q.C₂.le) → pE A' φ₁ = pE A' φ₂ := fun φ₁ φ₂ e => by
    by_cases h1 : φ₂ = φ₁
    · rw [h1]
    have := ext2 Q.C₂ φ₁ φ₂ (φ₁.comp Q.σ₂.toRingHom) e.symm
      (RingHom.ext fun a => congrArg φ₁ (cyc_fix Q.C₂ a)) h1 (sig_ne Q.C₂ φ₁)
    rw [this, s2]
  by_cases h1 : φ'.comp (incl Q.C₂.le) = φ.comp (incl Q.C₂.le)
  · exact one _ _ h1.symm
  have := ext2 Q.C₁ (φ.comp (incl Q.C₂.le)) (φ'.comp (incl Q.C₂.le)) (conjugate (φ.comp (incl Q.C₂.le))) h.symm
    (real_comp Q.C₁.le _) h1 (conj_ne _)
  rw [← sc φ']
  refine one _ _ ?_
  rw [conj_comp, this]
  exact RingHom.ext fun a => by simp [ComplexEmbedding.conjugate_coe_eq]
theorem infinitesimalChar_eq_embeddingParam {K : Fld} [NumberField K] (A : Isob K) (φ : K →+* ℂ) : isobaricInfinitesimalCharacter A φ = pz (pE A φ) := by
  simp only [isobaricInfinitesimalCharacter, pE, infChar_eq_pPart_param, pz, Multiset.map_bind]
theorem ind_inf {n : ℕ} (π : Cusp F (Fin n)) : ∃ d : Ba.InducedArchimedeanData F n, RankinSelbergTheory.Ind π d.e d.u d.l d.z ∧
    ∀ w : RP F, Finset.univ.val.map (d.u w) = π.inf w.1.embedding := by
  have hr : ∀ w : RP F, ∃ (e : Fin n → ℕ) (u : Fin n → ℂ), (∃ P ≤ Submodule.span ℂ (principalSeriesKFinite fun i => chR (e i) (u i)),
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
  have hE : IsEmpty (CP F) := ⟨fun w => not_isReal_iff_isComplex.2 w.2 (IsTotallyReal.isReal w.1)⟩
  exact ⟨⟨e, u, 0, 0⟩, ⟨hr, fun w => isEmptyElim w⟩, hm⟩
end TotallyRealFunctoriality.T3
end
end
section
open NumberField Filter Complex Polynomial
open scoped Classical
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace TotallyRealFunctoriality.T3
open AutomorphicRepresentationsGL hiding WBC
open CharactersWithLocalConditions AutomorphicTensorProduct BaseChangeAndInduction BaseChangeAndInduction.Ar AutomorphicTensorProduct.ComplexGammaQuotient UnitaryWhittaker.GammaQuotientDivisor InfinitePlace
theorem prod_tt {α M : Type} [CommMonoid M] (A : Multiset α) (f : α → M) : ∏ i : A, f i = (A.map f).prod := by
  conv_rhs => rw [← Multiset.map_univ_coe A, Multiset.map_map]
  rfl
theorem sum_tt {α β : Type} (A : Multiset α) (f : α → Multiset β) : ∑ i : A, f i = A.bind f := by
  have : ∑ i : A, f i = (A.map f).sum := by
    conv_rhs => rw [← Multiset.map_univ_coe A, Multiset.map_map]
    rfl
  rw [this]; rfl
theorem mprod_comm {α ι M : Type} [CommMonoid M] (A : Multiset α) (s : Finset ι) (f : α → ι → M) :
    (A.map fun a => ∏ x ∈ s, f a x).prod = ∏ x ∈ s, (A.map fun a => f a x).prod := by
  induction A using Multiset.induction_on with
  | empty => simp
  | cons a A ih => simp only [Multiset.map_cons, Multiset.prod_cons, ih, Finset.prod_mul_distrib]
section
variable {F : Fld} [NumberField F]
def eb (Q : QuadraticTowerSquare F) (b : Bool × Bool) : Hecke F := (Q.χ₁.pow b.1.toNat).hmul (Q.χ₂.pow b.2.toNat)
theorem dbl_add (χ : Hecke F) (v : AutomorphicTensorProduct.Pl F) (X Y : Multiset ℂ) : doubleByTwist χ v (X + Y) = doubleByTwist χ v X + doubleByTwist χ v Y := by
  simp only [doubleByTwist, Multiset.map_add]; abel
theorem eul_bind (Q : QuadraticTowerSquare F) (v : AutomorphicTensorProduct.Pl F) {α : Type} (A : Multiset α) (f : α → Multiset ℂ) :
    eulerPolynomial₂ (doubleByTwist Q.χ₁ v (doubleByTwist Q.χ₂ v (A.bind f))) = (A.map fun a => eulerPolynomial₂ (doubleByTwist Q.χ₁ v (doubleByTwist Q.χ₂ v (f a)))).prod := by
  induction A using Multiset.induction_on with
  | empty => simp [doubleByTwist, eulerPolynomial₂]
  | cons a A ih => rw [Multiset.cons_bind, dbl_add, dbl_add, eA, ih, Multiset.map_cons, Multiset.prod_cons]
theorem eb_loc_unif_eq_ite_mul_ite (Q : QuadraticTowerSquare F) (b : Bool × Bool) (v : AutomorphicTensorProduct.Pl F) : ((eb Q b).loc v (SymplecticTransfer.unif v) : ℂ) =
    (if b.1 then (lch Q.χ₁ v (SymplecticTransfer.unif v) : ℂ) else 1) * if b.2 then (lch Q.χ₂ v (SymplecticTransfer.unif v) : ℂ) else 1 := by
  have e : (eb Q b).loc v (SymplecticTransfer.unif v) = (Q.χ₁.pow b.1.toNat).loc v (SymplecticTransfer.unif v) * (Q.χ₂.pow b.2.toNat).loc v (SymplecticTransfer.unif v) := by
    simp only [Hecke.loc_apply]; rfl
  rw [e, LocalCoefficients.Lift.pow_loc, LocalCoefficients.Lift.pow_loc]
  rcases b with ⟨_ | _, _ | _⟩ <;> simp [lch] <;> rfl
theorem eul_b {α : Type} (A : Multiset α) (f : α → Multiset ℂ) : eulerPolynomial₂ (A.bind f) = (A.map fun a => eulerPolynomial₂ (f a)).prod := by
  induction A using Multiset.induction_on with
  | empty => simp [eulerPolynomial₂]
  | cons a A ih => rw [Multiset.cons_bind, eA, ih, Multiset.map_cons, Multiset.prod_cons]
def gE (T : Multiset ℂ) (c : ℂ) : Polynomial ℂ := eulerPolynomial₂ (T.map (c * ·))
theorem four_eul (Q : QuadraticTowerSquare F) (v : AutomorphicTensorProduct.Pl F) (T : Multiset ℂ) (X : Bool × Bool → Multiset ℂ)
    (h : ∀ b, X b = T.map (· * ((eb Q b).loc v (SymplecticTransfer.unif v) : ℂ))) :
    ∏ b, eulerPolynomial₂ (X b) = eulerPolynomial₂ (doubleByTwist Q.χ₁ v (doubleByTwist Q.χ₂ v T)) := by
  have g1 : eulerPolynomial₂ T = gE T 1 := by simp [gE]
  have l : ∀ c : ℂ, eulerPolynomial₂ (T.map (· * c)) = gE T c := fun c => congrArg eulerPolynomial₂ (Multiset.map_congr rfl fun _ _ => mul_comm _ _)
  have r : eulerPolynomial₂ (doubleByTwist Q.χ₁ v (doubleByTwist Q.χ₂ v T)) = (gE T 1 * gE T (lch Q.χ₂ v (SymplecticTransfer.unif v) : ℂ)) *
      (gE T (lch Q.χ₁ v (SymplecticTransfer.unif v) : ℂ) * gE T ((lch Q.χ₁ v (SymplecticTransfer.unif v) : ℂ) * (lch Q.χ₂ v (SymplecticTransfer.unif v) : ℂ))) := by
    simp only [doubleByTwist, Multiset.map_add, Multiset.map_map, Function.comp_def]
    rw [eA, eA, eA, g1]
    have : (T.map fun x => (lch Q.χ₁ v (SymplecticTransfer.unif v) : ℂ) * ((lch Q.χ₂ v (SymplecticTransfer.unif v) : ℂ) * x)) =
        T.map (((lch Q.χ₁ v (SymplecticTransfer.unif v) : ℂ) * (lch Q.χ₂ v (SymplecticTransfer.unif v) : ℂ)) * ·) :=
      Multiset.map_congr rfl fun x _ => by ring
    rw [this]; rfl
  simp only [h, eb_loc_unif_eq_ite_mul_ite, l]
  rw [r, Fintype.prod_prod_type, Fintype.prod_bool, Fintype.prod_bool, Fintype.prod_bool]
  simp only [Bool.false_eq_true, if_false, if_true, mul_one, one_mul]
  ring
variable [IsTotallyReal F]
theorem UH_holds_eb (Q : QuadraticTowerSquare F) (b : Bool × Bool) : UH (eb Q b) := fun a => by
  have h1 := BaseChangeAndInduction.isUnitaryHeckeCharacter_of_cyclic_prime Q.C₁ Nat.prime_two a
  have h2 := uh2 Q a
  have e : ((eb Q b).χ a : ℂ) = (Q.χ₁.χ a : ℂ) ^ b.1.toNat * (Q.χ₂.χ a : ℂ) ^ b.2.toNat := by
    simp [eb, Hecke.hmul, Hecke.pow]
  rw [e, norm_mul, norm_pow, norm_pow, h1, h2]; simp
theorem euler4 (I : In) (Q : QuadraticTowerSquare F) {A : Isob F} {A' : Isob Q.k} (uA : AutomorphicTensorProduct.Unit A) (uA' : AutomorphicTensorProduct.Unit A') (W : WBC Q.le A A')
    (ut : ∀ j : A × Bool × Bool, (j.1.1.f.tw (eb Q j.2)).Unitary) :
    ∀ᶠ v in cofinite, ∏ i : A', (pr1 Q.le i.1 (uA' _ (Multiset.coe_mem))).eul v =
      ∏ j : A × Bool × Bool, (pr1 (le_refl F) (cf (j.1.1.f.tw (eb Q j.2)) j.1.1.2) (ut j)).eul v := by
  have gl := I.glob
  have sp : ∀ᶠ v in cofinite, ∀ b : Bool × Bool, SphI (twI (eb Q b) A) v :=
    Filter.eventually_all.2 fun b => AutomorphicTensorProduct.sph_ev I _
  filter_upwards [(eventually_iff_forall_placesOver (h := Q.le)).1 W, LocalCoefficients.BaseChangeRankOne.unr_ae Q.χ₁, LocalCoefficients.BaseChangeRankOne.unr_ae Q.χ₂, AutomorphicTensorProduct.sph_ev I A, sp] with v hv u1 u2 s0 s1
  have R : ∏ j : A × Bool × Bool, (pr1 (le_refl F) (cf (j.1.1.f.tw (eb Q j.2)) j.1.1.2) (ut j)).eul v =
      (A.map fun a => ∏ b : Bool × Bool, eulerPolynomial₂ (sat ((a.f.tw (eb Q b)).loc v))).prod := by
    rw [← prod_tt, Fintype.prod_prod_type]
    exact Finset.prod_congr rfl fun a _ => Finset.prod_congr rfl fun b _ => pair_one_euler_refl gl _ _ _
  have R' : ∏ i : A', (pr1 Q.le i.1 (uA' _ (Multiset.coe_mem))).eul v =
      (A'.map fun a => ∏ w ∈ ov Q.le v, expand ℂ (fd Q.le w) (eulerPolynomial₂ (sat (a.f.loc w)))).prod := by
    rw [← prod_tt]
    exact Finset.prod_congr rfl fun a _ => pair_one_euler_eq_prod_expand gl _ _ _ _
  rw [R, R', mprod_comm]
  have L : ∀ x ∈ ov Q.le v, (A'.map fun a => expand ℂ (fd Q.le x) (eulerPolynomial₂ (sat (a.f.loc x)))).prod =
      expand ℂ (fd Q.le x) (eulerPolynomial₂ ((satI A v).map (· ^ fd Q.le x))) := fun x hx => by
    have e := hv x hx
    rw [BaseChangeAndInduction.mem_placesOver₆.1 hx] at e
    rw [← e, satI, eul_b, map_multiset_prod, Multiset.map_map]
    rfl
  rw [Finset.prod_congr rfl L, tower_eul Q u1 u2, satI, eul_bind]
  refine congrArg Multiset.prod (Multiset.map_congr rfl fun ρ m => ?_)
  refine (four_eul Q v _ _ fun b => ?_).symm
  exact SupportCharacterSeparation.sat_tw gl ρ.f ρ.2 (eb Q b) (s0 ρ m) (s1 b (cf (ρ.f.tw (eb Q b)) ρ.2) (Multiset.mem_map_of_mem _ m))
end
end TotallyRealFunctoriality.T3
end
end
section
open NumberField Filter Complex Polynomial
open scoped Classical
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace TotallyRealFunctoriality.T3
open AutomorphicRepresentationsGL hiding WBC
open CharactersWithLocalConditions AutomorphicTensorProduct BaseChangeAndInduction BaseChangeAndInduction.Ar AutomorphicTensorProduct.ComplexGammaQuotient UnitaryWhittaker.GammaQuotientDivisor InfinitePlace
theorem realChar_mul_xor (a c : Bool) (y : ℝˣ) : chR a.toNat 0 y * chR c.toNat 0 y = chR (xor a c).toNat 0 y := by
  have s : ((SignType.sign (y : ℝ) : ℝ) : ℂ) ^ 2 = 1 := by
    rcases lt_or_gt_of_ne y.ne_zero with h | h
    · simp [sign_neg h]
    · simp [sign_pos h]
  rcases a with _ | _ <;> rcases c with _ | _ <;> simp [chR, s, ← pow_two]
theorem gamma_duplication_prod {ι : Type} [Fintype ι] {n : ℕ} (e : ι → Fin n → ℕ) (u : ι → Fin n → ℂ) (c : ι → Bool) (s : ℂ) :
    (∏ b : Bool, ∏ w, ∏ i, BaseChangeAndInduction.gR (e w i + (xor b (c w)).toNat) (u w i) s) =
      (∏ _w : ι, ∏ _i : Fin n, Complex.I) * Ar.gR (∑ w, Finset.univ.val.map fun i => ((0 : ℤ), u w i)) s := by
  rw [gR_sum, Fintype.prod_bool, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun w _ => ?_
  rw [← Finset.prod_mul_distrib, gR_map_eq_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  have := gR_succ_mul_gR_eq_I_mul_gC (e w i) (u w i) s
  rcases hc : c w with _ | _
  · simp only [Bool.xor_false, Bool.toNat_true, Bool.toNat_false, add_zero]
    rw [this]; simp [BaseChangeAndInduction.gC]
  · simp only [Bool.xor_true, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false, add_zero]
    rw [mul_comm, this]; simp [BaseChangeAndInduction.gC]
section
variable {k : Fld} [NumberField k]
theorem ind_char' [IsEmpty (CP k)] (χ : Hecke k) (b : RP k → Bool) (t : RP k → ℝ)
    (h : ∀ w (y : ℝˣ), (χ.re w y : ℂ) = chR (b w).toNat (t w * Complex.I) y) :
    RankinSelbergTheory.Ind χ.cusp (fun w _ => (b w).toNat) (fun w _ => t w * Complex.I) 0 0 := by
  have LI := LocalHarmonicAnalysis.locAll.2.1
  refine ⟨fun w => ?_, fun w => isEmptyElim w⟩
  obtain ⟨β, a, ε, -, -, he, hM⟩ := (((LI k 1 χ.cusp).1 w).1 _).2 rfl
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
end
section
variable {F : Fld} [NumberField F] [IsTotallyReal F]
def sg (e : Bool) (b : Bool × Bool) : Bool := xor b.1 (b.2 && e)
theorem pow_realComponent_eq_realChar_and {η : Hecke F} {w : RP F} {e : Bool} (h : ∀ y : ℝˣ, (η.re w y : ℂ) = chR e.toNat 0 y) (c : Bool) (y : ℝˣ) :
    ((η.pow c.toNat).re w y : ℂ) = chR (c && e).toNat 0 y := by
  have e2 : (η.pow c.toNat).re w y = η.re w y ^ (c.toNat : ℤ) := by simp [Hecke.re, Hecke.pow]
  rw [e2]
  cases c
  · simp [chR]
  · simpa using h y
theorem re_twist (Q : QuadraticTowerSquare F) (χ : Hecke F) (t : RP F → ℝ) (hχ : ∀ v (y : ℝˣ), (χ.re v y : ℂ) = chR 0 (t v * Complex.I) y)
    (e₂ : RP F → Bool) (h₂ : ∀ w (y : ℝˣ), (Q.χ₂.re w y : ℂ) = chR (e₂ w).toNat 0 y) (b : Bool × Bool) (w : RP F) (y : ℝˣ) :
    (((LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm (le_refl F) χ).hmul (eb Q b)).re w y : ℂ) = chR (sg (e₂ w) b).toNat (t w * Complex.I) y := by
  have h₁ : ∀ y : ℝˣ, (Q.χ₁.re w y : ℂ) = chR (true).toNat 0 y := fun y => by simpa using QuadraticCharacterInduction.eta_re Q.C₁ w y
  rw [re_hmul, realComponent_heckeCharCompNorm_refl χ w (t w) (hχ w) y, eb, re_hmul, pow_realComponent_eq_realChar_and h₁, pow_realComponent_eq_realChar_and (h₂ w), realChar_mul_xor, chR_mul]
  simp [sg]
end
end TotallyRealFunctoriality.T3
end
end
section
open NumberField Filter Complex Polynomial
open scoped Classical
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace TotallyRealFunctoriality.T3
open AutomorphicRepresentationsGL hiding WBC
open CharactersWithLocalConditions AutomorphicTensorProduct BaseChangeAndInduction BaseChangeAndInduction.Ar AutomorphicTensorProduct.ComplexGammaQuotient UnitaryWhittaker.GammaQuotientDivisor InfinitePlace
variable {F : Fld} [NumberField F] [IsTotallyReal F]
def ShiftedComplexParameters (Q : QuadraticTowerSquare F) (t : RP F → ℝ) (a : CF Q.k) : Multiset (ℤ × ℂ) :=
  ∑ w, (a.f.parC w).map fun c => (c.1, c.2 + t (vb Q.le w) * Complex.I)
def ShiftedRealExponents {n : ℕ} (u : RP F → Fin n → ℂ) (t : RP F → ℝ) : Multiset (ℤ × ℂ) :=
  ∑ v, Finset.univ.val.map fun i => ((0 : ℤ), u v i + t v * Complex.I)
def RealPlacesImaginaryUnitProduct (F : Fld) [NumberField F] (n : ℕ) : ℂ := ∏ _w : RP F, ∏ _i : Fin n, Complex.I
theorem Ic_ne_zero (n : ℕ) : RealPlacesImaginaryUnitProduct F n ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun _ _ => Finset.prod_ne_zero_iff.2 fun _ _ => Complex.I_ne_zero
theorem prod_gR_eq_Ic_sq_mul_gR_Xf_sq {n : ℕ} (e : RP F → Fin n → ℕ) (u : RP F → Fin n → ℂ) (t : RP F → ℝ) (e₂ : RP F → Bool) (s : ℂ) :
    (∏ b : Bool × Bool, ∏ w, ∏ i, BaseChangeAndInduction.gR (e w i + (sg (e₂ w) b).toNat) (u w i + t w * Complex.I) s) =
      RealPlacesImaginaryUnitProduct F n ^ 2 * Ar.gR (ShiftedRealExponents u t) s ^ 2 := by
  rw [Fintype.prod_prod_type, Finset.prod_comm]
  have h : ∀ c : Bool, (∏ b : Bool, ∏ w, ∏ i, BaseChangeAndInduction.gR (e w i + (sg (e₂ w) (b, c)).toNat) (u w i + t w * Complex.I) s) =
      RealPlacesImaginaryUnitProduct F n * Ar.gR (ShiftedRealExponents u t) s := fun c => gamma_duplication_prod e (fun w i => u w i + t w * Complex.I) (fun w => c && e₂ w) s
  rw [Finset.prod_congr rfl fun c _ => h c]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_bool]
  ring
theorem id4 (M : MbX) (I : In) (Q : QuadraticTowerSquare F) {A : Isob F} {A' : Isob Q.k} (uA : AutomorphicTensorProduct.Unit A) (uA' : AutomorphicTensorProduct.Unit A') (W : WBC Q.le A A')
    (d : ∀ ρ : CF F, Ba.InducedArchimedeanData F ρ.rk) (hd : ∀ ρ : CF F, RankinSelbergTheory.Ind ρ.f (d ρ).e (d ρ).u (d ρ).l (d ρ).z) (t : RP F → ℝ) (χ : Hecke F)
    (hU : UH χ) (hχ : ∀ v (y : ℝˣ), (χ.re v y : ℂ) = chR 0 (t v * Complex.I) y) :
    ∃ D : ℂ, D ≠ 0 ∧ MeromorphicEq (Ar.gR (A'.bind (ShiftedComplexParameters Q t)))
      fun s => D * Ar.gR (A.bind (fun ρ => ShiftedRealExponents (d ρ).u t) + A.bind (fun ρ => ShiftedRealExponents (d ρ).u t)) s := by
  have hE : IsEmpty (CP F) := ⟨fun w => not_isReal_iff_isComplex.2 w.2 (IsTotallyReal.isReal w.1)⟩
  have gl := I.glob
  have FE := I.fe
  have LI := LocalHarmonicAnalysis.locAll.2.1
  have uH : ∀ b, (eb Q b).cusp.Unitary := fun b => (Hecke.unitary_iff _).2 (UH_holds_eb Q b)
  have ut : ∀ j : A.ToType × Bool × Bool, (j.1.1.f.tw (eb Q j.2)).Unitary := fun j => (uA _ Multiset.coe_mem).tw (uH j.2)
  obtain ⟨c, hc0, -, -, hinf⟩ := I.gammaComparisonOverExtensions₂ F A'.ToType (A.ToType × Bool × Bool) (fun i => pr1 Q.le i.1 (uA' _ Multiset.coe_mem))
    (fun j => pr1 (le_refl F) (cf (j.1.1.f.tw (eb Q j.2)) j.1.1.2) (ut j)) (euler4 I Q uA uA' W ut)
  have uχ : χ.cusp.Unitary := (Hecke.unitary_iff χ).2 hU
  have exT := fun i : A'.ToType => gam_ex FE i.1 (uA' _ Multiset.coe_mem) (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm Q.le χ) (LocalCoefficients.BaseChangeRankOne.unitary_heckeCharCompNorm Q.le uχ)
  choose x y hxy using exT
  set χ₀ := LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm (le_refl F) χ with hχ₀
  have u0 : χ₀.cusp.Unitary := LocalCoefficients.BaseChangeRankOne.unitary_heckeCharCompNorm (le_refl F) uχ
  have u1 : ∀ b, (χ₀.hmul (eb Q b)).cusp.Unitary := fun b => by rw [← Hecke.cusp_tw]; exact u0.tw (uH b)
  have ex : ∀ j : A.ToType × Bool × Bool, ∃ x' y' : ℂ → ℂ, RankinSelbergTheory.Gam j.1.1.f (χ₀.hmul (eb Q j.2)).cusp x' y' := fun j => by
    have uρ := uA _ (Multiset.coe_mem (x := j.1))
    obtain ⟨a₀, b₀, h⟩ := FE F _ 1 j.1.1.f _ j.1.1.2 one_pos uρ (u1 j.2)
    exact ⟨a₀, b₀, h _ _ uρ (u1 j.2) (RankinSelbergTheory.WhittakerModels.same_self _) (RankinSelbergTheory.WhittakerModels.same_self _)⟩
  choose x' y' hxy' using ex
  have idn := hinf χ x y x' y' hU (fun i => hxy i) (fun j => by
    show RankinSelbergTheory.Gam (j.1.1.f.tw (eb Q j.2)) ((Hecke.one F).cusp.tw χ₀) (x' j) (y' j)
    rw [Hecke.one_cusp_twist]
    exact gam_tw' gl j.1.1.2 one_pos _ (by rw [Hecke.cusp_tw]; exact hxy' j))
  have gT : ∀ i : A'.ToType, ∃ D : ℂ, D ≠ 0 ∧ MeromorphicEq (fun s => x i s / y i s) fun s => D * Ar.gR (ShiftedComplexParameters Q t i.1) s := fun i => by
    obtain ⟨Aa, hAa, eAa⟩ := ex_ind LI i.1.f
    have hX : CharacterMultisetAt (fun w j => (Aa w j).1) (fun w j => (Aa w j).2) = fun w => i.1.f.parC w := funext fun w => by rw [eAa w]; rfl
    obtain ⟨D, hD, e⟩ := exists_gammaQuotient_eq_mul_gR M i.1.f i.1.2 (uA' _ Multiset.coe_mem) hAa (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm Q.le χ).cusp (LocalCoefficients.BaseChangeRankOne.unitary_heckeCharCompNorm Q.le uχ)
      (fun w => (0, t (vb Q.le w) * Complex.I)) (parC_heckeCharCompNorm_of_real Q.le χ t hχ) (by have := hxy i; rwa [Hecke.one_cusp_twist] at this)
    simp only [add_zero, hX] at e
    exact ⟨D, hD, e⟩
  choose D1 hD1 e1 using gT
  choose e₂ h₂ using re_sgn Q
  have hInd : ∀ b, RankinSelbergTheory.Ind (χ₀.hmul (eb Q b)).cusp (fun w _ => (sg (e₂ w) b).toNat) (fun w _ => t w * Complex.I) 0 0 := fun b =>
    ind_char' _ (fun w => sg (e₂ w) b) t fun w y => re_twist Q χ t hχ e₂ h₂ b w y
  have e2 := fun j : A.ToType × Bool × Bool => gammaQuotient_eq_prod_real M j.1.1.f j.1.1.2 (uA _ Multiset.coe_mem) (hd j.1.1) _ (u1 j.2)
    (fun w => (sg (e₂ w) j.2).toNat) (fun w => t w * Complex.I) (hInd j.2) (hxy' j)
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
  set Kc : ℂ := (A.map fun ρ => RealPlacesImaginaryUnitProduct F ρ.rk ^ 2).prod with hKc
  have K0 : Kc ≠ 0 := Multiset.prod_ne_zero fun h => by
    obtain ⟨ρ, -, e⟩ := Multiset.mem_map.1 h
    exact pow_ne_zero 2 (Ic_ne_zero _) e
  have hP : ∀ s, (∏ j : A.ToType × Bool × Bool, ∏ w, ∏ i, BaseChangeAndInduction.gR ((d j.1.1).e w i + (sg (e₂ w) j.2).toNat)
      ((d j.1.1).u w i + t w * Complex.I) s) =
      Kc * Ar.gR (A.bind (fun ρ => ShiftedRealExponents (d ρ).u t) + A.bind (fun ρ => ShiftedRealExponents (d ρ).u t)) s := fun s => by
    rw [Fintype.prod_prod_type]
    simp only [prod_gR_eq_Ic_sq_mul_gR_Xf_sq]
    rw [prod_tt A fun ρ => RealPlacesImaginaryUnitProduct F ρ.rk ^ 2 * Ar.gR (ShiftedRealExponents (d ρ).u t) s ^ 2, Multiset.prod_map_mul, gammaQuotient_add, gammaQuotient_bind,
      show (A.map fun ρ => Ar.gR (ShiftedRealExponents (d ρ).u t) s ^ 2).prod = (A.map fun ρ => Ar.gR (ShiftedRealExponents (d ρ).u t) s).prod ^ 2 from
        Multiset.prod_map_pow, pow_two]
  refine ⟨(∏ i, D1 i)⁻¹ * ((∏ᶠ v, c v)⁻¹ * Kc), mul_ne_zero (inv_ne_zero dD) (mul_ne_zero (inv_ne_zero cf0) K0), ?_⟩
  have h5 := E1.symm.trans (key.trans (MeromorphicEq.mul (MeromorphicEq.rfl (f := fun _ => (∏ᶠ v, c v)⁻¹)) E2))
  have h6 := MeromorphicEq.mul (MeromorphicEq.rfl (f := fun _ => (∏ i, D1 i)⁻¹)) h5
  refine (MeromorphicEq.of_eq fun s => ?_).trans (h6.trans (MeromorphicEq.of_eq fun s => ?_))
  · rw [gammaQuotient_bind, ← prod_tt A' fun a => Ar.gR (ShiftedComplexParameters Q t a) s, Finset.prod_mul_distrib]
    exact (inv_mul_cancel_left₀ dD _).symm
  · rw [hP s]; ring
end TotallyRealFunctoriality.T3
end
end
section
open NumberField Filter Complex Polynomial
open scoped Classical
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace TotallyRealFunctoriality.T3
open AutomorphicRepresentationsGL hiding WBC
open CharactersWithLocalConditions AutomorphicTensorProduct BaseChangeAndInduction BaseChangeAndInduction.Ar AutomorphicTensorProduct.ComplexGammaQuotient UnitaryWhittaker.GammaQuotientDivisor InfinitePlace
open ComplexEmbedding (conjugate)
theorem bs {α ι : Type} [Fintype ι] (A : Multiset α) (f : α → ι → Multiset ℂ) (c : ι → ℂ) :
    A.bind (fun a => ∑ w, (f a w).map (· + c w)) = ∑ w, (A.bind fun a => f a w).map (· + c w) := by
  induction A using Multiset.induction_on with
  | empty => simp
  | cons a A ih => simp only [Multiset.cons_bind, ih, Multiset.map_add, Finset.sum_add_distrib]
theorem fin_eq (n : ℕ) (X U : Multiset ℂ) (h : n • (X + X) = U + U + U + U) (c : X.card = U.card) : X = U := by
  by_cases u : U.card = 0
  · rw [Multiset.card_eq_zero.1 u, Multiset.card_eq_zero.1 (c.trans u)]
  have e := congrArg Multiset.card h
  simp only [Multiset.card_nsmul, Multiset.card_add, c] at e
  have n2 : n = 2 := by
    have : n * 2 * U.card = 4 * U.card := by linarith
    have := Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero u) this
    omega
  subst n2
  ext y
  have := congrArg (Multiset.count y) h
  simp only [Multiset.count_nsmul, Multiset.count_add] at this
  omega
section
variable {F : Fld} [NumberField F] [IsTotallyReal F]
def FirstComplexExponents (Q : QuadraticTowerSquare F) (A' : Isob Q.k) (w : CP Q.k) : Multiset ℂ := A'.bind fun a => pz (a.f.parC w)
def SecondComplexExponents (Q : QuadraticTowerSquare F) (A' : Isob Q.k) (w : CP Q.k) : Multiset ℂ := A'.bind fun a => antiholomorphicExponents (a.f.parC w)
theorem pz_bind_Zf_eq_sum (Q : QuadraticTowerSquare F) (A' : Isob Q.k) (t : RP F → ℝ) :
    pz (A'.bind (ShiftedComplexParameters Q t)) = ∑ w, (FirstComplexExponents Q A' w).map (· + t (vb Q.le w) * Complex.I) := by
  have : pz (A'.bind (ShiftedComplexParameters Q t)) = A'.bind fun a => pz (ShiftedComplexParameters Q t a) := by simp only [pz, Multiset.map_bind]
  rw [this]
  simp only [ShiftedComplexParameters, pz_sum_map_translate]
  exact bs _ _ _
theorem qz_bind_Zf_eq_sum (Q : QuadraticTowerSquare F) (A' : Isob Q.k) (t : RP F → ℝ) :
    antiholomorphicExponents (A'.bind (ShiftedComplexParameters Q t)) = ∑ w, (SecondComplexExponents Q A' w).map (· + t (vb Q.le w) * Complex.I) := by
  have : antiholomorphicExponents (A'.bind (ShiftedComplexParameters Q t)) = A'.bind fun a => antiholomorphicExponents (ShiftedComplexParameters Q t a) := by simp only [antiholomorphicExponents, Multiset.map_bind]
  rw [this]
  simp only [ShiftedComplexParameters, qz_sum_map_translate]
  exact bs _ _ _
theorem pz_Xf_eq_sum {n : ℕ} (u : RP F → Fin n → ℂ) (t : RP F → ℝ) :
    pz (ShiftedRealExponents u t) = ∑ v, (Finset.univ.val.map (u v)).map (· + t v * Complex.I) := by
  rw [ShiftedRealExponents, pPart_sum₂]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [pz_map_zero_weight, Multiset.map_map]; rfl
theorem qz_Xf_eq_sum {n : ℕ} (u : RP F → Fin n → ℂ) (t : RP F → ℝ) :
    antiholomorphicExponents (ShiftedRealExponents u t) = ∑ v, (Finset.univ.val.map (u v)).map (· + t v * Complex.I) := by
  rw [ShiftedRealExponents, qPart_sum₂]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [qz_map_zero_pair, Multiset.map_map]; rfl
def RealPlaceExponents₂ (A : Isob F) (d : ∀ ρ : CF F, Ba.InducedArchimedeanData F ρ.rk) (v : RP F) : Multiset ℂ := A.bind fun ρ => Finset.univ.val.map ((d ρ).u v)
theorem sum_id (M : MbX) (I : In) (Q : QuadraticTowerSquare F) {A : Isob F} {A' : Isob Q.k} (uA : AutomorphicTensorProduct.Unit A) (uA' : AutomorphicTensorProduct.Unit A') (W : WBC Q.le A A')
    (d : ∀ ρ : CF F, Ba.InducedArchimedeanData F ρ.rk) (hd : ∀ ρ : CF F, RankinSelbergTheory.Ind ρ.f (d ρ).e (d ρ).u (d ρ).l (d ρ).z) (t : RP F → ℝ) (χ : Hecke F)
    (hU : UH χ) (hχ : ∀ v (y : ℝˣ), (χ.re v y : ℂ) = chR 0 (t v * Complex.I) y) :
    ∑ w, (FirstComplexExponents Q A' w + SecondComplexExponents Q A' w).map (· + t (vb Q.le w) * Complex.I) =
      ∑ v, (RealPlaceExponents₂ A d v + RealPlaceExponents₂ A d v + RealPlaceExponents₂ A d v + RealPlaceExponents₂ A d v).map (· + t v * Complex.I) := by
  obtain ⟨D, hD, e⟩ := id4 M I Q uA uA' W d hd t χ hU hχ
  have c := pz_add_qz_eq_of_gammaQuotient_eq hD e
  have p : pz (A.bind fun ρ => ShiftedRealExponents (d ρ).u t) = ∑ v, (RealPlaceExponents₂ A d v).map (· + t v * Complex.I) := by
    have : pz (A.bind fun ρ => ShiftedRealExponents (d ρ).u t) = A.bind fun ρ => pz (ShiftedRealExponents (d ρ).u t) := by simp only [pz, Multiset.map_bind]
    rw [this]
    simp only [pz_Xf_eq_sum]
    exact bs _ _ _
  have q : antiholomorphicExponents (A.bind fun ρ => ShiftedRealExponents (d ρ).u t) = ∑ v, (RealPlaceExponents₂ A d v).map (· + t v * Complex.I) := by
    have : antiholomorphicExponents (A.bind fun ρ => ShiftedRealExponents (d ρ).u t) = A.bind fun ρ => antiholomorphicExponents (ShiftedRealExponents (d ρ).u t) := by simp only [antiholomorphicExponents, Multiset.map_bind]
    rw [this]
    simp only [qz_Xf_eq_sum]
    exact bs _ _ _
  have pa : ∀ X Y : Multiset (ℤ × ℂ), pz (X + Y) = pz X + pz Y := fun X Y => Multiset.map_add _ _ _
  have qa : ∀ X Y : Multiset (ℤ × ℂ), antiholomorphicExponents (X + Y) = antiholomorphicExponents X + antiholomorphicExponents Y := fun X Y => Multiset.map_add _ _ _
  rw [pa, qa, p, q, pz_bind_Zf_eq_sum, qz_bind_Zf_eq_sum] at c
  simp only [Multiset.map_add, Finset.sum_add_distrib]
  rw [c]; abel
theorem over_w (I : In) (Q : QuadraticTowerSquare F) {A : Isob F} {A' : Isob Q.k} (W : WBC Q.le A A') (φ : Q.k →+* ℂ) (w : CP Q.k)
    (hw : w.1.embedding.comp (incl Q.le) = φ.comp (incl Q.le)) : FirstComplexExponents Q A' w = isobaricInfinitesimalCharacter A' φ ∧ SecondComplexExponents Q A' w = isobaricInfinitesimalCharacter A' φ := by
  have e1 : FirstComplexExponents Q A' w = isobaricInfinitesimalCharacter A' w.1.embedding := by
    rw [infinitesimalChar_eq_embeddingParam, pE]
    simp only [embeddingParam_embedding₂, FirstComplexExponents, pz, Multiset.map_bind]
  have e2 : SecondComplexExponents Q A' w = isobaricInfinitesimalCharacter A' (conjugate w.1.embedding) := by
    rw [infinitesimalChar_eq_embeddingParam, isobaricEmbeddingParam_conjugate, pE]
    simp only [embeddingParam_embedding₂, SecondComplexExponents, antiholomorphicExponents, pz, negateWeights₃, Multiset.map_bind, Multiset.map_map, Function.comp_def]
    refine Multiset.bind_congr fun a _ => Multiset.map_congr rfl fun x _ => ?_
    push_cast; ring
  rw [e1, e2, infinitesimalChar_eq_embeddingParam, infinitesimalChar_eq_embeddingParam, infinitesimalChar_eq_embeddingParam, embeddingParam_eq_of_comp_incl_eq I Q W hw, embeddingParam_eq_of_comp_incl_eq I Q W ((real_comp Q.le _).trans hw)]
  exact ⟨rfl, rfl⟩
theorem card_inf (Q : QuadraticTowerSquare F) (A' : Isob Q.k) (w : CP Q.k) : (FirstComplexExponents Q A' w).card = rank A' := by
  have LI := LocalHarmonicAnalysis.locAll.2.1
  rw [FirstComplexExponents, Multiset.card_bind, rank]
  refine congrArg Multiset.sum (Multiset.map_congr rfl fun a _ => ?_)
  obtain ⟨Aa, -, eAa⟩ := ex_ind LI a.f
  simp [pz, eAa w]
end
end TotallyRealFunctoriality.T3
namespace TotallyRealFunctoriality
open AutomorphicRepresentationsGL hiding WBC
open CharactersWithLocalConditions AutomorphicTensorProduct BaseChangeAndInduction BaseChangeAndInduction.Ar AutomorphicTensorProduct.ComplexGammaQuotient UnitaryWhittaker.GammaQuotientDivisor InfinitePlace T3
theorem inf4 (I : In) (M : MbX) : InfinitesimalCharInSquare := by
  intro F _ _ Q A A' uA uA' W φ
  choose d hd hdi using fun ρ : CF F => ind_inf ρ.f
  have hdn := ArchimedeanWhittakerTheory.HeckeCharacterDensity.heckeInfinityTypeDensity_holds F (fun _ => 0) (fun _ => 0)
  have hD := (Function.Surjective.denseRange (Prod.fst_surjective (α := RP F → ℝ) (β := CP F → ℝ))).dense_image continuous_fst hdn
  have key := eq_of_sum_map_imaginary_shift_eq (fun v => ∑ w ∈ Finset.univ.filter (fun w => vb Q.le w = v), (FirstComplexExponents Q A' w + SecondComplexExponents Q A' w))
    (fun v => RealPlaceExponents₂ A d v + RealPlaceExponents₂ A d v + RealPlaceExponents₂ A d v + RealPlaceExponents₂ A d v) _ hD (fun t ht => by
      obtain ⟨t₀, ⟨χ, hU, hI⟩, rfl⟩ := ht
      have hχ := re_of_inf χ _ _ _ _ hI
      have s := sum_id M I Q uA uA' W d hd t₀.1 χ hU hχ
      refine Eq.trans ?_ s
      rw [← Finset.sum_fiberwise Finset.univ (vb Q.le) fun w => (FirstComplexExponents Q A' w + SecondComplexExponents Q A' w).map (· + t₀.1 (vb Q.le w) * Complex.I)]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [← Multiset.coe_mapAddMonoidHom, map_sum]
      refine Finset.sum_congr rfl fun w hw => ?_
      rw [(Finset.mem_filter.1 hw).2]
      rfl)
  have hr : (InfinitePlace.mk (φ.comp (incl Q.le))).IsReal := IsTotallyReal.isReal _
  let v : RP F := ⟨_, hr⟩
  have ev : v.1.embedding = φ.comp (incl Q.le) := embedding_mk_eq_of_isReal (isReal_mk_iff.1 hr)
  have kv := key v
  have L : ∑ w ∈ Finset.univ.filter (fun w => vb Q.le w = v), (FirstComplexExponents Q A' w + SecondComplexExponents Q A' w) =
      (Finset.univ.filter (fun w => vb Q.le w = v)).card • (isobaricInfinitesimalCharacter A' φ + isobaricInfinitesimalCharacter A' φ) := by
    rw [← Finset.sum_const]
    refine Finset.sum_congr rfl fun w hw => ?_
    have h1 := (Finset.mem_filter.1 hw).2
    obtain ⟨a, b⟩ := over_w I Q W φ w (by rw [emb_comp, h1, ev])
    rw [a, b]
  rw [L] at kv
  have U1 : RealPlaceExponents₂ A d v = isobaricInfinitesimalCharacter A (φ.comp (incl Q.le)) := by
    rw [← ev]
    exact Multiset.bind_congr fun ρ _ => hdi ρ v
  let wc : CP Q.k := ⟨InfinitePlace.mk φ, IsTotallyComplex.isComplex _⟩
  have hvb : vb Q.le wc = v := Subtype.ext (InfinitePlace.comap_mk _ _)
  have c1 : (isobaricInfinitesimalCharacter A' φ).card = rank A' := by
    rw [← (over_w I Q W φ wc (by rw [emb_comp, hvb, ev])).1]
    exact card_inf Q A' wc
  have c2 : (RealPlaceExponents₂ A d v).card = rank A := by
    rw [RealPlaceExponents₂, Multiset.card_bind, rank]
    refine congrArg Multiset.sum (Multiset.map_congr rfl fun a _ => ?_)
    simp
  rw [← U1]
  exact fin_eq _ _ _ kv (c1.trans ((BaseChangeAndInduction.rank_eq_of_weakBaseChange I.glob W).trans c2.symm))
end TotallyRealFunctoriality
end
end
