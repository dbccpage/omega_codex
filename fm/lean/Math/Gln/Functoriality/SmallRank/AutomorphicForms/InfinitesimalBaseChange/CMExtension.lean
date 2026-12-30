import Gln.Functoriality.SmallRank.RealGroups.ArchimedeanTransfer.TwoTwists
import Gln.Functoriality.SmallRank.ClassFieldTheory.CyclicExtensions.LocalComponents
import Gln.Functoriality.SmallRank.Statements.CMFields.QuadraticSteps
import Gln.Functoriality.SmallRank.LFunctions.QuadraticBaseChangeGL2.RealPlace
import Gln.Functoriality.SmallRank.AutomorphicForms.InfinitesimalBaseChange.GammaDivisor
import Gln.Functoriality.SmallRank.RealGroups.ArchimedeanWhittaker.Defs
import Gln.Functoriality.SmallRank.LFunctions.RankinSelbergData.NonvanishingRightOfHalf
section
open NumberField Filter
open scoped Classical
noncomputable section
namespace UnitaryWhittaker.GammaQuotientDivisor
open AutomorphicRepresentationsGL hiding WBC
open CharactersWithLocalConditions AutomorphicTensorProduct BaseChangeAndInduction BaseChangeAndInduction.Ar InfinitePlace
open ComplexEmbedding (conjugate)
variable {k k' : Fld} [NumberField k] [NumberField k'] {s : G} {σ : k' ≃+* k'} {η : Hecke k}
theorem ext2 (C : CycExt k k' 2 s σ η) (a b c : k' →+* ℂ) (hb : b.comp (incl C.le) = a.comp (incl C.le))
    (hc : c.comp (incl C.le) = a.comp (incl C.le)) (hab : b ≠ a) (hac : c ≠ a) : b = c := by
  let _ := (incl C.le).toAlgebra
  let _ : Algebra k ℂ := (a.comp (incl C.le)).toAlgebra
  have fr : Module.finrank k k' = 2 := AutomorphicTensorProduct.finrank_cyc C Nat.prime_two
  have : FiniteDimensional k k' := Module.Finite.of_restrictScalars_finite ℚ k k'
  have card := AlgHom.card k k' ℂ
  rw [fr] at card
  let A : k' →ₐ[k] ℂ := { a with commutes' := fun _ => rfl }
  let B : k' →ₐ[k] ℂ := { b with commutes' := fun r => RingHom.congr_fun hb r }
  let D : k' →ₐ[k] ℂ := { c with commutes' := fun r => RingHom.congr_fun hc r }
  by_contra hbc
  have n1 : A ≠ B := fun e => hab (RingHom.ext fun x => (congrArg (fun f : k' →ₐ[k] ℂ => f x) e).symm)
  have n2 : A ≠ D := fun e => hac (RingHom.ext fun x => (congrArg (fun f : k' →ₐ[k] ℂ => f x) e).symm)
  have n3 : B ≠ D := fun e => hbc (RingHom.ext fun x => congrArg (fun f : k' →ₐ[k] ℂ => f x) e)
  have h3 : ({A, B, D} : Finset (k' →ₐ[k] ℂ)).card = 3 := Finset.card_eq_three.2 ⟨A, B, D, n1, n2, n3, rfl⟩
  have := Finset.card_le_univ ({A, B, D} : Finset (k' →ₐ[k] ℂ))
  omega
theorem real_comp [IsTotallyReal k] (h : k ≤ k') (ψ : k' →+* ℂ) : (conjugate ψ).comp (incl h) = ψ.comp (incl h) := by
  rw [conj_comp]
  exact ComplexEmbedding.isReal_iff.1 (isReal_mk_iff.1 (IsTotallyReal.isReal (InfinitePlace.mk (ψ.comp (incl h)))))
theorem sig_ne (C : CycExt k k' 2 s σ η) (ψ : k' →+* ℂ) : ψ.comp σ.toRingHom ≠ ψ := fun e => by
  have : σ = 1 := RingEquiv.ext fun x => ψ.injective (RingHom.congr_fun e x)
  have h := BaseChangeAndInduction.Ar.dvd_of_pow C 1 (by rw [pow_one, this])
  omega
theorem comp_sig [IsTotallyReal k] [IsTotallyComplex k'] (C : CycExt k k' 2 s σ η) (ψ : k' →+* ℂ) :
    ψ.comp σ.toRingHom = conjugate ψ :=
  ext2 C ψ _ _ (by ext a; exact congrArg ψ (cyc_fix C a)) (real_comp C.le ψ) (sig_ne C ψ) (conj_ne ψ)
def vb [IsTotallyReal k] (h : k ≤ k') (w : CP k') : RP k := ⟨w.1.comap (incl h), IsTotallyReal.isReal _⟩
theorem emb_comp [IsTotallyReal k] (h : k ≤ k') (w : CP k') : w.1.embedding.comp (incl h) = (vb h w).1.embedding := by
  have e : (vb h w).1 = InfinitePlace.mk (w.1.embedding.comp (incl h)) := by
    show w.1.comap (incl h) = _
    conv_lhs => rw [← w.1.mk_embedding, InfinitePlace.comap_mk]
  have r : ComplexEmbedding.IsReal (w.1.embedding.comp (incl h)) :=
    isReal_mk_iff.1 (e ▸ (vb h w).2)
  rw [e]; exact (embedding_mk_eq_of_isReal r).symm
theorem vb_bijective [IsTotallyReal k] [IsTotallyComplex k'] (C : CycExt k k' 2 s σ η) : Function.Bijective (vb (k' := k') C.le) := by
  constructor
  · intro w₁ w₂ e
    have h1 : w₂.1.embedding.comp (incl C.le) = w₁.1.embedding.comp (incl C.le) := by rw [emb_comp, emb_comp, e]
    apply Subtype.ext
    by_cases h : w₂.1.embedding = w₁.1.embedding
    · rw [← w₁.1.mk_embedding, ← w₂.1.mk_embedding, h]
    · have := ext2 C w₁.1.embedding _ _ h1 (real_comp C.le _) h (conj_ne _)
      rw [← w₁.1.mk_embedding, ← w₂.1.mk_embedding, this, mk_conjugate_eq]
  · intro v
    let _ := (incl C.le).toAlgebra
    obtain ⟨w, hw⟩ := InfinitePlace.comap_surjective (k := k) (K := k') v.1
    exact ⟨⟨w, IsTotallyComplex.isComplex w⟩, Subtype.ext hw⟩
theorem pz_eq_qz_of_conjugation_stable [IsTotallyReal k] [IsTotallyComplex k'] (C : CycExt k k' 2 s σ η) {n : ℕ} (T : Cusp k' (Fin n)) (hn : 0 < n)
    (hA : cjI σ {cf T hn} = {cf T hn}) (w : CP k') : pz (T.parC w) = antiholomorphicExponents (T.parC w) := by
  have I := LocalHarmonicAnalysis.locAll.2.1
  have e := pE_comp_eq_of_cjI_eq I {cf T hn} σ hA w.1.embedding
  rw [comp_sig C, isobaricEmbeddingParam_conjugate, isobaricEmbeddingParam_embedding] at e
  have e' : negateWeights₃ (T.parC w) = T.parC w := by simpa [complexPlaceParameters] using e
  rw [← qPart_negWeight (T.parC w), e']
end UnitaryWhittaker.GammaQuotientDivisor
end
end
section
open NumberField Filter Complex Polynomial
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryWhittaker.GammaQuotientDivisor
open AutomorphicRepresentationsGL hiding WBC
open CharactersWithLocalConditions AutomorphicTensorProduct BaseChangeAndInduction BaseChangeAndInduction.Ar AutomorphicTensorProduct.ComplexGammaQuotient InfinitePlace
variable {k k' : Fld} [NumberField k] [NumberField k']
def CharacterMultisetAt {ι : Type} {n : ℕ} (l : ι → Fin n → ℤ) (z : ι → Fin n → ℂ) (w : ι) : Multiset (ℤ × ℂ) :=
  Finset.univ.val.map fun j => (l w j, z w j)
theorem gR_map_eq_prod {n : ℕ} (A : Fin n → ℤ × ℂ) (s : ℂ) :
    Ar.gR (Finset.univ.val.map A) s = ∏ i, RankinSelbergTheory.iC (A i).1 (s + (A i).2) / RankinSelbergTheory.iC (A i).1 (1 - s - (A i).2) := by
  simp only [Ar.gR, Multiset.map_map, Function.comp]; rfl
theorem gR_sum {ι : Type} [Fintype ι] (M : ι → Multiset (ℤ × ℂ)) (s : ℂ) : Ar.gR (∑ w, M w) s = ∏ w, Ar.gR (M w) s :=
  prod_sum_map Finset.univ M _
theorem exists_gammaQuotient_eq_mul_gR (M : TotallyRealFunctoriality.MbX) {K : Fld} [NumberField K] [IsTotallyComplex K] {n : ℕ} (π : Cusp K (Fin n)) (hn : 0 < n)
    (u : π.Unitary) {e : RP K → Fin n → ℕ} {uu : RP K → Fin n → ℂ} {l : CP K → Fin n → ℤ} {z : CP K → Fin n → ℂ}
    (hI : RankinSelbergTheory.Ind π e uu l z) (χ : Cusp K (Fin 1)) (uχ : χ.Unitary) (b : CP K → ℤ × ℂ) (hb : ∀ w, χ.parC w = {b w})
    {x y : ℂ → ℂ} (h : RankinSelbergTheory.Gam π χ x y) : ∃ C : ℂ, C ≠ 0 ∧ MeromorphicEq (fun s => x s / y s)
      fun s => C * Ar.gR (∑ w, (CharacterMultisetAt l z w).map fun c => (c.1 + (b w).1, c.2 + (b w).2)) s := by
  have LI := LocalHarmonicAnalysis.locAll.2.1
  obtain ⟨B, hB, eB⟩ := ex_ind LI χ
  have e0 : b = fun w => B w 0 := funext fun w => by
    have h1 := (hb w).symm.trans (eB w)
    rw [show (Finset.univ : Finset (Fin 1)).val = {0} from rfl, Multiset.map_singleton] at h1
    exact Multiset.singleton_inj.1 h1
  subst e0
  have hs := M K n 1 π χ e uu l z 0 0 _ _ x y hn one_pos u uχ hI hB h
  have hE : IsEmpty (RP K) := ⟨fun w => not_isReal_iff_isComplex.2 (IsTotallyComplex.isComplex w.1) w.2⟩
  refine ⟨∏ w : CP K, ∏ i, Complex.I ^ (l w i + (B w 0).1).natAbs, Finset.prod_ne_zero_iff.2 fun w _ =>
    Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ Complex.I_ne_zero, hs.trans (MeromorphicEq.of_eq fun s => ?_)⟩
  rw [gR_sum]
  simp only [CharacterMultisetAt, Multiset.map_map, Function.comp, gR_map_eq_prod]
  simp only [TotallyRealFunctoriality.gP, Finset.univ_eq_empty, Finset.prod_empty, one_mul, Fin.prod_univ_one, BaseChangeAndInduction.gC, mul_div_assoc,
    Finset.prod_mul_distrib]
theorem gammaQuotient_eq_prod_real (M : TotallyRealFunctoriality.MbX) {K : Fld} [NumberField K] [IsEmpty (CP K)] {n : ℕ} (π : Cusp K (Fin n)) (hn : 0 < n)
    (u : π.Unitary) {e : RP K → Fin n → ℕ} {uu : RP K → Fin n → ℂ} {l : CP K → Fin n → ℤ} {z : CP K → Fin n → ℂ}
    (hI : RankinSelbergTheory.Ind π e uu l z) (χ : Cusp K (Fin 1)) (uχ : χ.Unitary) (e0 : RP K → ℕ) (t : RP K → ℂ)
    (hχ : RankinSelbergTheory.Ind χ (fun w _ => e0 w) (fun w _ => t w) 0 0) {x y : ℂ → ℂ} (h : RankinSelbergTheory.Gam π χ x y) :
    MeromorphicEq (fun s => x s / y s) fun s => ∏ w, ∏ i, BaseChangeAndInduction.gR (e w i + e0 w) (uu w i + t w) s := by
  have hs := M K n 1 π χ e uu l z _ _ 0 0 x y hn one_pos u uχ hI hχ h
  refine hs.trans (MeromorphicEq.of_eq fun s => ?_)
  simp only [TotallyRealFunctoriality.gP, Finset.univ_eq_empty, Finset.prod_empty, mul_one, Fin.prod_univ_one]
theorem ind_char [IsEmpty (CP k)] (χ : Hecke k) (b : Bool) (t : RP k → ℝ)
    (h : ∀ w (y : ℝˣ), (χ.re w y : ℂ) = chR b.toNat (t w * Complex.I) y) :
    RankinSelbergTheory.Ind χ.cusp (fun _ _ => b.toNat) (fun w _ => t w * Complex.I) 0 0 := by
  have LI := LocalHarmonicAnalysis.locAll.2.1
  refine ⟨fun w => ?_, fun w => isEmptyElim w⟩
  obtain ⟨β, a, ε, -, -, he, hM⟩ := (((LI k 1 χ.cusp).1 w).1 _).2 rfl
  have p := Hecke.parR_cusp LI χ w b (t w) 0 fun y => by simpa using h w y
  rw [p] at he
  have ha : ∀ i, a i = (.inl (b, t w), 0) := fun i => by
    have : a i ∈ Finset.univ.val.map a := Multiset.mem_map_of_mem _ (Finset.mem_univ i)
    rw [← he] at this
    exact Multiset.mem_singleton.1 this
  have hs : realInducingCharacter β a ε = fun _ => chR b.toNat (t w * Complex.I) := by
    funext i; simp [realInducingCharacter, ha]
  have hst : realStandardModule β a ε = Submodule.span ℂ (principalSeriesKFinite fun _ : Fin 1 => chR b.toNat (t w * Complex.I)) := by
    unfold realStandardModule
    rw [hs]
    congr 1
    ext f
    exact ⟨(·.1), fun hf => ⟨hf, fun x y _ _ l => absurd l (by simp [Subsingleton.elim x y])⟩⟩
  exact ⟨_, le_rfl, Loc.isGK_span_prin, hst ▸ hM⟩
theorem re_of_inf {K : Type} [Field K] [NumberField K] (χ : Hecke K) (e : RP K → ℕ) (u : RP K → ℂ) (l : CP K → ℤ) (z : CP K → ℂ)
    (h : ArchimedeanWhittakerTheory.HasHeckeInfinityType χ e u l z) (w : RP K) (y : ℝˣ) : (χ.re w y : ℂ) = chR (e w) (u w) y := by
  have := h (Pi.mulSingle w y, 1)
  have e1 : (χ.re w y : ℂ) = (χ.χ ((Pi.mulSingle w y, 1), 1) : ℂ) := rfl
  rw [e1, this, Finset.prod_eq_single w (fun w' _ hw => by simp [Pi.mulSingle_eq_of_ne hw, chR]) (by simp)]
  simp [chC]
theorem re_hmul (a b : Hecke k) (w : RP k) (y : ℝˣ) : ((a.hmul b).re w y : ℂ) = a.re w y * b.re w y := by
  simp [Hecke.re, Hecke.hmul]
theorem parR_heckeCharCompNorm (h : k ≤ k') (χ : Hecke k) (w' : RP k') (w : RP k) (e : w'.1.comap (incl h) = w.1) :
    (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm h χ).cusp.parR w' = χ.cusp.parR w := by
  let _ := (incl h).toAlgebra
  exact Hecke.parR_nm_eq_parR LocalHarmonicAnalysis.locAll.2.1 χ w' w e
theorem realComponent_heckeCharCompNorm_refl (χ : Hecke k) (v : RP k) (t : ℝ) (h : ∀ y : ℝˣ, (χ.re v y : ℂ) = chR 0 (t * Complex.I) y) (y : ℝˣ) :
    ((LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm (le_refl k) χ).re v y : ℂ) = chR 0 (t * Complex.I) y := by
  have LI := LocalHarmonicAnalysis.locAll.2.1
  have p1 : χ.cusp.parR v = {(.inl (false, t), 0)} := Hecke.parR_cusp LI χ v false t 0 fun y => by simpa using h y
  have p2 := parR_heckeCharCompNorm (le_refl k) χ v v (by
    have e : incl (le_refl k) = RingHom.id k := by ext x; rfl
    rw [e]; exact InfinitePlace.ext _ _ fun x => rfl)
  obtain ⟨e, t', x, hx⟩ := char_real _ ((LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm (le_refl k) χ).re_cont v)
  have p3 := Hecke.parR_cusp LI _ v e t' x hx
  rw [p2, p1] at p3
  have p4 := Multiset.singleton_inj.1 p3
  simp only [Prod.mk.injEq, Sum.inl.injEq] at p4
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := p4
  simpa using hx y
theorem parC_heckeCharCompNorm_of_real [IsTotallyReal k] (h : k ≤ k') (χ : Hecke k) (t : RP k → ℝ)
    (hχ : ∀ v (y : ℝˣ), (χ.re v y : ℂ) = chR 0 (t v * Complex.I) y) (w : CP k') :
    (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm h χ).cusp.parC w = {(0, t (vb h w) * Complex.I)} := by
  have LI := LocalHarmonicAnalysis.locAll.2.1
  rw [← embeddingParam_embedding₂]
  let _ := (incl h).toAlgebra
  show (χ.nm k').cusp.parameterAtEmbedding _ = _
  rw [Hecke.hecke_norm_embeddingParam LI]
  show χ.cusp.parameterAtEmbedding (w.1.embedding.comp (incl h)) = _
  have hr : (InfinitePlace.mk (w.1.embedding.comp (incl h))).IsReal := IsTotallyReal.isReal _
  unfold Cusp.parameterAtEmbedding
  rw [dif_pos hr]
  have hv : (⟨_, hr⟩ : RP k) = vb h w := Subtype.ext (by
    show _ = w.1.comap (incl h)
    conv_rhs => rw [← w.1.mk_embedding, InfinitePlace.comap_mk])
  rw [hv, Hecke.parR_cusp LI χ (vb h w) false (t (vb h w)) 0 fun y => by simpa using hχ _ y]
  simp [restrictRealParameterToComplex]
theorem gR_succ_mul_gR_eq_I_mul_gC (e : ℕ) (u s : ℂ) : BaseChangeAndInduction.gR (e + 1) u s * BaseChangeAndInduction.gR e u s = Complex.I * BaseChangeAndInduction.gC 0 u s := by
  have hp : Complex.I ^ ((e + 1) % 2) * Complex.I ^ (e % 2) = Complex.I := by
    rcases Nat.mod_two_eq_zero_or_one e with h | h
    · rw [h, show (e + 1) % 2 = 1 by omega]; simp
    · rw [h, show (e + 1) % 2 = 0 by omega]; simp
  simp only [BaseChangeAndInduction.gR, BaseChangeAndInduction.gC, Int.natAbs_zero, pow_zero, one_mul]
  have q : ∀ A B a b c d : ℂ, A * a / b * (B * c / d) = (A * B) * (c * a / (d * b)) := fun A B a b c d => by ring
  rw [← iR_mul_iR_succ_eq_iC e (s + u), ← iR_mul_iR_succ_eq_iC e (1 - s - u), q, hp]
theorem prod_gR_duplication {ι : Type} [Fintype ι] {n : ℕ} (e : ι → Fin n → ℕ) (u : ι → Fin n → ℂ) (s : ℂ) :
    (∏ b : Bool, ∏ w, ∏ i, BaseChangeAndInduction.gR (e w i + b.toNat) (u w i) s) =
      (∏ _w : ι, ∏ _i : Fin n, Complex.I) * Ar.gR (∑ w, Finset.univ.val.map fun i => ((0 : ℤ), u w i)) s := by
  rw [gR_sum, Fintype.prod_bool, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun w _ => ?_
  rw [← Finset.prod_mul_distrib, gR_map_eq_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [Bool.toNat_true, Bool.toNat_false, add_zero]
  rw [gR_succ_mul_gR_eq_I_mul_gC]
  simp [BaseChangeAndInduction.gC]
theorem euler' (gl : Glob) (h : k ≤ k') {n : ℕ} (hn : 0 < n) {p : Cusp k' (Fin n)} {q : Cusp k (Fin n)} (η : Hecke k) (up : p.Unitary)
    (ut : ∀ b : Bool, (q.tw (η.pow b.toNat)).Unitary) (hW : IsWeakAutomorphicInduction h {cf p hn} (twistOrbitSum η 2 {cf q hn})) :
    ∀ᶠ v in cofinite, ∏ _i : _root_.Unit, (pr1 h (cf p hn) up).eul v =
      ∏ b : Bool, (pr1 (le_refl k) (cf (q.tw (η.pow b.toNat)) hn) (ut b)).eul v := by
  filter_upwards [hW] with v hv
  have o : satI (twistOrbitSum η 2 {cf q hn}) v = sat ((q.tw (η.pow (0 : ℕ))).loc v) + sat ((q.tw (η.pow (1 : ℕ))).loc v) := by
    simp [twistOrbitSum, twI, Finset.sum_range_succ, satI]
  rw [o] at hv
  simp only [pair_one_euler_refl gl, Fintype.prod_bool, Finset.univ_unique, Finset.prod_singleton, pair_one_euler_eq_prod_expand gl h]
  simp only [Bool.toNat_true, Bool.toNat_false]
  have e2 : ∀ X Z : Multiset ℂ, eulerPolynomial₂ (X + Z) = eulerPolynomial₂ X * eulerPolynomial₂ Z := fun X Z => by
    simp only [eulerPolynomial₂, Multiset.map_add, Multiset.prod_add]
  rw [mul_comm, ← e2, hv, ← finprod_mem_coe_finset]
  simp only [Finset.mem_coe, AutomorphicTensorProduct.mem_placesOver₅]
  refine finprod_mem_congr rfl fun w _ => ?_
  simp [satI]
end UnitaryWhittaker.GammaQuotientDivisor
end
end
section
open NumberField Filter Complex Polynomial
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryWhittaker.GammaQuotientDivisor
open AutomorphicRepresentationsGL hiding WBC
open CharactersWithLocalConditions AutomorphicTensorProduct BaseChangeAndInduction BaseChangeAndInduction.Ar AutomorphicTensorProduct.ComplexGammaQuotient InfinitePlace
variable {k k' : Fld} [NumberField k] [NumberField k']
theorem chR_mul (e : ℕ) (u : ℂ) (y : ℝ) : chR 0 u y * chR e 0 y = chR e u y := by
  simp [chR, mul_comm]
theorem re_eta {s : G} {σ : k' ≃+* k'} {η : Hecke k} (C : CycExt k k' 2 s σ η) [IsTotallyComplex k'] (b : Bool) (w : RP k) (y : ℝˣ) :
    ((η.pow b.toNat).re w y : ℂ) = chR b.toNat 0 y := by
  have e2 : (η.pow b.toNat).re w y = η.re w y ^ (b.toNat : ℤ) := by simp [Hecke.re, Hecke.pow]
  rw [e2]
  cases b
  · simp [chR]
  · simpa using QuadraticCharacterInduction.eta_re C w y
theorem gammaQuotient_baseChange_identity (M : TotallyRealFunctoriality.MbX) (LG : GammaComparisonOverExtensions) (gl : Glob) (FE : RankinSelbergTheory.GlobalFunctionalEquation₂) (P1h : P1) [IsTotallyReal k] [IsCMField k'] {s : G}
    {σ : k' ≃+* k'} {η : Hecke k} (C : CycExt k k' 2 s σ η) {n : ℕ} (hn : 0 < n) (ρ : Cusp k (Fin n)) (T : Cusp k' (Fin n))
    (uρ : ρ.Unitary) (uT : T.Unitary) (hW : WBC C.le {cf ρ hn} {cf T hn}) {e : RP k → Fin n → ℕ} {u : RP k → Fin n → ℂ}
    {l₀ : CP k → Fin n → ℤ} {z₀ : CP k → Fin n → ℂ} {e' : RP k' → Fin n → ℕ} {u' : RP k' → Fin n → ℂ}
    {l : CP k' → Fin n → ℤ} {z : CP k' → Fin n → ℂ} (hρ : RankinSelbergTheory.Ind ρ e u l₀ z₀) (hT : RankinSelbergTheory.Ind T e' u' l z) (t : RP k → ℝ)
    (χ : Hecke k) (hU : UH χ) (hχ : ∀ v (y : ℝˣ), (χ.re v y : ℂ) = chR 0 (t v * Complex.I) y) :
    ∃ D : ℂ, D ≠ 0 ∧ MeromorphicEq (Ar.gR (∑ w, (CharacterMultisetAt l z w).map fun c => (c.1, c.2 + t (vb C.le w) * Complex.I)))
      fun s => D * Ar.gR (∑ v, Finset.univ.val.map fun i => ((0 : ℤ), u v i + t v * Complex.I)) s := by
  have : IsEmpty (CP k) := ⟨fun w => not_isReal_iff_isComplex.2 w.2 (IsTotallyReal.isReal w.1)⟩
  have uA : AutomorphicTensorProduct.Unit {cf ρ hn} := fun x hx => by rw [Multiset.mem_singleton.1 hx]; exact uρ
  have uA' : AutomorphicTensorProduct.Unit {cf T hn} := fun x hx => by rw [Multiset.mem_singleton.1 hx]; exact uT
  obtain ⟨-, -, -, -, hwai⟩ := (P1h k k' 2 s σ η C Nat.prime_two _ _ _ _ uA uA uA' uA').1 hW
  have ue := fun b : Bool => unitary_cyclicChar_pow C Nat.prime_two b.toNat
  have ut : ∀ b : Bool, (ρ.tw (η.pow b.toNat)).Unitary := fun b => uρ.tw (ue b)
  obtain ⟨c, hc0, -, -, hinf⟩ := LG k _root_.Unit Bool (fun _ => pr1 C.le (cf T hn) uT)
    (fun b => pr1 (le_refl k) (cf (ρ.tw (η.pow b.toNat)) hn) (ut b)) (euler' gl C.le hn η uT ut hwai)
  have uχ : χ.cusp.Unitary := (Hecke.unitary_iff χ).2 hU
  obtain ⟨x, y, hxy⟩ := gam_ex FE (cf T hn) uT (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm C.le χ) (LocalCoefficients.BaseChangeRankOne.unitary_heckeCharCompNorm C.le uχ)
  set χ₀ := LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm (le_refl k) χ with hχ₀
  have u0 : χ₀.cusp.Unitary := LocalCoefficients.BaseChangeRankOne.unitary_heckeCharCompNorm (le_refl k) uχ
  have u1 : ∀ b : Bool, (χ₀.hmul (η.pow b.toNat)).cusp.Unitary := fun b => by
    rw [← Hecke.cusp_tw]; exact u0.tw (ue b)
  have ex : ∀ b : Bool, ∃ x' y' : ℂ → ℂ, RankinSelbergTheory.Gam ρ (χ₀.hmul (η.pow b.toNat)).cusp x' y' := fun b => by
    obtain ⟨a₀, b₀, h⟩ := FE k n 1 ρ _ hn one_pos uρ (u1 b)
    exact ⟨a₀, b₀, h _ _ uρ (u1 b) (RankinSelbergTheory.WhittakerModels.same_self _) (RankinSelbergTheory.WhittakerModels.same_self _)⟩
  choose x' y' hxy' using ex
  have idn := hinf χ (fun _ => x) (fun _ => y) x' y' hU (fun _ => hxy) (fun b => by
    show RankinSelbergTheory.Gam (ρ.tw (η.pow b.toNat)) ((Hecke.one k).cusp.tw χ₀) (x' b) (y' b)
    rw [Hecke.one_cusp_twist]
    exact gam_tw' gl hn one_pos _ (by rw [Hecke.cusp_tw]; exact hxy' b))
  obtain ⟨D1, hD1, e1⟩ := exists_gammaQuotient_eq_mul_gR M T hn uT hT (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm C.le χ).cusp (LocalCoefficients.BaseChangeRankOne.unitary_heckeCharCompNorm C.le uχ)
    (fun w => (0, t (vb C.le w) * Complex.I)) (parC_heckeCharCompNorm_of_real C.le χ t hχ) (by have := hxy; rwa [Hecke.one_cusp_twist] at this)
  simp only [add_zero] at e1
  have hInd : ∀ b : Bool, RankinSelbergTheory.Ind (χ₀.hmul (η.pow b.toNat)).cusp (fun _ _ => b.toNat) (fun w _ => t w * Complex.I) 0 0 := fun b =>
    ind_char _ b t fun w y => by
      rw [re_hmul, realComponent_heckeCharCompNorm_refl χ w (t w) (hχ w) y, re_eta C b w y, chR_mul]
  have e2 := fun b : Bool => gammaQuotient_eq_prod_real M ρ hn uρ hρ _ (u1 b) (fun _ => b.toNat) (fun w => t w * Complex.I) (hInd b) (hxy' b)
  have E2 := MeromorphicEq.prod Finset.univ fun b _ => e2 b
  have mY : IsMeromorphicNowhereLocallyZero fun s => ∏ b, y' b s := IsMeromorphicNowhereLocallyZero.prod _ fun b _ => meromorphic_of_gammaFactor₂ (hxy' b)
  have cf0 := finprod_ne hc0
  have key : MeromorphicEq (fun s => x s / y s) fun s => (∏ᶠ v, c v)⁻¹ * ∏ b, x' b s / y' b s := by
    show ∀ᶠ s in codiscrete ℂ, _ = _
    filter_upwards [(meromorphic_of_gammaFactor₂ hxy).ne, mY.ne] with s h3 h4
    have := idn s
    simp only [Finset.univ_unique, Finset.prod_const, Finset.card_singleton, pow_one] at this
    rw [Finset.prod_div_distrib, div_eq_iff h3]
    field_simp
    linear_combination this
  refine ⟨D1⁻¹ * ((∏ᶠ v, c v)⁻¹ * ∏ _w : RP k, ∏ _i : Fin n, Complex.I), mul_ne_zero (inv_ne_zero hD1)
    (mul_ne_zero (inv_ne_zero cf0) (Finset.prod_ne_zero_iff.2 fun _ _ => Finset.prod_ne_zero_iff.2 fun _ _ => Complex.I_ne_zero)), ?_⟩
  have h5 := e1.symm.trans (key.trans (MeromorphicEq.mul (MeromorphicEq.rfl (f := fun _ => (∏ᶠ v, c v)⁻¹)) E2))
  have h6 := MeromorphicEq.mul (MeromorphicEq.rfl (f := fun _ => D1⁻¹)) h5
  refine (MeromorphicEq.of_eq fun s => ?_).trans (h6.trans (MeromorphicEq.of_eq fun s => ?_))
  · exact (inv_mul_cancel_left₀ hD1 _).symm
  · rw [prod_gR_duplication e (fun w i => u w i + t w * Complex.I) s]; ring
end UnitaryWhittaker.GammaQuotientDivisor
end
end
section
open NumberField Filter Complex
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryWhittaker.GammaQuotientDivisor
open AutomorphicRepresentationsGL hiding WBC
open CharactersWithLocalConditions AutomorphicTensorProduct BaseChangeAndInduction BaseChangeAndInduction.Ar AutomorphicTensorProduct.ComplexGammaQuotient InfinitePlace
variable {k k' : Fld} [NumberField k] [NumberField k']
theorem pz_sum_map_translate {ι : Type} [Fintype ι] (X : ι → Multiset (ℤ × ℂ)) (c : ι → ℂ) :
    pz (∑ w, (X w).map fun x => (x.1, x.2 + c w)) = ∑ w, (pz (X w)).map (· + c w) := by
  rw [pPart_sum₂]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [pz, Multiset.map_map, Function.comp]
  exact Multiset.map_congr rfl fun x _ => by ring
theorem qz_sum_map_translate {ι : Type} [Fintype ι] (X : ι → Multiset (ℤ × ℂ)) (c : ι → ℂ) :
    antiholomorphicExponents (∑ w, (X w).map fun x => (x.1, x.2 + c w)) = ∑ w, (antiholomorphicExponents (X w)).map (· + c w) := by
  rw [qPart_sum₂]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [antiholomorphicExponents, Multiset.map_map, Function.comp]
  exact Multiset.map_congr rfl fun x _ => by ring
theorem pz_map_zero_weight {n : ℕ} (a : Fin n → ℂ) : pz (Finset.univ.val.map fun i => ((0 : ℤ), a i)) = Finset.univ.val.map a := by
  rw [pz, Multiset.map_map]; exact Multiset.map_congr rfl fun i _ => by simp
theorem qz_map_zero_pair {n : ℕ} (a : Fin n → ℂ) : antiholomorphicExponents (Finset.univ.val.map fun i => ((0 : ℤ), a i)) = Finset.univ.val.map a := by
  rw [antiholomorphicExponents, Multiset.map_map]; exact Multiset.map_congr rfl fun i _ => by simp
theorem pz_qz_characterMultisetAt_eq_parC (M : TotallyRealFunctoriality.MbX) (FE : RankinSelbergTheory.GlobalFunctionalEquation₂) {K : Fld} [NumberField K] [IsCMField K] {n : ℕ} (hn : 0 < n) (T : Cusp K (Fin n))
    (uT : T.Unitary) {e' : RP K → Fin n → ℕ} {u' : RP K → Fin n → ℂ} {l : CP K → Fin n → ℤ} {z : CP K → Fin n → ℂ}
    (hT : RankinSelbergTheory.Ind T e' u' l z) (w : CP K) : pz (CharacterMultisetAt l z w) = pz (T.parC w) ∧ antiholomorphicExponents (CharacterMultisetAt l z w) = antiholomorphicExponents (T.parC w) := by
  have LI := LocalHarmonicAnalysis.locAll.2.1
  obtain ⟨A, hA, eA⟩ := ex_ind LI T
  refine pz_eq_and_qz_eq_of_weight_twists (CharacterMultisetAt l z) (fun w => T.parC w) (fun a => ?_) w
  obtain ⟨μ, uμ, -, hμ⟩ := ex_mu a
  obtain ⟨x, y, hxy⟩ := FE K n 1 T μ.cusp hn one_pos uT uμ
  have h := hxy _ _ uT uμ (RankinSelbergTheory.WhittakerModels.same_self _) (RankinSelbergTheory.WhittakerModels.same_self _)
  have hb : ∀ w, μ.cusp.parC w = {(2 * a w, (0 : ℂ))} := fun w => Hecke.complexParam_cusp_eq LI μ w _ _ (hμ w)
  obtain ⟨C1, hC1, e1⟩ := exists_gammaQuotient_eq_mul_gR M T hn uT hT μ.cusp uμ (fun w => (2 * a w, 0)) hb h
  obtain ⟨C2, hC2, e2⟩ := exists_gammaQuotient_eq_mul_gR M T hn uT hA μ.cusp uμ (fun w => (2 * a w, 0)) hb h
  have hZ : ∀ X : CP K → Multiset (ℤ × ℂ), (∑ w, (X w).map fun c => (c.1 + 2 * a w, c.2 + (0 : ℂ))) = sh a X := fun X => by
    simp only [sh, add_zero]
  have hX : CharacterMultisetAt (fun w i => (A w i).1) (fun w i => (A w i).2) = fun w => T.parC w := funext fun w => by
    rw [eA w]; rfl
  simp only [hZ, hX] at e1 e2
  have e3 := e1.symm.trans e2
  have e4 : MeromorphicEq (Ar.gR (sh a (CharacterMultisetAt l z))) fun s => (C1⁻¹ * C2) * Ar.gR (sh a fun w => T.parC w) s := by
    have := MeromorphicEq.mul (MeromorphicEq.rfl (f := fun _ => C1⁻¹)) e3
    exact (MeromorphicEq.of_eq fun s => (inv_mul_cancel_left₀ hC1 _).symm).trans (this.trans (MeromorphicEq.of_eq fun s => by ring))
  exact pz_add_qz_eq_of_gammaQuotient_eq (mul_ne_zero (inv_ne_zero hC1) hC2) e4
theorem half_eq {P U : Multiset ℂ} (h : P + P = U + U) : P = U := by
  ext y
  have := congrArg (Multiset.count y) h
  simp only [Multiset.count_add] at this
  omega
end UnitaryWhittaker.GammaQuotientDivisor
namespace UnitaryWhittaker
open AutomorphicRepresentationsGL hiding WBC
open CharactersWithLocalConditions AutomorphicTensorProduct BaseChangeAndInduction BaseChangeAndInduction.Ar AutomorphicTensorProduct.ComplexGammaQuotient InfinitePlace GammaQuotientDivisor
theorem infinitesimalCharacter_baseChange_totallyReal (M : TotallyRealFunctoriality.MbX) : TotallyRealFunctoriality.InfinitesimalCharBaseChange := by
  intro k k' _ _ _ s σ η C _ hTR n hn ρ T e u l₀ z₀ e' u' l z uρ uT hW hρ hT v w hw
  have : IsTotallyReal k := hTR
  have gl := BaseChangeAndInduction.Main.glob
  have FE := RankinSelbergTheory.Main.fe
  have uA : AutomorphicTensorProduct.Unit {cf ρ hn} := fun x hx => by rw [Multiset.mem_singleton.1 hx]; exact uρ
  have uA' : AutomorphicTensorProduct.Unit {cf T hn} := fun x hx => by rw [Multiset.mem_singleton.1 hx]; exact uT
  obtain ⟨hcj, -⟩ := (BaseChangeAndInduction.Main.p1 k k' 2 s σ η C Nat.prime_two _ _ _ _ uA uA uA' uA').1 hW
  have hpq := fun w => pz_qz_characterMultisetAt_eq_parC M FE hn T uT hT w
  have hself := fun w => pz_eq_qz_of_conjugation_stable C T hn hcj w
  have hPQ : ∀ w, antiholomorphicExponents (CharacterMultisetAt l z w) = pz (CharacterMultisetAt l z w) := fun w => by
    rw [(hpq w).1, (hpq w).2, hself w]
  let E := Equiv.ofBijective _ (vb_bijective C)
  have hd := ArchimedeanWhittakerTheory.HeckeCharacterDensity.heckeInfinityTypeDensity_holds k (fun _ => 0) (fun _ => 0)
  have hD := (Function.Surjective.denseRange (Prod.fst_surjective (α := RP k → ℝ) (β := CP k → ℝ))).dense_image continuous_fst hd
  have key := eq_of_sum_map_imaginary_shift_eq (fun v => pz (CharacterMultisetAt l z (E.symm v)) + antiholomorphicExponents (CharacterMultisetAt l z (E.symm v)))
    (fun v => Finset.univ.val.map (u v) + Finset.univ.val.map (u v)) _ hD (fun t ht => by
      obtain ⟨t₀, ⟨χ, hU, hI⟩, rfl⟩ := ht
      have hχ := re_of_inf χ _ _ _ _ hI
      obtain ⟨D, hD0, eD⟩ := gammaQuotient_baseChange_identity M BaseChangeAndInduction.Main.gammaComparisonOverExtensions_holds gl FE BaseChangeAndInduction.Main.p1 C hn ρ T uρ uT hW hρ hT t₀.1 χ hU hχ
      have c := pz_add_qz_eq_of_gammaQuotient_eq hD0 eD
      rw [pz_sum_map_translate, qz_sum_map_translate, pPart_sum₂, qPart_sum₂] at c
      simp only [pz_map_zero_weight, qz_map_zero_pair] at c
      have L : (∑ j, (pz (CharacterMultisetAt l z (E.symm j)) + antiholomorphicExponents (CharacterMultisetAt l z (E.symm j))).map (· + (t₀.1 j : ℂ) * Complex.I)) =
          (∑ w, (pz (CharacterMultisetAt l z w)).map (· + (t₀.1 (vb C.le w) : ℂ) * Complex.I)) +
            ∑ w, (antiholomorphicExponents (CharacterMultisetAt l z w)).map (· + (t₀.1 (vb C.le w) : ℂ) * Complex.I) := by
        rw [← Finset.sum_add_distrib, ← Equiv.sum_comp E]
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [Equiv.symm_apply_apply, Multiset.map_add]
        rfl
      have R : (∑ j, (Finset.univ.val.map (u j) + Finset.univ.val.map (u j)).map (· + (t₀.1 j : ℂ) * Complex.I)) =
          (∑ v, Finset.univ.val.map fun i => u v i + (t₀.1 v : ℂ) * Complex.I) +
            ∑ v, Finset.univ.val.map fun i => u v i + (t₀.1 v : ℂ) * Complex.I := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Multiset.map_add, Multiset.map_map]
        rfl
      show (∑ j, (pz (CharacterMultisetAt l z (E.symm j)) + antiholomorphicExponents (CharacterMultisetAt l z (E.symm j))).map (· + (t₀.1 j : ℂ) * Complex.I)) =
        ∑ j, (Finset.univ.val.map (u j) + Finset.univ.val.map (u j)).map (· + (t₀.1 j : ℂ) * Complex.I)
      rw [L, R]
      exact c)
  have kv := key v
  have hv : E.symm v = w := E.symm_apply_eq.2 (Subtype.ext hw.symm)
  simp only [hv, hPQ w] at kv
  have hU := half_eq kv
  constructor
  · rw [← hU]; simp [pz, CharacterMultisetAt]; rfl
  · rw [← hU, ← hPQ w]; simp [antiholomorphicExponents, CharacterMultisetAt]; rfl
end UnitaryWhittaker
end
end
