import Gln.Functoriality.SmallRank.AutomorphicForms.TotallyRealFunctoriality.TemperednessDescent
import Gln.Functoriality.SmallRank.AutomorphicForms.QuadraticInduction.TemperedAtInfinity
import Gln.Functoriality.SmallRank.RealGroups.ArchimedeanTransfer.TwoTwists
import Gln.Functoriality.SmallRank.PadicGroups.IwahoriSegments.Segments
section
open NumberField Filter Polynomial InfinitePlace
open scoped Classical
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace TotallyRealFunctoriality.TemperednessDescent
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
open ComplexEmbedding (conjugate)
section
variable {F K : Fld} [NumberField F] [NumberField K]
theorem zero_of_int {x : ℝ} (h : |x| < 1 / 2) {m : ℤ} (e : 2 * x = m) : x = 0 := by
  have b : |(m : ℝ)| < 1 := by rw [← e, abs_mul]; simp; linarith
  have b' : |m| < 1 := by exact_mod_cast b
  have z := Int.abs_lt_one_iff.1 b'
  rw [z] at e
  simpa using e
theorem unitary_of_sq_eq_one {k : Fld} [NumberField k] {χ : Hecke k} (q : ∀ a, χ.χ a ^ 2 = 1) : UH χ := fun a => by
  have e : ((χ.χ a : ℂ)) ^ 2 = 1 := by simpa using congrArg Units.val (q a)
  have n : ‖(χ.χ a : ℂ)‖ ^ 2 = 1 := by rw [← norm_pow, e, norm_one]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 n
theorem embeddingParameter_eq_restrict_realParameter (π : CF F) (w : RP F) {φ : F →+* ℂ} (hφ : InfinitePlace.mk φ = w.1) :
    π.f.parameterAtEmbedding φ = restrictRealParameterToComplex (π.f.parR w) := by
  have hh : (InfinitePlace.mk φ).IsReal := hφ ▸ w.2
  have e : (⟨_, hh⟩ : RP F) = w := Subtype.ext hφ
  simp only [Cusp.parameterAtEmbedding]
  rw [dif_pos hh, e]
theorem exists_mem_restrictRealComplex_re_eq {φ : Multiset (SymmetricPowerDeduction.RI × ℝ)} {a : SymmetricPowerDeduction.RI × ℝ} (ha : a ∈ φ) : ∃ b ∈ restrictRealParameterToComplex φ, b.2.re = a.2 := by
  rcases a with ⟨c | c, x⟩
  · exact ⟨_, Multiset.mem_bind.2 ⟨_, ha, Multiset.mem_singleton_self _⟩, by simp⟩
  · exact ⟨_, Multiset.mem_bind.2 ⟨_, ha, Multiset.mem_cons_self _ _⟩, by simp⟩
theorem re_half {A' : Isob K} (h : ∀ σ ∈ A', ∀ φ, ∀ a ∈ σ.f.parameterAtEmbedding φ, a.2.re = 0) (φ : K →+* ℂ) {p : ℂ} (hp : p ∈ isobaricInfinitesimalCharacter A' φ) :
    ∃ l : ℤ, 2 * p.re = l := by
  rw [Ar.isobaricInfChar_eq_pPart] at hp
  obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 hp
  obtain ⟨σ, hσ, m⟩ := Multiset.mem_bind.1 ha
  refine ⟨a.1, ?_⟩
  simp [h σ hσ φ a m]
  ring
theorem mem_inf_one (π : CF F) {φ : F →+* ℂ} {b : ℤ × ℂ} (hb : b ∈ π.f.parameterAtEmbedding φ) : b.2 + (b.1 : ℂ) / 2 ∈ isobaricInfinitesimalCharacter {π} φ := by
  rw [Ar.isobaricInfChar_eq_pPart]
  exact Multiset.mem_map.2 ⟨b, by simpa [pE] using hb, rfl⟩
theorem parR_snd_eq_zero_of_WBC (hi : InfinitesimalCharInSquare) (hm : RankinSelbergTheory.ArchimedeanComponentProperty) [IsTotallyReal F] (Q : QuadraticTowerSquare F) (π : CF F) (u : π.f.Unitary) {A' : Isob Q.k}
    (uA : AutomorphicTensorProduct.Unit A') (W : WBC Q.le {π} A') (h : ∀ σ ∈ A', ∀ φ, ∀ a ∈ σ.f.parameterAtEmbedding φ, a.2.re = 0) (w : RP F) :
    ∀ a ∈ π.f.parR w, a.2 = 0 := by
  intro a ha
  obtain ⟨φ', e⟩ := InductionLocalClassLemmas.ext_emb Q.le w.1.embedding
  have E := hi F Q {π} A' (TotallyRealFunctoriality.unit_one π.2 u) uA W φ'
  rw [e] at E
  obtain ⟨b, hb, hr⟩ := exists_mem_restrictRealComplex_re_eq ha
  have m := mem_inf_one π (φ := w.1.embedding) (b := b) (by rw [embeddingParameter_eq_restrict_realParameter π w (mk_embedding _)]; exact hb)
  rw [← E] at m
  obtain ⟨l, hl⟩ := re_half h φ' m
  have bd := (hm F _ π.f π.2 u).1 w _ ((LocalHarmonicAnalysis.parR_iff π.f w _).2 rfl) a ha
  refine zero_of_int bd (m := l - b.1) ?_
  push_cast
  rw [← hl, ← hr]
  simp
  ring
theorem weak_induction_square (gl : Glob) (Q : QuadraticTowerSquare F) {A : Isob F} {A' : Isob Q.k} (W : WBC Q.le A A') : IsWeakAutomorphicInduction Q.le A' (dbl Q.χ₁ (dbl Q.χ₂ A)) := by
  filter_upwards [(eventually_iff_forall_placesOver (h := Q.le)).1 W, sat_dbl gl Q.χ₁ (dbl Q.χ₂ A), sat_dbl gl Q.χ₂ A, LocalCoefficients.BaseChangeRankOne.unr_ae Q.χ₁,
    LocalCoefficients.BaseChangeRankOne.unr_ae Q.χ₂] with v hv a b u1 u2
  rw [a, b]
  refine Eq.trans ?_ (Ai.finprod_places_over_eq_prod (h := Q.le) v _).symm
  refine Eq.trans (tower_eul Q u1 u2 (satI A v)).symm (Finset.prod_congr rfl fun y hy => ?_)
  rw [hv y hy, BaseChangeAndInduction.mem_placesOver₆.1 hy]
theorem re_eq_zero_of_mem_exponents_over [IsTotallyComplex F] [IsTotallyComplex K] (h : F ≤ K) {A' : Isob K} (H : ∀ σ ∈ A', ∀ φ, ∀ a ∈ σ.f.parameterAtEmbedding φ, a.2.re = 0)
    (w : CP F) {b : ℤ × ℂ} (hb : b ∈ Ar.ParameterSumOverPlace h A' w) : b.2.re = 0 := by
  obtain ⟨w', -, m⟩ := Multiset.mem_sum.1 hb
  obtain ⟨σ, hσ, m⟩ := Multiset.mem_bind.1 m
  have key : ∀ c ∈ σ.f.parC w', c.2.re = 0 := fun c hc =>
    H σ hσ w'.1.embedding c (by rw [Ar.embeddingParam_embedding₂]; exact hc)
  unfold Ar.compatibleEmbeddingParameter at m
  split_ifs at m
  · exact key b m
  · obtain ⟨c, hc, rfl⟩ := Multiset.mem_map.1 m
    exact key c hc
theorem parC_snd_re_eq_zero_of_WBC (I : In) (hm : RankinSelbergTheory.ArchimedeanComponentProperty) [IsCMField F] (Q : QuadraticTowerSquare F) (q1 : UH Q.χ₁) (q2 : UH Q.χ₂) (π : CF F) (u : π.f.Unitary) {A' : Isob Q.k}
    (uA : AutomorphicTensorProduct.Unit A') (W : WBC Q.le {π} A') (h : ∀ σ ∈ A', ∀ φ, ∀ a ∈ σ.f.parameterAtEmbedding φ, a.2.re = 0) (w : CP F) :
    ∀ a ∈ π.f.parC w, a.2.re = 0 := by
  intro a ha
  have u1 : AutomorphicTensorProduct.Unit {π} := TotallyRealFunctoriality.unit_one π.2 u
  have db : ∀ {χ : Hecke F} {B : Isob F}, UH χ → AutomorphicTensorProduct.Unit B → AutomorphicTensorProduct.Unit (dbl χ B) := fun q u τ hτ => by
    rcases Multiset.mem_add.1 hτ with m | m
    · exact u τ m
    · obtain ⟨ρ, m', rfl⟩ := Multiset.mem_map.1 m
      exact BaseChangeAndInduction.CuspFormLocalComponents₂.tw_unitary _ _ q (u ρ m')
  have uX : AutomorphicTensorProduct.Unit (dbl Q.χ₁ (dbl Q.χ₂ {π})) := db q1 (db q2 u1)
  obtain ⟨hp, -⟩ := Ar.pPart_qPart_eq_of_isWeakInduction₂ Q.le I.gammaComparisonOverExtensions₂ I.glob I.fe I.gj0 hm uA uX (weak_induction_square I.glob Q W) w
  have mX : a ∈ Ar.complexPlaceParameters (dbl Q.χ₁ (dbl Q.χ₂ {π})) w :=
    Multiset.mem_bind.2 ⟨π, Multiset.mem_add.2 (.inl (Multiset.mem_add.2 (.inl (Multiset.mem_singleton_self _)))), ha⟩
  have m1 : a.2 + (a.1 : ℂ) / 2 ∈ pz (Ar.complexPlaceParameters (dbl Q.χ₁ (dbl Q.χ₂ {π})) w) := Multiset.mem_map.2 ⟨a, mX, rfl⟩
  rw [← hp] at m1
  obtain ⟨b, hb, e⟩ := Multiset.mem_map.1 m1
  have z := re_eq_zero_of_mem_exponents_over Q.le h w hb
  have bd := (hm F _ π.f π.2 u).2 w _ ((LocalHarmonicAnalysis.parC_jC_iff_eq π.f w _).2 rfl) a ha
  refine zero_of_int bd (m := b.1 - a.1) ?_
  have r := congrArg Complex.re e
  simp [z] at r
  push_cast
  linarith
theorem del_arg (hi : InfinitesimalCharInSquare) [IsTotallyReal F] (Q : QuadraticTowerSquare F) (π : CF F) (u : π.f.Unitary) {A' : Isob Q.k} (uA : AutomorphicTensorProduct.Unit A')
    (W : WBC Q.le {π} A') (w : RP F) (hw : ∀ a ∈ π.f.parR w, a.1.isLeft ∧ a.2 = 0) (σ : CF Q.k) (hσ : σ ∈ A') :
    ∃ φ, ∀ a ∈ σ.f.parameterAtEmbedding φ, a.1 = 0 ∧ a.2.re = 0 := by
  have pure : ∀ b ∈ restrictRealParameterToComplex (π.f.parR w), b.1 = 0 ∧ b.2.re = 0 := fun b hb => by
    obtain ⟨c, hc, m⟩ := Multiset.mem_bind.1 hb
    obtain ⟨l, x⟩ := hw c hc
    rcases c with ⟨c | c, y⟩
    · have e := Multiset.mem_singleton.1 m
      subst e
      simp at x
      simp [x]
    · simp at l
  have key : ∀ φ : Q.k →+* ℂ, InfinitePlace.mk (φ.comp (incl Q.le)) = w.1 → ∀ p ∈ isobaricInfinitesimalCharacter A' φ, p.re = 0 := fun φ hφ p hp => by
    have E := hi F Q {π} A' (TotallyRealFunctoriality.unit_one π.2 u) uA W φ
    rw [E, Ar.isobaricInfChar_eq_pPart] at hp
    obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.1 hp
    have hb' : b ∈ π.f.parameterAtEmbedding (φ.comp (incl Q.le)) := by simpa [pE] using hb
    rw [embeddingParameter_eq_restrict_realParameter π w hφ] at hb'
    simp [(pure b hb').1, (pure b hb').2]
  obtain ⟨φ', e⟩ := InductionLocalClassLemmas.ext_emb Q.le w.1.embedding
  have h1 : InfinitePlace.mk (φ'.comp (incl Q.le)) = w.1 := by rw [e, mk_embedding]
  have h2 : InfinitePlace.mk ((conjugate φ').comp (incl Q.le)) = w.1 := by
    rw [Ar.conj_comp, mk_conjugate_eq, h1]
  refine ⟨φ', fun a ha => ?_⟩
  have m1 : a.2 + (a.1 : ℂ) / 2 ∈ isobaricInfinitesimalCharacter A' φ' := by
    rw [Ar.isobaricInfChar_eq_pPart]
    exact Multiset.mem_map.2 ⟨a, Multiset.mem_bind.2 ⟨σ, hσ, ha⟩, rfl⟩
  have m2 : a.2 - (a.1 : ℂ) / 2 ∈ isobaricInfinitesimalCharacter A' (conjugate φ') := by
    rw [Ar.isobaricInfChar_eq_pPart, Ar.isobaricEmbeddingParam_conjugate, Ar.pPart_negWeight]
    exact Multiset.mem_map.2 ⟨a, Multiset.mem_bind.2 ⟨σ, hσ, ha⟩, rfl⟩
  have r1 := key _ h1 _ m1
  have r2 := key _ h2 _ m2
  simp at r1 r2
  have l0 : (a.1 : ℝ) = 0 := by linarith
  exact ⟨by exact_mod_cast l0, by linarith⟩
end
end TotallyRealFunctoriality.TemperednessDescent
end
end
section
open NumberField Filter
open scoped Classical
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace TotallyRealFunctoriality
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
namespace TemperednessDescent
variable {F : Fld} [NumberField F]
theorem spl_ex {Q : QuadraticTowerSquare F} {B : Finset (AutomorphicTensorProduct.Pl F)} (sp : Q.Spl B) {v : AutomorphicTensorProduct.Pl F} (hv : v ∈ B) :
    ∃ x e, IsSplitCompletionIso (incl Q.le) v x e := by
  obtain ⟨s1, s2, -⟩ := sp v hv
  obtain ⟨w, hw⟩ := BaseChangeAndInduction.exists_placeUnder_eq₂ Q.C₁.le v
  obtain ⟨e1, he1⟩ := exists_isSplitCompletionIso_of_splitIn AutomorphicTensorProduct.places Q.C₁ Nat.prime_two hw s1
  obtain ⟨x, hx⟩ := BaseChangeAndInduction.exists_placeUnder_eq₂ Q.C₂.le w
  obtain ⟨e2, he2⟩ := exists_isSplitCompletionIso_of_splitIn AutomorphicTensorProduct.places Q.C₂ Nat.prime_two hx (s2 w hw)
  exact ⟨x, _, isSplitCompletionIso_comp he1 he2⟩
def Lift (Q : QuadraticTowerSquare F) (π : CF F) (A' : Isob Q.k) : Prop :=
  WBC Q.le {π} A' ∧ IsExactAtSplitPlaces Q.le {π} A' ∧ AutomorphicTensorProduct.Unit A' ∧ rank A' = π.rk
structure Hy : Prop where
  hIn : AutomorphicTensorProduct.In
  S : SupercuspidalCorrespondenceExists
  hv : V4
  hb : BCN
  hs : SmallExponentRigidity
  hi : InfinitesimalCharInSquare
  hf : TensorProductLocalParameters.T4f
  ht : TensorProductLocalParameters.T4i
  hm : RankinSelbergTheory.ArchimedeanComponentProperty
theorem lift_ex (H : Hy) (tr : IsTotallyRealOrCM₂ F) (π : CF F) (u : π.f.Unitary) (B : Finset (AutomorphicTensorProduct.Pl F))
    (hB : ∀ v, ¬ (π.f.loc v).Sph → v ∈ B) : ∃ (Q : QuadraticTowerSquare F) (A' : Isob Q.k), Q.Spl B ∧ Pair B Q.χ₁ Q.χ₂ ∧ Lift Q π A' := by
  obtain ⟨Q, sp, pr⟩ := H.hv F B tr
  obtain ⟨A', W, X, U, R⟩ := H.hb F Q B {π} tr sp fun v hv τ hτ => by
    rw [Multiset.mem_singleton.1 hτ]
    by_contra c
    exact hv (hB v c)
  exact ⟨Q, A', sp, pr, W, X, U (TotallyRealFunctoriality.unit_one π.2 u), by simpa [rank] using R⟩
theorem core (H : Hy) (π : UC F) (tr : IsTotallyRealOrCM₂ F) (B₀ : Finset (AutomorphicTensorProduct.Pl F))
    (D : ∀ (Q : QuadraticTowerSquare F) (A' : Isob Q.k), Q.Spl B₀ → Lift Q (ofUnitaryCusp π) A' → ∀ σ ∈ A', ∀ᶠ x in cofinite, TensorProductLocalParameters.TpS σ x) :
    TotallyRealAndCMFunctoriality.Tempered π := by
  have u : (ofUnitaryCusp π).f.Unitary := π.2.2
  have fr : {v | ¬ ((ofUnitaryCusp π).f.loc v).Sph}.Finite := by
    refine (Filter.eventually_cofinite.1 (AutomorphicTensorProduct.sph_ev H.hIn {ofUnitaryCusp π})).subset fun v hv c => hv ?_
    exact c _ (Multiset.mem_singleton_self _)
  have L : ∀ B : Finset (AutomorphicTensorProduct.Pl F), B₀ ∪ fr.toFinset ⊆ B → ∃ (Q : QuadraticTowerSquare F) (A' : Isob Q.k), Q.Spl B ∧ Pair B Q.χ₁ Q.χ₂ ∧
      Lift Q (ofUnitaryCusp π) A' ∧ (∀ σ ∈ A', ∀ x, TensorProductLocalParameters.TpF σ x) ∧ ∀ σ ∈ A', ∀ φ, ∀ a ∈ σ.f.parameterAtEmbedding φ, a.2.re = 0 := fun B hB => by
    obtain ⟨Q, A', sp, pr, Lf⟩ := lift_ex H tr (ofUnitaryCusp π) u B fun v hv =>
      hB (Finset.mem_union_right _ (fr.mem_toFinset.2 hv))
    have d := D Q A' (fun v hv => sp v (hB (Finset.mem_union_left _ hv))) Lf
    exact ⟨Q, A', sp, pr, Lf, fun σ hσ => H.hf Q.k Q.base σ (Lf.2.2.1 σ hσ) (d σ hσ),
      fun σ hσ => H.ht Q.k Q.base σ (Lf.2.2.1 σ hσ) (d σ hσ)⟩
  obtain ⟨Q, A', -, pr, Lf, -, ti⟩ := L _ (Finset.Subset.refl _)
  refine ⟨fun v => ?_, fun w => ?_, fun w => ?_⟩
  · obtain ⟨Q, A', sp, -, Lf, tf, -⟩ := L (B₀ ∪ fr.toFinset ∪ {v}) Finset.subset_union_left
    obtain ⟨x, e, he⟩ := spl_ex sp (Finset.mem_union_right _ (Finset.mem_singleton_self v))
    have t := tempered_of_exactBaseChange H.hIn.glob AutomorphicTensorProduct.segment_first_statement_holds he (ofUnitaryCusp π) Lf.2.1 fun σ hσ => tf σ hσ x
    exact ((H.hs H.S).2 F (ofUnitaryCusp π) v u).2.1.1 t
  · rcases tr with tr | tr
    · have := tr
      exact parR_snd_eq_zero_of_WBC H.hi H.hm Q (ofUnitaryCusp π) u Lf.2.2.1 Lf.1 ti w
    · exact absurd w.2 (InfinitePlace.not_isReal_iff_isComplex.2 (IsTotallyComplex.isComplex w.1))
  · rcases tr with tr | tr
    · exact absurd (IsTotallyReal.isReal w.1) (InfinitePlace.not_isReal_iff_isComplex.2 w.2)
    · have := tr
      exact parC_snd_re_eq_zero_of_WBC H.hIn H.hm Q (unitary_of_sq_eq_one fun a => (pr.1 a).1) (unitary_of_sq_eq_one fun a => (pr.1 a).2) (ofUnitaryCusp π) u Lf.2.2.1 Lf.1 ti w
end TemperednessDescent
open TemperednessDescent
theorem t4F (hIn : AutomorphicTensorProduct.In) (S : SupercuspidalCorrespondenceExists) (hv : V4) (hb : BCN) (hs : SmallExponentRigidity) (hi : InfinitesimalCharInSquare) (hf : TensorProductLocalParameters.T4f) (ht : TensorProductLocalParameters.T4i) (hm : RankinSelbergTheory.ArchimedeanComponentProperty) : TemperedEverywhereOfAlmostEverywhere := by
  intro F _ π tr ae
  have T : ∀ᶠ v in cofinite, TensorProductLocalParameters.TpS (ofUnitaryCusp π) v := by
    filter_upwards [ae, AutomorphicTensorProduct.sph_ev hIn {ofUnitaryCusp π}] with v a b
    exact (((hs S).2 F (ofUnitaryCusp π) v π.2.2).2.2.2 (b _ (Multiset.mem_singleton_self _))).1 a
  exact core ⟨hIn, S, hv, hb, hs, hi, hf, ht, hm⟩ π tr ∅ fun Q A' _ Lf σ hσ => satake_norm_one_of_weakBaseChange hIn (ofUnitaryCusp π) Lf.1 T σ hσ
theorem c3t (hIn : AutomorphicTensorProduct.In) (S : SupercuspidalCorrespondenceExists) (hv : V4) (hb : BCN) (hs : SmallExponentRigidity) (hi : InfinitesimalCharInSquare) (hf : TensorProductLocalParameters.T4f) (ht : TensorProductLocalParameters.T4i) (hm : RankinSelbergTheory.ArchimedeanComponentProperty)
    (hd : TensorProductLocalParameters.Del 5) : C3T := by
  intro F _ π tr h
  refine core ⟨hIn, S, hv, hb, hs, hi, hf, ht, hm⟩ π tr ∅ fun Q A' _ Lf σ hσ => hd Q.k Q.base σ (Lf.2.2.1 σ hσ) (.inl ?_)
  have r : σ.rk ≤ rank A' := Multiset.le_sum_of_mem (Multiset.mem_map_of_mem CF.rk hσ)
  rw [Lf.2.2.2] at r
  exact r.trans h
theorem c3a (hIn : AutomorphicTensorProduct.In) (S : SupercuspidalCorrespondenceExists) (hv : V4) (hb : BCN) (hs : SmallExponentRigidity) (hi : InfinitesimalCharInSquare) (hf : TensorProductLocalParameters.T4f) (ht : TensorProductLocalParameters.T4i) (hm : RankinSelbergTheory.ArchimedeanComponentProperty)
    (hd : TensorProductLocalParameters.Del 5) : TotallyRealAndCMFunctoriality.RamanujanRankLeFive := fun F _ _ π h =>
  c3t hIn S hv hb hs hi hf ht hm hd F π (.inl inferInstance) h
theorem c3c (hIn : AutomorphicTensorProduct.In) (S : SupercuspidalCorrespondenceExists) (hv : V4) (hb : BCN) (hs : SmallExponentRigidity) (hi : InfinitesimalCharInSquare) (hf : TensorProductLocalParameters.T4f) (ht : TensorProductLocalParameters.T4i) (hm : RankinSelbergTheory.ArchimedeanComponentProperty)
    (hd : TensorProductLocalParameters.Del 5) (hI : TemperedOfInfinitePlace) : TotallyRealAndCMFunctoriality.TemperedOfUnitarySupportAtOnePlace := by
  intro F _ _ π h
  have H : Hy := ⟨hIn, S, hv, hb, hs, hi, hf, ht, hm⟩
  have tr : IsTotallyRealOrCM₂ F := .inl inferInstance
  rcases h with ⟨v, hv'⟩ | ⟨w, hw⟩
  · have s := ((hs S).2 F (ofUnitaryCusp π) v π.2.2).2.2.1.1 hv'
    refine core H π tr {v} fun Q A' sp Lf σ hσ => ?_
    obtain ⟨x, e, he⟩ := spl_ex sp (Finset.mem_singleton_self v)
    exact hd Q.k Q.base σ (Lf.2.2.1 σ hσ) (.inr ⟨x, ex_up he (ofUnitaryCusp π) Lf.2.1 s hIn.glob σ hσ⟩)
  · exact core H π tr ∅ fun Q A' _ Lf σ hσ => hI Q.k Q.base σ (Lf.2.2.1 σ hσ)
      (del_arg hi Q (ofUnitaryCusp π) π.2.2 Lf.2.2.1 Lf.1 w hw σ hσ)
end TotallyRealFunctoriality
end
end
