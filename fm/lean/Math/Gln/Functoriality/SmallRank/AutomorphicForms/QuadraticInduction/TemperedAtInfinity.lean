import Gln.Functoriality.SmallRank.AutomorphicForms.QuadraticInduction.SupercuspidalTypeTransport
import Gln.Functoriality.SmallRank.RealGroups.ArchimedeanTransfer.GammaQuotient
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.RealStandardModules
import Gln.Functoriality.SmallRank.AutomorphicForms.TensorProduct.WeakProductRanks
import Gln.Functoriality.SmallRank.AutomorphicForms.AutomorphicInduction.SplitPlaceIdentity
import Gln.Functoriality.SmallRank.ClassFieldTheory.CyclicExtensions.PrimeDegreePlaces
open NumberField Filter Matrix
open scoped Classical Topology
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace TotallyRealFunctoriality
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct BaseChangeAndInduction
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
open AutomorphicComparison (Rp GLv)
section arch
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
theorem param_embedding_eq_complexParam (π : Cusp K (Fin n)) (w : CP K) : π.parameterAtEmbedding w.1.embedding = π.parC w := by
  simp [Cusp.parameterAtEmbedding, InfinitePlace.not_isReal_iff_isComplex.2 w.2]
theorem tpC {ρ : Cusp K (Fin n)} (h : ∀ φ, ∀ a ∈ ρ.parameterAtEmbedding φ, a.2.re = 0) (w : CP K) {φ} (H : HasComplexParameter (jC w) ρ.1 φ) :
    ∀ a ∈ φ, a.2.re = 0 := by
  rw [(LocalHarmonicAnalysis.parC_jC_iff_eq ρ w φ).1 H]
  intro a ha
  exact h w.1.embedding a (by rw [param_embedding_eq_complexParam]; exact ha)
theorem chr_form (β : SymplecticTransfer.Blocks n) (a : Fin β.r → SymmetricPowerDeduction.RI × ℝ) (ε : Fin β.r → ℕ) (i : Fin n) :
    ∃ (e : ℕ) (u : ℂ) (m : ℤ), realInducingCharacter β a ε i = chR e u ∧ 2 * u.re = 2 * (a (β.blk i)).2 + m := by
  unfold realInducingCharacter
  rcases h : a (β.blk i) with ⟨c | c, x⟩
  · exact ⟨_, _, 0, rfl, by simp⟩
  · simp only
    split_ifs
    · exact ⟨_, _, ((c.1 : ℕ) : ℤ), rfl, by simp; ring⟩
    · exact ⟨_, _, -((c.1 : ℕ) : ℤ), rfl, by simp; ring⟩
theorem ind_real [IsTotallyReal K] (π : Cusp K (Fin n)) : ∃ (e : RP K → Fin n → ℕ) (u : RP K → Fin n → ℂ),
    RankinSelbergTheory.Ind π e u 0 0 ∧ ∀ w, ∀ a ∈ π.parR w, ∃ (j : Fin n) (m : ℤ), 2 * (u w j).re = 2 * a.2 + m := by
  have h : ∀ w, HasRealParameter (jR w) π.1 (π.parR w) := fun w => (LocalHarmonicAnalysis.parR_iff π w _).2 rfl
  choose β a ε a0 a1 ha hM using h
  choose ee uu mm he hm using fun w i => chr_form (β w) (a w) (ε w) i
  refine ⟨ee, uu, ⟨fun w => ⟨realStandardModule (β w) (a w) (ε w), ?_, Loc.realStandardModule_eq_span _ _ _ ▸ Loc.isLieKModule_span_standard, hM w⟩,
    fun w => absurd (IsTotallyReal.isReal w.1) (InfinitePlace.not_isReal_iff_isComplex.2 w.2)⟩, ?_⟩
  · have : (fun i => chR (ee w i) (uu w i)) = realInducingCharacter (β w) (a w) (ε w) := funext fun i => (he w i).symm
    rw [this]
    exact Submodule.span_mono fun _ h => h.1
  · intro w x hx
    rw [ha w] at hx
    obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 hx
    obtain ⟨j, rfl⟩ := (β w).surj i
    exact ⟨j, mm w j, hm w j⟩
end arch
section main
variable {k k' : Fld} [NumberField k] [NumberField k'] {n : ℕ}
theorem embeddingParam_singleton (T : Cusp k (Fin n)) (hn : 0 < n) (φ : k →+* ℂ) : pE {cf T hn} φ = T.parameterAtEmbedding φ := by
  simp [pE]
theorem unit_one {T : Cusp k (Fin n)} (hn : 0 < n) (u : T.Unitary) : AutomorphicTensorProduct.Unit {cf T hn} := fun π hπ => by
  rw [Multiset.mem_singleton.1 hπ]; exact u
theorem tempered_infinity_descent (hIn : AutomorphicTensorProduct.In) {s : G} {σ : k' ≃+* k'} {η : Hecke k} (C : CycExt k k' 2 s σ η) [IsCMField k]
    {T : Cusp k (Fin n)} {T' : Cusp k' (Fin n)} (hn : 0 < n) (u : T.Unitary) (u' : T'.Unitary)
    (W : WBC C.le {cf T hn} {cf T' hn}) (h : ∀ φ, ∀ a ∈ T'.parameterAtEmbedding φ, a.2.re = 0) : ∀ φ, ∀ a ∈ T.parameterAtEmbedding φ, a.2.re = 0 := by
  intro φ a ha
  obtain ⟨φ', rfl⟩ := InductionLocalClassLemmas.ext_emb C.le φ
  have e := hIn.arch.2 k k' 2 s σ η C Nat.prime_two inferInstance {cf T hn} {cf T' hn} (unit_one hn u) (unit_one hn u') W φ'
  rw [embeddingParam_singleton, embeddingParam_singleton] at e
  exact h φ' a (e ▸ ha)
theorem tempered_of_tempered_above_real (hi : InfinitesimalCharBaseChange) (hm : RankinSelbergTheory.ArchimedeanComponentProperty) {s : G} {σ : k' ≃+* k'} {η : Hecke k} [IsCMField k'] (C : CycExt k k' 2 s σ η)
    (tr : IsTotallyReal k) {ρ : Cusp k (Fin n)} {T : Cusp k' (Fin n)} (hn : 0 < n) (u : ρ.Unitary) (u' : T.Unitary)
    (W : WBC C.le {cf ρ hn} {cf T hn}) (h : ∀ φ, ∀ a ∈ T.parameterAtEmbedding φ, a.2.re = 0) : TpA ρ := by
  obtain ⟨e, uu, I1, hu⟩ := ind_real ρ
  obtain ⟨A, I2, hA⟩ := Ar.ex_ind LocalHarmonicAnalysis.locAll.2.1 T
  refine ⟨fun v φ H a ha => ?_, fun w => absurd (IsTotallyReal.isReal w.1) (InfinitePlace.not_isReal_iff_isComplex.2 w.2)⟩
  have e1 := (LocalHarmonicAnalysis.parR_iff ρ v φ).1 H
  subst e1
  obtain ⟨j, m, hj⟩ := hu v a ha
  let _ := (incl C.le).toAlgebra
  obtain ⟨w₁, hw₁⟩ := InfinitePlace.comap_surjective (k := k) (K := k') v.1
  let w : CP k' := ⟨w₁, IsTotallyComplex.isComplex w₁⟩
  have key := (hi k k' s σ η C (.inl tr) tr n hn ρ T e uu 0 0 0 0 (fun w i => (A w i).1) (fun w i => (A w i).2) u u' W I1 I2
    v w hw₁).1
  have m1 : uu v j ∈ Finset.univ.val.map (uu v) := Multiset.mem_map_of_mem _ (Finset.mem_univ_val j)
  rw [← key] at m1
  obtain ⟨i, -, hi'⟩ := Multiset.mem_map.1 m1
  have z0 : (A w i).2.re = 0 := tpC h w ((LocalHarmonicAnalysis.parC_jC_iff_eq T w _).2 rfl) (A w i) (by rw [hA w]; exact Multiset.mem_map_of_mem _ (Finset.mem_univ_val i))
  have r1 : (uu v j).re = ((A w i).1 : ℝ) / 2 := by
    rw [← hi']; simp [z0]
  have b := (hm k n ρ hn u).1 v _ ((LocalHarmonicAnalysis.parR_iff ρ v _).2 rfl) a ha
  have e2 : ((((A w i).1 - m : ℤ)) : ℝ) = 2 * a.2 := by
    push_cast; rw [r1] at hj; linarith
  have b2 : |(((A w i).1 - m : ℤ) : ℝ)| < 1 := by
    rw [e2, abs_mul]; simp; linarith
  have z1 : (A w i).1 - m = 0 := by
    have : |(A w i).1 - m| < 1 := by exact_mod_cast b2
    exact Int.abs_lt_one_iff.1 this
  rw [z1] at e2
  simp at e2
  linarith
end main
theorem tempered_at_infinity_of_simple_supercuspidal (hIn : AutomorphicTensorProduct.In) (hv : V4) (hu : UPq) (r : ℕ) (hd : TensorProductLocalParameters.Del r) (ht : TensorProductLocalParameters.T4i) (hi : InfinitesimalCharBaseChange) (hm : RankinSelbergTheory.ArchimedeanComponentProperty) : TemperedAtInfinityOfSimpleSupercuspidal := by
  intro k _ n ρ v t l tr o uρ i
  have hn : 0 < n := o.pos
  obtain ⟨Q, sp, -⟩ := hv k {v} tr
  obtain ⟨s1, s2, -⟩ := sp v (Finset.mem_singleton_self v)
  obtain ⟨T1, u1, W1, X1⟩ := hu k Q.E Q.s₁ Q.σ₁ Q.χ₁ Q.C₁ tr n hn ρ v t l o uρ s1 i
  obtain ⟨w, hw⟩ := BaseChangeAndInduction.exists_placeUnder_eq₂ Q.C₁.le v
  obtain ⟨e1, he1⟩ := exists_isSplitCompletionIso_of_splitIn AutomorphicTensorProduct.places Q.C₁ Nat.prime_two hw s1
  have f1 := fd_split AutomorphicTensorProduct.places Q.C₁ Nat.prime_two hw s1
  have tp1 := splE_incl he1 f1
  have i1 := in_lift hIn.glob he1 tp1 f1 ρ T1 hn X1 i
  obtain ⟨T2, u2, W2, X2⟩ := hu Q.E Q.k Q.s₂ Q.σ₂ _ Q.C₂ (.inr inferInstance) n hn T1 w (trS tp1 t) l o u1 (s2 w hw) i1
  obtain ⟨x, hx⟩ := BaseChangeAndInduction.exists_placeUnder_eq₂ Q.C₂.le w
  obtain ⟨e2, he2⟩ := exists_isSplitCompletionIso_of_splitIn AutomorphicTensorProduct.places Q.C₂ Nat.prime_two hx (s2 w hw)
  have f2 := fd_split AutomorphicTensorProduct.places Q.C₂ Nat.prime_two hx (s2 w hw)
  have tp2 := splE_incl he2 f2
  have c1 := InductionLocalClassLemmas.cl_eq_pull hIn.glob he1 f1 ρ T1 hn X1
  have c2 := InductionLocalClassLemmas.cl_eq_pull hIn.glob he2 f2 T1 T2 hn X2
  have cu0 : Cu (localComponentClass ρ v) := ⟨_, _, supercuspidal_of_simpleType hn t (hIn.glob _ _ ρ v hn).1 i, rfl⟩
  have cu2 : Cu (localComponentClass T2 x) := by
    rw [c2, c1]; exact cuspidal_pull_class tp2.symm (cuspidal_pull_class tp1.symm cu0)
  have d := hd Q.k Q.base (cf T2 hn) u2 (.inr ⟨x, fun c hc => by
    have hc' : c = localComponentClass T2 x := by
      have : c ∈ supp (localComponentClass T2 x) := hc
      rw [cu2.supp] at this
      exact Multiset.mem_singleton.1 this
    rw [hc']; exact AutomorphicTensorProduct.cc_unit u2 x⟩)
  have t2 : ∀ φ, ∀ a ∈ T2.parameterAtEmbedding φ, a.2.re = 0 := ht Q.k Q.base (cf T2 hn) u2 d
  have t1 := tempered_infinity_descent hIn Q.C₂ hn u1 u2 W2 t2
  rcases tr with tr | tr
  · exact tempered_of_tempered_above_real hi hm Q.C₁ tr hn uρ u1 W1 t1
  · exact ⟨fun w => absurd w.2 (InfinitePlace.not_isReal_iff_isComplex.2 (IsTotallyComplex.isComplex w.1)),
      tpC (tempered_infinity_descent hIn Q.C₁ hn uρ u1 W1 t1)⟩
end TotallyRealFunctoriality
