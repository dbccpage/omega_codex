import Mathlib
import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.DoubleCosetCount
import Gln.Functoriality.SmallRank.Statements.MoretBailly.TotallySplit
import Gln.Functoriality.SmallRank.Statements.MoretBailly.PlaneCurves
import Gln.Functoriality.SmallRank.EllipticCurves.TwistedModularCurve.Defs
import Gln.Functoriality.SmallRank.Curves.MoretBailly.ZerosOfCombinations
import Gln.Functoriality.SmallRank.EllipticCurves.TwistedModularCurve.GeometricMonodromy
section
namespace MoretBaillyTheory.CompletionsWeakApproximation

structure BundledCompletion (K : Type) [Field K] where
  carrier : Type
  [nf : NontriviallyNormedField carrier]
  [pr : ProperSpace carrier]
  [al : Algebra K carrier]

attribute [instance] BundledCompletion.nf BundledCompletion.pr BundledCompletion.al

variable {K : Type} [Field K]

noncomputable def BundledCompletion.abv (c : BundledCompletion K) : AbsoluteValue K ℝ where
  toFun x := ‖algebraMap K c.carrier x‖
  map_mul' x y := by simp
  nonneg' x := norm_nonneg _
  eq_zero' x := by simp
  add_le' x y := by simpa using norm_add_le _ _

theorem BundledCompletion.abv_apply (c : BundledCompletion K) (x : K) : c.abv x = ‖algebraMap K c.carrier x‖ := rfl

theorem dense_pi {I : Type} [Finite I] (c : I → BundledCompletion K)
    (hd : ∀ i, DenseRange (algebraMap K (c i).carrier))
    (hnt : ∀ i, (c i).abv.IsNontrivial)
    (hne : Pairwise fun i j => ¬ (c i).abv.IsEquiv (c j).abv) :
    DenseRange (fun (x : K) (i : I) => algebraMap K (c i).carrier x) := by
  let φ : ∀ i, WithAbs (c i).abv → (c i).carrier := fun i x => algebraMap K (c i).carrier x.ofAbs
  have hφ : ∀ i, Isometry (φ i) := fun i => by
    let f : WithAbs (c i).abv →+ (c i).carrier :=
      (algebraMap K (c i).carrier).toAddMonoidHom.comp (WithAbs.equiv (c i).abv).toAddMonoidHom
    have : ⇑f = φ i := rfl
    rw [← this]
    exact AddMonoidHomClass.isometry_of_norm f (fun x => rfl)
  have h1 := AbsoluteValue.denseRange_algebraMap_pi hnt hne
  have h2 : DenseRange (Pi.map φ) := DenseRange.piMap fun i => by
    have : Set.range (φ i) = Set.range (algebraMap K (c i).carrier) := by
      ext y; constructor
      · rintro ⟨x, rfl⟩; exact ⟨_, rfl⟩
      · rintro ⟨x, rfl⟩; exact ⟨WithAbs.toAbs _ x, rfl⟩
    show Dense (Set.range (φ i))
    rw [this]; exact hd i
  have hc : Continuous (Pi.map φ) := continuous_pi fun i => (hφ i).continuous.comp (continuous_apply i)
  have he : (fun (x : K) (i : I) => algebraMap K (c i).carrier x) =
      Pi.map φ ∘ algebraMap K (∀ i, WithAbs (c i).abv) := rfl
  rw [he]
  exact h2.comp h1 hc

end MoretBaillyTheory.CompletionsWeakApproximation
end
section
open NumberField IsDedekindDomain
namespace MoretBaillyTheory.CompletionsWeakApproximation
variable {K : Type} [Field K] [NumberField K]

theorem fin_proper (v : HeightOneSpectrum (𝓞 K)) : ProperSpace (v.adicCompletion K) :=
  have hres : Finite (IsLocalRing.ResidueField (v.adicCompletionIntegers K)) :=
    Nat.finite_of_card_ne_zero (by rw [AutomorphyLiftingStatement.card_res, Ne, Ideal.absNorm_eq_zero_iff]; exact v.ne_bot)
  Valued.integer.properSpace_iff_completeSpace_and_isDiscreteValuationRing_integer_and_finite_residueField.2
    ⟨inferInstance, inferInstanceAs (IsDiscreteValuationRing (v.adicCompletionIntegers K)),
     hres⟩

noncomputable def completionAtFinitePlace (v : HeightOneSpectrum (𝓞 K)) : BundledCompletion K :=
  @BundledCompletion.mk K _ (v.adicCompletion K) (Valued.toNontriviallyNormedField (v.adicCompletion K) (WithZero (Multiplicative ℤ)))
    (fin_proper v) (inferInstance : Algebra K (v.adicCompletion K))

theorem completionAtFinitePlace_carrier (v : HeightOneSpectrum (𝓞 K)) : (completionAtFinitePlace v).carrier = v.adicCompletion K := rfl

@[reducible] noncomputable def nfInf (v : InfinitePlace K) : NontriviallyNormedField v.Completion :=
  { (inferInstance : NormedField v.Completion) with
    non_trivial := ⟨2, by
      have h := (InfinitePlace.Completion.isometry_extensionEmbedding v).norm_map_of_map_zero
        (map_zero _) (2 : v.Completion)
      rw [← h, map_ofNat]
      norm_num⟩ }

noncomputable def completionAtInfinitePlace (v : InfinitePlace K) : BundledCompletion K :=
  letI := nfInf v
  @BundledCompletion.mk K _ v.Completion (nfInf v) (ProperSpace.of_locallyCompactSpace v.Completion)
    (inferInstance : Algebra K v.Completion)

theorem completionAtInfinitePlace_abv (v : InfinitePlace K) : (completionAtInfinitePlace v).abv = v.1 := by
  ext x
  rw [BundledCompletion.abv_apply]
  exact InfinitePlace.Completion.norm_coe v (WithAbs.toAbs v.1 x)

theorem completionAtFinitePlace_abv_lt (v : HeightOneSpectrum (𝓞 K)) (r : 𝓞 K) :
    (completionAtFinitePlace v).abv (algebraMap (𝓞 K) K r) < 1 ↔ r ∈ v.asIdeal :=
  FinitePlace.norm_lt_one_iff_mem K (v := v) r

theorem completionAtFinitePlace_abv_le (v : HeightOneSpectrum (𝓞 K)) (r : 𝓞 K) :
    (completionAtFinitePlace v).abv (algebraMap (𝓞 K) K r) ≤ 1 :=
  FinitePlace.norm_le_one K (v := v) r

theorem completionAtFinitePlace_dense (v : HeightOneSpectrum (𝓞 K)) : DenseRange (algebraMap K (completionAtFinitePlace v).carrier) := by
  show DenseRange (algebraMap K (v.adicCompletion K))
  exact   HeightOneSpectrum.denseRange_algebraMap K v

theorem completionAtInfinitePlace_dense (v : InfinitePlace K) : DenseRange (algebraMap K (completionAtInfinitePlace v).carrier) :=
  by
  have h := (InfinitePlace.Completion.denseRange_coe v).comp (WithAbs.toAbs_surjective v.1).denseRange
    (InfinitePlace.Completion.continuous_coe v)
  show DenseRange (algebraMap K v.Completion)
  exact h

end MoretBaillyTheory.CompletionsWeakApproximation
end
section
open NumberField IsDedekindDomain
namespace MoretBaillyTheory.CompletionsWeakApproximation
variable {K : Type} [Field K] [NumberField K]

noncomputable def cc (S : Finset (HeightOneSpectrum (𝓞 K))) (T : Set (InfinitePlace K)) :
    {v // v ∈ S} ⊕ {v // v ∈ T} → BundledCompletion K :=
  Sum.elim (fun v => completionAtFinitePlace v.1) (fun v => completionAtInfinitePlace v.1)

theorem completionAtFinitePlace_isNontrivial (v : HeightOneSpectrum (𝓞 K)) : (completionAtFinitePlace v).abv.IsNontrivial := by
  obtain ⟨r, hr, hr0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot v.ne_bot
  refine ⟨algebraMap (𝓞 K) K r, ?_, ((completionAtFinitePlace_abv_lt v r).2 hr).ne⟩
  exact (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 K) K)).2 hr0

theorem completionAtInfinitePlace_isNontrivial (v : InfinitePlace K) : (completionAtInfinitePlace v).abv.IsNontrivial := by
  rw [completionAtInfinitePlace_abv]; exact v.isNontrivial

theorem inf_two (v : InfinitePlace K) : 1 < (completionAtInfinitePlace v).abv 2 := by
  rw [completionAtInfinitePlace_abv]
  have : v (2 : K) = 2 := by
    rw [← InfinitePlace.norm_embedding_eq, map_ofNat]; norm_num
  show 1 < v (2 : K)
  rw [this]; norm_num

theorem fin_two (v : HeightOneSpectrum (𝓞 K)) : (completionAtFinitePlace v).abv 2 ≤ 1 := by
  have := completionAtFinitePlace_abv_le v 2
  rwa [map_ofNat] at this

theorem fin_inf (v : HeightOneSpectrum (𝓞 K)) (u : InfinitePlace K) :
    ¬ (completionAtFinitePlace v).abv.IsEquiv (completionAtInfinitePlace u).abv := fun h =>
  absurd ((h.le_one_iff).1 (fin_two v)) (not_le.2 (inf_two u))

theorem fin_fin (v v' : HeightOneSpectrum (𝓞 K)) (hne : v ≠ v') :
    ¬ (completionAtFinitePlace v).abv.IsEquiv (completionAtFinitePlace v').abv := by
  intro h
  have hn : ¬ v.asIdeal ≤ v'.asIdeal := fun hle =>
    hne (HeightOneSpectrum.ext (v.isMaximal.eq_of_le v'.isPrime.ne_top hle))
  obtain ⟨r, hr, hr'⟩ := Set.not_subset.1 hn
  exact hr' ((completionAtFinitePlace_abv_lt v' r).1 ((h.lt_one_iff).1 ((completionAtFinitePlace_abv_lt v r).2 hr)))

theorem inf_inf (u u' : InfinitePlace K) (hne : u ≠ u') :
    ¬ (completionAtInfinitePlace u).abv.IsEquiv (completionAtInfinitePlace u').abv := by
  intro h
  rw [completionAtInfinitePlace_abv, completionAtInfinitePlace_abv] at h
  exact hne ((InfinitePlace.eq_iff_isEquiv).2 h)

theorem cc_dense (S : Finset (HeightOneSpectrum (𝓞 K))) (T : Set (InfinitePlace K)) :
    DenseRange (fun (x : K) (i : {v // v ∈ S} ⊕ {v // v ∈ T}) => algebraMap K (cc S T i).carrier x) := by
  refine dense_pi _ (fun i => ?_) (fun i => ?_) ?_
  · rcases i with v | v
    · exact completionAtFinitePlace_dense v.1
    · exact completionAtInfinitePlace_dense v.1
  · rcases i with v | v
    · exact completionAtFinitePlace_isNontrivial v.1
    · exact completionAtInfinitePlace_isNontrivial v.1
  · rintro (v | v) (u | u) hij
    · exact fin_fin v.1 u.1 (fun h => hij (congrArg Sum.inl (Subtype.ext h)))
    · exact fin_inf v.1 u.1
    · exact fun h => fin_inf u.1 v.1 h.symm
    · exact inf_inf v.1 u.1 (fun h => hij (congrArg Sum.inr (Subtype.ext h)))

end MoretBaillyTheory.CompletionsWeakApproximation
end
section
open NumberField
namespace MoretBaillyTheory.CompletionsWeakApproximation
variable {K : Type} [Field K] [NumberField K] {K' : Type} [Field K'] [NumberField K']
  [Algebra K K'] [IsGalois K K']

theorem inf_place (v : InfinitePlace K) (hv : v.IsReal) (σ : K' →ₐ[K] v.Completion)
    (w : InfinitePlace K') (hw : w.comap (algebraMap K K') = v) :
    w.IsReal ∧ ∃ g : K' ≃ₐ[K] K', ∀ x : K', ‖σ (g x)‖ = w x := by
  let ψ : K' →+* ℝ := (InfinitePlace.Completion.extensionEmbeddingOfIsReal hv).comp σ.toRingHom
  let φ : K' →+* ℂ := Complex.ofRealHom.comp ψ
  let w₀ := InfinitePlace.mk φ
  have hn : ∀ y : v.Completion, ‖InfinitePlace.Completion.extensionEmbeddingOfIsReal hv y‖ = ‖y‖ :=
    (InfinitePlace.Completion.isometry_extensionEmbeddingOfIsReal hv).norm_map_of_map_zero (map_zero _)
  have h0 : ∀ x, w₀ x = ‖σ x‖ := by
    intro x
    rw [InfinitePlace.apply, ← hn]
    show ‖((ψ x : ℝ) : ℂ)‖ = _
    rw [Complex.norm_real]
    rfl
  have hr : w₀.IsReal := InfinitePlace.isReal_mk_iff.2 (ComplexEmbedding.isReal_iff.2 (by
    ext x
    simp [φ, ComplexEmbedding.conjugate_coe_eq]))
  have hc : w₀.comap (algebraMap K K') = v := InfinitePlace.ext _ _ fun x => by
    rw [InfinitePlace.comap_apply, h0, σ.commutes]
    exact InfinitePlace.Completion.norm_coe v (WithAbs.toAbs v.1 x)
  obtain ⟨g, hg⟩ := InfinitePlace.exists_smul_eq_of_comap_eq (hc.trans hw.symm)
  refine ⟨hg ▸ InfinitePlace.isReal_smul_iff.2 hr, g.symm, fun x => ?_⟩
  rw [← hg, InfinitePlace.smul_apply, h0]

end MoretBaillyTheory.CompletionsWeakApproximation
end
section
open NumberField IsDedekindDomain
open scoped Pointwise
namespace MoretBaillyTheory.CompletionsWeakApproximation
variable {K : Type} [Field K] [NumberField K] {K' : Type} [Field K'] [NumberField K']
  [Algebra K K'] [IsGalois K K']

theorem val_le_one (v : HeightOneSpectrum (𝓞 K)) (σ : K' →ₐ[K] v.adicCompletion K) (x : 𝓞 K') :
    Valued.v (σ x) ≤ 1 := by
  have hx : IsIntegral ℤ (σ (x : K')) := (x.isIntegral_coe).map (σ.restrictScalars ℤ)
  have h2 : IsIntegral (Valued.v : Valuation (v.adicCompletion K) _).integer (σ x) := hx.tower_top
  exact (Valuation.integer.integers _).mem_of_integral h2

noncomputable def primeOf (v : HeightOneSpectrum (𝓞 K)) (σ : K' →ₐ[K] v.adicCompletion K) :
    Ideal (𝓞 K') :=
  Ideal.comap ((σ.toRingHom.comp (algebraMap (𝓞 K') K')).codRestrict (v.adicCompletionIntegers K)
    (fun x => (HeightOneSpectrum.mem_adicCompletionIntegers _ _ _).2 (val_le_one v σ x)))
    (IsLocalRing.maximalIdeal _)

theorem mem_primeOf (v : HeightOneSpectrum (𝓞 K)) (σ : K' →ₐ[K] v.adicCompletion K) (x : 𝓞 K') :
    x ∈ primeOf v σ ↔ Valued.v (σ x) < 1 := by
  rw [primeOf, Ideal.mem_comap, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
    HeightOneSpectrum.adicCompletionIntegers.isUnit_iff_valued_eq_one]
  exact ⟨fun h => lt_of_le_of_ne (val_le_one v σ x) h, fun h => h.ne⟩

instance (v : HeightOneSpectrum (𝓞 K)) (σ : K' →ₐ[K] v.adicCompletion K) :
    (primeOf v σ).IsPrime := by
  rw [primeOf]; infer_instance

theorem primeOf_liesOver (v : HeightOneSpectrum (𝓞 K)) (σ : K' →ₐ[K] v.adicCompletion K) :
    (primeOf v σ).LiesOver v.asIdeal := by
  refine ⟨?_⟩
  ext r
  rw [Ideal.under, Ideal.mem_comap, mem_primeOf]
  have h1 : ((algebraMap (𝓞 K) (𝓞 K') r : 𝓞 K') : K') = algebraMap K K' (r : K) := rfl
  have hv : ∀ e : K, Valued.v (algebraMap K (v.adicCompletion K) e) = v.valuation K e :=
    HeightOneSpectrum.valuedAdicCompletion_eq_valuation' v
  rw [h1, σ.commutes, hv]
  exact (HeightOneSpectrum.valuation_lt_one_iff_mem v r).symm

theorem fin_place (v : HeightOneSpectrum (𝓞 K)) (σ : K' →ₐ[K] v.adicCompletion K)
    (w : HeightOneSpectrum (𝓞 K'))
    (hw : w.asIdeal.comap (algebraMap (𝓞 K) (𝓞 K')) = v.asIdeal) :
    ∃ g : K' ≃ₐ[K] K', ∀ x : 𝓞 K', x ∈ w.asIdeal ↔ Valued.v (σ (g x)) < 1 := by
  have := primeOf_liesOver v σ
  have hl : w.asIdeal.LiesOver v.asIdeal := ⟨hw.symm⟩
  obtain ⟨g, hg⟩ := Ideal.exists_smul_eq_of_isGaloisGroup v.asIdeal (primeOf v σ) w.asIdeal
    (K' ≃ₐ[K] K')
  refine ⟨g⁻¹, fun x => ?_⟩
  rw [← hg, Ideal.mem_pointwise_smul_iff_inv_smul_mem, mem_primeOf]
  rfl

end MoretBaillyTheory.CompletionsWeakApproximation
end
section
open Polynomial
open scoped Polynomial.Bivariate
namespace MoretBaillyTheory.CompletionsWeakApproximation

theorem ev_map {K L L' : Type} [Field K] [Field L] [Field L'] [Algebra K L] [Algebra K L']
    (f : L →ₐ[K] L') (Φ : K[X][Y]) (a b : L) :
    MoretBaillyTheorem.ev L' Φ (f a) (f b) = f (MoretBaillyTheorem.ev L Φ a b) := by
  have h : Φ.map (mapRingHom (algebraMap K L')) =
      (Φ.map (mapRingHom (algebraMap K L))).map (mapRingHom (f : L →+* L')) := by
    rw [Polynomial.map_map]
    congr 1
    ext x <;> simp
  have := Polynomial.map_mapRingHom_evalEval (f : L →+* L') (Φ.map (mapRingHom (algebraMap K L))) a b
  rw [← h] at this
  exact this

section
variable {K : Type} [Field K] [CharZero K] {I : Type} [Finite I] {k : I → Type}
  [∀ i, NontriviallyNormedField (k i)] [∀ i, ProperSpace (k i)] [∀ i, Algebra K (k i)]

theorem exists_root_zero {F : Type} [Field F] (E : Type) [Field E] [Algebra F E] [IsAlgClosed E]
    (Φ : F[X][Y]) (hm : Φ.Monic)
    (hi : Irreducible (Φ.map (mapRingHom (algebraMap F E)))) :
    ∃ a b : E, MoretBaillyTheorem.ev E Φ a b = 0 := by
  set P := Φ.map (mapRingHom (algebraMap F E)) with hP
  have hPm : P.Monic := hm.map _
  have hd : P.natDegree ≠ 0 := fun h => hi.not_isUnit (by
    rw [hPm.natDegree_eq_zero.1 h]; exact isUnit_one)
  set q : E[X] := P.map (evalRingHom 0) with hq
  have hqm : q.Monic := hPm.map _
  have hqd : q.degree ≠ 0 := by
    rw [degree_eq_natDegree hqm.ne_zero, hPm.natDegree_map]
    exact_mod_cast hd
  obtain ⟨b, hb⟩ := IsAlgClosed.exists_root q hqd
  refine ⟨0, b, ?_⟩
  have h1 : (evalRingHom (0 : E)) (eval (C b) P) = eval b q := by
    conv_rhs => rw [hq, eval_map]
    show evalRingHom (0 : E) (eval₂ (RingHom.id _) (C b) P) = _
    rw [Polynomial.hom_eval₂]
    simp
  have h2 : eval b q = 0 := hb
  rw [← h1] at h2
  exact h2

theorem exists_ab (mb : MoretBaillyPop) (gi : T.GeometricIrreducibilityAndFamily)
    (hd : DenseRange (fun (x : K) (i : I) => algebraMap K (k i) x))
    (Φ : K[X][Y]) (hm : Φ.Monic)
    (hi : Irreducible (Φ.map (mapRingHom (algebraMap K (AlgebraicClosure K)))))
    (U : ∀ i, Set (k i × k i)) (hU : ∀ i, IsOpen (U i))
    (hp : ∀ i, ∃ p ∈ U i, MoretBaillyTheorem.ev (k i) Φ p.1 p.2 = 0 ∧ MoretBaillyTheorem.ev (k i) (derivative Φ) p.1 p.2 ≠ 0) :
    ∃ a b : AlgebraicClosure K, MoretBaillyTheorem.ev _ Φ a b = 0 ∧
      ∀ (i : I) (σ : AlgebraicClosure K →ₐ[K] AlgebraicClosure (k i)),
        ∃ p ∈ U i, σ a = algebraMap (k i) _ p.1 ∧ σ b = algebraMap (k i) _ p.2 := by
  rcases isEmpty_or_nonempty I with hI | hI
  · obtain ⟨a, b, h⟩ := exists_root_zero (AlgebraicClosure K) Φ hm hi
    exact ⟨a, b, h, fun i => (hI.false i).elim⟩
  · obtain ⟨a, b, h, h2⟩ := mb K (AlgebraicClosure K) I k hd Φ hm
      (fun i => gi.1 K (AlgebraicClosure K) Φ hm hi (k i)) U hU (fun i => by
        obtain ⟨p, hpU, h0, h1⟩ := hp i
        refine ⟨p, hpU, h0, ?_⟩
        rw [derivative_map]
        exact h1)
    refine ⟨a, b, h, fun i σ => ?_⟩
    exact h2 i (AlgebraicClosure (k i)) (σ : AlgebraicClosure K →+* AlgebraicClosure (k i))
      (fun x => by
        have := σ.commutes x
        rw [IsScalarTower.algebraMap_apply K (k i) (AlgebraicClosure (k i))] at this
        exact this)

theorem core_of_ab (Φ : K[X][Y]) (U : ∀ i, Set (k i × k i)) (a b : AlgebraicClosure K)
    (h : MoretBaillyTheorem.ev _ Φ a b = 0)
    (h2 : ∀ (i : I) (σ : AlgebraicClosure K →ₐ[K] AlgebraicClosure (k i)),
        ∃ p ∈ U i, σ a = algebraMap (k i) _ p.1 ∧ σ b = algebraMap (k i) _ p.2) :
    ∃ (K' : Type) (_ : Field K') (_ : Algebra K K') (_ : FiniteDimensional K K')
      (_ : IsGalois K K') (a b : K'), MoretBaillyTheorem.ev K' Φ a b = 0 ∧
      ∀ i, ∃ σ : K' →ₐ[K] k i, ∀ g : K' ≃ₐ[K] K', (σ (g a), σ (g b)) ∈ U i := by
  let Kb := AlgebraicClosure K
  let F : IntermediateField K Kb := IntermediateField.adjoin K {a, b}
  have : FiniteDimensional K F := IntermediateField.finiteDimensional_adjoin
    (fun x _ => Algebra.IsIntegral.isIntegral x)
  let N : IntermediateField K Kb := IntermediateField.normalClosure K F Kb
  have haF : a ∈ F := IntermediateField.subset_adjoin _ _ (by simp)
  have hbF : b ∈ F := IntermediateField.subset_adjoin _ _ (by simp)
  have hFN : ∀ x ∈ F, x ∈ N := fun x hx => by
    exact (IntermediateField.val F).fieldRange_le_normalClosure ⟨⟨x, hx⟩, rfl⟩
  have : Normal K N := inferInstance
  have : FiniteDimensional K N := inferInstance
  have : IsGalois K N := ⟨⟩
  refine ⟨N, inferInstance, inferInstance, inferInstance, inferInstance, ⟨a, hFN a haF⟩,
    ⟨b, hFN b hbF⟩, ?_, ?_⟩
  · have := ev_map (IntermediateField.val N) Φ ⟨a, hFN a haF⟩ ⟨b, hFN b hbF⟩
    exact (IntermediateField.val N).injective (this.symm.trans (h.trans (map_zero _).symm))
  intro i
  let L := AlgebraicClosure (k i)
  let ι : k i →ₐ[K] L := IsScalarTower.toAlgHom K (k i) L
  let j : Kb →ₐ[K] L := IsAlgClosed.lift
  have hr : ∀ g : Kb →ₐ[K] Kb, ∀ x ∈ F, j (g x) ∈ ι.fieldRange := by
    intro g x hx
    let M : IntermediateField K Kb := (ι.fieldRange).comap (j.comp g)
    have hF : F ≤ M := by
      refine IntermediateField.adjoin_le_iff.2 ?_
      rintro y (rfl | rfl)
      · obtain ⟨p, -, h3, -⟩ := h2 i (j.comp g)
        exact ⟨p.1, h3.symm⟩
      · obtain ⟨p, -, -, h3⟩ := h2 i (j.comp g)
        exact ⟨p.2, h3.symm⟩
    exact hF hx
  have hN : ∀ x : N, (j.comp N.val) x ∈ ι.range := by
    intro x
    have hle : N ≤ (ι.fieldRange).comap j := by
      refine normalClosure_le_iff.2 fun f => ?_
      rintro _ ⟨y, rfl⟩
      have := hr (f.liftNormal Kb) y y.2
      have h5 : (f.liftNormal Kb) y = f y := f.liftNormal_commutes Kb y
      rw [h5] at this
      exact this
    obtain ⟨c, hc⟩ := (AlgHom.mem_fieldRange).1 (hle x.2)
    exact (AlgHom.mem_range _).2 ⟨c, hc⟩
  let e : k i ≃ₐ[K] ι.range := AlgEquiv.ofInjective ι ι.injective
  let σ₀ : N →ₐ[K] k i := e.symm.toAlgHom.comp ((j.comp N.val).codRestrict ι.range hN)
  have hσ : ∀ x : N, ι (σ₀ x) = j x := by
    intro x
    have := AlgEquiv.ofInjective_apply ι ι.injective (σ₀ x)
    change (e (e.symm _) : L) = _ at this
    rw [AlgEquiv.apply_symm_apply] at this
    exact this.symm
  refine ⟨σ₀, fun g => ?_⟩
  let gg : Kb →ₐ[K] Kb := (g : N →ₐ[K] N).liftNormal Kb
  have hg : ∀ x : N, gg x = (g x : Kb) := fun x => (g : N →ₐ[K] N).liftNormal_commutes Kb x
  obtain ⟨p, hpU, h3, h4⟩ := h2 i (j.comp gg)
  have e1' : ι (σ₀ (g ⟨a, hFN a haF⟩)) = ι p.1 := by rw [hσ, ← hg]; exact h3
  have e2' : ι (σ₀ (g ⟨b, hFN b hbF⟩)) = ι p.2 := by rw [hσ, ← hg]; exact h4
  have e1 := ι.injective e1'
  have e2 := ι.injective e2'
  rw [e1, e2]
  exact hpU
end
end MoretBaillyTheory.CompletionsWeakApproximation
end
section
open NumberField IsDedekindDomain Polynomial
namespace MoretBaillyTheory

theorem moretBailly_numberField_of (mb : MoretBaillyTheory.MoretBaillyPop) (gi : MoretBaillyTheory.T.GeometricIrreducibilityAndFamily) : MoretBaillyTheorem.MoretBaillyPlaneCurves := by
  intro K _ _ S T Φ U V hT hm hi hU hV
  let I := {v // v ∈ S} ⊕ {v // v ∈ T}
  let c := CompletionsWeakApproximation.cc S T
  let U' : ∀ i : I, Set ((c i).carrier × (c i).carrier) := fun i => match i with
    | Sum.inl v => U v.1
    | Sum.inr v => V v.1
  have hU' : ∀ i, IsOpen (U' i) := by
    rintro (v | v)
    · exact (hU v.1 v.2).1
    · exact (hV v.1 v.2).1
  have hp' : ∀ i, ∃ p ∈ U' i, MoretBaillyTheorem.ev (c i).carrier Φ p.1 p.2 = 0 ∧
      MoretBaillyTheorem.ev (c i).carrier (derivative Φ) p.1 p.2 ≠ 0 := by
    rintro (v | v)
    · exact (hU v.1 v.2).2
    · exact (hV v.1 v.2).2
  obtain ⟨a, b, h, h2⟩ := CompletionsWeakApproximation.exists_ab (k := fun i => (c i).carrier) mb gi
    (CompletionsWeakApproximation.cc_dense S T) Φ hm hi U' hU' hp'
  obtain ⟨K', iF, iA, iFD, iG, a', b', hab, hσ⟩ := CompletionsWeakApproximation.core_of_ab Φ U' a b h h2
  have : NumberField K' := NumberField.of_module_finite K K'
  refine ⟨K', iF, iA, iFD, iG, a', b', hab, ?_, ?_⟩
  · intro v hv w hw
    obtain ⟨σ₀, hσ₀⟩ := hσ (Sum.inl ⟨v, hv⟩)
    obtain ⟨g, hg⟩ := CompletionsWeakApproximation.fin_place v σ₀ w hw
    exact ⟨σ₀.comp g.toAlgHom, hg, hσ₀ g⟩
  · intro v hv w hw
    obtain ⟨σ₀, hσ₀⟩ := hσ (Sum.inr ⟨v, hv⟩)
    obtain ⟨hr, g, hg⟩ := CompletionsWeakApproximation.inf_place v (hT v hv) σ₀ w hw
    exact ⟨hr, σ₀.comp g.toAlgHom, hg, hσ₀ g⟩

end MoretBaillyTheory

end
section
namespace MoretBaillyTheory
theorem moretBailly_numberField : MoretBaillyTheorem.MoretBaillyPlaneCurves := moretBailly_numberField_of mb gi
end MoretBaillyTheory
end
