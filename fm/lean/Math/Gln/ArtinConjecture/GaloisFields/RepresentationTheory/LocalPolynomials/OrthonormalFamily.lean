import Gln.ArtinConjecture.GaloisFields.RepresentationTheory.LocalPolynomials.InfiniteTraceRange
import Gln.ArtinConjecture.GaloisFields.RepresentationTheory.LocalPolynomials.Statement
set_option autoImplicit false
open MeasureTheory Complex
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.a12_l7n_triv7
open ArtinGalois.AW ArtinGalois.AutomorphicHeckeAnalysis.Lc ArtinGalois.AutomorphicHeckeAnalysis.Lf

section
variable {n : ℕ} {sp : Prop} (μ : Measure (grp n sp)) [IsProbabilityMeasure μ] (ζ : ℂ)

theorem infinite_II (hn : 1 ≤ n) (hinv : μ.IsMulLeftInvariant) (hζ : ζ ≠ 0) : Infinite (GradedBasisIndex μ ζ) := by
  have := openPos μ hinv
  by_contra hfin
  rw [not_infinite_iff_finite] at hfin
  letI := Fintype.ofFinite (GradedBasisIndex μ ζ)
  let s0 : PlaceSide sp := ⟨false, fun h => absurd h (by decide)⟩
  let Z : Set (Lp ℂ 2 μ) := {TT μ 1} ∪ Set.range (vec μ ζ)
  have hZfin : Z.Finite := (Set.finite_singleton _).union (Set.finite_range _)
  letI : Fintype Z := hZfin.fintype
  set D := Z.toFinset.card with hD
  have hcov : ∀ e, LL μ ζ e ≤ Submodule.span ℂ Z := fun e =>
    le_trans (cover μ ζ e) (Submodule.span_mono (Set.union_subset_union_right _ (Set.image_subset_range _ _)))
  let v : ℕ → C(grp n sp, ℂ) := fun k => mono n sp ζ (Finsupp.single (s0, 1) k)
  have hv : ∀ k, ⇑(v k) = fun g => LocalSideVariable n sp ζ s0 1 g ^ k := by
    intro k; funext g
    simp only [v, mono, ContinuousMap.coe_mk, localMonomial]
    rw [Finsupp.prod_single_index (by simp)]
  have hvS : ∀ k, k ≤ D → v k ∈ BoundedDegreeMonomials n sp ζ D := by
    intro k hk
    refine ⟨_, ?_, rfl⟩
    show localWeightedDegree (Finsupp.single (s0, (1 : ℕ+)) k) ≤ D
    unfold localWeightedDegree
    rw [Finsupp.sum_single_index (by simp)]
    simpa using hk
  have hli : LinearIndependent ℂ v := by
    apply LinearIndependent.of_comp (ContinuousMap.coeFnLinearMap ℂ)
    have : ⇑(ContinuousMap.coeFnLinearMap ℂ) ∘ v = fun k => fun g => LocalSideVariable n sp ζ s0 1 g ^ k := by
      funext k; exact hv k
    rw [this]; exact pow_indep _ (range_inf hn sp ζ hζ)
  have hli2 : LinearIndependent ℂ ((TT μ).toLinearMap ∘ v) :=
    hli.map' (TT μ).toLinearMap (LinearMap.ker_eq_bot.2 (ContinuousMap.toLp_injective μ))
  let w : Fin (D + 1) → LL μ ζ D := fun k => ⟨TT μ (v k), by
    rw [degreeSubspace_eq_span_monomials]; exact Submodule.subset_span ⟨v k, hvS k (by omega), rfl⟩⟩
  have hw : LinearIndependent ℂ w := by
    apply LinearIndependent.of_comp (LL μ ζ D).subtype
    exact hli2.comp (fun k : Fin (D + 1) => (k : ℕ)) Fin.val_injective
  have h1 := hw.fintype_card_le_finrank
  have : FiniteDimensional ℂ (Submodule.span ℂ Z) := FiniteDimensional.span_of_finite ℂ hZfin
  have h2 : Module.finrank ℂ (LL μ ζ D) ≤ Module.finrank ℂ (Submodule.span ℂ Z) := Submodule.finrank_mono (hcov D)
  have h3 : Module.finrank ℂ (Submodule.span ℂ Z) ≤ D := finrank_span_le_card Z
  rw [Fintype.card_fin] at h1
  omega

theorem fst_finite (e : ℕ) : {x : GradedBasisIndex μ ζ | x.1 + 1 ≤ e}.Finite := by
  refine ((Set.finite_Iio e).preimage' (f := (Sigma.fst : GradedBasisIndex μ ζ → ℕ)) fun d _ => ?_).subset fun x hx => ?_
  · refine (Set.finite_range (fun i : Fin (kk μ ζ d) => (⟨d, i⟩ : GradedBasisIndex μ ζ))).subset ?_
    rintro ⟨d', i⟩ hx
    simp only [Set.mem_preimage, Set.mem_singleton_iff] at hx
    subst hx; exact ⟨i, rfl⟩
  · show x.1 ∈ Set.Iio e
    have : x.1 + 1 ≤ e := hx
    exact Set.mem_Iio.2 (by omega)

end

theorem gradedOrthonormalFamily_holds : ArtinGalois.AutomorphicHeckeAnalysis.GradedOrthonormalFamily := by
  intro n hn sp μ hμ hinv ζ
  have := openPos μ hinv
  have := infinite_II μ (ζ : ℂ) hn hinv (Circle.coe_ne_zero ζ)
  letI : Denumerable (GradedBasisIndex μ (ζ : ℂ)) := Denumerable.ofEncodableOfInfinite _
  let E : GradedBasisIndex μ (ζ : ℂ) ≃ ℕ := Denumerable.eqv _
  let ψ : ℕ → C(grp n sp, ℂ) := fun j => Nat.casesOn j 1 (fun j' => rep μ ζ (E.symm j'))
  let dg : ℕ → ℕ := fun j => Nat.casesOn j 0 (fun j' => (E.symm j').1 + 1)
  have hT : ∀ j, TT μ (ψ j) = Nat.casesOn j (TT μ 1) (fun j' => vec μ ζ (E.symm j')) := by
    intro j; cases j with
    | zero => rfl
    | succ j' => exact (rep_spec μ ζ _).2
  have hinner : ∀ j k, inner ℂ (TT μ (ψ j)) (TT μ (ψ k)) = if j = k then 1 else 0 := by
    intro j k
    rw [hT, hT]
    cases j with
    | zero =>
      cases k with
      | zero => exact inner_one μ
      | succ k' => rw [if_neg (by omega)]; exact inner_one_vec μ ζ _
    | succ j' =>
      cases k with
      | zero => rw [if_neg (by omega)]; exact inner_vec_one μ ζ _
      | succ k' =>
        show inner ℂ (vec μ ζ (E.symm j')) (vec μ ζ (E.symm k')) = _
        rw [inner_vec]
        congr 1
        apply propext
        constructor
        · intro h; have := E.symm.injective h; omega
        · intro h; rw [show j' = k' by omega]
  have hmem : ∀ j, ψ j ∈ Submodule.span ℂ (BoundedDegreeMonomials n sp ζ (dg j)) := by
    intro j; cases j with
    | zero => exact Submodule.subset_span (one_mem n sp ζ)
    | succ j' => exact (rep_spec μ ζ _).1
  refine ⟨fun j g => conj (ψ j g), dg, fun j => Complex.continuous_conj.comp (ψ j).continuous,
    fun j => ⟨‖ψ j‖, fun g => by rw [Complex.norm_conj]; exact (ψ j).norm_coe_le_norm g⟩, ?_, ?_, ?_, rfl, ?_, ?_, ?_⟩
  · intro j k
    have := hinner j k
    rw [inner_TT] at this
    rw [← this]
    refine integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
    simp only [Complex.conj_conj]; ring
  · intro e
    refine (((fst_finite μ (ζ : ℂ) e).image E).image Nat.succ |>.insert 0).subset ?_
    intro j hj
    cases j with
    | zero => exact Set.mem_insert _ _
    | succ j' =>
      refine Set.mem_insert_of_mem _ ⟨j', ⟨E.symm j', hj, E.apply_symm_apply j'⟩, rfl⟩
  · funext g; show conj ((1 : C(grp n sp, ℂ)) g) = 1; simp
  · intro j hj
    cases j with
    | zero => exact absurd rfl hj
    | succ j' => show 1 ≤ (E.symm j').1 + 1; omega
  · intro j
    rw [locPoly_iff]
    exact ⟨ψ j, hmem j, by funext g; simp⟩
  · intro e h hh
    obtain ⟨f, hf, rfl⟩ := (locPoly_iff n sp ζ e h).1 hh
    have h1 : TT μ f ∈ LL μ ζ e := by rw [LL, Submodule.mem_map]; exact ⟨f, hf, rfl⟩
    have h2 : TT μ f ∈ Submodule.span ℂ ((fun j => TT μ (ψ j)) '' {j | dg j ≤ e}) := by
      refine Submodule.span_mono ?_ (cover μ ζ e h1)
      rintro v (hv | ⟨x, hx, rfl⟩)
      · rw [Set.mem_singleton_iff] at hv
        exact ⟨0, Nat.zero_le e, by rw [hv]; rfl⟩
      · refine ⟨E x + 1, ?_, ?_⟩
        · show (E.symm (E x)).1 + 1 ≤ e
          rw [E.symm_apply_apply]; exact hx
        · show TT μ (rep μ ζ (E.symm (E x))) = vec μ ζ x
          rw [E.symm_apply_apply]; exact (rep_spec μ ζ x).2
    obtain ⟨l, hl, hlf⟩ := (Finsupp.mem_span_image_iff_linearCombination ℂ).1 h2
    have hf2 : f = ∑ j ∈ l.support, l j • ψ j := by
      apply ContinuousMap.toLp_injective μ (p := 2) (𝕜 := ℂ)
      show TT μ f = TT μ (∑ j ∈ l.support, l j • ψ j)
      rw [← hlf, Finsupp.linearCombination_apply, Finsupp.sum, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul]
    refine ⟨l, l.support, fun j hj => hl hj, fun g => ?_⟩
    rw [hf2]
    simp only [ContinuousMap.coe_sum, Finset.sum_apply, ContinuousMap.coe_smul, Pi.smul_apply, smul_eq_mul,
      Complex.conj_conj]

end ArtinGaloisProofs.a12_l7n_triv7
