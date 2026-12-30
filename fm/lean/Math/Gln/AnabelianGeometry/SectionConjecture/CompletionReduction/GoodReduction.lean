import Gln.AnabelianGeometry.SectionConjecture.GoodReduction.AlmostAllValuations
import Gln.AnabelianGeometry.SectionConjecture.CuspInertia.Main
import Gln.AnabelianGeometry.SectionConjecture.Completions.DecompositionAndInertia

set_option autoImplicit false

noncomputable section
namespace SectionsAndComplements.FunctionField₂.CompletionGoodReduction
open scoped IntermediateField Classical
open Filter NumberField IsDedekindDomain IsLocalRing BCu AlmostAllGoodReduction

theorem ev_mem_adjoin {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] {t : F} [FiniteDimensional k⟮t⟯ F] {S : Set F} {x : F}
    (hx : x ∈ IntermediateField.adjoin k S) : ∀ᶠ j in flt k t, red j x ∈ IntermediateField.adjoin j.κ (red j '' S) := by
  have h := approx (k := k) (t := t)
  induction hx using IntermediateField.adjoin_induction with
  | mem x hx => exact .of_forall fun j => IntermediateField.subset_adjoin _ _ ⟨x, hx, rfl⟩
  | algebraMap a => filter_upwards [h.const a] with j ⟨b, hb⟩ using hb ▸ algebraMap_mem _ b
  | add x y _ _ hx hy => filter_upwards [hx, hy, h.add x y] with j a b c using c ▸ add_mem a b
  | mul x y _ _ hx hy => filter_upwards [hx, hy, h.mul x y] with j a b c using c ▸ mul_mem a b
  | inv x _ hx => filter_upwards [hx, h.inv x] with j a c using c ▸ inv_mem a

def comap {M L L' : Type} [Field M] [Field L] [Field L'] (T : Red L L') (g : M →+* L) : Red M L' where
  W := T.W.comap g
  r := T.r.comp ((g.comp (T.W.comap g).subtype).codRestrict T.W fun x => x.2)
  ker x := (T.ker ⟨g x.1, x.2⟩).trans (BCu.mem_nonunits_comap g T.W x.1).symm

theorem exists_good (hRR : RiemannRochStatement) (hG : G) (hC : ConstExt) (h0 : I0) (K F : Type) [Field K] [CharZero K] [Field F] [Algebra K F]
    (hF : IsCurve K F) : ∃ A : Finset (AlgebraicClosure K), ∀ (k F' : Type) [Field k] [Algebra K k] [Field F'] [Algebra k F'] (i : F →+* F')
      (j : AlgebraicClosure K →ₐ[K] AlgebraicClosure k) (O : ValuationSubring (AlgebraicClosure k)), IsConstExt K F k F' i →
      (∀ a ∈ A, j a ∈ O) → ∃ (W : ValuationSubring F') (Φ : Type) (_ : Field Φ) (_ : Algebra (ResidueField O) Φ) (u : ResidueField W →+* Φ),
        W.comap (algebraMap k F') = O.comap (algebraMap k _) ∧ IntermediateField.adjoin (ResidueField O) (Set.range u) = ⊤ ∧
        genus k F' ≤ genus (ResidueField O) Φ := by
  obtain ⟨F₀, _, _, i₀, h₀⟩ := hC.ex K F (AlgebraicClosure K) hF
  have hF₀ := (hC.curve K F _ F₀ i₀ hF h₀).1
  obtain ⟨t, y, A, hA, H⟩ := hG (AlgebraicClosure K) F₀ hF₀
  have H' : ∀ᶠ j : Idx (AlgebraicClosure K) t in flt (AlgebraicClosure K) t, Transcendental (AlgebraicClosure K) t →
      ∀ x ∈ ({t, y} : Set F₀), red j x ∈ IntermediateField.adjoin j.κ (red j '' Set.range i₀) := by
    refine eventually_imp_distrib_left.2 fun ht => (eventually_all_finite (Set.toFinite _)).2 fun x _ => ?_
    have := ((hRR _ _ hF₀).poles t ht).1
    exact ev_mem_adjoin (h₀.top ▸ IntermediateField.mem_top)
  obtain ⟨A', H'⟩ := H'
  refine ⟨A ∪ A.image (·⁻¹) ∪ A', fun k F' _ _ _ _ i j O hi hO => ?_⟩
  have : CharZero k := charZero_of_injective_algebraMap (algebraMap K k).injective
  have hF' := (hC.curve K F _ F' i hF hi).1
  let ι : AlgebraicClosure k →ₐ[k] AlgebraicClosure F' := IsAlgClosed.lift
  let : Algebra (AlgebraicClosure k) (AlgebraicClosure F') := ι.toRingHom.toAlgebra
  have : IsScalarTower k (AlgebraicClosure k) (AlgebraicClosure F') := .of_algebraMap_eq fun a => (ι.commutes a).symm
  let : Algebra (AlgebraicClosure K) (AlgebraicClosure k) := j.toRingHom.toAlgebra
  obtain ⟨F₁, _, _, _, _, _, _, _, _, _, hs⟩ := exists_compositum k F' (AlgebraicClosure k) (AlgebraicClosure F')
  obtain ⟨i₁, h₁, hi₁⟩ := exists_square hC (fun a => (j.commutes a).trans (IsScalarTower.algebraMap_apply K k _ a)) hs hF h₀ hi
  have h₂ : IsConstExt k F' (AlgebraicClosure k) F₁ (algebraMap F' F₁) := by
    refine ⟨fun a => by rw [← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply], ?_, top_le_iff.1 fun x _ => ?_⟩
    · obtain ⟨s, hs, -⟩ := hF'.finite
      exact ⟨s, fun h => hs ((isAlgebraic_algebraMap_iff (algebraMap F' F₁).injective).1 (h.restrictScalars k))⟩
    · induction (hs ▸ Submodule.mem_top : x ∈ Submodule.span F' (Set.range (algebraMap _ F₁))) using Submodule.span_induction with
      | mem x hx => obtain ⟨a, rfl⟩ := hx; exact algebraMap_mem _ a
      | zero => exact zero_mem _
      | add x y _ _ a b => exact add_mem (a trivial) (b trivial)
      | smul c x _ a => exact Algebra.smul_def c x ▸ mul_mem (IntermediateField.subset_adjoin _ _ ⟨c, rfl⟩) (a trivial)
  have := isAlgClosed_residue O
  obtain ⟨-, Φ, _, _, R, t', y', hR, hy, htop⟩ := H _ _ F₁ i₁ (resRed O) h₁ (resRed_onto O) fun a ha => by
    refine ⟨_, fun e => ?_, hO a (by simp [ha]), rfl⟩
    rcases O.mem_nonunits_iff_or.1 (((resRed O).ker _).1 e) with e | e
    · exact hA ((map_eq_zero j).1 e ▸ ha)
    · exact e (map_inv₀ j a ▸ hO a⁻¹ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ ha))))
  have ht := const_transcendental hR.toConst
  have hΦ := ((h0 _ _ F₁ (resRed O) (i₁ t) 1 (fun _ => Φ) (fun _ => R) (fun _ => t') hR.curve ht (fun _ => hR.toConst)
    (Function.injective_of_subsingleton _)).curve 0).1
  have hW (a) : i₁ (algebraMap _ F₀ a) ∈ R.W ↔ j a ∈ O := by
    rw [h₁.comm]; exact SetLike.ext_iff.1 hR.above.1 (j a)
  let J : Idx (AlgebraicClosure K) t :=
    { κ := ResidueField O, E := Φ, R := comap R i₁, curve := hΦ, rr := hRR _ _ hΦ, mem := hR.sends.1
      tr := (congrArg _ hR.sends.2).mpr hR.transcendental
      const a h := ⟨_, sends_unique (hR.above.2 _ _ ⟨(hW a).1 h, rfl⟩) ((congrArg (R.Sends · _) (h₁.comm a)).mp ⟨h, rfl⟩)⟩ }
  obtain ⟨u, hu⟩ := exists_over (resRed (R.W.comap (algebraMap F' F₁))) R (algebraMap F' F₁) (resRed_onto _) rfl
  have hJ : IntermediateField.adjoin (ResidueField O) (red J '' Set.range i₀) ≤ .adjoin _ (Set.range u) := by
    refine IntermediateField.adjoin.mono _ _ _ ?_
    rintro _ ⟨_, ⟨f, rfl⟩, rfl⟩
    unfold red
    split_ifs with h
    · have h' : R.Sends (algebraMap F' F₁ (i f)) (J.R.r ⟨_, h⟩) := (congrArg (R.Sends · _) (hi₁ f)).mp ⟨h, rfl⟩
      exact ⟨_, sends_unique (hu.2 (i f) _ ⟨h'.1, rfl⟩) h'⟩
    · exact ⟨0, map_zero u⟩
  have hm := H' J (fun a ha => (hW a).2 (hO a (Finset.mem_union_right _ ha))) fun h => ht (by
    obtain ⟨a, rfl⟩ := hF₀.const t h
    exact h₁.comm a ▸ isAlgebraic_algebraMap _)
  refine ⟨_, Φ, _, _, u, ?_, top_le_iff.1 (htop ▸ IntermediateField.adjoin_le_iff.2 ?_),
    (hC.curve k F' _ F₁ _ hF' h₂).2.1.trans_eq hR.genus.symm⟩
  · ext a
    change algebraMap F' F₁ (algebraMap k F' a) ∈ R.W ↔ _
    rw [h₂.comm]; exact SetLike.ext_iff.1 hR.above.1 _
  · rintro _ (rfl | rfl)
    · exact ((dite_eq_left hR.sends.1).trans hR.sends.2 : red J t = _) ▸ hJ (hm t (by simp))
    · exact ((dite_eq_left hy.1).trans hy.2 : red J y = _) ▸ hJ (hm y (by simp))

theorem padic (K : Type) [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K)) :
    ∃ (p : ℕ) (_ : Fact p.Prime) (_ : Algebra ℚ_[p] (v.adicCompletion K)), 
      FiniteDimensional ℚ_[p] (v.adicCompletion K) ∧ (p : 𝓞 K) ∈ v.asIdeal := by
  have : CharZero (v.adicCompletion K) := algebraRat.charZero _
  obtain ⟨p, hp, f, hf⟩ := CompletionDecomposition.exists_padic_hom (v.adicCompletion K)
    (fun n => by simpa using FinitePlace.norm_le_one K v (n : 𝓞 K)) (Ideal.absNorm v.asIdeal)
    (Ideal.absNorm_eq_zero_iff.not.2 v.ne_bot) (by simpa using (FinitePlace.norm_lt_one_iff_mem K v _).2 (Ideal.absNorm_mem v.asIdeal))
  let : Algebra ℚ_[p] (v.adicCompletion K) := f.toAlgebra
  have : ContinuousSMul ℚ_[p] (v.adicCompletion K) := continuousSMul_of_algebraMap _ _ hf
  let b := Module.finBasis ℚ K
  let W := Submodule.span ℚ_[p] (Set.range fun i => algebraMap K (v.adicCompletion K) (b i))
  have : FiniteDimensional ℚ_[p] W := FiniteDimensional.span_of_finite _ (Set.finite_range _)
  have hW : W = ⊤ := by
    refine eq_top_iff.2 fun x _ => (v.denseRange_algebraMap K).induction_on (p := fun x => x ∈ W) x W.closed_of_finiteDimensional fun a => ?_
    rw [← b.sum_repr a, map_sum]
    refine sum_mem fun i _ => ?_
    have : algebraMap K (v.adicCompletion K) (b.repr a i • b i) = ((b.repr a i : ℚ) : ℚ_[p]) • algebraMap K (v.adicCompletion K) (b i) := by
      rw [Rat.smul_def, map_mul, map_ratCast, Algebra.smul_def, map_ratCast]
    rw [this]
    exact W.smul_mem _ (Submodule.subset_span ⟨i, rfl⟩)
  have : FiniteDimensional ℚ_[p] (v.adicCompletion K) := ⟨⟨(Set.finite_range _).toFinset, by rw [Set.Finite.coe_toFinset]; exact hW⟩⟩
  refine ⟨p, hp, inferInstance, this, (FinitePlace.norm_lt_one_iff_mem K v _).1 ?_⟩
  have h := (hf.tendsto 0).comp (tendsto_pow_atTop_nhds_zero_of_norm_lt_one (Padic.norm_p_lt_one (p := p)))
  simp only [Function.comp_def, map_pow, map_natCast, map_zero] at h
  simpa using tendsto_pow_atTop_nhds_zero_iff_norm_lt_one.1 h

end SectionsAndComplements.FunctionField₂.CompletionGoodReduction
