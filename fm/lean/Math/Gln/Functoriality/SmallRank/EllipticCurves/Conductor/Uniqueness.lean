import Gln.Functoriality.SmallRank.Statements.EllipticCurves.ConductorFunctionalEquation
import Gln.Functoriality.SmallRank.EllipticCurves.BadReduction.VariableChange
section
open NumberField IsDedekindDomain
open WeierstrassCurve.Affine
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace TotallyRealModularity.EllipticConductor.ConductorUniqueness
variable {F : Type} [Field F] [NumberField F] (E : WeierstrassCurve F)

def coords {K : Type} [Field K] {V : WeierstrassCurve K} : V.toAffine.Point → Finset K
  | .zero => ∅
  | .some x y _ => {x, y}

lemma card_eq {K L : Type} [Field K] [Algebra F K] [Field L] [NumberField L] [Algebra F L]
    (ι : L →ₐ[F] K) {l : ℕ} (hι : ∀ (x y : K) (h : (E.baseChange K).toAffine.Nonsingular x y),
      l • (Point.some x y h : (E.baseChange K).toAffine.Point) = 0 → x ∈ ι.range ∧ y ∈ ι.range) :
    Nat.card (torFix E L l ∅) = Nat.card {P : (E.baseChange K).toAffine.Point // l • P = 0} := by
  have inj := Point.map_injective (W' := E) ι
  refine Nat.card_congr (Equiv.ofBijective
    (fun Q => ⟨Point.map (W' := E) ι Q.1, ?_⟩) ⟨fun a b e => ?_, ?_⟩)
  · rw [← map_nsmul, show l • Q.1 = 0 from Q.2.1, map_zero]
  · exact Subtype.ext (inj (congrArg Subtype.val e))
  · rintro ⟨_ | ⟨x, y, h⟩, hP⟩
    · exact ⟨⟨0, by simp [torFix]⟩, Subtype.ext rfl⟩
    · obtain ⟨⟨a, rfl⟩, ⟨b, rfl⟩⟩ := hι x y h hP
      have hn := (baseChange_nonsingular E (f := ι) ι.injective a b).1 h
      have e : Point.map (W' := E) ι (Point.some _ _ hn) = Point.some _ _ h := rfl
      refine ⟨⟨Point.some _ _ hn, ?_, by simp⟩, Subtype.ext e⟩
      apply inj
      rw [map_nsmul, e, map_zero]
      exact hP

theorem exists_field [E.IsElliptic] {l : ℕ} (l0 : l ≠ 0) :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra F L) (_ : IsGalois F L),
      Nat.card (torFix E L l ∅) = l ^ 2 := by
  let K := AlgebraicClosure F
  let V : WeierstrassCurve K := E.baseChange K
  have hΔ : V.Δ ≠ 0 := by
    have : (E.map (algebraMap F K)).IsElliptic := inferInstance
    exact (WeierstrassCurve.isUnit_Δ (E.map (algebraMap F K))).ne_zero
  obtain ⟨-, fin, card⟩ := PadicAlgClValuationRing.xn1 K V l hΔ l0
  have hc := card (by exact_mod_cast l0)
  let S : Set K := ⋃ P : {P : V.toAffine.Point // l • P = 0}, (coords P.1 : Set K)
  have hS : S.Finite := Set.finite_iUnion fun P => Finset.finite_toSet _
  have : Finite S := hS
  let M := IntermediateField.adjoin F S
  have : FiniteDimensional F M :=
    IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  let L := IntermediateField.normalClosure F M K
  have : FiniteDimensional F L := inferInstance
  have : IsGalois F L := { }
  have : NumberField L := NumberField.of_module_finite F L
  have hM : ∀ z ∈ S, z ∈ L := fun z hz =>
    IntermediateField.le_normalClosure M (IntermediateField.subset_adjoin F S hz)
  refine ⟨L, L.toField, inferInstance, inferInstance, inferInstance,
    (card_eq E L.val fun x y h hP => ?_).trans hc⟩
  exact ⟨⟨⟨x, hM x (Set.mem_iUnion.2 ⟨⟨_, hP⟩, by simp [coords]⟩)⟩, rfl⟩,
    ⟨⟨y, hM y (Set.mem_iUnion.2 ⟨⟨_, hP⟩, by simp [coords]⟩)⟩, rfl⟩⟩

theorem exists_prime (v : HeightOneSpectrum (𝓞 F)) :
    ∃ l : ℕ, l.Prime ∧ l ≠ 2 ∧ (l : 𝓞 F) ∉ v.asIdeal := by
  by_contra H
  push Not at H
  have h3 := H 3 (by norm_num) (by norm_num)
  have h5 := H 5 (by norm_num) (by norm_num)
  refine v.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 ?_)
  have := sub_mem (v.asIdeal.mul_mem_left 2 h3) h5
  norm_num at this
  exact this

end TotallyRealModularity.EllipticConductor.ConductorUniqueness

namespace TotallyRealModularity.EllipticConductor
open ConductorUniqueness

theorem sanCond : TotallyRealModularity.ConductorUnique := by
  intro F _ _ W _ f f' h h'
  funext v
  obtain ⟨g, m, a⟩ := h v
  obtain ⟨g', m', a'⟩ := h' v
  rcases WeierstrassCurve.hasGoodReduction_or_hasMultiplicativeReduction_or_hasAdditiveReduction
    (R := v.adicCompletionIntegers F) (W := minEq W v) with hg | hm | ha
  · rw [g hg, g' hg]
  · rw [m hm, m' hm]
  · obtain ⟨l, hl, l2, lv⟩ := exists_prime v
    obtain ⟨L, _, _, _, _, hc⟩ := exists_field W hl.ne_zero
    obtain ⟨⟨P, hP, hPo⟩⟩ := v.asIdeal.nonempty_primesOver (S := 𝓞 L)
    have e := (a ha l hl l2 lv L P hP hPo hc).trans (a' ha l hl l2 lv L P hP hPo hc).symm
    exact_mod_cast e

end TotallyRealModularity.EllipticConductor

end
end
section
open NumberField IsDedekindDomain
open WeierstrassCurve.Affine
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace TotallyRealModularity.EllipticConductor.LocalMatrixIdentities
variable {F : Type} [Field F] [NumberField F] (E : WeierstrassCurve F)

def coords {K : Type} [Field K] {V : WeierstrassCurve K} : V.toAffine.Point → Finset K
  | .zero => ∅
  | .some x y _ => {x, y}

lemma card_eq {K L : Type} [Field K] [Algebra F K] [Field L] [NumberField L] [Algebra F L]
    (ι : L →ₐ[F] K) {l : ℕ} (hι : ∀ (x y : K) (h : (E.baseChange K).toAffine.Nonsingular x y),
      l • (Point.some x y h : (E.baseChange K).toAffine.Point) = 0 → x ∈ ι.range ∧ y ∈ ι.range) :
    Nat.card (torFix E L l ∅) = Nat.card {P : (E.baseChange K).toAffine.Point // l • P = 0} := by
  have inj := Point.map_injective (W' := E) ι
  refine Nat.card_congr (Equiv.ofBijective
    (fun Q => ⟨Point.map (W' := E) ι Q.1, ?_⟩) ⟨fun a b e => ?_, ?_⟩)
  · rw [← map_nsmul, show l • Q.1 = 0 from Q.2.1, map_zero]
  · exact Subtype.ext (inj (congrArg Subtype.val e))
  · rintro ⟨_ | ⟨x, y, h⟩, hP⟩
    · exact ⟨⟨0, by simp [torFix]⟩, Subtype.ext rfl⟩
    · obtain ⟨⟨a, rfl⟩, ⟨b, rfl⟩⟩ := hι x y h hP
      have hn := (baseChange_nonsingular E (f := ι) ι.injective a b).1 h
      have e : Point.map (W' := E) ι (Point.some _ _ hn) = Point.some _ _ h := rfl
      refine ⟨⟨Point.some _ _ hn, ?_, by simp⟩, Subtype.ext e⟩
      apply inj
      rw [map_nsmul, e, map_zero]
      exact hP

theorem exists_field [E.IsElliptic] {l : ℕ} (l0 : l ≠ 0) :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra F L) (_ : IsGalois F L),
      Nat.card (torFix E L l ∅) = l ^ 2 := by
  let K := AlgebraicClosure F
  let V : WeierstrassCurve K := E.baseChange K
  have hΔ : V.Δ ≠ 0 := by
    have : (E.map (algebraMap F K)).IsElliptic := inferInstance
    exact (WeierstrassCurve.isUnit_Δ (E.map (algebraMap F K))).ne_zero
  obtain ⟨-, fin, card⟩ := PadicAlgClValuationRing.xn1 K V l hΔ l0
  have hc := card (by exact_mod_cast l0)
  let S : Set K := ⋃ P : {P : V.toAffine.Point // l • P = 0}, (coords P.1 : Set K)
  have hS : S.Finite := Set.finite_iUnion fun P => Finset.finite_toSet _
  have : Finite S := hS
  let M := IntermediateField.adjoin F S
  have : FiniteDimensional F M :=
    IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  let L := IntermediateField.normalClosure F M K
  have : FiniteDimensional F L := inferInstance
  have : IsGalois F L := { }
  have : NumberField L := NumberField.of_module_finite F L
  have hM : ∀ z ∈ S, z ∈ L := fun z hz =>
    IntermediateField.le_normalClosure M (IntermediateField.subset_adjoin F S hz)
  refine ⟨L, L.toField, inferInstance, inferInstance, inferInstance,
    (card_eq E L.val fun x y h hP => ?_).trans hc⟩
  exact ⟨⟨⟨x, hM x (Set.mem_iUnion.2 ⟨⟨_, hP⟩, by simp [coords]⟩)⟩, rfl⟩,
    ⟨⟨y, hM y (Set.mem_iUnion.2 ⟨⟨_, hP⟩, by simp [coords]⟩)⟩, rfl⟩⟩

section swan
variable {L : Type} [Field L] [NumberField L] [Algebra F L]

lemma log_le {l : ℕ} (hl : l.Prime) (h : Nat.card (torFix E L l ∅) = l ^ 2) (S : Set Gal(L/F)) :
    Nat.log l (Nat.card (torFix E L l S)) ≤ 2 := by
  have : Finite (torFix E L l ∅) :=
    Nat.finite_of_card_ne_zero (by rw [h]; exact pow_ne_zero 2 hl.ne_zero)
  have sub : torFix E L l S ⊆ torFix E L l ∅ := fun Q hQ => ⟨hQ.1, by simp⟩
  have := Nat.card_mono (Set.toFinite _) sub
  calc _ ≤ Nat.log l (l ^ 2) := Nat.log_mono_right (by rwa [h] at this)
    _ = 2 := Nat.log_pow hl.one_lt 2

lemma zero_le_torsionSwanConductor {l : ℕ} (hl : l.Prime) (h : Nat.card (torFix E L l ∅) = l ^ 2) (P : Ideal (𝓞 L)) :
    0 ≤ swanConductorOfTorsionPoints E L P l := by
  refine finsum_nonneg fun i => mul_nonneg (by positivity) ?_
  have : (Nat.log l (Nat.card (torFix E L l (ramGrp F L P (i + 1)))) : ℚ) ≤ 2 := by
    exact_mod_cast log_le E hl h _
  linarith
end swan

theorem exists_prime (v : HeightOneSpectrum (𝓞 F)) :
    ∃ l : ℕ, l.Prime ∧ l ≠ 2 ∧ (l : 𝓞 F) ∉ v.asIdeal := by
  by_contra H
  push Not at H
  have h3 := H 3 (by norm_num) (by norm_num)
  have h5 := H 5 (by norm_num) (by norm_num)
  refine v.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 ?_)
  have := sub_mem (v.asIdeal.mul_mem_left 2 h3) h5
  norm_num at this
  exact this

theorem two_le [E.IsElliptic] {f : HeightOneSpectrum (𝓞 F) → ℕ} (h : IsCond E f) (v : HeightOneSpectrum (𝓞 F))
    (hA : (minEq E v).HasAdditiveReduction (v.adicCompletionIntegers F)) : 2 ≤ f v := by
  obtain ⟨-, -, ad⟩ := h v
  obtain ⟨l, hl, l2, lv⟩ := exists_prime v
  obtain ⟨L, _, _, _, _, hc⟩ := exists_field E hl.ne_zero
  obtain ⟨⟨P, hP, hPo⟩⟩ := v.asIdeal.nonempty_primesOver (S := 𝓞 L)
  have e := ad hA l hl l2 lv L P hP hPo hc
  have := zero_le_torsionSwanConductor E hl hc P
  have : (2 : ℚ) ≤ f v := by linarith
  exact_mod_cast this
end TotallyRealModularity.EllipticConductor.LocalMatrixIdentities
end
end
