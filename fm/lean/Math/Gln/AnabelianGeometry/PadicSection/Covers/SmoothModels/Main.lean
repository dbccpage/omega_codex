import Gln.AnabelianGeometry.PadicSection.Basic.Padic
import Gln.AnabelianGeometry.PadicSection.Covers.SmoothModels.Charts
import Gln.AnabelianGeometry.PadicSection.Covers.SmoothModels.Contraction
import Gln.AnabelianGeometry.PadicSection.Covers.SmoothModels.Degree
import Gln.AnabelianGeometry.PadicSection.Covers.SmoothModels.Extension
import Gln.AnabelianGeometry.PadicSection.Covers.SmoothModels.Regular
import Gln.AnabelianGeometry.PadicSection.Covers.SmoothModels.ResidueBound
import Gln.AnabelianGeometry.PadicSection.Covers.SmoothModels.Riemann

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.PadicSection.Covers
open Polynomial IsLocalRing Forms
open SectionsAndComplements.FunctionField₂ (genus)
open scoped Pointwise IntermediateField

variable {p : ℕ} [Fact p.Prime]

namespace Model

theorem exists_not_isIntegral {R : Type} [Field R] (h : genus (primeClosure R) R ≠ 0) :
    ∃ a : R, ¬ IsIntegral ℤ a := by
  by_contra! hR
  have := KaehlerDifferential.subsingleton_of_surjective (primeClosure R) R fun a =>
    ⟨⟨a, mem_algebraicClosure_iff'.2 (hR a).tower_top⟩, rfl⟩
  exact h (rank_subsingleton' _ _)

theorem exists_isGauss {F : Type} [Field F] [Algebra ℚ_[p] F] {v : ValuationSubring F}
    (hv : ∀ a : ℚ_[p], algebraMap ℚ_[p] F a ∈ v ↔ ‖a‖ ≤ 1) (h : residueGenus v ≠ 0) :
    ∃ x, IsGauss p x v := by
  obtain ⟨x, hx⟩ := residue_surjective.exists.1 (exists_not_isIntegral h)
  refine ⟨x, hv, fun P hP => ?_⟩
  have hu : IsUnit (P.eval₂ (Int.castRingHom v) x) := (residue_ne_zero_iff_isUnit _).1 fun e =>
    hx ⟨P, hP, by rw [← e, hom_eval₂]; congr 1⟩
  rw [← (v.valuation_eq_one_iff _).1 hu]
  exact congrArg _ (aeval_algHom_apply v.subtype.toIntAlgHom x P)

theorem IsGauss.not_isAlgebraic {F : Type} [Field F] [Algebra ℚ_[p] F] {v : ValuationSubring F} {t : F}
    (h : IsGauss p t v) : Transcendental ℚ_[p] t := by
  intro ha
  have h1 : v.valuation t = 1 := by simpa using h.2 _ monic_X
  have hm := minpoly.monic ha.isIntegral
  have hc := (Curve.mem_iff_spectralNorm_le (v := v.comap (algebraMap (algebraicClosure ℚ_[p] F) F))
    h.padic ⟨t, mem_algebraicClosure_iff.2 ha⟩).1 ((v.valuation_le_one_iff t).1 h1.le)
  rw [spectralNorm, IntermediateField.minpoly_eq, spectralValue_le_one_iff hm] at hc
  let c (i : ℕ) : ℤ_[p] := ⟨_, hc i⟩
  refine (h.2 _ (monic_X_pow_add (degree_sum_fin_lt fun i : Fin (minpoly ℚ_[p] t).natDegree =>
    ((c i).zmodRepr : ℤ)))).not_lt ?_
  have e := minpoly.aeval ℚ_[p] t
  rw [hm.as_sum, Finset.sum_range] at e
  simp only [map_add, map_pow, map_sum, map_mul, aeval_X, aeval_C] at e ⊢
  rw [eq_neg_of_add_eq_zero_left e, neg_add_eq_sub, v.valuation.map_sub_swap, ← Finset.sum_sub_distrib]
  refine v.valuation.map_sum_lt one_ne_zero fun i _ => ?_
  rw [← sub_mul, map_mul, map_pow, h1, one_pow, mul_one, map_natCast,
    ← map_natCast (algebraMap ℚ_[p] F), ← map_sub, ← v.mem_nonunits_iff, v.mem_nonunits_iff_or,
    ← map_inv₀, h.padic, map_eq_zero, or_iff_not_imp_left, not_le, norm_inv]
  exact fun h0 => (one_lt_inv₀ (norm_pos_iff.2 h0)).2 (c i).norm_sub_zmodRepr_lt_one

theorem IsGauss.finite_map {X : Curve p} [Algebra ℚ_[p] X.F] [IsScalarTower ℚ_[p] X.k X.F] {t : X.F}
    {v : ValuationSubring X.F} (h : IsGauss p t v) :
    Transcendental X.k t ∧ FiniteDimensional X.k⟮t⟯ X.F ∧ FiniteDimensional ℚ_[p]⟮t⟯ X.F := by
  have ht : Transcendental X.k t := h.not_isAlgebraic.extendScalars X.k
  obtain ⟨x, -, _⟩ := X.isCurve.finite
  have : Algebra.EssFiniteType X.k X.k⟮x⟯ :=
    IntermediateField.essFiniteType_iff.2 (IntermediateField.fg_adjoin_of_finite (Set.toFinite _))
  have := Algebra.EssFiniteType.comp X.k X.k⟮x⟯ X.F
  have := Algebra.EssFiniteType.comp ℚ_[p] X.k X.F
  have := Algebra.EssFiniteType.of_comp X.k X.k⟮t⟯ X.F
  have := Algebra.EssFiniteType.of_comp ℚ_[p] ℚ_[p]⟮t⟯ X.F
  have halg := X.isCurve.isAlgebraic_adjoin (E := X.F) ht
  have hb : IsTranscendenceBasis X.k fun _ : Unit => t :=
    (algebraicIndependent_unique_type_iff.2 ht).isTranscendenceBasis_iff_isAlgebraic.2
      (by rw [Set.range_const]; exact IntermediateField.isAlgebraic_adjoin_iff_top.1 halg)
  have := ((Algebra.IsAlgebraic.isTranscendenceBasis_iff ℚ_[p] X.k).2 hb).isAlgebraic_field
  rw [Set.range_const] at this
  exact ⟨ht, Algebra.finite_of_essFiniteType_of_isAlgebraic,
    Algebra.finite_of_essFiniteType_of_isAlgebraic⟩

theorem exists_algebra (X : Curve p) : ∃ _ : Algebra (PadicAlgCl p) X.Ω,
    (∀ a : X.Ω, IsAlgebraic X.k a ↔ ∃ c, algebraMap (PadicAlgCl p) X.Ω c = a) ∧
    ∀ a : ℚ_[p], algebraMap (PadicAlgCl p) X.Ω (algebraMap ℚ_[p] _ a) =
      algebraMap X.k X.Ω (algebraMap ℚ_[p] _ a) := by
  let j : X.k →ₐ[ℚ_[p]] PadicAlgCl p := IsAlgClosed.lift
  let _ : Algebra X.k (PadicAlgCl p) := j.toRingHom.toAlgebra
  have : IsScalarTower ℚ_[p] X.k (PadicAlgCl p) := .of_algebraMap_eq fun a => (j.commutes a).symm
  have : IsAlgClosure X.k (PadicAlgCl p) := ⟨inferInstance, .tower_top (K := ℚ_[p]) X.k⟩
  let e : PadicAlgCl p ≃ₐ[X.k] X.constants := IsAlgClosure.equiv _ _ _
  let ι : PadicAlgCl p →ₐ[X.k] X.Ω := X.constants.val.comp e
  refine ⟨ι.toRingHom.toAlgebra, fun a => ⟨fun h => ?_, ?_⟩, fun a => ?_⟩
  · exact (e.surjective ⟨a, mem_algebraicClosure_iff.2 h⟩).imp fun _ => congrArg Subtype.val
  · rintro ⟨c, rfl⟩
    exact mem_algebraicClosure_iff.1 (e c).2
  · rw [← j.commutes]
    exact ι.commutes _

section GaussNorm
variable {Ω : Type} [Field Ω] [Algebra (PadicAlgCl p) Ω] {abs : AbsoluteValue Ω ℝ} {x : Ω}

theorem curve_of_finite {K : Type} [Field K] [IsAlgClosed K] [Algebra K Ω] {L : IntermediateField K Ω}
    [Algebra (RatFunc K) L] [FiniteDimensional (RatFunc K) L] [IsScalarTower K (RatFunc K) L]
    (hL : Algebra.IsAlgebraic L Ω) : ProPGrothendieck.Cv L ∅ := by
  have : Algebra.EssFiniteType K[X] (RatFunc K) := .of_isLocalization _ (nonZeroDivisors K[X])
  have := Algebra.EssFiniteType.comp K K[X] (RatFunc K)
  have := IsLocalization.isAlgebraic (RatFunc K) (nonZeroDivisors K[X])
  refine ⟨IntermediateField.essFiniteType_iff.1 (.comp K (RatFunc K) L), ?_,
    IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic _, hL, Set.finite_empty⟩
  rw [← trdeg_add_eq K (RatFunc K) (A := L), trdeg_eq_zero (R := RatFunc K),
    ← trdeg_add_eq K K[X] (A := RatFunc K), trdeg_eq_zero (R := K[X])]
  simp

theorem IsGaussNorm.valuation_aeval (h : IsGaussNorm p abs x) {A : Type} [Field A] {f : A →+* Ω}
    {v : ValuationSubring A} (hv : ∀ a, a ∈ v ↔ abs (f a) ≤ 1) {t : A} (ht : f t = x) (P : ℤ[X])
    (hP : P.Monic) : v.valuation (aeval t P) = 1 := by
  have h1 := h.one_le _ (hP.map (algebraMap ℤ (PadicAlgCl p)))
  rw [aeval_map_algebraMap, ← ht,
    show aeval (f t) P = f (aeval t P) from aeval_algHom_apply f.toIntAlgHom t P] at h1
  have h0 : aeval t P ≠ 0 := fun e => by norm_num [e] at h1
  refine le_antisymm ((v.valuation_le_one_iff _).2 ?_) ((v.valuation.one_le_val_iff h0).2 ?_)
  · rw [aeval_eq_sum_range]
    exact sum_mem fun i _ => zsmul_mem (pow_mem ((hv t).2 (ht ▸ h.self_eq.le)) i) _
  · rw [v.valuation_le_one_iff, hv, map_inv₀, map_inv₀]
    exact inv_le_one_of_one_le₀ h1

theorem IsGaussNorm.apply_aeval (h : IsGaussNorm p abs x) (σ : Ω →+* Ω) (hx : σ x = x)
    (hσ : ∀ c : PadicAlgCl p, ∃ c' : PadicAlgCl p, ‖c'‖ = ‖c‖ ∧ algebraMap _ Ω c' = σ (algebraMap _ Ω c))
    (P : (PadicAlgCl p)[X]) : abs (σ (aeval x P)) = abs (aeval x P) := by
  induction IsAlgClosed.splits P using Submonoid.closure_induction with
  | one => simp
  | mul P Q _ _ hP hQ => simp only [map_mul, hP, hQ]
  | mem P hP =>
    have hadd (c : PadicAlgCl p) : abs (x + algebraMap _ Ω c) = max 1 ‖c‖ := by
      simpa using h.sub_eq (-c)
    obtain ⟨c, rfl⟩ | ⟨c, rfl⟩ := hP <;> obtain ⟨c', hn, hc⟩ := hσ c
    · rw [aeval_C, ← hc, h.algebraMap_eq, h.algebraMap_eq, hn]
    · rw [map_add, aeval_X, aeval_C, map_add, hx, ← hc, hadd, hadd, hn]

variable {L : IntermediateField (PadicAlgCl p) Ω} [Algebra (RatFunc (PadicAlgCl p)) L]
  [FiniteDimensional (RatFunc (PadicAlgCl p)) L] [IsScalarTower (PadicAlgCl p) (RatFunc (PadicAlgCl p)) L]
  {κ : Type} [Field κ] [IsAlgClosed κ] {C : AbsoluteGrothendieck.CurvePicardCorrespondences.Cv κ}
  {R : AbsoluteGrothendieck.ReductionOfPlaces.ReductionValuationRing ({ F := L } : AbsoluteGrothendieck.CurvePicardCorrespondences.Cv (PadicAlgCl p)) C} {s : R.O}
  (hR : ∀ a : L, a ∈ R.O ↔ abs a ≤ 1) (hs : R.KeepsDegree s)
include hR hs

theorem IsGaussNorm.of_regular (h : IsGaussNorm p abs x) : IsGaussNorm p abs s.1.1 := by
  have key (P : (PadicAlgCl p)[X]) (hP : P.Monic) : 1 ≤ abs (aeval s.1.1 P) := by
    obtain ⟨h0, h1⟩ := inv_aeval_mem hs hP
    rw [IntermediateField.aeval_coe, ← inv_le_one₀ (abs.pos fun e => h0 (Subtype.ext e)), ← map_inv₀]
    exact (hR _).1 h1
  exact ⟨h.1, h.2, ((hR _).1 s.2).antisymm (by simpa using key _ monic_X), key⟩

theorem apply_mem_of_regular {v : ValuationSubring Ω} (hv : ∀ a, a ∈ v ↔ abs a ≤ 1) (σ : Ω →+* Ω)
    (hσ : ∀ P : (PadicAlgCl p)[X], abs (σ (aeval s.1.1 P)) = abs (aeval s.1.1 P)) {f : Ω} (hf : f ∈ L)
    (h : f ∈ v) : σ f ∈ v := by
  simp only [IntermediateField.aeval_coe] at hσ
  refine le_of_regular hs (V := v.comap (σ.comp (algebraMap L Ω))) (fun P hP => (hv _).2 ?_)
    (fun P hP => (hv _).2 ?_) ((hR ⟨f, hf⟩).2 ((hv f).1 h))
  · exact (hσ P).trans_le ((hR _).1 hP)
  · refine le_of_eq_of_le ?_ ((hR _).1 hP)
    rw [map_inv₀, map_inv₀, IntermediateField.coe_inv, map_inv₀]
    exact congrArg _ (hσ P)

end GaussNorm

theorem exists_norm_eq {X : Curve p} [Algebra (PadicAlgCl p) X.Ω]
    (halg : ∀ a : X.Ω, IsAlgebraic X.k a ↔ ∃ c, algebraMap (PadicAlgCl p) X.Ω c = a)
    (hcomm : ∀ a : ℚ_[p], algebraMap (PadicAlgCl p) X.Ω (algebraMap ℚ_[p] _ a) =
      algebraMap X.k X.Ω (algebraMap ℚ_[p] _ a)) (σ : X.Galois) (c : PadicAlgCl p) :
    ∃ c' : PadicAlgCl p, ‖c'‖ = ‖c‖ ∧ algebraMap _ X.Ω c' = σ (algebraMap _ X.Ω c) := by
  obtain ⟨c', h⟩ := (halg _).1 ((Curve.isAlgebraic_apply_iff σ).2 ((halg _).2 ⟨c, rfl⟩))
  let _ := ((algebraMap X.k X.Ω).comp (algebraMap ℚ_[p] X.k)).toAlgebra
  let ι : PadicAlgCl p →ₐ[ℚ_[p]] X.Ω := ⟨algebraMap _ _, hcomm⟩
  let τ : X.Ω →ₐ[ℚ_[p]] X.Ω := ⟨σ, fun _ => Curve.apply_algebraMap σ _⟩
  refine ⟨c', congrArg spectralValue (?_ : minpoly ℚ_[p] c' = minpoly ℚ_[p] c), h⟩
  rw [← minpoly.algHom_eq ι ι.injective c', ← minpoly.algHom_eq (τ.comp ι) (τ.comp ι).injective c]
  exact congrArg _ h

end Model

open Model in
theorem smoothModelStep : SmoothModelStep := by
  rintro p _ X hp ⟨v₀, hv₀, hgenus⟩
  let _ := ((algebraMap X.k X.F).comp (algebraMap ℚ_[p] X.k)).toAlgebra
  have : IsScalarTower ℚ_[p] X.k X.F := .of_algebraMap_eq' rfl
  obtain ⟨t₀, ht₀⟩ := exists_isGauss (p := p) hv₀ (two_pos.trans_le (X.two_le_genus.trans hgenus)).ne'
  obtain ⟨t, hunique⟩ := contractionStep p X.F t₀ v₀ ht₀.finite_map.2.2 ht₀
  have ht := (hunique v₀).2 rfl
  lift t to v₀ using (v₀.valuation_le_one_iff t).1 (by simpa using (ht.2 _ monic_X).le)
  obtain ⟨htr, hfin, hfin'⟩ := ht.finite_map
  have hdeg := degreeStep_of riemannStep residueBoundStep p X v₀ t htr hfin' hunique hgenus
  obtain ⟨_, halg, hcomm⟩ := exists_algebra X
  obtain ⟨L, hL, hΩ⟩ : ∃ L : IntermediateField (PadicAlgCl p) X.Ω,
      (∀ f, f ∈ L ↔ f ∈ X.geometric) ∧ Algebra.IsAlgebraic L X.Ω :=
    ⟨X.geometric.toSubfield.toIntermediateField fun c =>
      Curve.mem_geometric_of_isAlgebraic ((halg _).2 ⟨c, rfl⟩), fun _ => .rfl,
      (inferInstance : Algebra.IsAlgebraic X.geometric X.Ω)⟩
  obtain ⟨g, hX, _, _, _, hg⟩ := exists_genus_padicAlgCl halg L hL
  replace hg : AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.IsRiemannGenus (PadicAlgCl p) L g := hg ▸ AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.isRiemannGenus_genus
  obtain ⟨abs, -, habs, -⟩ := exists_isGaussNorm (x := algebraMap X.F X.Ω t) (curve_of_finite hΩ)
    fun h => (transcendental_algebraMap_iff (algebraMap X.F X.Ω).injective).2 htr <| (halg _).2 <|
      minpoly.mem_range_of_degree_eq_one _ _
        (IsAlgClosed.degree_eq_one_of_irreducible _ (minpoly.irreducible h.isIntegral))
  obtain ⟨v, hv⟩ : ∃ v : ValuationSubring X.Ω, ∀ a, a ∈ v ↔ abs a ≤ 1 :=
    (Extension.exists_residue (.id _) habs.isNonarchimedean).imp fun _ ⟨_, _, _, _, h, _⟩ => h
  have hpadic : X.IsPadic v := fun a => by
    rw [hv, ← hcomm, habs.algebraMap_eq, norm_algebraMap']
  have hres : v.comap (algebraMap X.F X.Ω) = v₀ := (hunique _).1
    ⟨fun a => by rw [← hpadic, IsScalarTower.algebraMap_apply X.k X.F X.Ω]; rfl,
      habs.valuation_aeval (fun _ => hv _) rfl⟩
  obtain ⟨κ, _, _, _, C, R, s, g', hR, hst, hs, hle, hg'⟩ := constantExtensionStep p X L v₀ t abs g
    halg hL habs (fun a => (SetLike.ext_iff.1 hres a).symm.trans (hv _)) (hX ▸ hgenus) hfin hdeg
  have hgood : R.Good := ⟨g, hg, (genus_le_of_regular hs hg hg').antisymm hle ▸ hg'⟩
  have hstable (σ : X.Galois) {f} (hf : f ∈ X.geometric) : f ∈ v → σ f ∈ v :=
    apply_mem_of_regular hR hs hv σ
      (hst ▸ habs.apply_aeval σ (σ.commutes _) (exists_norm_eq halg hcomm σ)) ((hL f).2 hf)
  have hfix (σ : X.Galois) : σ • v ∈ X.fibre X.geometric v := fun f hf => by
    rw [ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem]
    exact ⟨fun h => by simpa using hstable σ (Curve.apply_mem_of_normal σ⁻¹ hf) h, hstable σ⁻¹ hf⟩
  obtain ⟨x, hx, hsep⟩ := exists_regular_separating p hgood hs
  obtain ⟨-, D, -, hD⟩ := exists_isGaussNorm (x := x.1.1) (curve_of_finite hΩ)
    ((transcendental_algebraMap_iff (algebraMap L X.Ω).injective).2 (AbsoluteGrothendieck.ReductionOfPlaces.on_tr R x hx.1))
  let Φ : Frame X v :=
    { ne_two := hp, isTypeTwo := ⟨hpadic, _, habs.valuation_aeval (f := .id _) hv rfl⟩,
      smul_mem_fibre := hfix, isAlgebraic_iff := halg, commutes := hcomm, abs,
      isNonarchimedean := habs.isNonarchimedean, abs_algebraMap := habs.algebraMap_eq, mem_iff := hv,
      x := x.1.1, x_mem := (hL _).1 x.1.2, D, D_x := hD }
  refine ⟨v, _, Φ, X.isEtale_bot, ?_⟩
  rw [show Φ.field ⊥ = L from SetLike.ext fun f => by rw [Φ.mem_field, bot_sup_eq, hL]]
  exact chartsStep p X.Ω κ L C R x abs D hΩ hR (habs.of_regular hR hx) hD hgood hx hsep

end MainClauses.AnabelianReciprocity.PadicSection.Covers
