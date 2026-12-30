import Gln.AnabelianGeometry.SectionConjecture.CompletionReduction.GoodReduction
import Gln.AnabelianGeometry.SectionConjecture.CompletionReduction.GenusSeparableConstants
import Gln.AnabelianGeometry.SectionConjecture.AlmostAllPlaces.Main
import Gln.AnabelianGeometry.PadicSection.Statement

set_option autoImplicit false

noncomputable section
namespace SectionsAndComplements.FunctionField₂
namespace CompletionGoodReduction
open scoped IntermediateField Classical
open Filter NumberField IsDedekindDomain IsLocalRing Polynomial MainClauses.AnabelianReciprocity

theorem isIntegral_int (p : ℕ) [Fact p.Prime] {R : Type} [Field R] [CharP R p] {x : R} (h : IsAlgebraic (⊥ : Subfield R) x) :
    IsIntegral ℤ x := by
  have : Algebra.IsIntegral ℤ (⊥ : Subfield R) := Algebra.isIntegral_of_surjective fun a => by
    obtain ⟨n, hn⟩ := (mem_bot_iff_intCast p R).1 a.2
    exact ⟨n, Subtype.ext hn⟩
  exact isIntegral_trans x h.isIntegral

theorem genus_le_of_perfect {κ₀ R κ Φ : Type} [Field κ₀] [PerfectField κ₀] [Field R] [Algebra κ₀ R] [Field κ] [Field Φ] [Algebra κ Φ]
    [IsAlgClosed κ] (hκ : ∀ x : κ, IsIntegral ℤ x) (h₀ : ∀ a : κ₀, IsIntegral ℤ (algebraMap κ₀ R a))
    (hc : ∀ a : R, IsAlgebraic κ₀ a → a ∈ (algebraMap κ₀ R).range) (u : R →+* Φ)
    (top : IntermediateField.adjoin κ (Set.range u) = ⊤) : genus κ Φ ≤ genus κ₀ R := by
  have h (a : κ₀) : ∃ b, algebraMap κ Φ b = u (algebraMap κ₀ R a) := IntermediateField.mem_bot.1
    ((IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic (algebraicClosure κ Φ)).le
      (mem_algebraicClosure_iff'.2 (map_isIntegral_int u (h₀ a)).tower_top))
  choose f hf using h
  have inj := (algebraMap κ Φ).injective
  let : Algebra R Φ := u.toAlgebra
  let : Algebra κ₀ Φ := (u.comp (algebraMap κ₀ R)).toAlgebra
  let : Algebra κ₀ κ := RingHom.toAlgebra
    ⟨⟨⟨f, inj (by simp [hf])⟩, fun _ _ => inj (by simp [hf])⟩, inj (by simp [hf]), fun _ _ => inj (by simp [hf])⟩
  have : IsScalarTower κ₀ R Φ := .of_algebraMap_eq fun _ => rfl
  have : IsScalarTower κ₀ κ Φ := .of_algebraMap_eq fun a => (hf a).symm
  have : Algebra.IsIntegral κ₀ κ := ⟨fun x => (hκ x).tower_top⟩
  refine genus_le_of_isSeparable hc (top_le_iff.1 fun x hx => ?_)
  clear hx
  induction top.ge (IntermediateField.mem_top (x := x)) using IntermediateField.adjoin_induction with
  | mem x hx => obtain ⟨a, rfl⟩ := hx; exact algebraMap_mem _ a
  | algebraMap a => exact IntermediateField.subset_adjoin _ _ ⟨a, rfl⟩
  | add _ _ _ _ a b => exact add_mem a b
  | mul _ _ _ _ a b => exact mul_mem a b
  | inv _ _ a => exact inv_mem a

theorem genus_le (p : ℕ) [Fact p.Prime] {R κ Φ : Type} [Field R] [Field κ] [Field Φ] [Algebra κ Φ] [IsAlgClosed κ] [CharP κ p]
    (hκ : ∀ x : κ, IsAlgebraic (⊥ : Subfield κ) x) (u : R →+* Φ) (top : IntermediateField.adjoin κ (Set.range u) = ⊤) :
    genus κ Φ ≤ genus (algebraicClosure (⊥ : Subfield R) R) R := by
  have : CharP Φ p := charP_of_injective_algebraMap (algebraMap κ Φ).injective p
  have : CharP R p := u.charP u.injective p
  have := Subfield.fintypeBot R p
  have : PerfectField (algebraicClosure (⊥ : Subfield R) R) := Algebra.IsAlgebraic.perfectField (⊥ : Subfield R)
  exact genus_le_of_perfect (fun x => isIntegral_int p (hκ x)) (fun a => isIntegral_int p (mem_algebraicClosure_iff.1 a.2))
    (fun a ha => ⟨⟨a, mem_algebraicClosure_iff.2 (ha.restrictScalars _)⟩, rfl⟩) u top

theorem residue_algebraic (p : ℕ) [Fact p.Prime] {Ω : Type} [Field Ω] [Algebra ℚ_[p] Ω] [Algebra.IsAlgebraic ℚ_[p] Ω]
    (O : ValuationSubring Ω) (hO : ∀ a : ℚ_[p], ‖a‖ ≤ 1 → algebraMap _ Ω a ∈ O) [CharP (ResidueField O) p]
    (x : ResidueField O) : IsAlgebraic (⊥ : Subfield (ResidueField O)) x := by
  obtain ⟨x, rfl⟩ := residue_surjective x
  let : Algebra ℤ_[p] Ω := ((algebraMap ℚ_[p] Ω).comp (algebraMap _ _)).toAlgebra
  have : IsScalarTower ℤ_[p] ℚ_[p] Ω := .of_algebraMap_eq fun _ => rfl
  have : FaithfulSMul ℤ_[p] Ω := (faithfulSMul_iff_algebraMap_injective _ _).2
    ((algebraMap ℚ_[p] Ω).injective.comp Subtype.val_injective)
  let φ : ℤ_[p] →+* O := (algebraMap ℤ_[p] Ω).codRestrict O fun a => hO a a.2
  let ψ : ℤ_[p] →+* (⊥ : Subfield (ResidueField O)) := ((residue O).comp φ).codRestrict _ fun a => by
    obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.1 (PadicInt.maximalIdeal_eq_span_p (p := p) ▸ a.sub_zmodRepr_mem)
    rw [eq_add_of_sub_eq hb]
    simp
  obtain ⟨q, hq, hx⟩ := (IsFractionRing.isAlgebraic_iff ℤ_[p] ℚ_[p] Ω).2 (Algebra.IsAlgebraic.isAlgebraic x.1)
  obtain ⟨_⟩ : Nonempty (NormalizedGCDMonoid ℤ_[p]) := inferInstance
  refine ⟨q.primPart.map ψ, fun h => PadicInt.p_nonunit (q.isPrimitive_primPart p ((C_dvd_iff_dvd_coeff _ _).2 fun n => ?_)), ?_⟩
  · rw [← Ideal.mem_span_singleton, ← PadicInt.maximalIdeal_eq_span_p]
    exact fun hu => (hu.map ψ).ne_zero (by rw [← coeff_map, h, coeff_zero])
  · have h : eval₂ φ x q.primPart = 0 := Subtype.ext ((hom_eval₂ _ φ O.subtype x).trans (aeval_primPart_eq_zero hq hx))
    rw [aeval_def, eval₂_map]
    exact (hom_eval₂ _ φ (residue O) x).symm.trans (by rw [h, map_zero])

end CompletionGoodReduction
open CompletionGoodReduction Filter NumberField IsDedekindDomain IsLocalRing MainClauses.AnabelianReciprocity

theorem pAe_of_goodReductionForm (hRR : RiemannRochStatement) (h : PadicSection.GoodReductionForm) : PAe := by
  intro K F _ _ _ _ hF hg
  have hBa := basics hRR
  obtain ⟨A, H⟩ := exists_good hRR (AlmostAllGoodReduction.good_reduction_almost_all_valuations hRR hBa i0 (i1 hRR hBa i0) constExt) constExt i0 K F hF
  have alg : Algebra.IsAlgebraic ℚ (AlgebraicClosure K) := .trans ℚ K _
  obtain ⟨n, hn⟩ := eventually_atTop.1 (((eventually_all_finset A).2 fun a _ => CompletionDecomposition.eventually_mem a (alg.isAlgebraic a)).and
    (eventually_ge_atTop 5))
  refine (eventually_exists_prime K n).mono fun v ⟨q, hqn, hq, hqv⟩ F' _ _ i hi hF' _ => ?_
  obtain ⟨p, hp, _, _, hpv⟩ := CompletionGoodReduction.padic K v
  obtain rfl : p = q := by_contra fun hne => v.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 (by
    obtain ⟨a, b, hab⟩ := ((Nat.coprime_primes hp.out hq).2 hne).cast (R := 𝓞 K)
    exact hab ▸ add_mem (Ideal.mul_mem_left _ _ hpv) (Ideal.mul_mem_left _ _ hqv)))
  obtain ⟨O, hO⟩ := BCu.exists_comap (algebraMap ℚ_[p] (AlgebraicClosure (v.adicCompletion K))) (CompletionDecomposition.ball ℚ_[p])
  have hO' (a : ℚ_[p]) : algebraMap _ _ a ∈ O ↔ ‖a‖ ≤ 1 := SetLike.ext_iff.1 hO a
  have hpO : (p : AlgebraicClosure (v.adicCompletion K)) ∈ O.nonunits := by
    rw [← map_natCast (algebraMap ℚ_[p] _), ← CompletionDecomposition.mem_nonunits_comap, hO, CompletionDecomposition.mem_nonunits_ball]
    exact Padic.norm_p_lt_one
  let j : AlgebraicClosure K →ₐ[K] AlgebraicClosure (v.adicCompletion K) := IsAlgClosed.lift
  obtain ⟨W, Φ, _, _, u, hW, top, hle⟩ := H _ F' i j O hi fun a ha => (hn p hqn).1 a ha hq (O.comap j.toRingHom)
    (by rwa [CompletionDecomposition.mem_nonunits_comap, map_natCast])
  have := BCu.isAlgClosed_residue O
  have : CharP (ResidueField O) p := (CharP.charP_iff_prime_eq_zero hq).2
    ((map_natCast (residue O) p).symm.trans (((BCu.resRed O).ker _).2 hpO))
  have : Algebra.IsAlgebraic ℚ_[p] (AlgebraicClosure (v.adicCompletion K)) := .trans _ (v.adicCompletion K) _
  have := residue_algebraic p O fun a => (hO' a).2
  exact h p _ F' (hn p hqn).2 hF' (hg.trans (constExt.curve K F _ F' i hF hi).2.1)
    ⟨W, fun a => (SetLike.ext_iff.1 hW _).trans (hO' a), hle.trans (genus_le p this u top)⟩

end SectionsAndComplements.FunctionField₂

theorem SectionsAndComplements.sectionConjecture_good (hLib : FunctionField₂.RiemannRochCurve.RiemannRochHypotheses) (hRE : FunctionField₂.RiemannExistenceStatement) (hH : FunctionField₂.MochizukiHomTheorem) (hP : MainClauses.AnabelianReciprocity.PadicSection.GoodReductionForm)
    (hL : MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.LocalToGlobal) : SectionConjecture :=
  sectionConjecture_ae hLib hRE hH (FunctionField₂.pAe_of_goodReductionForm (FunctionField₂.RiemannRochCurve.rr hLib) hP) hL
