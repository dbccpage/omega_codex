import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.WittVectors.NormCoefficients
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.WittVectors.ResidueEmbedding
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.WittVectors.Part05Lemmas
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.WittVectors.PowerSumCongruence
noncomputable section
open Classical Polynomial
namespace PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory
open HE HR
open FunctionFieldLFunctionRoots₂ FunctionFieldLFunctionRoots
theorem coeff_aeval_powerSeries_X_eq_coeff_single {k : Type} [Field k] (P : MvPolynomial (Fin 1) k) (i : ℕ) :
    PowerSeries.coeff i (MvPolynomial.aeval (fun _ : Fin 1 => (PowerSeries.X : PowerSeries k)) P) = P.coeff (Finsupp.single 0 i) := by
  induction P using MvPolynomial.induction_on' with
  | add P Q hP hQ => simp [hP, hQ]
  | monomial α a =>
    obtain ⟨n, rfl⟩ : ∃ n, α = Finsupp.single 0 n := ⟨α 0, Finsupp.unique_single α⟩
    rw [MvPolynomial.aeval_monomial, Finsupp.prod_single_index (by simp), CompatibilityTheory.MvPolynomial.coeff_monomial,
      ← Algebra.smul_def, map_smul, PowerSeries.coeff_X_pow]
    simp [eq_comm]
theorem finprod_algHom_eq_prod_frobenius_pow {ka κ k M : Type} [Field ka] [Finite ka] [Field κ] [Finite κ] [Field k] [IsAlgClosed k] [Algebra ka κ]
    [Algebra ka k] [CommMonoid M] (τ0 : κ →ₐ[ka] k) (u : κ) (G : k → M) :
    ∏ᶠ τ : κ →ₐ[ka] k, G (τ u) = ∏ i ∈ Finset.range (Module.finrank ka κ), G (τ0 u ^ Nat.card ka ^ i) := by
  have := Fintype.ofFinite ka
  have hb : Function.Bijective fun n : Fin (Module.finrank ka κ) => τ0.comp (FiniteField.frobeniusAlgHom ka κ ^ n.1) := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun a b h => (FiniteField.bijective_frobeniusAlgHom_pow ka κ).1 ?_, by rw [AlgHom.card, Fintype.card_fin]⟩
    ext y
    exact τ0.toRingHom.injective (DFunLike.congr_fun h y)
  rw [finprod_eq_prod_of_fintype, ← hb.prod_comp, ← Fin.prod_univ_eq_prod_range (fun i => G (τ0 u ^ Nat.card ka ^ i))]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [AlgHom.comp_apply, AlgHom.coe_pow, FiniteField.coe_frobeniusAlgHom, pow_iterate, map_pow, Nat.card_eq_fintype_card]
theorem esymmSeries_sum_neg {R ι : Type} [CommRing R] (S : Finset ι) (n : ι → ℕ) (A : ι → Multiset R) :
    EsymmSeries ((∑ x ∈ S, n x • A x).map Neg.neg) = ∏ x ∈ S, ((A x).map fun a => 1 + (-a) • PowerSeries.X).prod ^ n x := by
  induction S using Finset.induction_on with
  | empty => simp [EsymmSeries]
  | insert x S hx ih =>
    rw [Finset.sum_insert hx, Finset.prod_insert hx, ← ih]
    simp only [EsymmSeries, Multiset.map_add, Multiset.prod_add, Multiset.map_nsmul, Multiset.prod_nsmul, Multiset.map_map,
      Function.comp_def, PowerSeries.smul_eq_C_mul]
theorem mem_place_of_vr {p : ℕ} [Fact p.Prime] {ka K : Type} [Field ka] [Field K] [Algebra ka K] [CharP (Cl K) p] {f : K}
    {x : B.HPlace ka K} {c : Cl K} (h : Vr p f x c) : f ∈ x.1 := by
  obtain ⟨hc, s, hs, hv⟩ := h
  rw [← hs]
  have := s.add_mem _ _ ((s.valuation_le_one_iff _).1 hv.le) (mem_of_mem_constantSubfield (p := p) s hc)
  rwa [sub_add_cancel] at this
theorem wittVector_lemma_six_holds : W6 := by
  rintro l p _ _ ka K _ _ _ hB f a D r F _ s rfl hD hr hs i
  obtain ⟨_, _⟩ := charP_and_charP_closure hB
  obtain ⟨-, -, _, _, hK⟩ := hB
  have hta := transcendental_of_finiteDimensional_adjoin hK a
  have ha0 : a ≠ 0 := fun h => hta (h ▸ isAlgebraic_zero)
  have hlt : (below s).valuation a < 1 := (valuation_comap_lt_one_iff₅ _ s a).2 hs
  let x0 : B.HPlace ka K := ⟨below s, fun c => map_mem_valuationSubring_of_finite _ _ c, fun h =>
    (valuation_lt_one_iff_inv_notMem₂ _ _).1 hlt ha0 (h ▸ ValuationSubring.mem_top _)⟩
  obtain ⟨t, ht⟩ := (base_holds ka K hK).1 x0
  have hx0 : 0 < D x0 := pos_of_valuation_eq_unif_zpow_lt_one x0 t a ht _ (hD x0 t ht) hlt
  let T : UnitRootTestData ka K (Cl K) := ⟨0, 0, 0, 1, ∅, x0, x0, HahnSeries.C.comp (algebraMap K (Cl K)), 0, 1, fun _ => -f, 1⟩
  obtain ⟨P, hP, hc⟩ := oneAddGenericMatrix_det_coeff_congr_const T (fun _ => (PowerSeries.X : PowerSeries (Cl K))) hK a hta D hD x0 hx0
    (fun _ x hx => x.1.neg_mem _ (mem_place_of_vr (hr x hx))) (Module.finBasis _ K)
  obtain ⟨κ, h1, h2⟩ := hc (Finsupp.single (0 : Fin 1) i)
  have h3 := (valuation_comap_lt_one_iff₅ (algebraMap K (Cl K)) s _).1 h1
  rw [map_sub] at h3
  rw [charpoly_reverse_coeff_eq_det_oneAddGenericMatrix_coeff (Module.finBasis _ K)]
  suffices e : (-1) ^ i * (vs D r).esymm i = algebraMap K (Cl K) (algebraMap ka K κ) by rw [e]; exact h3
  rw [← IsScalarTower.algebraMap_apply, ← h2, ← Multiset.esymm_neg, ← coeff_esymmSeries]
  refine Eq.trans (congrArg _ (Eq.trans ?_ hP)) (coeff_aeval_powerSeries_X_eq_coeff_single P i)
  rw [vs, esymmSeries_sum_neg, Finset.prod_filter]
  refine Finset.prod_congr rfl fun x _ => ?_
  split_ifs with hx
  swap
  · rw [Int.toNat_eq_zero.2 (not_lt.1 hx), pow_zero]
  congr 1
  have hf := mem_place_of_vr (hr x hx)
  obtain ⟨hk, s', hs', hv⟩ := hr x hx
  obtain ⟨τ, hl, hτ⟩ := exists_localHom_constantSubfield (p := p) hK x s' hs'
  have hm : τ ∈ {σ : x.1 →+* Cl K | IsLocalHom σ ∧ ∀ c, σ (constantsToPlaceRing x c) = algebraMap ka (Cl K) c} :=
    ⟨hl, fun c => by
      rw [IsScalarTower.algebraMap_apply ka K (Cl K)]
      exact (constant_eq_of_valuation_sub_lt_one₃ s' (algebraMap_mem_constantSubfield c) (hτ _).1 (hτ (constantsToPlaceRing x c)).2).symm⟩
  rw [setOf_isLocalHom_eq_range_residueEmbeddingComp] at hm
  obtain ⟨τ0, rfl⟩ := hm
  have := finite_residueField_place (base_holds ka K hK) x
  let _ := residueFieldAlgebraOfConstants (constantsToPlaceRing x)
  have e1 : τ0 (IsLocalRing.residue x.1 ⟨f, hf⟩) = r x := constant_unique_of_valuation_sub_lt_one s' (hτ ⟨f, hf⟩).1 hk (hτ ⟨f, hf⟩).2 hv
  have e2 : residueOrZero₂ x.1 (-f) = -IsLocalRing.residue x.1 ⟨f, hf⟩ := by
    rw [residueOrZero₂, dif_pos (x.1.neg_mem _ hf), ← map_neg]; rfl
  have e3 := finprod_algHom_eq_prod_frobenius_pow τ0 (IsLocalRing.residue x.1 ⟨f, hf⟩) (fun c => 1 + (-c) • (PowerSeries.X : PowerSeries (Cl K)))
  have e4 : Module.finrank ka (IsLocalRing.ResidueField x.1) = x.deg := (finrank_place_residueField_eq_deg x).symm
  rw [e1, e4] at e3
  rw [NG_eq_prod_embeddings, Multiset.map_map]
  refine Eq.trans e3.symm (finprod_congr fun τ => ?_)
  show _ = 1 + ∑ _i : Fin 1, τ (residueOrZero₂ x.1 (-f)) • (PowerSeries.X : PowerSeries (Cl K))
  rw [e2, map_neg, Fin.sum_univ_one]

end PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory
