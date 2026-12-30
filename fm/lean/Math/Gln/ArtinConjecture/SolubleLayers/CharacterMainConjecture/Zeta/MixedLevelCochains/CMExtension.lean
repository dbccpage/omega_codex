import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.MixedLevelCochains.Units
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.ComplexMultiplication

noncomputable section
namespace ArtinSoluble.C.Zeta.MixedLevelCochains
open NumberField Function Module
open ComplexEmbedding (conjugate)
open scoped Z.K nonZeroDivisors
variable {k K : Type} [Field k] [NumberField k] [Field K] [NumberField K] [Algebra k K] {p : ℕ} [hp : Fact p.Prime]

structure Setup (X : Z.K.CMTypeData k p) (r : ℕ) (V Mx : Set (Pl K)) where
  σ : Fin (r + 1) → K →+* ℂ
  mem : ∀ i, (σ i).comp (algebraMap k K) ∈ X.Φ
  bij : Bijective (Sum.elim σ fun i => conjugate (σ i))
  pl : (K →+* ℂ) → Pl K
  le : ∀ (τ : K →+* ℂ) x y, ‖X.ι (τ x)‖ ≤ ‖X.ι (τ y)‖ ↔ (pl τ).valuation K x ≤ (pl τ).valuation K y
  conn : ∀ v, v ∈ V ↔ ∃ τ : K →+* ℂ, τ.comp (algebraMap k K) ∈ X.Φ ∧ pl τ = v
  mixed : ∀ τ : K →+* ℂ, τ.comp (algebraMap k K) ∉ X.Φ → pl τ ∈ V → pl τ ∈ Mx
  trans : ∀ (τ : K →+* ℂ) (v : Pl K), v.asIdeal.under (𝓞 k) = (pl τ).asIdeal.under (𝓞 k) →
    ∃ τ' : K →+* ℂ, τ'.comp (algebraMap k K) = τ.comp (algebraMap k K) ∧ pl τ' = v

namespace Setup
variable {X : Z.K.CMTypeData k p} {r : ℕ} {V Mx : Set (Pl K)} (S : Setup X r V Mx) {c x : K}
include S

def res (i : Fin (r + 1)) : X.Φ := ⟨_, S.mem i⟩

theorem res_apply (i a) : (S.res i).1 a = S.σ i (algebraMap k K a) := rfl

theorem exists_σ {τ : K →+* ℂ} (h : τ.comp (algebraMap k K) ∈ X.Φ) : ∃ i, S.σ i = τ := by
  obtain ⟨i | i, rfl⟩ := S.bij.2 τ
  exacts [⟨i, rfl⟩, absurd (S.mem i) ((X.type _).1 h)]

theorem res_surj : Surjective S.res := fun s =>
  (S.exists_σ (τ := ComplexEmbedding.lift K s.1) (by simp)).imp fun i e => by simp [res, e]

theorem range_eq : Set.range (S.pl ∘ S.σ) = V := Set.ext fun v => by
  rw [S.conn]
  exact ⟨fun ⟨i, e⟩ => ⟨_, S.mem i, e⟩, fun ⟨τ, h, e⟩ => (S.exists_σ h).imp fun i h => by simp [h, e]⟩

theorem place_embedding_mem (i) : S.pl (S.σ i) ∈ V := S.range_eq.le ⟨i, rfl⟩

theorem finite : V.Finite := (Set.finite_range _).subset S.range_eq.ge

theorem ncard : V.ncard ≤ r + 1 := by simpa [S.range_eq, -comp_apply] using Set.ncard_image_le (f := S.pl ∘ S.σ) (s := .univ)

theorem forall_iff {P : Pl K → Prop} : (∀ v ∈ V, P v) ↔ ∀ i, P (S.pl (S.σ i)) :=
  ⟨fun h i => h _ (S.place_embedding_mem i), fun h _ m => (S.range_eq.ge m).elim fun i e => e ▸ h i⟩

theorem lt : ∀ v ∈ V, v.valuation K p < 1 := S.forall_iff.2 fun i => by
  have := (S.le (S.σ i) 1 p).not.1
  simp only [map_one, map_natCast, norm_one, not_le, norm_p] at this
  exact this (inv_lt_one_of_one_lt₀ (mod_cast hp.out.one_lt))

theorem dividesAt_iff_norm_le : DividesAt V c x ↔ ∀ i, ‖X.ι (S.σ i x)‖ ≤ ‖X.ι (S.σ i c)‖ := by simp only [S.le]; exact S.forall_iff

theorem norm_eq_one {τ} (h : (S.pl τ).valuation K x = 1) : ‖X.ι (τ x)‖ = 1 := by
  simpa using le_antisymm ((S.le τ x 1).2 (by simp [h])) ((S.le τ 1 x).2 (by simp [h]))

theorem degree : finrank ℚ K = 2 * (r + 1) := by
  rw [← Embeddings.card K ℂ, ← Fintype.card_of_bijective S.bij]; simp [two_mul]

theorem rank : Units.rank K = r := by
  have := X.isCM
  have := isTotallyComplex_of_algebra k K
  have := IsTotallyComplex.finrank K
  have := S.degree
  rw [Units.rank, InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces, IsTotallyComplex.nrRealPlaces_eq_zero]; omega

theorem norm_eq (x : K) : (Algebra.norm ℚ x : ℂ) = (∏ i, S.σ i x) * ∏ i, conjugate (S.σ i) x := by
  refine (Algebra.norm_eq_prod_embeddings ℚ ℂ x).trans ?_
  have : Bijective fun τ : K →+* ℂ => τ.toRatAlgHom := bijective_iff_has_inverse.2 ⟨(·.toRingHom), fun _ => rfl, fun _ => rfl⟩
  rw [← (this.comp S.bij).prod_comp, Fintype.prod_sum_type]; rfl

theorem abs_norm (x : K) : |(Algebra.norm ℚ x : ℝ)| = ‖∏ i, S.σ i x‖ ^ 2 := by simpa [sq] using congr(‖$(S.norm_eq x)‖)

theorem trace_norm (s : X.Φ) (x : K) : s.1 (Algebra.trace k K x) = ∑ i with S.res i = s, S.σ i x ∧
    s.1 (Algebra.norm k x) = ∏ i with S.res i = s, S.σ i x := by
  let _ := s.1.toAlgebra
  let f (i : ({i | S.res i = s} : Finset _)) : K →ₐ[k] ℂ := ⟨S.σ i, fun a => congr(($((Finset.mem_filter.1 i.2).2)).1 a)⟩
  have : Bijective f := ⟨fun i j e => Subtype.ext (Sum.inl_injective (@S.bij.1 (.inl i) (.inl j) (congrArg AlgHom.toRingHom e))), fun τ => by
    obtain ⟨i, e⟩ := S.exists_σ (τ := τ) (τ.comp_algebraMap ▸ s.2)
    exact ⟨⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, Subtype.ext (congr(($e).comp (algebraMap k K)).trans τ.comp_algebraMap)⟩⟩,
      AlgHom.coe_ringHom_injective e⟩⟩
  rw [← Finset.sum_coe_sort, ← Finset.prod_coe_sort]
  exact ⟨(trace_eq_sum_embeddings ℂ).trans (this.sum_comp _).symm, (Algebra.norm_eq_prod_embeddings k ℂ x).trans (this.prod_comp _).symm⟩

theorem prod_eq (x : K) : ∏ i, S.σ i x = ∏ s : X.Φ, s.1 (Algebra.norm k x) := by
  simp only [S.trace_norm, Finset.prod_fiberwise]

theorem card : r + 1 = finrank k K * X.Φ.card := by
  have := S.prod_eq (algebraMap k K 2)
  rw [Algebra.norm_algebraMap] at this
  simp only [map_pow, map_ofNat, Finset.prod_const, ← pow_mul, Finset.card_univ, Fintype.card_fin, Fintype.card_coe] at this
  exact (Nat.pow_right_inj one_lt_two).1 (mod_cast this)

theorem norm_prod_embeddings_unit {x : Kˣ} (h : x ∈ GlobalUnits K) : ‖∏ i, S.σ i x‖ = 1 :=
  (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 ((S.abs_norm _).symm.trans (abs_norm_unit_eq_one h))

theorem prod_pow {x : Kˣ} (h : x ∈ GlobalUnits K) {w : ℕ} (hw : 2 * Units.torsionOrder k ∣ w) : (∏ i, S.σ i x) ^ w = 1 := by
  obtain ⟨j, rfl⟩ := hw
  have : (∏ i, S.σ i x) ^ Units.torsionOrder k = starRingEnd ℂ (∏ i, S.σ i x) ^ Units.torsionOrder k := by
    obtain ⟨u, rfl⟩ := mem_units_iff_exists.1 h
    obtain ⟨e, he⟩ : ∃ e : (𝓞 k)ˣ, Algebra.norm k (toU u).1 = e := ⟨Units.map (RingOfIntegers.norm k) u, rfl⟩
    have := X.isCM
    have t : IsCMField.unitsMulComplexConjInv k e ^ Units.torsionOrder k = 1 := by simp [Units.torsionOrder]
    rw [Subtype.ext_iff, Subgroup.coe_pow, IsCMField.unitsMulComplexConjInv_apply, mul_pow, inv_pow, Subgroup.coe_one, mul_inv_eq_one] at t
    rw [S.prod_eq, map_prod, ← Finset.prod_pow, ← Finset.prod_pow, he]
    refine Finset.prod_congr rfl fun s _ => ?_
    rw [← IsCMField.complexEmbedding_complexConj, ← map_pow s.1, ← map_pow s.1]
    exact congrArg (fun u : (𝓞 k)ˣ => s.1 u) t
  rw [pow_mul, two_mul, pow_add]
  nth_rw 1 [this]
  rw [← mul_pow, Complex.conj_mul', S.norm_prod_embeddings_unit h]; simp

theorem sep (Ψ : (k →+* ℂ) → Prop) (hc : c ≠ 0) : ∃ ε : k, IsIntegral ℤ (algebraMap k K ε) ∧
    (∀ τ : K →+* ℂ, Ψ (τ.comp (algebraMap k K)) → (S.pl τ).valuation K (algebraMap k K ε) = 1) ∧
    DividesAt {v | ¬ ∃ τ : K →+* ℂ, Ψ (τ.comp (algebraMap k K)) ∧ S.pl τ = v} c (algebraMap k K ε) := by
  classical
  have fin := (HeckeSeries₂.finite_ord hc).inter_of_left {v | ¬ ∃ τ : K →+* ℂ, Ψ (τ.comp (algebraMap k K)) ∧ S.pl τ = v}
  have : IsCoprime (∏ v ∈ fin.toFinset, v.asIdeal.under (𝓞 k))
      (∏ τ : K →+* ℂ with Ψ (τ.comp (algebraMap k K)), (S.pl τ).asIdeal.under (𝓞 k)) :=
    .prod_left fun v hv => .prod_right fun τ hτ => Ideal.isCoprime_of_isMaximal fun e =>
      (S.trans τ v e).elim fun τ' h => absurd (Finset.mem_filter.1 hτ).2 fun k => (fin.mem_toFinset.1 hv).2 ⟨τ', by rwa [h.1], h.2⟩
  obtain ⟨a, ha, b, hb, e⟩ := Ideal.isCoprime_iff_exists.1 this
  replace ha := Submodule.mem_finsetInf.1 (Ideal.prod_le_inf ha)
  replace hb := Submodule.mem_finsetInf.1 (Ideal.prod_le_inf hb)
  have lt {v : Pl K} {a : 𝓞 k} (h : a ∈ v.asIdeal.under (𝓞 k)) : v.valuation K (algebraMap k K a) < 1 :=
    (v.valuation_lt_one_iff_mem (K := K) (algebraMap _ _ a)).2 h
  obtain ⟨n, hn⟩ := exists_dividesAt_pow fin (fun v h => lt (ha v (fin.mem_toFinset.2 h))) hc
  have i : IsIntegral ℤ (algebraMap k K a ^ n) := a.isIntegral_coe.algebraMap.pow n
  use (a : k) ^ n
  rw [map_pow]
  refine ⟨i, fun τ h => ?_, fun v h => ?_⟩
  · rw [eq_sub_of_add_eq e]; push_cast
    rw [map_pow, Valuation.map_one_sub_of_lt _ (lt (hb τ (by simpa))), one_pow]
  · by_cases e : ord v c = 0
    exacts [(HeckeSeries₂.val_int v ⟨_, i⟩).trans ((HeckeSeries₂.ord_eq_zero v hc).1 e).ge, hn v ⟨e, h⟩]

theorem exists_eps (hc : c ≠ 0) : ∃ (ε : k) (g : UnitsAt V), algebraMap k K ε = g.1 ∧ DividesAt Vᶜ c g.1 := by
  obtain ⟨ε, -, h1, h2⟩ := S.sep (· ∈ X.Φ) hc
  exact ⟨ε, ⟨.mk0 (algebraMap k K ε) fun e => by simpa [e] using h1 _ (S.mem 0), S.forall_iff.2 fun i => h1 _ (S.mem i)⟩, rfl,
    fun v h => h2 v ((S.conn v).not.1 h)⟩

theorem exists_basis {n : Type} [Fintype n] (h : Fintype.card n = finrank k K) :
    ∃ b : Basis n k K, (∀ i, DividesAt V 1 (b i)) ∧ ∀ x, DividesAt V 1 x → ∀ i, DividesAt V 1 (algebraMap k K (b.repr x i)) := by
  obtain ⟨R, _, hR⟩ : ∃ R : Subalgebra (𝓞 k) k, IsPrincipalIdealRing R ∧ ∀ a ∈ R, DividesAt V 1 (algebraMap k K a) := by
    let P : Ideal ℤ := .span {(p : ℤ)}
    have : P.IsMaximal := Int.ideal_span_isMaximal_of_prime p
    refine ⟨Localization.subalgebra.ofField k (Algebra.algebraMapSubmonoid (𝓞 k) P.primeCompl)
      (algebraMapSubmonoid_le_nonZeroDivisors_of_faithfulSMul _ P.primeCompl_le_nonZeroDivisors), ?_, ?_⟩
    · generalize_proofs _ le
      have := IsLocalization.isDedekindDomain (𝓞 k) le (Localization.subalgebra.ofField k _ le)
      exact IsDedekindDomain.isPrincipalIdealRing_localization_over_prime (𝓞 k) P (by simp [P, hp.out.ne_zero])
    rintro _ ⟨a, _, ⟨m, hm, rfl⟩, rfl⟩
    rw [map_mul]
    refine (DividesAt.int a.isIntegral_coe.algebraMap).dividesAt_mul_right fun v hv => ?_
    have e : P = v.asIdeal.under ℤ := this.eq_of_le Ideal.IsPrime.ne_top' ((Ideal.span_singleton_le_iff_mem _).2
      ((v.valuation_lt_one_iff_mem (K := K) (algebraMap ℤ _ p)).1 (by simpa using S.lt v hv)))
    simpa using inv_le_one_of_one_le₀ (not_lt.1 fun l => hm (e.ge ((v.valuation_lt_one_iff_mem (K := K) (algebraMap ℤ _ m)).1 l)))
  have : IsFractionRing R k := .of_field R k fun z => by
    obtain ⟨a, b, -, e⟩ := IsFractionRing.div_surjective (A := 𝓞 k) z
    exact ⟨algebraMap _ _ a, algebraMap _ _ b, e.symm⟩
  let L := Submodule.span R (Set.range (integralBasis K))
  have : L.IsLattice k := ⟨Submodule.fg_span (Set.finite_range _), by
    rw [Submodule.span_span_of_tower]; exact Submodule.span_eq_top_of_span_eq_top ℚ k _ (integralBasis K).span_eq⟩
  obtain ⟨b⟩ : Nonempty (Basis n R L) := ⟨(Free.chooseBasis R L).reindex
    (Fintype.equivOfCardEq (h.trans (finrank_eq_card_basis ((Free.chooseBasis R L).extendOfIsLattice k))).symm)⟩
  refine ⟨b.extendOfIsLattice k, fun i => ?_, fun x hx i => ?_⟩
  · obtain ⟨c, e⟩ := (Submodule.mem_span_range_iff_exists_fun R).1 (b i).2
    rw [Basis.extendOfIsLattice_apply, ← e]
    exact .sum fun j => by
      rw [Subalgebra.smul_def, Algebra.smul_def, integralBasis_apply]; exact (hR _ (c j).2).dividesAt_mul_right (.int (RingOfIntegers.isIntegral_coe _))
  obtain ⟨D, D0, hD⟩ := exists_den fun _ : Unit => x
  obtain ⟨ε, g, e, d⟩ := S.exists_eps (c := (D : K)) (mod_cast D0)
  have m : g.1 * x ∈ L := Submodule.span_subset_span ℤ R _ ((mem_span_integralBasis K).2
    ⟨⟨_, (hx.dividesAt_mul_left (.unit g)).isInt ((DividesAt.int (hD ())).trans (d.mul .rfl))⟩, rfl⟩)
  obtain ⟨c, hc⟩ := b.equivFun.symm.surjective ⟨_, m⟩
  have : ε • x = (b.extendOfIsLattice k).equivFun.symm fun i => c i := by
    rw [Algebra.smul_def, e]; simpa [Subalgebra.smul_def] using congr(($hc).1).symm
  rw [LinearEquiv.eq_symm_apply] at this
  simpa [← congrFun this i, e] using (hR _ (c i).2).dividesAt_mul_left (.inv g)

end Setup
end ArtinSoluble.C.Zeta.MixedLevelCochains
