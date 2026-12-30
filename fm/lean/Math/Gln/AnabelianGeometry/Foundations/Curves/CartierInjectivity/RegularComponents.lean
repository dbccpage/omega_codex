import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CartierInjectivity.Statements
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties
import Gln.AnabelianGeometry.Foundations.Curves.Curves.LevelVectors.PowerDecomposition
import Gln.AnabelianGeometry.Foundations.Curves.Curves.RiemannHurwitz.Eigenspaces

namespace PadicSections
namespace G
open PadicSections.B PadicSections.O PadicSections.Z

theorem bOrdAvg_d2 {k E : Type} [Field k] [CharP k 2] [Field E] [Algebra k E] (a b s : E) :
    dd (k := k) (a ^ 2 + b ^ 2 * s) = b ^ 2 • dd (k := k) s := by
  have hE : CharP E 2 := charP_of_injective_algebraMap (algebraMap k E).injective 2
  have h2 : ∀ x : E, dd (k := k) (x ^ 2) = 0 := by
    intro x
    rw [dd, Derivation.leibniz_pow, ← Nat.cast_smul_eq_nsmul E, CharP.cast_eq_zero, zero_smul]
  rw [dd, Derivation.map_add, Derivation.leibniz]
  rw [← dd, ← dd, ← dd, h2, h2, smul_zero, add_zero, zero_add]

theorem bOrdAvg_vle {E : Type} [Field E] (A : ValuationSubring E) (x y : E) (hy : y ≠ 0) :
    A.valuation x ≤ A.valuation y ↔ x / y ∈ A := by
  rw [← A.valuation_le_one_iff, map_div₀, div_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hy))]

theorem bOrdAvg_tr {E : Type} [Field E] (A : ValuationSubring E) (σ : E →+* E) (x y : E) :
    (A.comap σ).valuation x ≤ (A.comap σ).valuation y ↔ A.valuation (σ x) ≤ A.valuation (σ y) := by
  by_cases hy : y = 0
  · subst hy
    simp only [map_zero, le_zero_iff, Valuation.zero_iff]
    exact ⟨fun h => by rw [h, map_zero], fun h => σ.injective (by rw [h, map_zero])⟩
  · rw [bOrdAvg_vle _ _ _ hy, bOrdAvg_vle _ _ _ ((map_ne_zero σ).2 hy), ValuationSubring.mem_comap,
      map_div₀]

theorem valuation_comap_lt_iff {E : Type} [Field E] (A : ValuationSubring E) (σ : E →+* E) (x y : E) :
    (A.comap σ).valuation x < (A.comap σ).valuation y ↔ A.valuation (σ x) < A.valuation (σ y) := by
  rw [← not_le, ← not_le, bOrdAvg_tr]

theorem bOrdAvg_stab {k E : Type} [Field k] [IsAlgClosed k] [CharP k 2] [Field E] [Algebra k E]
    (hE : IsFunField k E) (σ : E →ₐ[k] E) (hσ : Function.Surjective σ) (τ : E) (hτ : σ τ = τ)
    (h : E) (hh : FormIn (0 : HDiv k E) (h • dd (k := k) τ)) :
    FormIn (0 : HDiv k E) (σ h • dd (k := k) τ) := by
  have hq : (2 : ℕ).Prime := Nat.prime_two
  have hF := PadicSections.K.frobenius_uniformizerPowersSpan_holds 2
  have hDU := frobeniusCoeffUniqueImplication_holds.{0} 2 (PadicSections.K.frobeniusTermOrderGe_holds 2) (PadicSections.K.infiniteOrderEqZero_holds 2)
  have hDt := dUniformizerNeZeroImplication_holds.{0} 2 hF hDU
  intro W s hs
  let W' : HPlace k E := ⟨W.1.comap σ.toRingHom, fun c => by
      rw [ValuationSubring.mem_comap]
      simpa using W.2.1 c, fun htop => W.2.2 (by
      refine top_unique (fun x _ => ?_)
      obtain ⟨x', rfl⟩ := hσ x
      have : x' ∈ W.1.comap σ.toRingHom := by rw [htop]; exact ValuationSubring.mem_top x'
      exact this)⟩
  obtain ⟨s', rfl⟩ := hσ s
  have key : ∀ x y, W'.1.valuation x ≤ W'.1.valuation y ↔ W.1.valuation (σ x) ≤ W.1.valuation (σ y) :=
    bOrdAvg_tr W.1 σ.toRingHom
  have keylt : ∀ x y, W'.1.valuation x < W'.1.valuation y ↔ W.1.valuation (σ x) < W.1.valuation (σ y) :=
    valuation_comap_lt_iff W.1 σ.toRingHom
  have hs' : IsUnif W' s' := by
    refine ⟨?_, fun a ha => ?_⟩
    · have e := (keylt s' 1).2 (by rw [map_one, map_one]; exact hs.1)
      rwa [map_one] at e
    · have ha' := (keylt a 1).1 (by rw [map_one]; exact ha)
      rw [map_one, map_one] at ha'
      exact (key a s').2 (hs.2 _ ha')
  obtain ⟨g, hg, hgv⟩ := hh W' s' hs'
  simp only [Finsupp.coe_zero, Pi.zero_apply, neg_zero, zpow_zero] at hgv
  try rw [ValuationSubring.valuation_le_one_iff] at hgv
  obtain ⟨b, hb⟩ := hF k E hq hE W' s' hs' τ
  rw [Fin.sum_univ_two] at hb
  simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, mul_one] at hb
  have hdτ : dd (k := k) τ = b 1 ^ 2 • dd (k := k) s' := by rw [hb]; exact bOrdAvg_d2 _ _ _
  have hgb : g = h * b 1 ^ 2 := by
    rw [hdτ, smul_smul] at hg
    have hne := hDt k E hq hE W' s' hs'
    have e0 : (h * b 1 ^ 2 - g) • dd (k := k) s' = 0 := by rw [sub_smul, hg, sub_self]
    rcases smul_eq_zero.1 e0 with e1 | e1
    · exact (sub_eq_zero.1 e1).symm
    · exact absurd e1 hne
  have hτ' : τ = σ (b 0) ^ 2 + σ (b 1) ^ 2 * σ s' := by
    conv_lhs => rw [← hτ, hb]
    simp [map_add, map_mul, map_pow]
  refine ⟨σ h * σ (b 1) ^ 2, ?_, ?_⟩
  · rw [hτ', bOrdAvg_d2, smul_smul]
  · simp only [Finsupp.coe_zero, Pi.zero_apply, neg_zero, zpow_zero]
    have hgW : g ∈ W'.1 := hgv
    rw [ValuationSubring.valuation_le_one_iff, ← map_pow, ← map_mul, ← hgb]
    exact hgW

theorem bOrdAvg_main : RegularFormComponents := by
  intro l k F E _ _ _ _ _ _ _ _ _ hl hl2 hF hE c t r G hr rinj hsum j hj
  have hq : (2 : ℕ).Prime := Nat.prime_two
  have hFS := boundedPoleFormsSpanEqUnconditional_holds.{0} 2
  have hspan : ∀ ω : KaehlerDifferential k E, ω ∈ holo k E ↔ FormIn (0 : HDiv k E) ω :=
    fun ω => hFS k E hq hE 0 ω
  have hl0 := hl.pos
  have hN : (l : k) ≠ 0 := by
    intro h
    have h' : 2 ∣ l := (CharP.cast_eq_zero_iff k 2 l).1 h
    exact hl2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hl).1 h').symm
  have : NeZero (l : k) := ⟨hN⟩
  have hN0 : l ≠ 0 := hl.ne_zero
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot k l
  have hfin : FiniteDimensional F E := Module.finite_of_finrank_pos (by rw [c.deg]; exact hl0)
  have hint : IsIntegral F c.y := IsIntegral.of_finite F c.y
  let pb := PowerBasis.ofAdjoinEqTop hint c.gen
  have hdim : pb.dim = l := by rw [← pb.finrank, c.deg]
  have hmin : minpoly F c.y = Polynomial.X ^ l - Polynomial.C c.f := by
    have hq : (Polynomial.X ^ l - Polynomial.C c.f : Polynomial F).Monic :=
      Polynomial.monic_X_pow_sub_C _ hN0
    have hq0 : Polynomial.aeval c.y (Polynomial.X ^ l - Polynomial.C c.f) = 0 := by
      rw [map_sub, Polynomial.aeval_X_pow, Polynomial.aeval_C, c.pow, sub_self]
    refine (Polynomial.eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint) hq
      (minpoly.dvd F c.y hq0) ?_).symm
    rw [Polynomial.natDegree_X_pow_sub_C]
    exact (hdim.symm.trans pb.natDegree_minpoly.symm).le
  have hroot : ∀ i : ℕ, Polynomial.aeval (ζ ^ i • pb.gen) (minpoly F pb.gen) = 0 := by
    intro i
    show Polynomial.aeval (ζ ^ i • c.y) (minpoly F c.y) = 0
    have h1 : (ζ ^ i) ^ l = 1 := by rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
    rw [hmin, map_sub, Polynomial.aeval_X_pow, Polynomial.aeval_C, smul_pow, h1, one_smul, c.pow,
      sub_self]
  let σ : ℕ → E →ₐ[F] E := fun i => pb.lift (ζ ^ i • pb.gen) (hroot i)
  have hσ : ∀ i, σ i pb.gen = ζ ^ i • pb.gen := fun i => pb.lift_gen _ (hroot i)
  have hσs : ∀ i, Function.Surjective (σ i) := fun i => by
    have hinj : Function.Injective (σ i).toLinearMap := (σ i).toRingHom.injective
    exact LinearMap.injective_iff_surjective.1 hinj
  have hpd : pull E (dd (k := k) t) = dd (k := k) (algebraMap F E t) := KaehlerDifferential.map_D k k F E t
  let R : Submodule k E :=
    (holo k E).comap ((LinearMap.id : E →ₗ[k] E).smulRight (dd (k := k) (algebraMap F E t)))
  have hR : ∀ h : E, h ∈ R ↔ h • dd (k := k) (algebraMap F E t) ∈ holo k E := fun h => Iff.rfl
  have hstabR : ∀ i, ∀ x ∈ R, σ i x ∈ R := by
    intro i x hx
    rw [hR, hspan] at hx ⊢
    exact bOrdAvg_stab hE ((σ i).restrictScalars k) (hσs i) _ ((σ i).commutes t) x hx
  have hsumH : (∑ j ∈ Finset.range l, c.y ^ r j • pull E (G j • dd (k := k) t)) =
      (∑ j ∈ Finset.range l, algebraMap F E (G j) * c.y ^ r j) • dd (k := k) (algebraMap F E t) := by
    rw [Finset.sum_smul]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [map_smul, hpd, ← algebraMap_smul E (G i) (dd (k := k) (algebraMap F E t)), smul_smul, mul_comm]
  have hHR : (∑ j ∈ Finset.range l, algebraMap F E (G j) * c.y ^ r j) ∈ R := by
    rw [hR, ← hsumH]; exact hsum
  have hjd : r j < pb.dim := hdim ▸ hr j hj
  have hproj := PadicSections.V.powerBasis_component_mem_of_stable l hN hζ pb hdim σ hσ R hstabR hHR ⟨r j, hjd⟩
  have hterm : ∀ i ∈ Finset.range l,
      pb.basis.repr (algebraMap F E (G i) * c.y ^ r i) ⟨r j, hjd⟩ = if i = j then G j else 0 := by
    intro i hi
    have hi' := Finset.mem_range.1 hi
    have hid : r i < pb.dim := hdim ▸ hr i hi'
    have e1 : c.y ^ r i = pb.basis ⟨r i, hid⟩ := by rw [PowerBasis.coe_basis]; rfl
    rw [e1, ← Algebra.smul_def, map_smul, pb.basis.repr_self, Finsupp.smul_apply,
      Finsupp.single_apply]
    by_cases hij : i = j
    · subst hij; simp
    · rw [if_neg hij, if_neg, smul_zero]
      intro h1
      exact hij (rinj (Finset.mem_coe.2 hi) (Finset.mem_coe.2 (Finset.mem_range.2 hj))
        (Fin.mk.inj_iff.1 h1))
  have hrepr : pb.basis.repr (∑ j ∈ Finset.range l, algebraMap F E (G j) * c.y ^ r j) ⟨r j, hjd⟩ = G j := by
    rw [map_sum, Finsupp.coe_finsetSum, Finset.sum_apply, Finset.sum_congr rfl hterm,
      Finset.sum_ite_eq' (Finset.range l) j, if_pos (Finset.mem_range.2 hj)]
  rw [hrepr] at hproj
  have hg : pb.gen = c.y := rfl
  rw [hg, hR] at hproj
  rw [map_smul, hpd, ← algebraMap_smul E (G j) (dd (k := k) (algebraMap F E t)), smul_smul, mul_comm]
  exact hproj

end G
end PadicSections
