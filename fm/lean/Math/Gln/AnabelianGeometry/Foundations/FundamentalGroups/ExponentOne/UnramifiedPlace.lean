import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.ExponentOne.KummerExtensionAction
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.ExponentOne.DistinctConstants
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.ExponentOne.KummerCharacters
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.ConstantMapUniqueness.MissedPlaces

noncomputable section

namespace PadicSections
namespace G

theorem valuation_eq_one_of_mem_kSet₂ (p : ℕ) [Fact p.Prime] (W : ValuationSubring (HE.Cl (RatFunc (ZMod p))))
    (x : HE.Cl (RatFunc (ZMod p))) (hx : x ∈ HE.kSet (K := RatFunc (ZMod p)) p) (hx0 : x ≠ 0) :
    W.valuation x = 1 := by
  obtain ⟨n, hn1, hxn⟩ := hx
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hK : p ^ n - 1 ≠ 0 := by
    have : 2 ≤ p ^ n := le_trans hp2 (by
      calc p = p ^ 1 := (pow_one p).symm
        _ ≤ p ^ n := Nat.pow_le_pow_right (by omega) hn1)
    omega
  have h1 := congrArg W.valuation (pow_pow_sub_one_eq_one p n hp2 hn1 x hx0 hxn)
  rw [map_pow, map_one] at h1
  rcases lt_trichotomy (W.valuation x) 1 with h | h | h
  · have := pow_lt_one₀ zero_le h hK; rw [h1] at this; exact absurd this (lt_irrefl _)
  · exact h
  · have := one_lt_pow₀ h hK; rw [h1] at this; exact absurd this (lt_irrefl _)

theorem eq_one_of_pow_eq_one_valueGroup₂ {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (x : Γ) (r : ℕ) (hr : r ≠ 0)
    (h : x ^ r = 1) : x = 1 := by
  rcases lt_trichotomy x 1 with h' | h' | h'
  · have := pow_lt_one₀ zero_le h' hr; rw [h] at this; exact absurd this (lt_irrefl _)
  · exact h'
  · have := one_lt_pow₀ h' hr; rw [h] at this; exact absurd this (lt_irrefl _)

theorem kummerRootUnramifiedPlace_holds : KummerRootUnramifiedPlace := by
  classical
  intro p _ m c hcinj hck
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have : CharP (RatFunc (ZMod p)) p :=
    charP_of_injective_algebraMap (algebraMap (ZMod p) (RatFunc (ZMod p))).injective p
  set S : Finset (HE.Cl (RatFunc (ZMod p))) :=
    Finset.univ.biUnion (fun i => ((minpoly (ZMod p) (c i)).aroots (HE.Cl (RatFunc (ZMod p)))).toFinset)
    with hS
  obtain ⟨c', hc'inj, hc'k⟩ := existsDistinctConstants_holds p (S.card + 1)
  obtain ⟨j, hj⟩ : ∃ j, c' j ∉ S := by
    by_contra h
    push Not at h
    have := Finset.card_le_card_of_injOn (s := (Finset.univ : Finset (Fin (S.card + 1)))) (fun j => c' j)
      (fun j _ => h j) (hc'inj.injOn (s := Set.univ) |>.mono (by simp))
    simp at this
  set ρ := c' j with hρ
  have hρk : ρ ∈ HE.kSet (K := RatFunc (ZMod p)) p := hc'k j
  have hint : IsIntegral (ZMod p) ρ := HitPointsOnLine.kIntP hρk
  set π := minpoly (ZMod p) ρ with hπ
  have hirr : Irreducible π := minpoly.irreducible hint
  have hmon : π.Monic := minpoly.monic hint
  set ψ := Polynomial.aeval (R := ZMod p) (HE.ratFuncVariableInClosure (F := ZMod p)) with hψ
  have hψinj : Function.Injective ψ := transcendental_iff_injective.mp HitPointsOnLine.transcendental_ratFuncVariable
  set A : Subring (HE.Cl (RatFunc (ZMod p))) := ψ.range.toSubring with hA
  have ha0 : ψ π ∈ A := ⟨π, rfl⟩
  set I : Ideal A := Ideal.span {⟨ψ π, ha0⟩} with hI
  have hIt : I ≠ ⊤ := by
    intro h
    rw [hI, Ideal.span_singleton_eq_top] at h
    obtain ⟨b, hb⟩ := isUnit_iff_exists_inv.mp h
    obtain ⟨q, hq⟩ := (b.2 : (b : HE.Cl (RatFunc (ZMod p))) ∈ ψ.range)
    have hq' : ψ q = b := hq
    have h1 : ψ (π * q) = ψ 1 := by
      rw [map_mul, map_one, hq']
      exact congrArg Subtype.val hb
    have h2 : π * q = 1 := hψinj h1
    exact hirr.not_isUnit ⟨⟨π, q, h2, by rw [mul_comm]; exact h2⟩, rfl⟩
  obtain ⟨W0, -, hIW⟩ := Ideal.image_subset_nonunits_valuationSubring I hIt
  have hπW0 : ψ π ∈ W0.nonunits := hIW ⟨⟨ψ π, ha0⟩, Ideal.subset_span rfl, rfl⟩
  have hψπ0 : ψ π ≠ 0 := by
    intro h; apply hirr.ne_zero; apply hψinj; rw [h, map_zero]
  have hψkz : ψ π ∈ HE.kz (F := ZMod p) p := by
    have : ψ π = algebraMap (RatFunc (ZMod p)) _ (Polynomial.aeval (RatFunc.X : RatFunc (ZMod p)) π) := by
      rw [hψ, HE.ratFuncVariableInClosure, Polynomial.aeval_algebraMap_apply]
    rw [this]; exact IntermediateField.algebraMap_mem _ _
  have hinvkz : (ψ π)⁻¹ ∈ HE.kz (F := ZMod p) p := inv_mem hψkz
  have hinvW0 : (ψ π)⁻¹ ∉ W0 := by
    rcases (ValuationSubring.mem_nonunits_iff_or W0).mp hπW0 with h | h
    · exact absurd h hψπ0
    · exact h
  refine ⟨W0.comap (HE.kz (F := ZMod p) p).val.toRingHom, ?_, ?_⟩
  · intro htop
    have : (⟨(ψ π)⁻¹, hinvkz⟩ : HE.kz (F := ZMod p) p) ∈
        W0.comap (HE.kz (F := ZMod p) p).val.toRingHom := by rw [htop]; exact ValuationSubring.mem_top _
    exact hinvW0 this
  intro r hr hrp k u hu W hW g hg
  have hWkz : ∀ x ∈ HE.kz (F := ZMod p) p, (x ∈ W ↔ x ∈ W0) := by
    intro x hx
    have e : (⟨x, hx⟩ : HE.kz (F := ZMod p) p) ∈ W.comap (HE.kz (F := ZMod p) p).val.toRingHom ↔
        (⟨x, hx⟩ : HE.kz (F := ZMod p) p) ∈ W0.comap (HE.kz (F := ZMod p) p).val.toRingHom := by
      rw [hW]
    exact e
  have hπW : W.valuation (ψ π) < 1 := by
    rw [← ValuationSubring.mem_nonunits_iff, ValuationSubring.mem_nonunits_iff_or]
    right; intro h; exact hinvW0 ((hWkz _ hinvkz).mp h)
  set q := π.map (algebraMap (ZMod p) (HE.Cl (RatFunc (ZMod p)))) with hqdef
  have hqmon : q.Monic := hmon.map _
  have hq0 : q ≠ 0 := hqmon.ne_zero
  have hqprod : (q.roots.map (fun a => Polynomial.X - Polynomial.C a)).prod = q :=
    Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq hqmon IsAlgClosed.card_roots_eq_natDegree
  have hψq : ψ π = (q.roots.map (fun a => HE.ratFuncVariableInClosure (F := ZMod p) - a)).prod := by
    have e1 : ψ π = q.eval (HE.ratFuncVariableInClosure (F := ZMod p)) := by
      rw [hψ, Polynomial.aeval_def, hqdef, Polynomial.eval_map]
    rw [e1]
    conv_lhs => rw [← hqprod]
    rw [Polynomial.eval_multiset_prod, Multiset.map_map]
    congr 1
    apply Multiset.map_congr rfl
    intro a _
    simp
  obtain ⟨a, haq, hav⟩ : ∃ a ∈ q.roots, W.valuation (HE.ratFuncVariableInClosure (F := ZMod p) - a) < 1 := by
    by_contra h
    push Not at h
    have : 1 ≤ W.valuation (ψ π) := by
      rw [hψq, map_multiset_prod, Multiset.map_map]
      apply Multiset.one_le_prod_of_one_le
      intro x hx
      obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.mp hx
      exact h b hb
    exact absurd hπW (not_lt.mpr this)
  have haroot : Polynomial.aeval a π = 0 := by
    have := (Polynomial.mem_roots hq0).mp haq
    rw [Polynomial.IsRoot, hqdef, Polynomial.eval_map, ← Polynomial.aeval_def] at this
    exact this
  have hak : a ∈ HE.kSet (K := RatFunc (ZMod p)) p := by
    obtain ⟨N, hN1, hρN⟩ := hρk
    refine ⟨N, hN1, ?_⟩
    have hdvd : π ∣ (Polynomial.X ^ (p ^ N) - Polynomial.X : Polynomial (ZMod p)) :=
      minpoly.dvd (ZMod p) ρ (by rw [map_sub, map_pow, Polynomial.aeval_X, hρN, sub_self])
    obtain ⟨t, ht⟩ := hdvd
    have : Polynomial.aeval a (Polynomial.X ^ (p ^ N) - Polynomial.X : Polynomial (ZMod p)) = 0 := by
      rw [ht, map_mul, haroot, zero_mul]
    rw [map_sub, map_pow, Polynomial.aeval_X, sub_eq_zero] at this
    exact this
  have hane : ∀ i, a ≠ c i := by
    intro i hai
    rw [hai] at haroot
    have e : π = minpoly (ZMod p) (c i) := minpoly.eq_of_irreducible_of_monic hirr haroot hmon
    apply hj
    rw [hS, Finset.mem_biUnion]
    refine ⟨i, Finset.mem_univ _, ?_⟩
    rw [Multiset.mem_toFinset, Polynomial.mem_aroots]
    refine ⟨(minpoly.monic (HitPointsOnLine.kIntP (hck i))).ne_zero, ?_⟩
    rw [← e]; exact minpoly.aeval (ZMod p) ρ
  have hunit : ∀ i, W.valuation (HE.ratFuncVariableInClosure (F := ZMod p) - c i) = 1 := by
    intro i
    have hac : W.valuation (a - c i) = 1 :=
      valuation_eq_one_of_mem_kSet₂ p W _ (HitPointsOnLine.kSub hak (hck i)) (sub_ne_zero.mpr (hane i))
    have e : HE.ratFuncVariableInClosure (F := ZMod p) - c i = (a - c i) + (HE.ratFuncVariableInClosure (F := ZMod p) - a) := by ring
    rw [e, Valuation.map_add_eq_of_lt_left _ (by rw [hac]; exact hav), hac]
  have hvu : W.valuation u = 1 := by
    apply eq_one_of_pow_eq_one_valueGroup₂ _ r hr.ne_zero
    rw [← map_pow, hu, map_prod]
    refine Finset.prod_eq_one (fun i _ => ?_)
    rw [map_zpow₀, hunit i, one_zpow]
  have hu0 : u ≠ 0 := by
    intro h; rw [h, map_zero] at hvu; exact zero_ne_one hvu
  have huW : u ∈ W := (ValuationSubring.valuation_le_one_iff W u).mp hvu.le
  have hgc := fixes_constants_of_inertAt p W g hg
  have hgur : g (u ^ r) = u ^ r := by
    rw [hu, map_prod]
    refine Finset.prod_congr rfl (fun i _ => ?_)
    rw [map_zpow₀, map_sub, aut_apply_ratFuncVariable, hgc _ (hck i)]
  set ζ := g u / u with hζ
  have hζr : ζ ^ r = 1 := by rw [hζ, div_pow, ← map_pow, hgur, div_self (pow_ne_zero _ hu0)]
  have hζk : ζ - 1 ∈ HE.kSet (K := RatFunc (ZMod p)) p :=
    HitPointsOnLine.kSub ⟨r - 1, by have := hr.two_le; omega, pow_pow_sub_one_eq_self_of_pow_prime_eq_one p r hr hrp ζ hζr⟩
      ⟨1, le_rfl, one_pow _⟩
  have hgu : g u - u = (ζ - 1) * u := by rw [hζ]; field_simp
  have hv := hg.2 u huW
  rw [hgu, map_mul, hvu, mul_one] at hv
  by_contra hne
  have hζ1 : ζ - 1 ≠ 0 := by
    intro h; apply hne; have : ζ = 1 := sub_eq_zero.mp h
    rw [hζ, div_eq_one_iff_eq hu0] at this; exact this
  rw [valuation_eq_one_of_mem_kSet₂ p W _ hζk hζ1] at hv
  exact lt_irrefl _ hv

end G
end PadicSections
