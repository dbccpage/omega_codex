import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.WittVectors.ResidueEmbedding
import Gln.AnabelianGeometry.Foundations.Curves.WeilDifferentials.Main
import Gln.AnabelianGeometry.Foundations.AutomorphicForms.AdditiveCharacterCongruences.RiemannRochLargeDegree
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.ArtinSchreierCharacter.Frobenius
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.WittVectors.Part01
noncomputable section
open Classical Polynomial
namespace PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory
open HE HR
open FunctionFieldLFunctionRoots₂ FunctionFieldLFunctionRoots
theorem exists_strong_approximation_single {ka K : Type} [Field ka] [Finite ka] [Field K] [Algebra ka K] (hK : B.IsFunField ka K)
    (T : Finset (B.HPlace ka K)) (m x : B.HPlace ka K) (hm : m ∉ T) (u : x.1) :
    ∃ f : K, (∀ z, z ≠ m → f ∈ z.1) ∧ ∀ z ∈ T, z.1.valuation (f - if z = x then (u : K) else 0) < 1 := by
  obtain ⟨g, K0, om, hW⟩ := weilDifferentialExists_holds base_holds ka K hK
  have hb := base_holds ka K hK
  let ξ : B.HPlace ka K → K := fun z => if z = x then u else 0
  have hξ : ∀ z, ξ z ∈ z.1 := fun z => by
    by_cases h : z = x
    · subst h; simp [ξ]
    · simp [ξ, h]
  let E : B.HDiv ka K := ∑ v ∈ T, Finsupp.single v 1
  have hE : ∀ z, E z = if z ∈ T then 1 else 0 := fun z => by
    simp [E, Finsupp.finsetSum_apply, Finsupp.single_apply]
  let D : B.HDiv ka K := Finsupp.single m (|(K0 + E).deg| + 1) - E
  have hd : (K0 - D).deg < 0 := by
    rw [show K0 - D = K0 + E - Finsupp.single m (|(K0 + E).deg| + 1) by simp only [D]; abel,
      divisor_deg_sub₅, divisor_deg_single₄]
    have h1 : (1 : ℤ) ≤ m.deg := by exact_mod_cast (hb.2.2.2.2.2.2.1 m).1
    nlinarith [le_abs_self (K0 + E).deg, abs_nonneg (K0 + E).deg]
  obtain ⟨f, hf⟩ := (hW.2.2.2.2.2.2.1 D ξ (Submodule.subset_span (Set.mem_iUnion.2 ⟨0, fun V t _ => by
    simpa using hξ V⟩))).2 (fun a ha => by
      rw [hb.2.2.1 _ hd, Submodule.mem_bot] at ha; simp [ha])
  have h : ∀ z, z ≠ m → ∃ t, B.IsUnif z t ∧ z.1.valuation (f - ξ z) ≤ z.1.valuation t ^ E z := fun z hz => by
    obtain ⟨t, ht⟩ := hb.1 z
    have := hf z t ht
    rw [Valuation.map_sub_swap]
    exact ⟨t, ht, by simpa [D, Finsupp.single_eq_of_ne hz, PadicSections.K.PrincipalRepartition] using this⟩
  refine ⟨f, fun z hz => ?_, fun z hz => ?_⟩
  · obtain ⟨t, ht, h1⟩ := h z hz
    have : f - ξ z ∈ z.1 := (z.1.valuation_le_one_iff _).1 (h1.trans (by
      rw [hE]; split_ifs
      · simpa using ht.1.le
      · simp))
    simpa using z.1.add_mem _ _ this (hξ z)
  · obtain ⟨t, ht, h1⟩ := h z (fun e => hm (e ▸ hz))
    rw [hE, if_pos hz, zpow_one] at h1
    exact lt_of_le_of_lt h1 ht.1
theorem exists_sum_pow_prime_pow_ne_zero {p : ℕ} [hp : Fact p.Prime] {k : Type} [Field k] [Finite k] [CharP k p] (N : ℕ) (h : Nat.card k = p ^ N) :
    ∃ u : k, ∑ i ∈ Finset.range N, u ^ p ^ i ≠ 0 := by
  let _ : Algebra (ZMod p) k := ZMod.algebra k p
  have h1 : Module.finrank (ZMod p) k = N := by
    apply Nat.pow_right_injective hp.out.two_le
    have := Module.natCard_eq_pow_finrank (K := ZMod p) (V := k)
    rw [Nat.card_zmod, h] at this
    exact this.symm
  obtain ⟨u, hu⟩ := Algebra.trace_surjective (ZMod p) k 1
  refine ⟨u, ?_⟩
  have := FiniteField.algebraMap_trace_eq_sum_pow (ZMod p) k u
  rw [hu, map_one, h1, Nat.card_zmod] at this
  rw [← this]; exact one_ne_zero
theorem wittVector_lemma_seven_implication_holds : ProductFormulaDef1 := by
  intro h1 h3 l p _ hp ka K _ _ _ hB M T x j ζ ⟨m, hm⟩ hTM hx hζ
  obtain ⟨_, _⟩ := charP_and_charP_closure hB
  have ⟨_, _, _, _, hK⟩ := hB
  obtain ⟨e, he, hq⟩ := exists_card_eq_prime_pow_of_charP (p := p) (ka := ka)
  obtain ⟨s0, hs0, hF0⟩ := exists_frobenius_above_of_isFrobeniusOverPlace hK he hq x _ (isFrobeniusOverPlace_chosenFrobenius hp.out hK x)
  obtain ⟨τ, hl, hτ⟩ := exists_localHom_constantSubfield (p := p) hK x s0 hs0
  have := finite_residueField_place (base_holds ka K hK) x
  have := charP_residueField_valuationSubring (p := p) x.1
  have hc : Nat.card (IsLocalRing.ResidueField (below s0)) = _ := PuncturedLineFrobeniusOrbits.residueFieldCardOverPlace_holds ka K hK x s0 hs0
  rw [hs0, hq, ← pow_mul] at hc
  obtain ⟨ub, hu⟩ := exists_sum_pow_prime_pow_ne_zero _ hc
  obtain ⟨u, rfl⟩ := IsLocalRing.residue_surjective ub
  have hu' : ∑ i ∈ Finset.range (e * x.deg), τ u ^ p ^ i ≠ 0 := by
    have := (map_ne_zero (IsLocalRing.ResidueField.lift τ)).2 hu
    simpa only [map_sum, map_pow, IsLocalRing.ResidueField.lift_residue_apply] using this
  have hTm : ∀ z ∈ T, z ≠ m := fun z hz e => Finset.disjoint_left.1 hTM hz (e ▸ hm)
  obtain ⟨f, hf, hv⟩ := exists_strong_approximation_single hK T m x (fun h => hTm m h rfl) u
  obtain ⟨y, et, hW, ho⟩ := h1 l p ka K hB j (WittVector.teichmuller p f) ζ hζ
  have H := fun (z : B.HPlace ka K) (hz : z ≠ m) (s : ClosureValuationSubring K) (hs : below s = z.1) => h3 l p ka K hB j _ y ζ et s hW (fun i _ => by
    rw [hs]
    cases i with
    | zero => exact hf z hz
    | succ i => rw [WittVector.teichmuller_coeff_pos _ _ _ (Nat.succ_pos i)]; exact zero_mem _)
  have H2 := fun (z : B.HPlace ka K) (hz : z ≠ m) (s : ClosureValuationSubring K) (hs : below s = z.1) g n (c : Cl K) (hg : Fr p g s n)
      (hc : c ∈ ClosureConstantSubfield₃ p K) (hv : s.valuation (algebraMap K _ f - c) < 1) =>
    (H z hz s hs).2 g n (WittVector.teichmuller p c) hg (fun i _ => by
      cases i with
      | zero => exact ⟨hc, hv⟩
      | succ i =>
        simp only [WittVector.teichmuller_coeff_pos _ _ _ (Nat.succ_pos i)]
        exact ⟨(ClosureConstantSubfield₃ p K).zero_mem, by simp⟩)
  have hcm : ∀ (z : B.HPlace ka K) (s : ClosureValuationSubring K), below s = z.1 → ∀ a, z.1.valuation a < 1 → s.valuation (algebraMap K _ a) < 1 :=
    fun z s hs a ha => (valuation_comap_lt_one_iff₅ (algebraMap K (Cl K)) s _).1 (by
      have e : s.comap (algebraMap K (Cl K)) = z.1 := hs
      rw [e]; exact ha)
  obtain ⟨t, ht, hte⟩ := H2 x (hTm x hx) s0 hs0 _ _ (τ u) hF0 (hτ u).1 (by
    have a1 := hcm x s0 hs0 _ (hv x hx)
    rw [if_pos rfl, map_sub] at a1
    rw [← sub_add_sub_cancel _ (algebraMap K (Cl K) u)]
    exact lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt a1 (hτ u).2))
  have hco : t.Coprime (p ^ j) := by
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · simp
    refine Nat.Coprime.pow_right _ ((Nat.Prime.coprime_iff_not_dvd hp.out).2 fun hd => hu' ?_).symm
    have a1 : WittVector.constantCoeff _ = WittVector.constantCoeff _ := ht 0 hj
    rw [map_natCast, (CharP.cast_eq_zero_iff (Cl K) p t).2 hd, map_sum] at a1
    rw [← a1]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [wittVector_frobenius_iterate_eq_map, WittVector.map_teichmuller]; rfl
  obtain ⟨a, ha⟩ := exists_pow_eq_self_of_coprime (hco.coprime_dvd_right (orderOf_dvd_of_pow_eq_one hζ))
  refine ⟨et ^ a, Subgroup.isOpen_mono (fun g hg => ?_) ho, fun g => ?_, ?_, fun z hz g hg => ?_⟩
  · rw [MonoidHom.mem_ker] at hg ⊢
    rw [MonoidHom.pow_apply, hg, one_pow]
  · obtain ⟨n, -, hn⟩ := hW.2.2 g
    rw [MonoidHom.pow_apply, hn, ← pow_mul ζ, pow_right_comm, hζ, one_pow]
  · rintro g ⟨s, ⟨hs1, hs2⟩, hg⟩
    by_cases hs : below s = ⊤
    · rw [MonoidHom.pow_apply, (h3 l p ka K hB j _ y ζ et s hW (fun i _ => hs ▸ ValuationSubring.mem_top _)).1 g hg, one_pow]
    · rw [MonoidHom.pow_apply, (H ⟨below s, fun c => map_mem_valuationSubring_of_finite _ _ c, hs⟩
        (fun e => hs2 ⟨m, hm, by rw [← e]⟩) s rfl).1 g hg, one_pow]
  · rw [MonoidHom.pow_apply]
    split_ifs with h
    · subst h
      rw [asFr_holds ka K hK _ et z (fun s hs => (H z (hTm z hz) s hs).1) g _ hg (isFrobeniusOverPlace_chosenFrobenius hp.out hK z), hte, ha]
    · obtain ⟨s, hs, hF⟩ := exists_frobenius_above_of_isFrobeniusOverPlace hK he hq z g hg
      obtain ⟨t', ht', e'⟩ := H2 z (hTm z hz) s hs g _ 0 hF (zero_mem _) (by
        simpa [h] using hcm z s hs _ (hv z hz))
      rw [e', ← pow_eq_pow_of_wittVector_pow_dvd_sub (k := Cl K) hζ 0 t' (by
        simpa [wittVector_frobenius_iterate_eq_map] using wittVector_congr_iff_pow_dvd_sub.1 ht'), pow_zero, one_pow]

end PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory
