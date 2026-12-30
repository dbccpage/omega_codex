import Mathlib
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.AlmostAllPlaces.MultiplicationTable

noncomputable section

universe u

namespace PadicSections
namespace V

open Polynomial

variable {E : Type u} [Field E] (O : ValuationSubring E) {F : Type u} [Field F] [Algebra E F]

theorem exists_eq_C_mul_map_isUnit_coeff (p : E[X]) (hp : p ≠ 0) :
    ∃ c : E, c ≠ 0 ∧ ∃ q : O[X], (∃ i, IsUnit (q.coeff i)) ∧
      p = C c * q.map (algebraMap O E) := by
  obtain ⟨i, hi, hmax⟩ := p.support.exists_max_image (fun j => O.valuation (p.coeff j))
    (Polynomial.nonempty_support_iff.mpr hp)
  have hc : p.coeff i ≠ 0 := Polynomial.mem_support_iff.mp hi
  have hl : C (p.coeff i)⁻¹ * p ∈ Polynomial.lifts (algebraMap O E) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro n
    rw [Polynomial.coeff_C_mul]
    by_cases hn : p.coeff n = 0
    · exact ⟨0, by simp [hn]⟩
    · have h1 := hmax n (Polynomial.mem_support_iff.mpr hn)
      have h2 : O.valuation (p.coeff i) ≠ 0 := (Valuation.ne_zero_iff _).mpr hc
      have : O.valuation ((p.coeff i)⁻¹ * p.coeff n) ≤ 1 := by
        rw [map_mul, map_inv₀, inv_mul_le_iff₀ (zero_lt_iff.mpr h2), mul_one]
        exact h1
      exact ⟨⟨_, (O.valuation_le_one_iff _).mp this⟩, rfl⟩
  obtain ⟨q, hq⟩ := (Polynomial.mem_lifts _).mp hl
  refine ⟨p.coeff i, hc, q, ⟨i, ?_⟩, ?_⟩
  · have h3 : algebraMap O E (q.coeff i) = 1 := by
      rw [← Polynomial.coeff_map, hq, Polynomial.coeff_C_mul, inv_mul_cancel₀ hc]
    have h4 : q.coeff i = 1 := Subtype.ext (by simpa using h3)
    rw [h4]
    exact isUnit_one
  · rw [hq, ← mul_assoc, ← C_mul, mul_inv_cancel₀ hc, C_1, one_mul]

theorem exists_mul_eval_eq_of_mem_adjoin_singleton (x y : F) (hy : y ∈ IntermediateField.adjoin E ({x} : Set F)) (hy0 : y ≠ 0) :
    ∃ c : E, ∃ p q : O[X], (∃ i, IsUnit (p.coeff i)) ∧ (∃ i, IsUnit (q.coeff i)) ∧
      q.eval₂ ((algebraMap E F).comp (algebraMap O E)) x ≠ 0 ∧
      y * q.eval₂ ((algebraMap E F).comp (algebraMap O E)) x =
        algebraMap E F c * p.eval₂ ((algebraMap E F).comp (algebraMap O E)) x := by
  obtain ⟨r, s, hrs⟩ := (IntermediateField.mem_adjoin_simple_iff (F := E) y).mp hy
  have hev : ∀ (c : E) (q : O[X]), aeval x (C c * q.map (algebraMap O E)) =
      algebraMap E F c * q.eval₂ ((algebraMap E F).comp (algebraMap O E)) x := by
    intro c q
    rw [Polynomial.aeval_def, eval₂_mul, eval₂_C, eval₂_map]
  have hs0 : aeval x s ≠ 0 := by
    intro h; apply hy0; rw [hrs, h, div_zero]
  have hr0 : r ≠ 0 := by
    rintro rfl; apply hy0; rw [hrs, map_zero, zero_div]
  have hs : s ≠ 0 := by
    rintro rfl; exact hs0 (map_zero _)
  obtain ⟨c1, _, p, hp, rfl⟩ := exists_eq_C_mul_map_isUnit_coeff O r hr0
  obtain ⟨c2, hc2, q, hq, rfl⟩ := exists_eq_C_mul_map_isUnit_coeff O s hs
  rw [hev] at hs0 hrs
  have hQ : q.eval₂ ((algebraMap E F).comp (algebraMap O E)) x ≠ 0 := right_ne_zero_of_mul hs0
  have hC : algebraMap E F c2 ≠ 0 := left_ne_zero_of_mul hs0
  refine ⟨c1 / c2, p, q, hp, hq, hQ, ?_⟩
  rw [hrs, hev, map_div₀]
  field_simp

theorem valuation_eq_valuation_const_of_mul_eval_eq (x : F) (V : ValuationSubring F)
    (hP : ∀ p : O[X], (∃ i, IsUnit (p.coeff i)) →
      V.valuation (p.eval₂ ((algebraMap E F).comp (algebraMap O E)) x) = 1)
    (y : F) (c : E) (p q : O[X]) (hp : ∃ i, IsUnit (p.coeff i)) (hq : ∃ i, IsUnit (q.coeff i))
    (h : y * q.eval₂ ((algebraMap E F).comp (algebraMap O E)) x =
        algebraMap E F c * p.eval₂ ((algebraMap E F).comp (algebraMap O E)) x) :
    V.valuation y = V.valuation (algebraMap E F c) := by
  have := congrArg V.valuation h
  rwa [map_mul, map_mul, hP p hp, hP q hq, mul_one, mul_one] at this

variable {Fb : Type u} [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb]

theorem residue_eval_eq_aeval_map_residue (G : GoodRed E O F Fb) (x : F) (hx : x ∈ G.A) (p : O[X]) :
    ∃ h : p.eval₂ ((algebraMap E F).comp (algebraMap O E)) x ∈ G.A,
      G.res ⟨_, h⟩ = aeval (G.red x) (p.map (IsLocalRing.residue O)) := by
  let ψ : O →+* G.A := ((algebraMap E F).comp (algebraMap O E)).codRestrict G.A
    (fun o => (G.int_iff o).2 o.2)
  have key : ((p.eval₂ ψ ⟨x, hx⟩ : G.A) : F) = p.eval₂ ((algebraMap E F).comp (algebraMap O E)) x := by
    have := Polynomial.hom_eval₂ p ψ G.A.subtype ⟨x, hx⟩
    exact this
  refine ⟨key ▸ (p.eval₂ ψ ⟨x, hx⟩).2, ?_⟩
  have e1 : (⟨_, key ▸ (p.eval₂ ψ ⟨x, hx⟩).2⟩ : G.A) = p.eval₂ ψ ⟨x, hx⟩ := Subtype.ext key.symm
  rw [e1, Polynomial.hom_eval₂, Defs_red_mem G hx, Polynomial.aeval_def, Polynomial.eval₂_map]
  congr 1
  ext o
  exact G.res_const o o.2

theorem valuation_eval_eq_one_of_isUnit_coeff (G : GoodRed E O F Fb) (x : F) (hx : x ∈ G.A)
    (ht : Transcendental (IsLocalRing.ResidueField O) (G.red x)) (p : O[X])
    (hp : ∃ i, IsUnit (p.coeff i)) :
    G.A.valuation (p.eval₂ ((algebraMap E F).comp (algebraMap O E)) x) = 1 := by
  obtain ⟨h, hr⟩ := residue_eval_eq_aeval_map_residue O G x hx p
  have hne : G.res ⟨_, h⟩ ≠ 0 := by
    rw [hr]
    intro h0
    apply ht
    obtain ⟨i, hi⟩ := hp
    refine ⟨p.map (IsLocalRing.residue O), ?_, h0⟩
    intro hz
    have := congrArg (fun r => r.coeff i) hz
    simp only [Polynomial.coeff_map, Polynomial.coeff_zero] at this
    exact (IsLocalRing.residue_ne_zero_iff_isUnit _).mpr hi this
  refine le_antisymm ((G.A.valuation_le_one_iff _).mpr h) (not_lt.mp ?_)
  intro hlt
  exact hne ((G.res_eq_zero _).mpr hlt)

theorem residue_mem_adjoin_reduction (G : GoodRed E O F Fb) (x : F) (hx : x ∈ G.A)
    (ht : Transcendental (IsLocalRing.ResidueField O) (G.red x)) (y : F)
    (hyK : y ∈ IntermediateField.adjoin E ({x} : Set F)) (hyA : y ∈ G.A) :
    G.res ⟨y, hyA⟩ ∈
      IntermediateField.adjoin (IsLocalRing.ResidueField O) ({G.red x} : Set Fb) := by
  by_cases hy0 : y = 0
  · subst hy0
    have : (⟨0, hyA⟩ : G.A) = 0 := rfl
    rw [this, map_zero]
    exact zero_mem _
  obtain ⟨c, p, q, hp, hq, hQ, h⟩ := exists_mul_eval_eq_of_mem_adjoin_singleton O x y hyK hy0
  have hvA := valuation_eq_valuation_const_of_mul_eval_eq O x G.A (valuation_eval_eq_one_of_isUnit_coeff O G x hx ht) y c p q hp hq h
  have hcA : algebraMap E F c ∈ G.A := by
    rw [← G.A.valuation_le_one_iff, ← hvA, G.A.valuation_le_one_iff]
    exact hyA
  have hcO : c ∈ O := (G.int_iff c).1 hcA
  obtain ⟨hPA, hP⟩ := residue_eval_eq_aeval_map_residue O G x hx p
  obtain ⟨hQA, hQr⟩ := residue_eval_eq_aeval_map_residue O G x hx q
  have e : G.res ⟨y, hyA⟩ * G.res ⟨_, hQA⟩ = G.res ⟨_, hcA⟩ * G.res ⟨_, hPA⟩ := by
    rw [← map_mul, ← map_mul]
    congr 1
    exact Subtype.ext h
  have hQne : G.res ⟨_, hQA⟩ ≠ 0 := by
    rw [Ne, G.res_eq_zero, not_lt, valuation_eval_eq_one_of_isUnit_coeff O G x hx ht q hq]
  have hy' : G.res ⟨y, hyA⟩ = G.res ⟨_, hcA⟩ * G.res ⟨_, hPA⟩ / G.res ⟨_, hQA⟩ := by
    rw [eq_div_iff hQne, e]
  rw [hy', hP, hQr]
  have hc' := G.res_const c hcO
  rw [show (⟨_, hcA⟩ : G.A) = ⟨algebraMap E F c, (G.int_iff c).2 hcO⟩ from rfl, hc']
  have hmem : ∀ r : Polynomial (IsLocalRing.ResidueField O), aeval (G.red x) r ∈
      IntermediateField.adjoin (IsLocalRing.ResidueField O) ({G.red x} : Set Fb) := fun r =>
    IntermediateField.algebra_adjoin_le_adjoin _ _ (Polynomial.aeval_mem_adjoin_singleton _ _)
  exact div_mem (mul_mem (IntermediateField.algebraMap_mem _ _) (hmem _)) (hmem _)

theorem valuation_sum_mul_eq_one_of_coeff_eq_one (G : GoodRed E O F Fb) (x : F) (hx : x ∈ G.A)
    (ht : Transcendental (IsLocalRing.ResidueField O) (G.red x)) {n : ℕ} (ω : Fin n → F)
    (hω : ∀ i, ω i ∈ G.A)
    (hli : LinearIndependent (IntermediateField.adjoin (IsLocalRing.ResidueField O) ({G.red x} : Set Fb))
      (fun i => G.red (ω i)))
    (a : Fin n → F) (haK : ∀ i, a i ∈ IntermediateField.adjoin E ({x} : Set F))
    (haA : ∀ i, a i ∈ G.A) (i0 : Fin n) (h1 : a i0 = 1) :
    G.A.valuation (∑ i, a i * ω i) = 1 := by
  let sA : G.A := ∑ i, (⟨a i, haA i⟩ : G.A) * ⟨ω i, hω i⟩
  have hs : (sA : F) = ∑ i, a i * ω i := by simp [sA]
  let t : Fin n → IntermediateField.adjoin (IsLocalRing.ResidueField O) ({G.red x} : Set Fb) :=
    fun i => ⟨G.res ⟨a i, haA i⟩, residue_mem_adjoin_reduction O G x hx ht (a i) (haK i) (haA i)⟩
  have hres : G.res sA = ∑ i, t i • G.red (ω i) := by
    simp only [sA, map_sum, map_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Defs_red_mem G (hω i)]
    rfl
  have hne : G.res sA ≠ 0 := by
    intro h0
    rw [hres] at h0
    have h2 := Fintype.linearIndependent_iff.mp hli t h0 i0
    have ht0 : (t i0 : Fb) = 1 := by
      show G.res ⟨a i0, haA i0⟩ = 1
      rw [show (⟨a i0, haA i0⟩ : G.A) = 1 from Subtype.ext h1, map_one]
    rw [h2] at ht0
    simp at ht0
  rw [← hs]
  refine le_antisymm ((G.A.valuation_le_one_iff _).mpr sA.2) (not_lt.mp ?_)
  intro hlt
  exact hne ((G.res_eq_zero _).mpr hlt)

theorem valuation_coeff_le_valuation_sum_mul (G : GoodRed E O F Fb) (x : F) (hx : x ∈ G.A)
    (ht : Transcendental (IsLocalRing.ResidueField O) (G.red x)) {n : ℕ} (ω : Fin n → F)
    (hω : ∀ i, ω i ∈ G.A)
    (hli : LinearIndependent (IntermediateField.adjoin (IsLocalRing.ResidueField O) ({G.red x} : Set Fb))
      (fun i => G.red (ω i)))
    (a : Fin n → F) (haK : ∀ i, a i ∈ IntermediateField.adjoin E ({x} : Set F)) (j : Fin n) :
    G.A.valuation (a j) ≤ G.A.valuation (∑ i, a i * ω i) := by
  obtain ⟨i0, -, hmax⟩ := Finset.univ.exists_max_image (fun i => G.A.valuation (a i))
    ⟨j, Finset.mem_univ _⟩
  by_cases h0 : a i0 = 0
  · have hj : G.A.valuation (a j) = 0 := by
      have := hmax j (Finset.mem_univ _)
      rw [h0, map_zero] at this
      exact le_antisymm this zero_le
    rw [hj]
    exact zero_le
  let b : Fin n → F := fun i => a i / a i0
  have hbK : ∀ i, b i ∈ IntermediateField.adjoin E ({x} : Set F) := fun i => div_mem (haK i) (haK i0)
  have hbA : ∀ i, b i ∈ G.A := fun i => by
    rw [← G.A.valuation_le_one_iff]
    simp only [b, map_div₀]
    exact div_le_one_of_le₀ (hmax i (Finset.mem_univ _)) zero_le
  have hb1 : b i0 = 1 := div_self h0
  have hsum : ∑ i, a i * ω i = a i0 * ∑ i, b i * ω i := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [b]
    field_simp
  rw [hsum, map_mul, valuation_sum_mul_eq_one_of_coeff_eq_one O G x hx ht ω hω hli b hbK hbA i0 hb1, mul_one]
  exact hmax j (Finset.mem_univ _)

theorem uniqueExtension_holds : PadicSections.V.GaussValuationUniqueExtension.{u} := by
  intro E _ O F _ _ Fb _ _ G x hN B hB hPB
  obtain ⟨hx, ht, hpos, heq⟩ := hN
  have : FiniteDimensional (IntermediateField.adjoin (IsLocalRing.ResidueField O) ({G.red x} : Set Fb)) Fb :=
    Module.finite_of_finrank_pos (heq ▸ hpos)
  have : FiniteDimensional (IntermediateField.adjoin E ({x} : Set F)) F :=
    Module.finite_of_finrank_pos hpos
  let bb := Module.finBasis (IntermediateField.adjoin (IsLocalRing.ResidueField O) ({G.red x} : Set Fb)) Fb
  have hn : 0 < Module.finrank
      (IntermediateField.adjoin (IsLocalRing.ResidueField O) ({G.red x} : Set Fb)) Fb := heq ▸ hpos
  choose ω' hω' using fun i => G.res_surj (bb i)
  let ω := fun i => (ω' i : F)
  have hω : ∀ i, ω i ∈ G.A := fun i => (ω' i).2
  have hred : ∀ i, G.red (ω i) = bb i := fun i => by
    rw [Defs_red_mem G (hω i)]
    exact hω' i
  have hli : LinearIndependent
      (IntermediateField.adjoin (IsLocalRing.ResidueField O) ({G.red x} : Set Fb))
      (fun i => G.red (ω i)) := by
    have : (fun i => G.red (ω i)) = bb := funext hred
    rw [this]
    exact bb.linearIndependent
  have hliK : LinearIndependent (IntermediateField.adjoin E ({x} : Set F)) ω := by
    rw [Fintype.linearIndependent_iff]
    intro g hg j
    have h1 := valuation_coeff_le_valuation_sum_mul O G x hx ht ω hω hli (fun i => (g i : F)) (fun i => (g i).2) j
    have h3 : ∑ i, (g i : F) * ω i = 0 := by
      rw [← hg]
      rfl
    rw [h3, map_zero] at h1
    have h2 : (g j : F) = 0 := (Valuation.zero_iff _).mp (le_antisymm h1 zero_le)
    exact Subtype.ext h2
  have : Nonempty (Fin (Module.finrank
      (IntermediateField.adjoin (IsLocalRing.ResidueField O) ({G.red x} : Set Fb)) Fb)) := ⟨⟨0, hn⟩⟩
  let β := basisOfLinearIndependentOfCardEqFinrank hliK (by rw [Fintype.card_fin]; exact heq.symm)
  have hKAB : ∀ y ∈ IntermediateField.adjoin E ({x} : Set F), y ∈ G.A → y ∈ B := by
    intro y hyK hyA
    by_cases hy0 : y = 0
    · rw [hy0]
      exact B.zero_mem
    obtain ⟨c, p, q, hp, hq, _, h⟩ := exists_mul_eval_eq_of_mem_adjoin_singleton O x y hyK hy0
    have hvA := valuation_eq_valuation_const_of_mul_eval_eq O x G.A (valuation_eval_eq_one_of_isUnit_coeff O G x hx ht) y c p q hp hq h
    have hvB := valuation_eq_valuation_const_of_mul_eval_eq O x B hPB y c p q hp hq h
    have hcA : algebraMap E F c ∈ G.A := by
      rw [← G.A.valuation_le_one_iff, ← hvA, G.A.valuation_le_one_iff]
      exact hyA
    have hcB : algebraMap E F c ∈ B := (hB c).2 ((G.int_iff c).1 hcA)
    rw [← B.valuation_le_one_iff, hvB, B.valuation_le_one_iff]
    exact hcB
  have hAB : ∀ a ∈ G.A, a ∈ B := by
    let N : Submodule B F := Submodule.span B (Set.range ω)
    have hmemN : ∀ a ∈ G.A, a ∈ N := by
      intro a ha
      rw [← β.sum_repr a]
      refine Submodule.sum_mem _ fun i _ => ?_
      have hc : ((β.repr a i : IntermediateField.adjoin E ({x} : Set F)) : F) ∈ B := by
        refine hKAB _ (β.repr a i).2 ?_
        rw [← G.A.valuation_le_one_iff]
        have h4 := valuation_coeff_le_valuation_sum_mul O G x hx ht ω hω hli
          (fun i => ((β.repr a i : IntermediateField.adjoin E ({x} : Set F)) : F))
          (fun i => (β.repr a i).2) i
        have hsum : ∑ i, ((β.repr a i : IntermediateField.adjoin E ({x} : Set F)) : F) * ω i = a := by
          conv_rhs => rw [← β.sum_repr a]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [coe_basisOfLinearIndependentOfCardEqFinrank]
          rfl
        rw [hsum] at h4
        exact h4.trans ((G.A.valuation_le_one_iff _).mpr ha)
      have h5 : β.repr a i • β i = (⟨_, hc⟩ : B) • ω i := by
        rw [coe_basisOfLinearIndependentOfCardEqFinrank]
        rfl
      rw [h5]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    have hfix : ∀ a ∈ G.A, ∀ m ∈ N, a • m ∈ N := by
      intro a ha m hm
      induction hm using Submodule.span_induction with
      | mem m hm' =>
        obtain ⟨i, rfl⟩ := hm'
        exact hmemN _ (G.A.mul_mem _ _ ha (hω i))
      | zero =>
        rw [smul_zero]
        exact N.zero_mem
      | add m1 m2 _ _ h1 h2 =>
        rw [smul_add]
        exact N.add_mem h1 h2
      | smul r m _ h =>
        rw [smul_comm]
        exact N.smul_mem r h
    have hN0 : N ≠ ⊥ := by
      intro h
      have h6 := hmemN 1 G.A.one_mem
      rw [h, Submodule.mem_bot] at h6
      exact one_ne_zero h6
    intro a ha
    have hint : IsIntegral B a := isIntegral_of_smul_mem_submodule N hN0
      (Submodule.fg_span (Set.finite_range ω)) a (hfix a ha)
    obtain ⟨y, hy⟩ := (IsIntegrallyClosed.isIntegral_iff (R := B) (K := F)).mp hint
    rw [← hy]
    exact y.2
  have hBA : ∀ f ∈ B, f ∈ G.A := by
    intro f hf
    by_contra hfA
    have hf0 : f ≠ 0 := fun h => hfA (h ▸ G.A.zero_mem)
    obtain ⟨c, hc⟩ := G.val_surj f
    have hgt : 1 < G.A.valuation f := by
      rw [← not_le, G.A.valuation_le_one_iff]
      exact hfA
    have hc0 : algebraMap E F c ≠ 0 := by
      intro h0
      rw [h0, map_zero] at hc
      rw [hc] at hgt
      exact not_lt.mpr zero_le hgt
    have hu : G.A.valuation (f / algebraMap E F c) = 1 := by
      rw [map_div₀, hc, div_self]
      exact (Valuation.ne_zero_iff _).mpr hc0
    have huA : (f / algebraMap E F c)⁻¹ ∈ G.A := by
      rw [← G.A.valuation_le_one_iff, map_inv₀, hu, inv_one]
    have hcB : algebraMap E F c ∈ B := by
      have h7 : algebraMap E F c = f * (f / algebraMap E F c)⁻¹ := by
        field_simp
      rw [h7]
      exact B.mul_mem _ _ hf (hAB _ huA)
    have hcA : algebraMap E F c ∈ G.A := (G.int_iff c).2 ((hB c).1 hcB)
    rw [← G.A.valuation_le_one_iff, ← hc] at hcA
    exact not_le.mpr hgt hcA
  exact le_antisymm (fun f hf => hBA f hf) (fun a ha => hAB a ha)

end V
end PadicSections
