import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaSections.Part02

noncomputable section

open Classical

namespace PadicSections.G.ThetaVarieties

theorem baseFixedField_le_of_closed {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω]
    [Algebra K k] [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω] (hU : IsUniversalDomain p K k Ω)
    (L : IntermediateField K Ω) (hL : IsAlgClosedFiniteTrdeg L) : k0 K k Ω ≤ L := by
  rintro a ⟨x, rfl⟩
  have : IsAlgClosed L := hL.1
  have : Algebra.IsAlgebraic K k := hU.2.1.isAlgebraic
  have hx : IsIntegral K x := Algebra.IsIntegral.isIntegral x
  have ha : IsIntegral K ((IsScalarTower.toAlgHom K k Ω) x) := hx.map _
  have hb : IsIntegral L ((IsScalarTower.toAlgHom K k Ω) x) := ha.tower_top
  have hdeg := IsAlgClosed.degree_eq_one_of_irreducible L (minpoly.irreducible hb)
  obtain ⟨y, hy⟩ := minpoly.mem_range_of_degree_eq_one L _ hdeg
  show (IsScalarTower.toAlgHom K k Ω) x ∈ L
  rw [← hy]
  exact y.2

theorem exists_decomposition_denominator_ne_zero {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω]
    [Algebra K k] [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω] (hp : p.Prime)
    (hU : IsUniversalDomain p K k Ω) {h : ℕ} (T : ThetaVarietyData K Ω) (hT : T.IsThetaVariety p k h) (L : IntermediateField K Ω)
    (hL : IsAlgClosedFiniteTrdeg L) (n : ℕ) (hn : 2 ≤ n) :
    ∀ (A : T.M) (F : Finset T.M), T.IsFixedOverSubfield L A →
      ∃ B : Fin n → T.M, (∀ i, T.IsFixedOverSubfield L (B i)) ∧ ∑ i, B i = A ∧ ∀ X ∈ F, T.ThetaTranslateProduct B X ≠ 0 := by
  have hk := baseFixedField_le_of_closed hU L hL
  have hp1 : ¬ (p : ℤ) ∣ 1 := by
    intro hd
    have := Int.eq_one_of_dvd_one (by positivity) hd
    have : p = 1 := by exact_mod_cast this
    exact hp.one_lt.ne' this
  induction n, hn using Nat.le_induction with
  | base =>
    intro A F hA
    obtain ⟨Z, hZ, hZF⟩ := hT.o11 (F ∪ F.image (· + A)) {1, -1}
      (by
        intro n hn
        simp only [Finset.mem_insert, Finset.mem_singleton] at hn
        rcases hn with rfl | rfl
        · exact hp1
        · intro hd; exact hp1 (dvd_neg.mp hd))
    have hZL := ThetaVarietyData.fixed_mono_intermediateField T hk hZ
    refine ⟨![Z, A - Z], ?_, ?_, ?_⟩
    · intro i; fin_cases i
      · exact hZL
      · exact ThetaVarietyData.fixed_sub_intermediateField T hA hZL
    · simp [Fin.sum_univ_two]
    · intro X hX
      simp only [ThetaVarietyData.ThetaTranslateProduct, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      refine mul_ne_zero ?_ ?_
      · have := hZF X (Finset.mem_union_left _ hX) 1 (by simp)
        rwa [one_zsmul] at this
      · have := hZF (X + A) (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hX)) (-1) (by simp)
        have e : X + (A - Z) = X + A + (-1 : ℤ) • Z := by rw [neg_one_zsmul]; abel
        rw [e]; exact this
  | succ n hn ih =>
    intro A F hA
    obtain ⟨Z, hZ, hZF⟩ := hT.o11 F {1} (by intro n hn; rw [Finset.mem_singleton] at hn; rw [hn]; exact hp1)
    have hZL := ThetaVarietyData.fixed_mono_intermediateField T hk hZ
    obtain ⟨B', hB', hs, hF⟩ := ih (A - Z) F (ThetaVarietyData.fixed_sub_intermediateField T hA hZL)
    refine ⟨Fin.cons Z B', ?_, ?_, ?_⟩
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa using hZL
      · simpa using hB' j
    · rw [Fin.sum_univ_succ]; simp only [Fin.cons_zero, Fin.cons_succ, hs]; abel
    · intro X hX
      simp only [ThetaVarietyData.ThetaTranslateProduct, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
      refine mul_ne_zero ?_ (hF X hX)
      have := hZF X hX 1 (by simp)
      rwa [one_zsmul] at this

end PadicSections.G.ThetaVarieties
