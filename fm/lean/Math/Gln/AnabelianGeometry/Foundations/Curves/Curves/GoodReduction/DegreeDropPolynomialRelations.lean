import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.GoodReduction.DefectlessStatements

noncomputable section

universe u

namespace PadicSections
namespace K

open B V Polynomial

theorem RDegDropP_poly {E : Type u} [Field E] {O : ValuationSubring E} {F : Type u} [Field F]
    [Algebra E F] {Fb : Type u} [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb]
    (G : GoodRed E O F Fb) (x : F) (hx : x ∈ G.A)
    (htr : Transcendental (IsLocalRing.ResidueField O) (G.red x)) {m : ℕ} (y : Fin m → F)
    (hy : ∀ j, y j ∈ G.A)
    (hind : LinearIndependent
      (IntermediateField.adjoin (IsLocalRing.ResidueField O) ({G.red x} : Set Fb))
      (fun j => G.red (y j))) :
    ∀ p : Fin m → E[X], ∑ j, aeval x (p j) * y j = 0 → ∀ j, p j = 0 := by
  classical
  intro p hp
  by_contra hne
  push Not at hne
  obtain ⟨j1, hj1⟩ := hne
  set S : Finset (Σ _ : Fin m, ℕ) :=
    Finset.univ.sigma (fun j => Finset.range ((p j).natDegree + 1)) with hSdef
  have hSne : S.Nonempty := ⟨⟨j1, (p j1).natDegree⟩, by simp [S]⟩
  obtain ⟨⟨j0, a0⟩, hmem, hmax⟩ :=
    S.exists_max_image (fun t => O.valuation ((p t.1).coeff t.2)) hSne
  set c := (p j0).coeff a0 with hcdef
  have hle : ∀ j a, O.valuation ((p j).coeff a) ≤ O.valuation c := by
    intro j a
    by_cases ha : a ≤ (p j).natDegree
    · exact hmax ⟨j, a⟩ (by simp [S]; omega)
    · rw [coeff_eq_zero_of_natDegree_lt (by omega), map_zero]
      exact zero_le
  have hc : c ≠ 0 := by
    intro hc0
    have h1 := hle j1 (p j1).natDegree
    rw [hc0, map_zero] at h1
    exact hj1 (leadingCoeff_eq_zero.1 ((Valuation.zero_iff _).1 (le_antisymm h1 zero_le)))
  have hv : O.valuation c ≠ 0 := (Valuation.ne_zero_iff _).2 hc
  have hmemO : ∀ j a, c⁻¹ * (p j).coeff a ∈ O := by
    intro j a
    rw [← O.valuation_le_one_iff, map_mul, map_inv₀]
    calc (O.valuation c)⁻¹ * O.valuation ((p j).coeff a)
        ≤ (O.valuation c)⁻¹ * O.valuation c := by gcongr; exact hle j a
      _ = 1 := inv_mul_cancel₀ hv
  set w : Fin m → ℕ → IsLocalRing.ResidueField O :=
    fun j a => IsLocalRing.residue O ⟨_, hmemO j a⟩ with hwdef
  set q : Fin m → (IsLocalRing.ResidueField O)[X] :=
    fun j => ∑ a ∈ Finset.range ((p j).natDegree + 1), monomial a (w j a) with hqdef
  set T : G.A := ∑ j, (∑ a ∈ Finset.range ((p j).natDegree + 1),
      (⟨algebraMap E F (c⁻¹ * (p j).coeff a), (G.int_iff _).2 (hmemO j a)⟩ : G.A) *
        (⟨x, hx⟩ : G.A) ^ a) * (⟨y j, hy j⟩ : G.A) with hTdef
  have hTF : (T : F) = algebraMap E F c⁻¹ * ∑ j, aeval x (p j) * y j := by
    simp [T, aeval_eq_sum_range, Finset.mul_sum, Finset.sum_mul, Algebra.smul_def, mul_assoc]
  have hT0 : T = 0 := Subtype.ext (by rw [hTF, hp, mul_zero]; rfl)
  have hres : ∑ j, aeval (G.red x) (q j) * G.red (y j) = 0 := by
    have h1 := congrArg G.res hT0
    rw [map_zero, hTdef] at h1
    rw [← h1]
    rw [map_sum G.res]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [map_mul G.res, Defs_red_mem G (hy j), map_sum G.res]
    congr 1
    simp only [q, map_sum, aeval_monomial]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [map_mul G.res, map_pow G.res, G.res_const _ (hmemO j a), Defs_red_mem G hx]
  set g : Fin m → IntermediateField.adjoin (IsLocalRing.ResidueField O) ({G.red x} : Set Fb) :=
    fun j => aeval (IntermediateField.AdjoinSimple.gen (IsLocalRing.ResidueField O) (G.red x))
      (q j) with hgdef
  have hg : ∑ j, g j • G.red (y j) = 0 := by
    rw [← hres]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [IntermediateField.smul_def, smul_eq_mul, hgdef,
      IntermediateField.AdjoinSimple.coe_aeval_gen_apply]
  have hg0 := Fintype.linearIndependent_iff.1 hind g hg j0
  have hq0 : aeval (G.red x) (q j0) = 0 := by
    rw [← IntermediateField.AdjoinSimple.coe_aeval_gen_apply]
    exact congrArg Subtype.val hg0
  have hqz : q j0 = 0 := by
    by_contra hqn
    exact htr ⟨q j0, hqn, hq0⟩
  have ha0 : a0 < (p j0).natDegree + 1 := by simpa [S] using hmem
  have hcoef : (q j0).coeff a0 = 1 := by
    simp only [q, finsetSum_coeff, coeff_monomial]
    rw [Finset.sum_ite_eq', if_pos (Finset.mem_range.2 ha0), hwdef]
    have : (⟨c⁻¹ * (p j0).coeff a0, hmemO j0 a0⟩ : O) = 1 :=
      Subtype.ext (by simp only [← hcdef]; exact inv_mul_cancel₀ hc)
    simp only [this, map_one]
  rw [hqz, coeff_zero] at hcoef
  exact zero_ne_one hcoef

end K
end PadicSections
