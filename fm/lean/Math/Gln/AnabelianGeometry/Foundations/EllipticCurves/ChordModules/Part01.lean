import Mathlib
import Gln.AnabelianGeometry.Foundations.EllipticCurves.ChordModules.CoordinateDifferenceUnit
import Gln.AnabelianGeometry.Foundations.EllipticCurves.ChordModules.ChordFactorization
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory

theorem mul_mem_span_of_mem_subring {K : Type} [CommRing K] (A : Subring K) {s : Set K} {a x : K} (ha : a ∈ A)
    (hx : x ∈ Submodule.span A s) : a * x ∈ Submodule.span A s :=
  Submodule.smul_mem _ (⟨a, ha⟩ : A) hx

section D
variable {l : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {ρ : ℝ} {f r r' : ℕ} {R Ω κ : Type} [NormedCommRing R] [Field Ω] [Field κ]
  {P : HeightTwoPeriodRing k ρ f R} {b : ConstantFieldWithResidueMap l Ω κ} {a : κ} {ε : ℤˣ} {E : El P b a ε} {S : Sv P r} {S' : Sv P r'}
  (T : Tm E S S')

theorem exists_inv_chordSumX_sub_const_coeff (j : Fin (r' + 1)) (hj : T.e j = 0) :
    ∃ v, (ChordSumX T - S.C.c (S'.C.co T.x j 0)) * v = 1 ∧ ‖v‖ ≤ 1 := by
  haveI := S.C.um.1
  obtain ⟨v, -, hv, hvn⟩ := (T.on 0).2.2.2.2 j hj
  have ht : ‖(ChordSumX T - (T.p 0).1) * v‖ < 1 := lt_of_le_of_lt
    (by rw [mul_comm]; exact norm_mul_le_of_le_one_of_le₄ hvn (norm_chordSumX_sub_le_radius T)) P.ul.2.2.2.1
  obtain ⟨w, hw, hwn⟩ := exists_inv_one_add_norm_le_one (isCompleteUltrametricRing_of_ce S.C.toCe) _ ht
  refine ⟨v * w, ?_, norm_mul_le_of_le_one_of_le₄ hvn hwn⟩
  linear_combination w * hv + hw

theorem norm_chordSumX_le_one : ‖ChordSumX T‖ ≤ 1 := by
  haveI := S.C.um.1
  have : ChordSumX T = (T.p 0).1 + (ChordSumX T - (T.p 0).1) := by ring
  rw [this]
  exact ultrametric_norm_add_le_of_le₁₁ (T.on 0).1.1 ((norm_chordSumX_sub_le_radius T).trans P.ul.2.2.2.1.le)
end D

theorem chordIdealIdentity_holds (hL3 : L3) : ChordIdealIdentity := by
  intro l f r r' _ k ρ R Ω κ _ _ _ P b a ε E S S' T W
  set c := W.C.c with hc
  set X := W.ψ T.x with hX
  set Y := W.ψ T.y with hY
  have hunit : ∀ i : Fin 3, i ≠ 0 → ∃ I, (X - c (T.p i).1) * I = 1 := by
    intro i hi
    obtain ⟨I, hI, -⟩ := exists_inv_psi_x_sub_const T W (T.p i).1 (T.on i).1.1 (fun j hj => by
      obtain ⟨v, -, hv, hvn⟩ := (T.on i).2.2.2.2 j hj
      exact ⟨v, hv, hvn⟩)
    exact ⟨I, hI⟩
  obtain ⟨I1, hI1⟩ := hunit 1 (by decide)
  obtain ⟨I2, hI2⟩ := hunit 2 (by decide)
  obtain ⟨Ic, hIc, -⟩ := exists_inv_psi_x_sub_const T W (ChordSumX T) (norm_chordSumX_le_one T) (exists_inv_chordSumX_sub_const_coeff T)
  obtain ⟨z, -, hz, -⟩ := T.ch.1
  have hβ : (c (T.p 1).1 - c (T.p 2).1) * c z = 1 := by rw [← map_sub, ← map_mul, hz, map_one]
  have H1 : Y ^ 2 = X * (X - 1) * (X - c (S.C.c E.la.1)) := by
    have h := congrArg W.ψ T.sh.1.2.2.2.2.1
    simp only [map_pow, map_mul, map_sub, map_one, psi_const_eq_const_const] at h
    exact h
  have e1 : c (T.p 1).2 ^ 2 = c (T.p 1).1 * (c (T.p 1).1 - 1) * (c (T.p 1).1 - c (S.C.c E.la.1)) := by
    have h := congrArg c (T.on 1).2.2.1
    simp only [map_pow, map_mul, map_sub, map_one] at h
    exact h
  have e2 : c (T.p 2).2 ^ 2 = c (T.p 2).1 * (c (T.p 2).1 - 1) * (c (T.p 2).1 - c (S.C.c E.la.1)) := by
    have h := congrArg c (T.on 2).2.2.1
    simp only [map_pow, map_mul, map_sub, map_one] at h
    exact h
  have hm : c T.m * (c (T.p 1).1 - c (T.p 2).1) = c (T.p 1).2 - c (T.p 2).2 := by
    rw [← map_sub, ← map_mul, T.ch.2.1, map_sub]
  have hxc : c (ChordSumX T) = c T.m ^ 2 + 1 + c (S.C.c E.la.1) - c (T.p 1).1 - c (T.p 2).1 := by
    unfold ChordSumX; simp only [map_add, map_sub, map_pow, map_one]
  have hyc : c (ChordSumY T) = -(c T.m * (c (ChordSumX T) - c (T.p 2).1) + c (T.p 2).2) := by
    unfold ChordSumY; simp only [map_add, map_sub, map_mul, map_neg]
  set β := c z
  set d := (Y + c (T.p 1).2) * I1 - (Y + c (T.p 2).2) * I2 with hd
  have hlinv := chord_mul_inverse_eq_one X Y (c (T.p 1).1) (c (T.p 1).2) (c (T.p 2).1) (c (T.p 2).2) (c T.m) (c (S.C.c E.la.1))
    (c (ChordSumX T)) β I1 I2 Ic H1 e1 e2 hm hβ hxc hI1 hI2 hIc
  have hg1 : T.g W 1 = (Y + c (T.p 1).2) * I1 := by
    show (W.ψ T.y + W.C.c (T.p 1).2) * Ring.inverse (W.ψ T.x - W.C.c (T.p 1).1) = _
    rw [ringInverse_eq_of_mul_eq_one₃ hI1]
  have hg2 : T.g W 2 = (Y + c (T.p 2).2) * I2 := by
    show (W.ψ T.y + W.C.c (T.p 2).2) * Ring.inverse (W.ψ T.x - W.C.c (T.p 2).1) = _
    rw [ringInverse_eq_of_mul_eq_one₃ hI2]
  have hgc : ChordSumFunction T W = (Y + c (ChordSumY T)) * Ic := by
    show (W.ψ T.y + W.C.c (ChordSumY T)) * Ring.inverse (W.ψ T.x - W.C.c (ChordSumX T)) = _
    rw [ringInverse_eq_of_mul_eq_one₃ hIc]
  have hℓ : Ring.inverse (Y - c T.m * (X - c (T.p 2).1) - c (T.p 2).2) = β * d * Ic :=
    ringInverse_eq_of_mul_eq_one₃ hlinv
  have ha1 : ChordLineQuotient T W = β * d := by
    show (W.ψ T.x - W.C.c (ChordSumX T)) * Ring.inverse (W.ψ T.y - W.C.c T.m * (W.ψ T.x - W.C.c (T.p 2).1) - W.C.c (T.p 2).2) = _
    rw [hℓ]
    linear_combination β * d * hIc
  have ha1g : ChordLineQuotient T W * ChordSumFunction T W = 1 + c T.m * (β * d) := by
    rw [hgc, ← ha1]
    show (W.ψ T.x - W.C.c (ChordSumX T)) * Ring.inverse (W.ψ T.y - W.C.c T.m * (W.ψ T.x - W.C.c (T.p 2).1) - W.C.c (T.p 2).2) * _ = 1 + c T.m * ((W.ψ T.x - W.C.c (ChordSumX T)) * Ring.inverse (W.ψ T.y - W.C.c T.m * (W.ψ T.x - W.C.c (T.p 2).1) - W.C.c (T.p 2).2))
    rw [hℓ]
    linear_combination β * d * Ic * (Y + c (ChordSumY T)) * hIc + hlinv + β * d * Ic * hyc
  have hcA : ∀ s, c s ∈ W.C.A := doubleSeries_const_mem_A W hL3
  have hXA : X ∈ W.C.A := psi_mem_A_of_mem W hL3 T.sh.1.1
  have hg1' := chord_function_eq_of_diff X Y (c (T.p 1).1) (c (T.p 1).2) (c (T.p 2).1) (c (T.p 2).2) β I1 I2 hβ hI1 hI2
  have hg12 := chord_function_mul_eq X Y (c (T.p 1).1) (c (T.p 1).2) (c (T.p 2).1) (c (T.p 2).2) (c T.m) (c (S.C.c E.la.1)) β I1 I2
    H1 e1 e2 hm hβ hI1 hI2
  rw [ha1g, ha1, hg1, hg2]
  set g1 := (Y + c (T.p 1).2) * I1
  set g2 := (Y + c (T.p 2).2) * I2
  apply le_antisymm
  · rw [Submodule.span_le]
    have hdm : d ∈ Submodule.span W.C.A {1, g1, g2, g1 * g2} := by
      rw [hd]
      exact Submodule.sub_mem _ (Submodule.subset_span (by simp)) (Submodule.subset_span (by simp))
    have h1m : (1 : W.K) ∈ Submodule.span W.C.A {1, g1, g2, g1 * g2} := Submodule.subset_span (by simp)
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · exact mul_mem_span_of_mem_subring _ (hcA z) hdm
    · refine Submodule.add_mem _ h1m ?_
      first
        | exact mul_mem_span_of_mem_subring _ (hcA T.m) (mul_mem_span_of_mem_subring _ (hcA z) hdm)
        | exact mul_mem_span_of_mem_subring _ (mul_mem (hcA T.m) (hcA z)) hdm
  · rw [Submodule.span_le]
    set M := Submodule.span W.C.A {β * d, 1 + c T.m * (β * d)}
    have hbd : β * d ∈ M := Submodule.subset_span (by simp)
    have h1 : (1 : W.K) ∈ M := by
      have h2 : 1 + c T.m * (β * d) ∈ M := Submodule.subset_span (by simp)
      have h3 := Submodule.sub_mem _ h2 (mul_mem_span_of_mem_subring _ (hcA T.m) hbd)
      rwa [add_sub_cancel_right] at h3
    have hdM : d ∈ M := by
      have h3 := mul_mem_span_of_mem_subring _ (Subring.sub_mem _ (hcA (T.p 1).1) (hcA (T.p 2).1)) hbd
      rwa [← mul_assoc (c (T.p 1).1 - c (T.p 2).1) β d, hβ, one_mul] at h3
    have hg1M : g1 ∈ M := by
      rw [hg1']
      have hA1 : β * (c (T.p 2).2 - c (T.p 1).2) ∈ W.C.A := mul_mem (hcA z) (Subring.sub_mem _ (hcA _) (hcA _))
      have hA2 : β * (X - c (T.p 2).1) ∈ W.C.A := mul_mem (hcA z) (Subring.sub_mem _ hXA (hcA _))
      have t1 := mul_mem_span_of_mem_subring _ hA1 h1
      rw [mul_one] at t1
      exact Submodule.add_mem _ t1 (mul_mem_span_of_mem_subring _ hA2 hdM)
    have hg2M : g2 ∈ M := by
      have : g2 = g1 - d := by rw [hd]; ring
      rw [this]; exact Submodule.sub_mem _ hg1M hdM
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact h1
    · exact hg1M
    · exact hg2M
    · rw [hg12]
      have hcst : c (T.p 1).1 + c (T.p 2).1 - 1 - c (S.C.c E.la.1) = c ((T.p 1).1 + (T.p 2).1 - 1 - S.C.c E.la.1) := by
        simp only [map_add, map_sub, map_one]
      have hA3 : X + (c (T.p 1).1 + c (T.p 2).1 - 1 - c (S.C.c E.la.1)) ∈ W.C.A := by
        rw [hcst]; exact Subring.add_mem _ hXA (hcA _)
      have t3 := mul_mem_span_of_mem_subring _ hA3 h1
      rw [mul_one] at t3
      exact Submodule.add_mem _ t3 (mul_mem_span_of_mem_subring _ (mul_mem (hcA z) (Subring.add_mem _ (hcA _) (hcA _))) hdM)

end PadicSections.G.LocalCurveModels
