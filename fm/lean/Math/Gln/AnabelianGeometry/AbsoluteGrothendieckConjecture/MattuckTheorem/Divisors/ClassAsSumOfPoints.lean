import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MattuckTheorem.ValuesAndClasses
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DivisorClasses.Conorm.Classes

namespace AbsoluteGrothendieck.CurvePlaceCharts
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.CurvePicardCorrespondences Polynomial
open AbsoluteGrothendieck.GoodReductionLogForms (Val Tr)
open AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
open scoped IntermediateField
noncomputable section
variable {k : Type} [Field k] [IsAlgClosed k] [CharZero k] {X : Cv k}

theorem exists_eq_sum_single_of_nonneg_of_deg_eq (n : ℕ) : ∀ E : Dv k X.F, 0 ≤ E → deg E = n →
    ∃ W : Fin n → Place k X.F, E = ∑ m : Fin n, Finsupp.single (W m) (1 : ℤ) := by
  induction n with
  | zero =>
    intro E h0 hd
    exact ⟨Fin.elim0, by rw [← eq_of_le_of_deg h0 (by rw [hd, deg_zero]; rfl)]; simp⟩
  | succ n ih =>
    intro E h0 hd
    have hE : E ≠ 0 := by
      rintro rfl
      rw [deg_zero] at hd
      omega
    obtain ⟨V, hV⟩ := Finsupp.ne_iff.1 hE
    have h1 : (0 : ℤ) ≤ E V := h0 V
    have h2 : E V ≠ 0 := hV
    obtain ⟨W, hW⟩ := ih (E - Finsupp.single V 1) (fun Q => by
      have h3 : (0 : ℤ) ≤ E Q := h0 Q
      show (0 : ℤ) ≤ E Q - Finsupp.single V (1 : ℤ) Q
      by_cases h : V = Q
      · subst h; rw [Finsupp.single_eq_same]; omega
      · rw [Finsupp.single_eq_of_ne (Ne.symm h)]; omega) (by rw [deg_sub, deg_single, hd]; push_cast; ring)
    refine ⟨Fin.cons V W, ?_⟩
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    rw [← hW]; abel

theorem effective_eq_of_dm_le_one_of_isDiv {E E' : Dv k X.F} {h : X.F} (h0 : 0 ≤ E) (h0' : 0 ≤ E') (hd : dm k (LL E) ≤ 1)
    (hh : IsDiv X h (E' - E)) : E' = E := by
  have m1 : h ∈ RiemannRochSubspace₄ E := (mem_riemannRochSpace_iff₆ E h).2 (Or.inr fun V => by
    have h1 : (0 : ℤ) ≤ E' V := h0' V
    rw [← hh.2 V, Finsupp.sub_apply]; omega)
  have := riemannRochSpace_finiteDimensional E
  have e : RiemannRochSubspace₄ (0 : Dv k X.F) = RiemannRochSubspace₄ E :=
    Submodule.eq_of_le_of_finrank_le (riemannRochSpace_mono₁₁ h0) (by rw [← dim_eq_finrank_riemannRochSpace, ← dim_eq_finrank_riemannRochSpace, dim_riemannRoch_zero]; exact hd)
  rw [← e, mem_riemannRochSpace_iff₆] at m1
  obtain ⟨c, rfl⟩ := const_of_regular (k := k) (f := h) fun V => by simpa using m1.resolve_left hh.1 V
  ext V
  have h2 := hh.2 V
  rw [ord_const, Finsupp.sub_apply] at h2
  omega

variable (X) in
theorem classIsSumOfGenusPoints_holds : ClassIsSumOfGenusPoints X := by
  classical
  intro g P x hg
  obtain ⟨D, hD⟩ := GoodReductionLogForms.pic_ex x
  have hD0 : deg D = 0 := ((divisorClassRepresentation_holds k X).2.1 D).2 ⟨x, hD⟩
  have ex : ∃ n : ℕ, 0 < dm k (LL (D + Finsupp.single P (n : ℤ))) ∧ n ≤ g := ⟨g, by
    have := hg.1 (D + Finsupp.single P (g : ℤ))
    rw [deg_add, deg_single, hD0] at this
    omega, le_rfl⟩
  obtain ⟨n, ⟨hn, hng⟩, hmin⟩ : ∃ n : ℕ, (0 < dm k (LL (D + Finsupp.single P (n : ℤ))) ∧ n ≤ g) ∧
      ∀ m : ℕ, m < n → ¬ (0 < dm k (LL (D + Finsupp.single P (m : ℤ))) ∧ m ≤ g) :=
    ⟨Nat.find ex, Nat.find_spec ex, fun m hm => Nat.find_min ex hm⟩
  have h1 : dm k (LL (D + Finsupp.single P (n : ℤ))) ≤ 1 := by
    rcases n with _ | n
    · have := dim_riemannRoch_le_deg_add_one (D := D + Finsupp.single P ((0 : ℕ) : ℤ)) (by rw [deg_add, deg_single, hD0]; simp)
      rw [deg_add, deg_single, hD0] at this
      omega
    · have h2 := hmin n (Nat.lt_succ_self n)
      have h3 := dim_riemannRoch_add_single_le (D + Finsupp.single P (n : ℤ)) P
      rw [add_assoc, ← Finsupp.single_add] at h3
      push_cast
      omega
  obtain ⟨f, hf0, hf⟩ := (dim_riemannRoch_pos_iff _).1 hn
  rw [← dim_riemannRoch_add_principal _ hf0] at h1
  set E := D + Finsupp.single P (n : ℤ) + dv k f with hE
  have E0 : 0 ≤ E := fun V => by
    have := hf V
    show (0 : ℤ) ≤ (D + Finsupp.single P (n : ℤ)) V + ord V f
    omega
  have hR : Rep x (E - Finsupp.single P (n : ℤ)) := by
    have := GoodReductionLogForms.pic_move hD (f := f) (D := dv k f) ⟨hf0, fun _ => rfl⟩
    convert this using 1
    rw [hE]; abel
  obtain ⟨W, hW⟩ := exists_eq_sum_single_of_nonneg_of_deg_eq g (E + Finsupp.single P ((g : ℤ) - n))
    (add_nonneg E0 (Finsupp.single_nonneg.2 (by omega)))
    (by rw [deg_add, hE, deg_add, deg_add, deg_principal_divisor_eq_zero₂, deg_single, deg_single, hD0]; ring)
  refine ⟨W, eq_of_rep_of_rep hR ?_, fun τ σ hs hP hx m => ?_⟩
  · have := rep_finset_sum Finset.univ (fun m => cl (W m) P) _ (fun m _ => rep_cl_single_sub_single (W m) P)
    convert this using 1
    rw [Finset.sum_sub_distrib, ← hW, Finsupp.single_sub]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Finsupp.smul_single, nsmul_eq_mul, mul_one]
    abel
  · obtain ⟨π, p1, -, -, p4⟩ := GoodReductionLogForms.semilinear_preserves_place_orders X τ σ hs
    have hP' : π P = P := ((p1 _ _).1 hP).symm
    have h3 := p4 _ (isPull_of_semi hs) _ _ hR
    rw [hx, Finsupp.mapDomain_sub, Finsupp.mapDomain_single, hP'] at h3
    obtain ⟨h, hh⟩ := (GoodReductionLogForms.pic_eq h3 hR).1 rfl
    rw [sub_sub_sub_cancel_right] at hh
    have h4 := effective_eq_of_dm_le_one_of_isDiv E0 (fun V => by
      obtain ⟨Q, rfl⟩ := π.surjective V
      rw [Finsupp.mapDomain_apply_of_injective π.injective]; exact E0 Q) h1 hh
    have h5 : Finsupp.mapDomain π (∑ m : Fin g, Finsupp.single (W m) (1 : ℤ)) =
        ∑ m : Fin g, Finsupp.single (W m) (1 : ℤ) := by
      rw [← hW, Finsupp.mapDomain_add, h4, Finsupp.mapDomain_single, hP']
    have h6 := DFunLike.congr_fun h5 (π (W m))
    rw [Finsupp.mapDomain_apply_of_injective π.injective] at h6
    by_contra hc
    push Not at hc
    rw [Finsupp.finsetSum_apply, Finsupp.finsetSum_apply, Finset.sum_eq_zero (s := Finset.univ)
      (f := fun i => Finsupp.single (W i) (1 : ℤ) (π (W m))) (fun i _ =>
        Finsupp.single_eq_of_ne fun e => hc i ((p1 _ _).2 e.symm))] at h6
    have h7 := Finset.single_le_sum (s := Finset.univ) (f := fun i => Finsupp.single (W i) (1 : ℤ) (W m))
      (fun i _ => by rw [Finsupp.single_apply]; split_ifs <;> simp) (Finset.mem_univ m)
    simp only [Finsupp.single_eq_same] at h7
    omega

end
end AbsoluteGrothendieck.CurvePlaceCharts
