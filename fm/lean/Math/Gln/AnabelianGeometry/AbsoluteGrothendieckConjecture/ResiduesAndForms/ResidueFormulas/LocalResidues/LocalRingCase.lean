import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.ResidueFormulas.LocalResidues.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.Foundations.VisiblePoints.ComponentRepresentatives
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.Foundations.VisiblePoints.GeometricComponentExistence
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.Foundations.VisiblePoints.GeometricComponents
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.Foundations.Residues.ResidueTheorem
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.Foundations.Residues.Additivity

open MvPolynomial

noncomputable section

namespace AbsoluteGrothendieck.ResiduesAndForms.P.LocalResidues

open AbsoluteGrothendieck.ResiduesAndForms.C.VisiblePoints₂

theorem eval_eq_zero_of_mem_pointIdeal_pow {k : Type} [Field k] {n : ℕ} (q : Fin n → k) (a : Fin n) {Nt : ℕ} (hN : 1 ≤ Nt)
    {P : MvPolynomial (Fin n) k}
    (hP : P ∈ Ideal.span (Set.range fun j => C (q a) * X j - C (q j) * X a) ^ Nt) :
    eval q P = 0 := by
  have hle : Ideal.span (Set.range fun j => C (q a) * X j - C (q j) * X a) ≤
      RingHom.ker (eval q) := by
    rw [Ideal.span_le]
    rintro _ ⟨j, rfl⟩
    simp [mul_comm]
  have h1 := Ideal.pow_le_self (Nat.one_le_iff_ne_zero.mp hN) hP
  exact hle h1

open scoped Classical in
theorem residueFormulaGeneralCase_thm : residueFormulaGeneralCase := by
  intro hpoly htay hreg hemp K _ _ _ _ hK d HH _ _ _ _ D' Y _ u M Γ _ x h _ hKH Ω _ _ _ _ hKΩ k _ _ _ _ _ hk N yr hyr b i hi G _ _ _ _ _ ι hι w q a hqa n A B hA hB hBq φ hφ
  haveI : CharZero k := charZero_of_injective_algebraMap (algebraMap K k).injective
  have hu : ∀ r j, algebraMap HH Ω (u (yr r) j) ≠ 0 := fun r j =>
    (map_ne_zero _).mpr (h.2.2.2.1 (yr r) j)
  choose N0 hN0 using fun r => hreg K hK d HH D' Y u M Γ x h hKH Ω hKΩ k hk N yr hyr b i hi G ι hι w q a hqa r
  set Nt := Finset.univ.sup N0 + 1 with hNt
  have hle : ∀ r, N0 r ≤ Nt := fun r =>
    (Finset.le_sup (f := N0) (Finset.mem_univ r)).trans (Nat.le_succ _)
  obtain ⟨m', μ, hμ, hmem⟩ := htay k (d + 1) q a hqa n A B hA hB hBq Nt
  have hXq : eval q (X a ^ m' : MvPolynomial (Fin (d + 1)) k) ≠ 0 := by
    simp [hqa]
  obtain ⟨φp, hφp⟩ := formDxCoeffsExist_thm K hK d HH D' Y u M Γ x h hKH Ω hKΩ k hk N yr b i hi G ι hι w μ (X a ^ m')
  have hP := hpoly K hK d HH D' Y u M Γ x h hKH Ω hKΩ k hk N yr hyr b i hi G ι hι w q a hqa m' μ (X a ^ m') hμ (isHomogeneous_X_pow a m') hXq φp
    hφp rfl
  have hval : eval q A / eval q B = eval q μ / eval q (X a ^ m' : MvPolynomial (Fin (d + 1)) k) := by
    have e := eval_eq_zero_of_mem_pointIdeal_pow q a (by omega) hmem
    simp only [map_sub, map_mul, map_pow, eval_X] at e
    rw [div_eq_div_iff hBq hXq]
    simpa using sub_eq_zero.mp e
  rw [hval, ← hP]
  refine Finset.sum_congr rfl fun r _ => ?_
  have hXr : eval₂ (algebraMap k Ω) (fun j => algebraMap HH Ω (u (yr r) j))
      (X a ^ m' : MvPolynomial (Fin (d + 1)) k) ≠ 0 := by
    simp [hu]
  rw [if_pos hXr]
  by_cases hBr : eval₂ (algebraMap k Ω) (fun j => algebraMap HH Ω (u (yr r) j)) B = 0
  · rw [if_neg (not_not.mpr hBr)]
    haveI : IsEmpty {V : AbsoluteGrothendieck.ResiduesAndForms.C.Res.Place k (G r) //
        placeLiesOver (fun j => algebraMap HH Ω (u (yr r) j)) (G r) (ι r) q a V} :=
      ⟨fun V => hemp k Ω (d + 1) _ (hu r) (b r) (G r) (ι r) (hι r) q a hqa n B hB hBq hBr V.1 V.2⟩
    rw [finsum_of_isEmpty]
  · rw [if_pos hBr]
    haveI : Finite {V : AbsoluteGrothendieck.ResiduesAndForms.C.Res.Place k (G r) //
        placeLiesOver (fun j => algebraMap HH Ω (u (yr r) j)) (G r) (ι r) q a V} := (placesOverPointFinite_thm k (fun j => algebraMap HH Ω (u (yr r) j)) (hu r) 0
      (by simp [h.2.2.1 (yr r)]) (b r) (G r) (ι r) (hι r) q a hqa).to_subtype
    have hA' : (A * X a ^ m' - μ * B).IsHomogeneous (n + m') := by
      refine (hA.mul (isHomogeneous_X_pow a m')).sub ?_
      exact Nat.add_comm m' n ▸ hμ.mul hB
    have hB' : (B * X a ^ m').IsHomogeneous (n + m') := hB.mul (isHomogeneous_X_pow a m')
    have hB'q : eval q (B * X a ^ m') ≠ 0 := by
      rw [map_mul]
      exact mul_ne_zero hBq hXq
    have hB'v : eval₂ (algebraMap k Ω) (fun j => algebraMap HH Ω (u (yr r) j)) (B * X a ^ m') ≠ 0 := by
      rw [eval₂_mul]
      exact mul_ne_zero hBr hXr
    have hzero := hN0 r (n + m') _ _ hA' hB' hB'q
      (Ideal.pow_le_pow_right (hle r) hmem) (φ r - φp r) hB'v (by
        rw [map_sub, hφ r hBr, hφp r hXr]
        simp only [eval₂_sub, eval₂_mul, eval₂_pow, eval₂_X] at hXr ⊢
        field_simp)
    have e : ∀ V : {V : AbsoluteGrothendieck.ResiduesAndForms.C.Res.Place k (G r) //
        placeLiesOver (fun j => algebraMap HH Ω (u (yr r) j)) (G r) (ι r) q a V},
        AbsoluteGrothendieck.ResiduesAndForms.C.Res.placeResidue V.1 (φ r) =
          AbsoluteGrothendieck.ResiduesAndForms.C.Res.placeResidue V.1 (φp r) + AbsoluteGrothendieck.ResiduesAndForms.C.Res.placeResidue V.1 (φ r - φp r) := by
      intro V
      rw [← AbsoluteGrothendieck.ResiduesAndForms.C.Res.resF_add_eq, add_sub_cancel]
    rw [finsum_congr e, finsum_add_distrib (Set.toFinite _) (Set.toFinite _), hzero, add_zero]

end AbsoluteGrothendieck.ResiduesAndForms.P.LocalResidues
