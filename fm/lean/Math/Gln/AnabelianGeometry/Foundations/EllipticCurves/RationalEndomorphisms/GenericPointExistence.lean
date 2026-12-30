import Mathlib
import Gln.AnabelianGeometry.Foundations.EllipticCurves.RationalEndomorphisms.GenericPointMap
noncomputable section
open Classical
namespace PadicSections.G.LtL_T0_D
open PadicSections.B PadicSections.G.LocalCurveModels PadicSections.G.LocalCurveModels.H PadicSections.G.LtL_TR_A PadicSections.G.LtL_T0_A PadicSections.G.LtL_T0_B PadicSections.G.LtL_T0_C
open PadicSections.G.ArtinSchreierPicard (Val)
open WeierstrassCurve.Affine

variable {K L : Type} [Field K] [Field L] [Algebra K L] {a : K}

theorem exists_w (hE2 : E2) [IsAlgClosed K] (ha : IsLegendreParameter a) (hL : IsFunField K L) {S : Subfield K}
    {u0 : PtL a L} {x y : L} (hu : HasAffineCoordinates₂ u0 x y) (hPl : IsPicardPullbackMap a u0 (pl a u0))
    (hPb : ∀ Q, IsPointPullback a u0 (vp a u0 Q) (Finsupp.single Q 1)) (hb : Function.Bijective (vp a u0))
    (δ : AddMonoid.End (Pt a)) (hδ : IsRationalEndomorphism a S δ) :
    ∃ w : PtL a L, HasCoordsIn₂ (RationalValueSubfield S ![x, y] : Set L) w ∧ ∀ P, GenericPointMap hb w P = δ P := by
  haveI := pt_infinite ha
  rcases hδ with h0 | ⟨p, hp, hev⟩
  · exact ⟨0, rational_point_zero _, fun P => by rw [dw_zero_apply, h0]; rfl⟩
  rw [Filter.eventually_cofinite] at hev
  let good : Pt a → Prop := fun P => (∀ x0 y0, HasAffineCoordinates₂ P x0 y0 → MvPolynomial.eval ![x0, y0] (p 2) ≠ 0 ∧
    HasAffineCoordinates₂ (δ P) (MvPolynomial.eval ![x0, y0] (p 0) / MvPolynomial.eval ![x0, y0] (p 2))
      (MvPolynomial.eval ![x0, y0] (p 1) / MvPolynomial.eval ![x0, y0] (p 2))) ∧ P ≠ 0
  have hbad : {P | ¬ good P}.Finite := by
    refine (hev.union (Set.finite_singleton (0 : Pt a))).subset ?_
    intro P hP
    simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    by_contra hc
    push Not at hc
    exact hP ⟨hc.1, hc.2⟩
  have hinf := hbad.infinite_compl
  have hgood : ∀ P, good P → ∃ x0 y0, (∀ i, Val ((Equiv.ofBijective _ hb).symm P) (![x, y] i) (![x0, y0] i)) ∧
      MvPolynomial.eval ![x0, y0] (p 2) ≠ 0 ∧
      HasAffineCoordinates₂ (δ P) (MvPolynomial.eval ![x0, y0] (p 0) / MvPolynomial.eval ![x0, y0] (p 2))
        (MvPolynomial.eval ![x0, y0] (p 1) / MvPolynomial.eval ![x0, y0] (p 2)) := by
    intro P hP
    have hQ := vp_ofBijective_symm_apply hb P
    obtain ⟨x1, y1, hx1, hy1, hc1⟩ := exists_coords_valueAtPlace_of_ne_zero ((Equiv.ofBijective _ hb).symm P) hu (by rw [hQ]; exact hP.2)
    rw [hQ] at hc1
    obtain ⟨h1, h2⟩ := hP.1 x1 y1 hc1
    refine ⟨x1, y1, fun i => ?_, h1, h2⟩
    fin_cases i
    · exact hx1
    · exact hy1
  obtain ⟨P1, hP1⟩ := hinf.nonempty
  obtain ⟨x0, y0, hv0, hne0, -⟩ := hgood P1 (by simpa using hP1)
  have hg2 : MvPolynomial.aeval ![x, y] (p 2) ≠ 0 := by
    intro h
    have := val_pol _ _ _ hv0 (p 2)
    rw [h] at this
    exact hne0 (val_zero_c _ this)
  have hvals : ∀ P, good P → ∃ X0 Y0, HasAffineCoordinates₂ (δ P) X0 Y0 ∧
      Val ((Equiv.ofBijective _ hb).symm P) (MvPolynomial.aeval ![x, y] (p 0) / MvPolynomial.aeval ![x, y] (p 2)) X0 ∧
      Val ((Equiv.ofBijective _ hb).symm P) (MvPolynomial.aeval ![x, y] (p 1) / MvPolynomial.aeval ![x, y] (p 2)) Y0 := by
    intro P hP
    obtain ⟨x1, y1, hv, hne, hco⟩ := hgood P hP
    exact ⟨_, _, hco, val_div _ (val_pol _ _ _ hv (p 0)) (val_pol _ _ _ hv (p 2)) hne,
      val_div _ (val_pol _ _ _ hv (p 1)) (val_pol _ _ _ hv (p 2)) hne⟩
  set X := MvPolynomial.aeval ![x, y] (p 0) / MvPolynomial.aeval ![x, y] (p 2) with hXd
  set Y := MvPolynomial.aeval ![x, y] (p 1) / MvPolynomial.aeval ![x, y] (p 2) with hYd
  have heqn : Y ^ 2 = X * (X - 1) * (X - algebraMap K L a) := by
    by_contra hne
    have hne' : Y ^ 2 - X * (X - 1) * (X - algebraMap K L a) ≠ 0 := sub_ne_zero.2 hne
    have hfin := (ZeroSetFiniteness.finite_valuation_ne_one₂ hL hne').preimage (Equiv.ofBijective _ hb).symm.injective.injOn
    apply hinf
    refine hfin.subset ?_
    intro P hP
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_not] at hP
    obtain ⟨X0, Y0, hco, hX0, hY0⟩ := hvals P hP
    have hone : Val ((Equiv.ofBijective _ hb).symm P) (1 : L) (1 : K) := by
      simpa using val_const ((Equiv.ofBijective _ hb).symm P) (1 : K)
    have h1 := val_sub _ (val_pow _ hY0 2) (val_mul _ (val_mul _ hX0 (val_sub _ hX0 hone)) (val_sub _ hX0 (val_const ((Equiv.ofBijective _ hb).symm P) a)))
    rw [eqn_of_co hco, sub_self] at h1
    have := (val_def _).1 h1
    rw [map_zero, sub_zero] at this
    simp only [Set.mem_preimage, Set.mem_ofPred_eq]
    exact ne_of_lt this
  have hns : (LegendreAffineCurve (algebraMap K L a)).Nonsingular X Y := legendre_nonsingular_of_equation (admissible_parameter_algebraMap ha) heqn
  refine ⟨Point.some X Y hns, ?_, ?_⟩
  · rw [rational_point_some_iff]
    exact ⟨⟨p 0, p 2, hp 0, hp 2, hg2, rfl⟩, ⟨p 1, p 2, hp 1, hp 2, hg2, rfl⟩⟩
  obtain ⟨A, hA⟩ := exists_addMonoidHom_dw_eq_add hE2 hL ha hPl hPb hb (Point.some X Y hns)
  refine agree _ δ A _ hA (fun P Q => map_add δ P Q) (hbad.subset ?_)
  intro P hP
  simp only [Set.mem_ofPred_eq] at hP ⊢
  intro hg
  apply hP
  obtain ⟨X0, Y0, hco, hX0, hY0⟩ := hvals P hg
  exact co_uniq (coords_valueAtPlace_of_values ha _ ⟨hns, rfl⟩ hX0 hY0) hco

end PadicSections.G.LtL_T0_D
