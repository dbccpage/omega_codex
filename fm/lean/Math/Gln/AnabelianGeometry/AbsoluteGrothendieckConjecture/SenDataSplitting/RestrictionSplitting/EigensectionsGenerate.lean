import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.RestrictionSplitting.CurveHolomorphic
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.RestrictionSplitting.ConnectionBlocks

namespace AbsoluteGrothendieck.W71.Ti
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.SenModuleBundle.Stmt AbsoluteGrothendieck.PadicPeriodAnalysis.LeafBundleTheorem
noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MulSemiringAction G Cp]
    {S : W4Base p Cp G} {L : LeafData S} {Y : leafFunctionData S L}

theorem exists_eq_sum_smul_eigensections (N : leafBundle S L Y) (hN : leafBundleDecomposes N) : ∃ XX : Finset Cp,
    ∀ r ∈ admissibleNormRadii Cp p, ∀ w ∈ idempotentBundleSections (N.B.e r) r,
      ∃ (n : ℕ) (f : Fin n → S.PS) (y : Fin n → Cp) (u : Fin n → Fin N.B.n → S.PS),
        (∀ j, f j ∈ tateAlgebraEqualRadius Cp S.g r ∧ y j ∈ XX ∧ u j ∈ idempotentBundleSections (N.B.e r) r ∧
          N.B.na (u j) = (MvPowerSeries.C (y j) : S.PS) • u j) ∧ w = ∑ j, f j • u j := by
  classical
  obtain ⟨XX, -, E, mx, -, -, hE, -, hsum, h1, -⟩ := hN
  refine ⟨XX, fun r hr w hw => ?_⟩
  have hx : ∀ x : XX, ∃ (k : ℕ) (f : Fin k → S.PS) (u : Fin k → Fin N.B.n → S.PS),
      (∀ j, f j ∈ tateAlgebraEqualRadius Cp S.g r ∧ u j ∈ idempotentBundleSections (N.B.e r) r ∧
        N.B.na (u j) = (MvPowerSeries.C (x : Cp) : S.PS) • u j) ∧ (E x r).mulVec w = ∑ j, f j • u j := by
    intro x
    obtain ⟨k, ws, hws, hgen⟩ := h1 x x.2 x (by
      rw [sub_self]; exact ⟨0, (S.lat 0).zero_mem, restriction_be_zero⟩) r hr
    obtain ⟨hm, hid, hl, -⟩ := hE r hr x x.2
    have hmem : ∀ i, (E x r).mulVec w i ∈ tateAlgebraEqualRadius Cp S.g r := by
      intro i
      rw [Matrix.mulVec, dotProduct]
      exact Subring.sum_mem _ fun c _ => Subring.mul_mem _ (hm i c) (hw.1 c)
    have h2 : (N.B.e r).mulVec ((E x r).mulVec w) = (E x r).mulVec w := by rw [Matrix.mulVec_mulVec, hl]
    have h3 : (E x r).mulVec ((E x r).mulVec w) = (E x r).mulVec w := by rw [Matrix.mulVec_mulVec, hid]
    obtain ⟨f, hf, hdec⟩ := hgen ((E x r).mulVec w) ⟨⟨hmem, h2⟩, h3⟩
    exact ⟨k, f, ws, fun j => ⟨hf j, (hws j).1.1, (hws j).2⟩, hdec⟩
  choose k f u h hdec using hx
  let q := (Fintype.equivFin (Σ x : XX, Fin (k x))).symm
  refine ⟨_, fun t => f (q t).1 (q t).2, fun t => (q t).1, fun t => u (q t).1 (q t).2,
    fun t => ⟨(h _ _).1, (q t).1.2, (h _ _).2.1, (h _ _).2.2⟩, ?_⟩
  rw [Equiv.sum_comp q (fun z => f z.1 z.2 • u z.1 z.2), Fintype.sum_sigma]
  simp_rw [← hdec]
  rw [← Matrix.sum_mulVec, Finset.sum_coe_sort XX (fun x => E x r), hsum r hr, hw.2]

theorem holR_subst (hF : FunAuxiliaryStatement p) (io : ℂ_[p] →+* Cp) (hio : ∀ a, ‖io a‖ = ‖a‖)
    (hι : ∀ a, S.ι a = io (AbsoluteGrothendieck.GaussFieldAbelConverse.zc p a)) (n : ℕ) (hn : L.n0 ≤ n) (f : S.PS)
    (hf : f ∈ tateAlgebraEqualRadius Cp S.g (Y.rho n)) :
    IsHolomorphicOverRadius (fun a : Fin S.h → ℤ_[p] => S.be (toV p a)) ((p : ℝ) ^ n * ‖S.vr‖)
      (MvPowerSeries.subst (levelCurve₂ Y L.n0) f) := by
  rw [← levelCurve_eq_levelCurve_n0 Y n hn, ← curveRestriction_jt_eq_subst Y n hn f hf]
  exact ex_holR hF io hio hι n _ (Y.levelRestriction_mem₂ n hn f hf)

def curveSubstitutionHom (Y : leafFunctionData S L) : S.PS →+* PowerSeries Cp :=
  (MvPowerSeries.substAlgHom
    (MvPowerSeries.hasSubst_of_constantCoeff_zero (xi_const Y L.n0 le_rfl))).toRingHom

theorem curveSubstHom_apply (f : S.PS) : curveSubstitutionHom Y f = MvPowerSeries.subst (levelCurve₂ Y L.n0) f := by
  simp [curveSubstitutionHom, MvPowerSeries.coe_substAlgHom]

theorem curveSubstHom_sF : curveSubstitutionHom Y Y.sF = PowerSeries.X := by rw [curveSubstHom_apply, subst_curve_sF Y _ le_rfl]

theorem curveSubstHom_C (c : Cp) : curveSubstitutionHom Y (MvPowerSeries.C c) = PowerSeries.C c := by
  rw [curveSubstHom_apply, MvPowerSeries.subst_C]
  rfl

theorem curveSubstHom_ds (n : ℕ) (hn : L.n0 ≤ n) (f : S.PS) (hf : f ∈ tateAlgebraEqualRadius Cp S.g (Y.rho n)) :
    curveSubstitutionHom Y (Y.ds f) = PowerSeries.derivative (R := Cp) (curveSubstitutionHom Y f) := by
  rw [curveSubstHom_apply, curveSubstHom_apply, ← levelCurve_eq_levelCurve_n0 Y n hn, derivative_subst_curve Y n hn f hf]

theorem theta_eigenvector_curveSubstitutionHom {R : ℕ} (T C C' : Matrix (Fin R) (Fin R) S.PS) (n : ℕ) (hn : L.n0 ≤ n)
    (w : Fin (R + R) → S.PS) (hw : ∀ i, w i ∈ tateAlgebraEqualRadius Cp S.g (Y.rho n)) (y : Cp)
    (he : (senBlockIdempotent Y.sF T C).mulVec w = w)
    (hna : senBlockConnection (⇑Y.ds) Y.sF T C C' w = (MvPowerSeries.C y : S.PS) • w) (i : Fin R) :
    ThetaConnection (T.map (curveSubstitutionHom Y)) (fun k => curveSubstitutionHom Y (w (Fin.castAdd R k))) i =
      (1 + PowerSeries.C y * PowerSeries.X) * curveSubstitutionHom Y (w (Fin.castAdd R i)) := by
  have h := congrArg (curveSubstitutionHom Y) (theta_eigenvector_of_connection_eigensection (⇑Y.ds) (map_zero _) (map_add _)
    (fun a b => by rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]; ring) Y.sF Y.leafDeriv_leafCoord T C C' w _ he hna i)
  rw [map_add, map_mul, map_mul, map_add, map_one, map_mul, curveSubstHom_sF, curveSubstHom_C, curveSubstHom_ds n hn _ (hw _),
    RingHom.map_mulVec] at h
  exact h

end
end AbsoluteGrothendieck.W71.Ti
