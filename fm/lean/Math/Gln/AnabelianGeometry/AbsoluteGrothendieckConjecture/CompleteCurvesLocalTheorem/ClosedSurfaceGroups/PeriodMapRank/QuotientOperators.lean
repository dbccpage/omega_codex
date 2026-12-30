import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.PeriodMapRank.QuotientEigenspaces
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.PeriodMapRank.CupProductCoboundary
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.SurfaceGroupClasses.GradedSenMatrix
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TransportRankOne.HeisenbergCoverOperators.Basic

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.R1
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.W71.Ch AbsoluteGrothendieck.ClosedSurfaceGroupGalois.CuspSections AbsoluteGrothendieck.TransportRankOne.CupProductCoboundary PowerSeries Matrix
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem r1_in_mul {CC : Type} [Field CC] {K : Subfield CC} {f g : PowerSeries CC} (hf : ∀ n, coeff n f ∈ K)
    (hg : ∀ n, coeff n g ∈ K) (n : ℕ) : coeff n (f * g) ∈ K := by
  rw [coeff_mul]
  exact sum_mem fun q _ => mul_mem (hf _) (hg _)

theorem r1_in_mat {CC : Type} [Field CC] {K : Subfield CC} {a b c : ℕ} {Y : Matrix (Fin a) (Fin b) (PowerSeries CC)}
    {Z : Matrix (Fin b) (Fin c) (PowerSeries CC)} (hY : ∀ i j n, coeff n (Y i j) ∈ K)
    (hZ : ∀ i j n, coeff n (Z i j) ∈ K) (i : Fin a) (j : Fin c) (n : ℕ) : coeff n ((Y * Z) i j) ∈ K := by
  rw [Matrix.mul_apply, map_sum]
  exact sum_mem fun k _ => r1_in_mul (hY i k) (hZ k j) n

theorem r1_quot {g h h' R n q : ℕ} (G : GaussField₂ p g) {β : (Fin h → ℤ_[p]) → G.CC} {β0 : (Fin h' → ℤ_[p]) → G.CC}
    (H : exponentialProperties β0) (hβF : ∀ a, β0 a ∈ G.FF) (hβq : ∀ a, ∃ a', β0 a' = β ((q : ℤ_[p]) • a))
    {T0 T : Matrix (Fin R) (Fin R) (PowerSeries G.CC)} {δ : Fin R → PowerSeries G.CC}
    {w : Fin n → Fin R → PowerSeries G.CC} {y : Fin n → G.CC}
    (hG : ClosedSurfaceClasses.Grd G.FF β0 T0 δ (Submodule.span (PowerSeries G.CC) (Set.range w)) T)
    (hw : ∀ f, IsEig β0 T0 (y f) (w f)) (hwF : ∀ f r m, coeff m (w f r) ∈ G.FF) (hwδ : ∀ f, δ ⬝ᵥ w f = 0)
    (hδF : ∀ i m, coeff m (δ i) ∈ G.FF) {Y Y' : Fin h → Matrix (Fin R) (Fin R) (PowerSeries G.CC)}
    {cm : Fin h → Fin h → G.CC}
    (hY : ∀ i, Y i * Y' i = 1 ∧ Y' i * Y i = 1 ∧ Matrix.vecMul δ (Y i) = δ ∧
      (∀ r r', Hol β0 (Y i r r') ∧ Hol β0 (Y' i r r') ∧ ∀ n, coeff n (Y i r r') ∈ G.FF) ∧
      (∀ v, δ ⬝ᵥ v = 0 → ThetaConnection T0 ((Y i).mulVec v) = (Y i).mulVec (ThetaConnection T0 v - (C (β (Pi.single i 1)) * X) • v)) ∧
      ∃ m, Y i ^ q = es (- (q : G.CC) * β (Pi.single i 1)) • (1 : Matrix (Fin R) (Fin R) _) - vecMulVec m δ)
    (hc : ∀ i l, l < i → ∃ m, Y i * Y l = (C (cm i l) : PowerSeries G.CC) • (Y l * Y i) - vecMulVec m δ)
    (hk : ∀ i f, Y i *ᵥ w f ∈ Submodule.span (PowerSeries G.CC) (Set.range w) ∧
      Y' i *ᵥ w f ∈ Submodule.span (PowerSeries G.CC) (Set.range w)) :
    ∃ (r : ℕ) (Hp : (Fin r → PowerSeries G.CC) → Prop) (T1 : Matrix (Fin r) (Fin r) (PowerSeries G.CC))
      (δ1 : Fin r → PowerSeries G.CC) (Z Z' : Fin h → Matrix (Fin r) (Fin r) (PowerSeries G.CC)),
      r1_Dat G β q Hp T1 δ1 Z Z' cm ∧ ∀ x, (∀ f, ¬ Eqv β0 (y f) x) → ¬ Eqv β0 0 x →
        Module.finrank G.CC (kernelEigenSpan Hp T1 δ1 x) = Module.finrank G.CC (Eig β0 T x) := by
  obtain ⟨hTF, g1, g2, -, -, xu, u, i0, hu, h0, -, h1⟩ := hG
  obtain ⟨r, A, B, hA, hB, hAB, hker⟩ := r1_split G.FF w hwF
  have Q : r1_Q _ A B := ⟨hAB, hker⟩
  have hle : ∀ v ∈ Submodule.span (PowerSeries G.CC) (Set.range w),
      v ∈ powerSeriesSaturation (Submodule.span (PowerSeries G.CC) (Set.range w)) := fun v hv => ⟨1, one_ne_zero, by rwa [one_smul]⟩
  have hw' : ∀ f, IsEig β0 T (y f) (w f) := fun f => ⟨(hw f).1, fun i => by
    rw [← (hw f).2 i, ThetaConnection, ThetaConnection, g1 _ (hle _ (Submodule.subset_span ⟨f, rfl⟩))]⟩
  have hT := r1_sat_Th fun f => (hw' f).2
  have hδ : ∀ v ∈ powerSeriesSaturation (Submodule.span (PowerSeries G.CC) (Set.range w)), δ ⬝ᵥ v = 0 := fun v hv => by
    obtain ⟨c, hc, h⟩ := r1_sat_lin (dotProductBilin (PowerSeries G.CC) (PowerSeries G.CC) δ) ⊥ hwδ hv
    exact (smul_eq_zero.1 h).resolve_left hc
  have hN : ∀ i, ∀ v ∈ powerSeriesSaturation (Submodule.span (PowerSeries G.CC) (Set.range w)),
      Y i *ᵥ v ∈ powerSeriesSaturation (Submodule.span (PowerSeries G.CC) (Set.range w)) := fun i v hv =>
    r1_sat_lin (Y i).mulVecLin _ (fun f => (hk i f).1) hv
  have hN' : ∀ i, ∀ v ∈ powerSeriesSaturation (Submodule.span (PowerSeries G.CC) (Set.range w)),
      Y' i *ᵥ v ∈ powerSeriesSaturation (Submodule.span (PowerSeries G.CC) (Set.range w)) := fun i v hv =>
    r1_sat_lin (Y' i).mulVecLin _ (fun f => (hk i f).2) hv
  have hTT : ∀ v, δ ⬝ᵥ v = 0 → ThetaConnection T v - ThetaConnection T0 v ∈ powerSeriesSaturation (Submodule.span (PowerSeries G.CC) (Set.range w)) :=
    fun v hv => hle _ (by
      convert g2 v hv using 1
      funext i
      simp [ThetaConnection])
  have hH : ∀ Z : Matrix (Fin R) (Fin R) (PowerSeries G.CC), (∀ i j, Hol β0 (Z i j)) →
      (∀ v ∈ powerSeriesSaturation (Submodule.span (PowerSeries G.CC) (Set.range w)),
        Z *ᵥ v ∈ powerSeriesSaturation (Submodule.span (PowerSeries G.CC) (Set.range w))) →
      ∀ v, r1_Hp β0 A v → r1_Hp β0 A ((A * Z * B) *ᵥ v) := by
    rintro Z h2 h3 _ ⟨v, hv, rfl⟩
    exact ⟨Z *ᵥ v, fun i => (holomorphicSubring H.cl).sum_mem (t := Finset.univ) fun j _ => (holomorphicSubring H.cl).mul_mem (h2 i j) (hv j),
      (Q.bar h3 v).symm⟩
  refine ⟨r, r1_Hp β0 A, quotientThetaMatrix A B T, δ ᵥ* B, fun i => A * Y i * B, fun i => A * Y' i * B,
    ⟨?_, ?_, ?_, fun i m => ?_, Q.idem hT (AbsoluteGrothendieck.TransportRankOne.ConvergesOnOpenPolydisc₂.T0_idem _ _ _ _ hu.1), fun i => ?_, fun i l hl => ?_⟩,
    fun x hx hx0 => r1_dim H hw' hu.1 Q hδ hx (r1_eig_dot hu h0 h1 hx0)⟩
  · rintro a _ ⟨v, hv, rfl⟩
    obtain ⟨a', ha⟩ := hβq a
    rw [← ha]
    exact ⟨es (β0 a') • v, fun i => (holomorphicSubring H.cl).mul_mem (eigensection_hol_es a') (hv i), mulVec_smul _ _ _⟩
  · rintro σ h2 h3 _ ⟨v, hv, rfl⟩
    refine ⟨coeffAutAction σ v, fun i => act_Hol σ h2 (fun a => h3 _ (hβF a)) (hv i), funext fun i => ?_⟩
    simp only [coeffAutAction_apply, mulVec, dotProduct, map_sum, map_mul, map_eq_self_of_coeff_fixed σ fun m => h3 _ (hA _ _ m)]
  · refine r1_in_mat hA fun i j m => ?_
    rw [Matrix.add_apply, map_add]
    refine add_mem (r1_in_mul (fun m => ?_) (fun m => ?_) m) (r1_in_mat hTF hB i j m)
    · rw [coeff_X]
      split_ifs
      exacts [one_mem _, zero_mem _]
    · rw [coeff_derivative]
      exact mul_mem (hB i j _) (add_mem (natCast_mem _ _) (one_mem _))
  · rw [vecMul, dotProduct, map_sum]
    exact sum_mem fun k _ => r1_in_mul (hδF k) (hB k i) m
  · obtain ⟨a1, a2, a3, a4, a5, m, a6⟩ := hY i
    have hd : ∀ v, δ ⬝ᵥ Y i *ᵥ v = δ ⬝ᵥ v := fun v => by rw [dotProduct_mulVec, a3]
    refine ⟨by rw [Q.mul (hN i), a1, Matrix.mul_one, hAB], by rw [Q.mul (hN' i), a2, Matrix.mul_one, hAB], ?_,
      ⟨hH _ (fun a b => (a4 a b).1) (hN i), hH _ (fun a b => (a4 a b).2.1) (hN' i),
        r1_in_mat (r1_in_mat hA fun a b => (a4 a b).2.2) hB⟩, fun v hv => ?_, A *ᵥ m, ?_⟩
    · refine dotProduct_eq _ _ fun v => ?_
      rw [← dotProduct_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, Q.dot hδ, hd, dotProduct_mulVec]
    · obtain ⟨v, rfl⟩ : ∃ v', v = A *ᵥ v' := ⟨_, (Q.ab v).symm⟩
      rw [Q.dot hδ] at hv
      rw [Q.bar (hN i), Q.th hT, Q.th hT, ← mulVec_smul, ← mulVec_sub, Q.bar (hN i), Q.congr (hTT _ ((hd v).trans hv)),
        a5 v hv]
      refine (Q.congr ?_).symm
      rw [← mulVec_sub, sub_sub_sub_cancel_right]
      exact hN i _ (hTT v hv)
    · rw [Q.pow (hN i), a6, Q.mul_smul_sub_vecMulVec_mul, Matrix.mul_one, hAB]
  · obtain ⟨m, hm⟩ := hc i l hl
    exact ⟨A *ᵥ m, by rw [Q.mul (hN i), Q.mul (hN l), hm, Q.mul_smul_sub_vecMulVec_mul]⟩

end
end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.R1
