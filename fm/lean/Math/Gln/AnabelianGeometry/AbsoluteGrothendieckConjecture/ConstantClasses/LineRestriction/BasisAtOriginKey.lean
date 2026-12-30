import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ConstantClasses.LineRestriction.LineGaussNorm

namespace AbsoluteGrothendieck.ConstantClassPlane.Line
open AbsoluteGrothendieck.L0 Matrix
noncomputable section

def originMatricesKey {K K1 : Type} [NontriviallyNormedField K] [CharZero K] [NontriviallyNormedField K1] (φ : K →+* K1) (t : K1)
    (r ρ A : ℝ) {m : ℕ} (V : Matrix (Fin m) (Fin m) (IteratedPowerSeries K)) (q : IteratedPowerSeries K) (g0 : Matrix (Fin m) (Fin m) K) : Prop :=
  ∃ G0 G1 H0 : Matrix (Fin m) (Fin m) K1, (∀ i j, ‖H0 i j‖ ≤ A) ∧ G0 * H0 * G0ᵀ * g0.map φ = 1 ∧
    ∀ (u : Fin m → IteratedPowerSeries K) (B : ℝ), 0 ≤ B → (∀ k, T2 r ρ (u k)) → (∀ l, g2 r ρ (∑ i, V i l * u i) ≤ B * g2 r ρ q) →
      ∀ j, ‖∑ k, G0 k j * φ (co (u k) 0 0)‖ ≤ B ∧
        ‖∑ k, (G0 k j * (φ (co (u k) 1 0) + t * φ (co (u k) 0 1)) + G1 k j * φ (co (u k) 0 0))‖ * r ≤ B

theorem exists_origin_matrices_key {K K1 : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CharZero K]
    [NontriviallyNormedField K1] [IsUltrametricDist K1] [CharZero K1] {φ : K →+* K1} (hφ : ∀ a, ‖φ a‖ = ‖a‖) {t : K1}
    (hG : ∀ (P : Polynomial K) (i : ℕ), ‖P.coeff i‖ * ‖t‖ ^ i ≤ ‖Polynomial.eval₂ φ t P‖)
    {r ρ : ℝ} (hr : 0 < r) (hρ0 : 0 < ρ) (hρ : ρ = ‖t‖ * r) {m : ℕ} {C : ℝ}
    (hL : ∀ N : (Fin m → TT K1 r) → ℝ, (∀ (f : TT K1 r) v, N (f • v) = g1 r (f : PowerSeries K1) * N v) →
      (∀ v w, N (v + w) ≤ max (N v) (N w)) → (∃ c1 : ℝ, 0 < c1 ∧ ∀ v i, c1 * g1 r (v i : PowerSeries K1) ≤ N v) →
      ∃ G : Matrix (Fin m) (Fin m) (TT K1 r), IsUnit G.det ∧ ∀ f : Fin m → TT K1 r,
        (∀ b : ℝ, 0 ≤ b → (∀ i, g1 r (f i : PowerSeries K1) ≤ b) → N (G *ᵥ f) ≤ b) ∧
        ∀ i, g1 r (f i : PowerSeries K1) ≤ C * N (G *ᵥ f))
    {V : Matrix (Fin m) (Fin m) (IteratedPowerSeries K)} {q : IteratedPowerSeries K} {g : Matrix (Fin m) (Fin m) (TT K ρ)}
    (hV : ∀ i k, T2 r ρ (V i k)) (hq : T2 r ρ q) (hq0 : q ≠ 0) (hd : V.det ≠ 0) (hg : IsUnit g.det)
    {A : ℝ} (hA : 0 ≤ A) {Gr : Matrix (Fin m) (Fin m) (IteratedPowerSeries K)}
    (hGr : Gr = Vᵀ * g.map (fun f => (PowerSeries.C (f : PowerSeries K) : IteratedPowerSeries K)) * V.map io2)
    (hb : ∀ i k, g2 r ρ (Gr.adjugate i k) * g2 r ρ q ^ 2 ≤ A * g2 r ρ Gr.det)
    {g0 : Matrix (Fin m) (Fin m) K} (hg0 : ∀ i k, g0 i k = PowerSeries.constantCoeff (g i k : PowerSeries K)) :
    originMatricesKey φ t r ρ (|C| ^ 2 * A) V q g0 := by
  classical
  obtain ⟨S, hS⟩ := T2_ring (K := K) hr hρ0
  let l : S →+* TT K1 r := ((restrictToLine₂ φ t).comp S.subtype).codRestrict (TT K1 r) fun x =>
    mem_tateAlgebra_of_convergent hr (convergent_restrictToLine hφ hr.le hρ ((hS _).1 x.2))
  have hl : ∀ x : S, (l x : PowerSeries K1) = restrictToLine₂ φ t x := fun x => rfl
  have hln : ∀ x : S, g1 r (l x : PowerSeries K1) = g2 r ρ (x : IteratedPowerSeries K) := fun x =>
    gaussNorm_restrictToLine hφ hG hr hρ0 hρ ((hS _).1 x.2)
  have hl0 : ∀ x : S, (x : IteratedPowerSeries K) ≠ 0 → l x ≠ 0 := fun x hx h0 => by
    have h1 := hln x
    rw [h0] at h1
    exact hx ((g2_eq_zero hr hρ0 ((hS _).1 x.2)).1 (h1.symm.trans (multUltrametricNorm_lineGaussNorm hr).zero))
  let cS : TT K ρ →+* S := ((PowerSeries.C (R := PowerSeries K)).comp (TT K ρ).subtype).codRestrict S fun x =>
    (hS _).2 ((T2_C hr hρ0 _).1.2 (conv_coe_tateAlgebra hρ0 x))
  let iS : S →+* S := ((io2 (K := K)).comp S.subtype).codRestrict S fun x =>
    (hS _).2 ((twoVarTate_planeInvolution_iff_and_gaussNorm _).1.2 ((hS _).1 x.2))
  have hli : ∀ x : S, l (iS x) = tateNegVariable hr (l x) := fun x => Subtype.ext (restrictToLine₂_io2 φ t x)
  let VS : Matrix (Fin m) (Fin m) S := Matrix.of fun i k => ⟨V i k, (hS _).2 (hV i k)⟩
  let qS : S := ⟨q, (hS _).2 hq⟩
  let GS : Matrix (Fin m) (Fin m) S := VSᵀ * g.map cS * VS.map iS
  have hGS : GS.map S.subtype = Gr := by
    rw [hGr, Matrix.map_mul, Matrix.map_mul]
    rfl
  have hGl : (VS.map l)ᵀ * g.map (l.comp cS) * (VS.map l).map (tateNegVariable hr) = GS.map l := by
    rw [Matrix.map_mul, Matrix.map_mul]
    congr 1
    ext1 i j
    exact (hli _).symm
  have hdS : (VS.map l).det ≠ 0 := by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
    refine hl0 _ ?_
    have h1 := S.subtype.map_det VS
    rw [Subring.subtype_apply] at h1
    rw [h1]
    exact hd
  have hqS : l qS ≠ 0 := hl0 qS hq0
  have hn := multUltrametricNorm_lineGaussNorm (L := K1) hr
  obtain ⟨G, Gi, hGG, hP, hQ⟩ := exists_basis_adjugate_norm_le hn hL hdS hqS
  have hgi : (g⁻¹).map (l.comp cS) * g.map (l.comp cS) = 1 := by
    rw [← Matrix.map_mul, Matrix.nonsing_inv_mul g hg, Matrix.map_one _ (map_zero _) (map_one _)]
  have hH := norm_gram_inverse_apply_le hn (tateNegVariable hr) (tateNegVariable_n hr) hdS hqS hgi hA (abs_nonneg C) (fun i k => by
    rw [hGl, ← RingHom.mapMatrix_apply, ← RingHom.map_det, ← RingHom.map_adjugate, RingHom.mapMatrix_apply,
      Matrix.map_apply]
    simp only [hln]
    have h1 := S.subtype.map_det GS
    have h2 := congrFun (congrFun (S.subtype.map_adjugate GS) i) k
    rw [RingHom.mapMatrix_apply, hGS] at h1
    rw [RingHom.mapMatrix_apply, RingHom.mapMatrix_apply, hGS, Matrix.map_apply] at h2
    rw [Subring.subtype_apply] at h1 h2
    rw [h1, h2]
    exact hb i k) hQ
  refine ⟨G.map (tateConstantCoeff r), G.map fun x => PowerSeries.coeff 1 (x : PowerSeries K1),
    (Gi.map (tateNegVariable hr) * (g⁻¹).map (l.comp cS) * Giᵀ).map (tateConstantCoeff r),
    fun i j => (tateConstantCoeff_le hr _).trans (hH i j), ?_, fun u B hB hu hVu j => ?_⟩
  · have h1 : g0.map φ = (g.map (l.comp cS)).map (tateConstantCoeff r) := by
      ext i k
      change φ (g0 i k) = PowerSeries.constantCoeff (restrictToLine₂ φ t (PowerSeries.C (g i k : PowerSeries K)))
      rw [constantCoeff_restrictToLine, hg0]
      simp [co]
    rw [h1]
    exact gram_inverse_map_mul_eq_one (tateConstantCoeff r) (tateNegVariable hr) (tateConstantCoeff_tateNegVariable hr) hGG hgi
  · let uS : Fin m → S := fun k => ⟨u k, (hS _).2 (hu k)⟩
    have h1 := norm_sum_mul_le_of_adjugate_bound hn hdS hqS hP hB (fun k => l (uS k)) (fun k => by
      have h2 : ∑ i, (VS.map l) i k * l (uS i) = l (∑ i, VS i k * uS i) := by
        simp only [map_sum, map_mul, Matrix.map_apply]
      rw [h2]
      simp only [hln]
      have h3 : ((∑ i, VS i k * uS i : S) : IteratedPowerSeries K) = ∑ i, V i k * u i := by
        rw [AddSubmonoidClass.coe_finsetSum]
        rfl
      rw [h3]
      exact hVu k) j
    have h4 : ((∑ k, G k j * l (uS k) : TT K1 r) : PowerSeries K1) =
        ∑ k, (G k j : PowerSeries K1) * restrictToLine₂ φ t (u k) := by
      rw [AddSubmonoidClass.coe_finsetSum]
      rfl
    have h5 := fun i => (g1_le hr (conv_coe_tateAlgebra hr (∑ k, G k j * l (uS k))) i).trans h1
    constructor
    · have h6 := h5 0
      rw [h4, pow_zero, mul_one, PowerSeries.coeff_zero_eq_constantCoeff_apply] at h6
      simp only [map_sum, map_mul, constantCoeff_restrictToLine] at h6
      exact h6
    · have h6 := h5 1
      rw [h4, pow_one, map_sum] at h6
      refine le_of_eq_of_le ?_ h6
      congr 2
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_succ]
      simp [coeff_one_restrictToLine, constantCoeff_restrictToLine, tateConstantCoeff]

end
end AbsoluteGrothendieck.ConstantClassPlane.Line
