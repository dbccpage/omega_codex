import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AbelRelationChowForm.AbelConverseConclusion.Statement

namespace AbsoluteGrothendieck.PointsSpecialisationsForms.Lr
open AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.L0 MvPolynomial
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem lr_mv_back {CC : Type} [Field CC] {n : ℕ} (f : ℂ_[p] →+* CC) {A B : Matrix (Fin n) (Fin n) ℂ_[p]}
    (hAB : A * B = 1) (U : Fin n → CC) : lr_mv f A (lr_mv f B U) = U := by
  change (A.map f).mulVec ((B.map f).mulVec U) = U
  rw [Matrix.mulVec_mulVec, ← Matrix.map_mul, hAB, Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mulVec]

theorem lr_ratio {CC : Type} [Field CC] {n : ℕ} (f : ℂ_[p] →+* CC) {A B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ_[p]}
    (hAB : A * B = 1) {U y : Fin (n + 1) → CC} (hU : U 0 = 1) {la : CC} (hy : y = la • lr_mv f B U) {b : Fin (n + 1)}
    (hb : y b ≠ 0) (i : Fin (n + 1)) : U i = (∑ l, f (A i l) * (y l / y b)) / ∑ l, f (A 0 l) * (y l / y b) := by
  have hla : la ≠ 0 := fun h => hb (by rw [hy, h, zero_smul]; rfl)
  have h : ∀ i, ∑ l, f (A i l) * (y l / y b) = la / y b * U i := fun i => by
    rw [← congrFun (lr_mv_back f hAB U) i, lr_mv, Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by rw [congrFun hy l, Pi.smul_apply, smul_eq_mul]; ring
  rw [h, h, hU, mul_one, mul_div_cancel_left₀ _ (div_ne_zero hla hb)]

theorem lr_last {X : Ctx p} {M : Mod X} (z : Pt M) (XX : Finset z.G.CC) (w : z.G.CC → Fin (M.d + 1) → z.G.CC)
    {δ : ℕ} (U : Fin δ → Fin (M.d + 1) → z.G.CC) (MU : Fin δ → z.G.CC)
    (A B : Matrix (Fin (M.d + 1)) (Fin (M.d + 1)) ℂ_[p]) (hAB : A * B = 1) (hBA : B * A = 1)
    (hU0 : ∀ a, U a 0 = 1)
    (hvis : ∀ y, z.IsVisible₂ y ↔ y ≠ 0 ∧ ∃ (a : Fin δ) (la : z.G.CC), y = la • lr_mv z.G.io B (U a))
    (hfrm : ∀ XX', z.Reps XX' → ∀ y j k, z.G.frm (z.c j) (fun i => z.etaAt XX' y i k) =
      lr_S XX (fun x => (z.m x : z.G.CC)) z.E w y j k)
    (h1 : ∀ a j k, lr_S XX (fun x => (z.m x : z.G.CC)) z.E w (lr_mv z.G.io B (U a)) j k =
      MU a * lr_mv z.G.io B (U a) j * lr_mv z.G.io B (U a) k)
    (hform : ∀ a, ∃ H G V W : MvPolynomial (Fin (M.d + 1)) ℂ_[p], ∀ a',
      (∀ P : MvPolynomial (Fin (M.d + 1)) ℂ_[p],
        MvPolynomial.aeval (U a) P = 0 ↔ MvPolynomial.aeval (U a') P = 0) →
      ∀ (L : Subfield z.G.CC) (x0 : z.G.CC) (F : Polynomial z.G.CC) (hL : GaussFieldAbelConverse.GenOver z.G.FF L x0 F)
        (D : Fin (M.d + 1) → z.G.CC → z.G.CC), isLogDerivations (z.G.ext hL) D →
        MvPolynomial.aeval (U a') V / MvPolynomial.aeval (U a') W ∈ L →
        ∀ i, MU a' * U a' i = MvPolynomial.aeval (U a') H / MvPolynomial.aeval (U a') G *
          ∑ l, z.G.io (A i l) * (z.G.θ l)⁻¹ *
            D l (MvPolynomial.aeval (U a') V / MvPolynomial.aeval (U a') W)) :
    ∀ y, z.IsVisible₂ y → ∀ XX, z.Reps XX → ∃ (g : Fin (M.d + 1) → L0.Rat p y) (v : L0.Rat p y),
        ∀ (φ : L0.Rat p y →ₐ[ℂ_[p]] z.G.CC) (y' : Fin (M.d + 1) → z.G.CC), z.IsVisible₂ y' →
        (∀ (j k : Fin (M.d + 1)) (r : L0.Rat p y), (r : z.G.CC) = y j / y k → φ r = y' j / y' k) →
        ∀ (L : Subfield z.G.CC) (x0 : z.G.CC) (F : Polynomial z.G.CC)
          (hL : GaussFieldAbelConverse.GenOver z.G.FF L x0 F) (D : Fin (M.d + 1) → z.G.CC → z.G.CC), isLogDerivations (z.G.ext hL) D →
          (∀ r, φ r ∈ L) → ∀ j k,
            z.G.frm (z.c j) (fun i => z.etaAt XX y' i k) * z.G.θ k = φ (g j) * D k (φ v) := by
  intro y hy XX' hXX'
  obtain ⟨hy0, a, la, hya⟩ := (hvis y).1 hy
  obtain ⟨H, G, V, W, hf⟩ := hform a
  obtain ⟨b, hb⟩ := Function.ne_iff.1 hy0
  let r : Fin (M.d + 1) → L0.Rat p y := fun l => ⟨y l / y b, IntermediateField.subset_adjoin _ _ ⟨l, b, rfl⟩⟩
  let u : Fin (M.d + 1) → L0.Rat p y := fun i =>
    (∑ l, algebraMap ℂ_[p] _ (A i l) * r l) / ∑ l, algebraMap ℂ_[p] _ (A 0 l) * r l
  have hu : ∀ (ψ : L0.Rat p y →ₐ[ℂ_[p]] z.G.CC) (y' : Fin (M.d + 1) → z.G.CC) (a' : Fin δ) (la' : z.G.CC),
      y' = la' • lr_mv z.G.io B (U a') → y' b ≠ 0 → (∀ l, ψ (r l) = y' l / y' b) → ∀ i, ψ (u i) = U a' i :=
    fun ψ y' a' la' e h0 hr i => by
      rw [lr_ratio z.G.io hAB (hU0 a') e h0 i]
      simp only [u, map_div₀, map_sum, map_mul, AlgHom.commutes, hr]
      rfl
  have hp : ∀ (ψ : L0.Rat p y →ₐ[ℂ_[p]] z.G.CC) (U' : Fin (M.d + 1) → z.G.CC), (∀ i, ψ (u i) = U' i) →
      ∀ P : MvPolynomial (Fin (M.d + 1)) ℂ_[p], ψ (aeval u P) = aeval U' P := fun ψ U' h P => by
    rw [← AlgHom.comp_apply, comp_aeval, funext h]
  refine ⟨fun j => (∑ m, algebraMap ℂ_[p] _ (B j m) * u m) * (aeval u H / aeval u G), aeval u V / aeval u W,
    fun φ y' hy' hφ L x0 F hL D hD hr j k => ?_⟩
  obtain ⟨hy0', a', la', hya'⟩ := (hvis y').1 hy'
  have hb' : y' b ≠ 0 := fun h => by
    have := hφ b b 1 (by rw [div_self hb]; rfl)
    rw [map_one, h, div_zero] at this
    exact one_ne_zero this
  have e1 := hu φ y' a' la' hya' hb' fun l => hφ l b _ rfl
  have e2 := hp φ _ e1
  have e3 := hp (L0.Rat p y).val _ (hu (L0.Rat p y).val y a la hya hb fun l => rfl)
  have e4 : φ (aeval u V / aeval u W) = aeval (U a') V / aeval (U a') W := by rw [map_div₀, e2, e2]
  have e5 := hf a' (fun P => by
    rw [← e2, ← e3, map_eq_zero φ, map_eq_zero (L0.Rat p y).val])
    L x0 F hL D hD (e4 ▸ hr _)
  have hθ : z.G.θ k ≠ 0 := fun h => by
    have := z.G.gauss (MvPolynomial.X k)
    rw [eval₂_X, mvPolynomialGaussNorm, support_X, Finset.sup_singleton, coeff_X, h] at this
    simp at this
  have e6 : MU a' * lr_mv z.G.io B (U a') k = aeval (U a') H / aeval (U a') G *
      ((z.G.θ k)⁻¹ * D k (aeval (U a') V / aeval (U a') W)) := by
    rw [← congrFun (lr_mv_back z.G.io hBA fun l => (z.G.θ l)⁻¹ * D l (aeval (U a') V / aeval (U a') W)) k,
      lr_mv, lr_mv, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [mul_left_comm, e5, mul_left_comm, lr_mv]
    simp only [mul_assoc]
  rw [hfrm XX' hXX', hya', lr_S_smul _ _ _ _ _ _ (fun h => hy0' (by rw [hya', h, zero_smul])), h1, e4, map_mul,
    map_div₀, e2, e2, map_sum, mul_right_comm (MU a'), e6]
  simp only [map_mul, AlgHom.commutes, e1]
  change _ = lr_mv z.G.io B (U a') j * _ * _
  field_simp

end
end AbsoluteGrothendieck.PointsSpecialisationsForms.Lr
