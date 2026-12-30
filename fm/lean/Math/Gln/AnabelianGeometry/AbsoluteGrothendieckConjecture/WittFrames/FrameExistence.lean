import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WittFrames.IntegralWittVectors.FrameChange

namespace AbsoluteGrothendieck.WittFrames.FrameExistence₃
noncomputable section
open WittVector AbsoluteGrothendieck.WittFrames.IntegralWittVectors
variable {p : ℕ} [Fact p.Prime]

theorem exists_big (hC : CoefficientProperties) (hH : HahnSeriesFieldExistence) (hA : SphericallyCompleteAlgClosedCriterion) (hE : ExtensionStatement) (p : ℕ) [Fact p.Prime]
    (E : Type) [NormedField E] [IsUltrametricDist E] [CompleteSpace E] [IsAlgClosed E] [CharP E p] :
    ∃ (K : Type) (_ : NormedField K) (j : E →+* K), Big K ∧ Iso j ∧ ResOnto j := by
  obtain ⟨k, hk1, hk2, hk3⟩ := hC p E
  obtain ⟨K, iK, u, cp, sp, fu, ι, h1, h2⟩ := hH k
  have hB : Big K := ⟨u, cp, hA k K ι sp fu h1 h2, sp, fu⟩
  have one : ∀ {L : Type} [NormedField L] (φ : k →+* L), (∀ a : k, ‖φ a‖ ≤ 1) → ∀ a : k, a ≠ 0 → ‖φ a‖ = 1 := by
    intro L _ φ hφ a ha
    have h3 : ‖φ a‖ * ‖φ a⁻¹‖ = 1 := by rw [← norm_mul, ← map_mul, mul_inv_cancel₀ ha, map_one, norm_one]
    nlinarith [hφ a, hφ a⁻¹, norm_nonneg (φ a), norm_nonneg (φ a⁻¹)]
  obtain ⟨j, hj, hjG⟩ := hE E K (k.subtype.prod ι).range hB
    (by
      rintro _ ⟨a, rfl⟩
      by_cases ha : a = 0
      · subst ha; simp
      · exact (one k.subtype (fun b => hk2 b b.2) a ha).trans (one ι h1 a ha).symm)
    (fun y hy => by
      obtain ⟨a, ha⟩ := hk3 y hy
      exact ⟨_, ⟨a, rfl⟩, ha⟩)
  refine ⟨K, inferInstance, j, hB, hj, fun y hy => ?_⟩
  obtain ⟨a, ha⟩ := h2 y hy
  exact ⟨a, by rw [show j a = ι a from hjG _ ⟨a, rfl⟩]; exact ha⟩

section
variable {E K : Type} [NormedField E] [NormedField K] {j : E →+* K} {h : ℕ}

theorem isIntegralWittMatrix_map_iff (hj : Iso j) (M : Matrix (Fin h) (Fin h) (WittVector p E)) :
    IsIntegralWittMatrix p (M.map (WittVector.map j)) ↔ IsIntegralWittMatrix p M := by
  simp only [IsIntegralWittMatrix, Matrix.map_apply, map_coeff, hj _]

theorem map_smul_w (c : WittVector p E) (M : Matrix (Fin h) (Fin h) (WittVector p E)) :
    (c • M).map (WittVector.map j) = WittVector.map j c • M.map (WittVector.map j) :=
  Matrix.ext fun a b => by simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul]

theorem map_frob_m [CharP E p] [CharP K p] (M : Matrix (Fin h) (Fin h) (WittVector p E)) :
    (M.map (WittVector.map j)).map frobenius = (M.map frobenius).map (WittVector.map j) :=
  Matrix.ext fun a b => (map_frob j (M a b)).symm

theorem sys_map [CharP E p] [CharP K p] (hj : Iso j) {μ : ℕ → WittVector p E} {ξ : WittVector p E}
    {g gi : ℕ → Matrix (Fin h) (Fin h) (WittVector p E)} (S : Sys p μ ξ g gi) :
    Sys p (fun l : ℕ => WittVector.map j (μ l)) (WittVector.map j ξ)
      (fun l : ℕ => (g l).map (WittVector.map j)) (fun l : ℕ => (gi l).map (WittVector.map j)) where
  mu_int := fun l n => by rw [map_coeff, hj]; exact S.mu_int l n
  mu_ne := fun l => by rw [map_coeff]; exact (map_ne_zero j).2 (S.mu_ne l)
  mu_lim := by simpa only [map_coeff, hj _] using S.mu_lim
  xi := fun n => by
    rw [← map_natCast (WittVector.map j) p, ← map_sub, map_coeff, hj]; exact S.xi n
  mu_frob := fun l => by rw [← map_frob, S.mu_frob]
  inv := fun l => by rw [← Matrix.map_mul, S.inv, Matrix.map_one _ (map_zero _) (map_one _)]
  le := fun a b hab => by
    rw [← Matrix.map_mul, ← Matrix.map_mul, ← map_smul_w, isIntegralWittMatrix_map_iff hj, isIntegralWittMatrix_map_iff hj]; exact S.le a b hab
  fr := fun l => by
    rw [map_frob_m, map_frob_m, ← Matrix.map_mul, ← Matrix.map_mul, ← map_smul_w, isIntegralWittMatrix_map_iff hj, isIntegralWittMatrix_map_iff hj]
    exact S.fr l

theorem fr_of_map (hj : Iso j) {gi : ℕ → Matrix (Fin h) (Fin h) (WittVector p E)}
    {e : Matrix (Fin h) (Fin h) (WittVector p E)}
    (H : Fr p (fun l : ℕ => (gi l).map (WittVector.map j)) (e.map (WittVector.map j))) : Fr p gi e := by
  refine ⟨fun l => ?_, H.2.congr fun l => ?_⟩
  · have := H.1 l
    rwa [← Matrix.map_mul, isIntegralWittMatrix_map_iff hj] at this
  · rw [← Matrix.map_mul, ← RingHom.mapMatrix_apply, ← RingHom.map_det, map_coeff, hj]
end

theorem as_frame (p : ℕ) [Fact p.Prime] (hC : CoefficientProperties) (hH : HahnSeriesFieldExistence) (hA : SphericallyCompleteAlgClosedCriterion) (hE : ExtensionStatement)
    (hK : FrameOverBigField p) (hF : FrameDescent p) : FrameExistence p := by
  intro E _ _ _ _ _ h μ ξ g gi h1 h2 h3 h4 h5 _ h7 h8 h9
  have S : Sys p μ ξ g gi := ⟨h1, h2, h3, h4, h5, h7, h8, h9⟩
  obtain ⟨K, iK, j, hB, hj, hR⟩ := exists_big hC hH hA hE p E
  have : CharP K p := charP_of_injective_ringHom j.injective p
  obtain ⟨f, hf⟩ := hK K h _ _ _ _ hB (sys_map hj S)
  obtain ⟨e, he⟩ := hF E K j h _ _ _ _ f hB hR (sys_map hj S)
    (fun i hi l => Matrix.ext fun a b => by
      ext n
      simp only [Matrix.map_apply, map_coeff, hi.2]) hf
  have he' := fr_of_map hj he
  obtain ⟨fi, a1, a2, a3, -, -⟩ := vertexKernelSecondStep_holds₄ p E h μ ξ g gi e S he'
  exact ⟨e, fi, a1, fun l => ⟨he'.1 l, a2 l⟩, a3⟩

end
end AbsoluteGrothendieck.WittFrames.FrameExistence₃
