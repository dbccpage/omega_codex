import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ConstantClasses.InvariantFrame.HorizontalCycles

namespace AbsoluteGrothendieck.ConstantClassPlane.InvariantFrame
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.ConstantClassPlane.BoundedCocycles Matrix PowerSeries
noncomputable section

variable {p : ℕ} [Fact p.Prime] {h R : ℕ} (D : PlaneClassData p h R) {n n' : ℕ} {CE : ℝ}

def tateMatrixToSeries {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] {ρ : ℝ} {m : ℕ}
    (G : Matrix (Fin m) (Fin m) (TT K ρ)) : Matrix (Fin m) (Fin m) (PowerSeries K) := G.map (TT K ρ).subtype

theorem restrictYZero_seriesCombination {K : Type} [NontriviallyNormedField K] {m : ℕ} (e : Fin m → Fin R → IteratedPowerSeries K)
    (G : Matrix (Fin m) (Fin m) (PowerSeries K)) (i : Fin m) :
    (fun r => restrictYZero (ivC e G i r)) = ∑ l, constantCoeff (G l i) • fun r => restrictYZero (e l r) := by
  funext r
  simp [ivC, restrictYZero, PowerSeries.smul_eq_C_mul]

theorem frame_change_of_isUnit_det₃ {e : Fin D.m → Fin R → IteratedPowerSeries D.K} {g : Matrix (Fin D.m) (Fin D.m) (TT D.K (D.ρ n))}
    (hF : D.Frame n n' ⊤ CE e g) (G : Matrix (Fin D.m) (Fin D.m) (TT D.K (D.ρ n))) (hG : IsUnit G.det) :
    D.Frame n n' ⊤ CE (ivC e (tateMatrixToSeries G)) (Gᵀ * g * G.map (tateAlgebraNegVariable _ _)) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hF
  refine ⟨fun i => ⟨hor_sum_C_smul₂ D (fun l => (h1 l).1) (fun l => G l i), ?_⟩, ?_, ?_, fun i k => ?_, ?_⟩
  · rw [restrictYZero_seriesCombination]
    exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (h1 l).2
  · rw [show (fun i => fun r => restrictYZero (ivC e (tateMatrixToSeries G) i r)) = _ from funext (restrictYZero_seriesCombination e (tateMatrixToSeries G))]
    rw [Fintype.linearIndependent_iff] at h2 ⊢
    intro a ha
    have hd : ((tateMatrixToSeries G).map constantCoeff).det ≠ 0 := by
      have := (hG.map ((constantCoeff (R := D.K)).comp (TT D.K (D.ρ n)).subtype)).ne_zero
      rwa [RingHom.map_det] at this
    have h0 : (tateMatrixToSeries G).map constantCoeff *ᵥ a = 0 := by
      funext l
      refine h2 _ ?_ l
      rw [← ha]
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Finset.sum_smul, Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by rw [mul_comm]
    exact congrFun (Matrix.eq_zero_of_mulVec_eq_zero hd h0)
  · rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
    refine (hG.mul h3).mul ?_
    have := hG.map (tateAlgebraNegVariable D.K (D.ρ n))
    rwa [RingHom.map_det] at this
  · have e1 : ∀ f : TT D.K (D.ρ n), ((tateAlgebraNegVariable D.K (D.ρ n) f : TT D.K (D.ρ n)) : PowerSeries D.K) =
        rescale (-1 : D.K) (f : PowerSeries D.K) := fun _ => rfl
    simp only [ivC, b_left, b_right, h4, io2_C, Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply,
      AddSubmonoidClass.coe_finsetSum, Subring.coe_mul, e1, map_sum, map_mul, Finset.mul_sum, Finset.sum_mul,
      tateMatrixToSeries, Subring.subtype_apply]
    first
      | exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      | (rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring)
  · intro η hη hd
    obtain ⟨μ, hμ1, hμ2, hμ3⟩ := h5 η hη hd
    have e1 : ivC (ivC e (tateMatrixToSeries G)) (tateMatrixToSeries G⁻¹) = e := by
      rw [seriesCombination_mul, tateMatrixToSeries, tateMatrixToSeries, ← Matrix.map_mul, Matrix.mul_nonsing_inv _ hG,
        Matrix.map_one _ (map_zero _) (map_one _), seriesCombination_one]
    have e2 : ∑ k, (∑ l, μ l * C ((G⁻¹ k l : TT D.K (D.ρ n)) : PowerSeries D.K)) • ivC e (tateMatrixToSeries G) k =
        ∑ l, μ l • e l := by
      conv_rhs => rw [← e1]
      generalize ivC e (tateMatrixToSeries G) = e'
      simp only [ivC, Finset.sum_smul, Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]; rfl
    refine ⟨_, fun k => levelRing_top_sum D Finset.univ fun l => levelRing_top_mul D (hμ1 l) (levelRing_top_C D (G⁻¹ k l)), fun i => ?_, ?_⟩
    · rw [e2]; simp only [ivC, b_left, hμ2]
    · rw [e2]; exact hμ3

theorem exists_isUnit_det_of_subring_le {A : Type} [CommRing A] {S S' : Subring A} (hle : S ≤ S') {m : ℕ} (g : Matrix (Fin m) (Fin m) S)
    (hg : IsUnit g.det) : ∃ g' : Matrix (Fin m) (Fin m) S', IsUnit g'.det ∧ ∀ i k, (g' i k : A) = g i k := by
  refine ⟨g.map (Subring.inclusion hle), ?_, fun _ _ => rfl⟩
  have := hg.map (Subring.inclusion hle)
  rwa [RingHom.map_det] at this

theorem frame_of_frame_add_level {j : ℕ} {e : Fin D.m → Fin R → IteratedPowerSeries D.K}
    {g : Matrix (Fin D.m) (Fin D.m) (TT D.K (D.ρ (n + j)))} (hF : D.Frame (n + j) n' ⊤ CE e g) :
    ∃ g', D.Frame n n' ⊤ (CE * (p : ℝ) ^ j) e g' := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hF
  have hn : n ≤ n + j := Nat.le_add_right _ _
  have hρ : D.ρ n ≤ D.ρ (n + j) := by
    unfold PB.ρ
    exact pow_le_pow_right₀ (by exact_mod_cast (Fact.out : p.Prime).one_le) hn
  obtain ⟨g', hg1, hg2⟩ := exists_isUnit_det_of_subring_le (invariantFrame_TT_le (D.toPB.ρ_pos n) hρ) g h3
  refine ⟨g', fun i => ⟨⟨fun r => (D.toPB.A_mono hn ((h1 i).1.1 r)).1, (h1 i).1.2⟩, (h1 i).2⟩, h2, hg1,
    fun i k => ?_, ?_⟩
  · rw [hg2, h4]
  · intro η hη hd
    obtain ⟨μ, hμ1, hμ2, hμ3⟩ := h5 η hη hd
    refine ⟨μ, fun k => (D.toPB.A_mono hn (hμ1 k)).1, hμ2, fun r => ?_⟩
    have hA : D.A (n + j) ⊤ ((∑ k, μ k • e k) r) := by
      rw [Finset.sum_apply]; exact levelRing_top_sum D _ fun k => levelRing_top_mul D (hμ1 k) ((h1 k).1.1 r)
    refine (D.toPB.A_mono hn hA).2.2.trans ((hμ3 r).trans (le_of_eq ?_))
    ring

theorem frame_F {e : Fin D.m → Fin R → IteratedPowerSeries D.K} {g : Matrix (Fin D.m) (Fin D.m) (TT D.K (D.ρ n))}
    (hF : D.Frame n n' ⊤ CE e g) (hs : ∀ σ i, D.star σ (e i) = e i) : D.Frame n n' D.F CE e g := by
  obtain ⟨h1, h2⟩ := hF
  refine ⟨fun i => ⟨⟨fun r => D.toPB.levelRing_of_fixed_by_delta ((h1 i).1.1 r) fun σ hσ => ?_, (h1 i).1.2⟩, (h1 i).2⟩, h2⟩
  have := hs σ i
  rw [star_eq_a2_of_mem_De D hσ] at this
  exact congrFun this r

end
end AbsoluteGrothendieck.ConstantClassPlane.InvariantFrame
