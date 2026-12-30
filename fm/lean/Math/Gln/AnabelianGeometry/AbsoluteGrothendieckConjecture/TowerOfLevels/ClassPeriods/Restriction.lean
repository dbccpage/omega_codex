import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerOfLevels.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AbelRelationChowForm.DerivationBoundReduction.Orbits
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFieldsAbelConverse.GaloisRestriction.ArithmeticFormsBasic

namespace AbsoluteGrothendieck.W77.ClassPeriods
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0
  AbsoluteGrothendieck.CrossedProductTowers Filter Topology Matrix
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem gHom_restrict_and_hy_eq (hI : In p) {g g' : ℕ} (G : GaussField₂ p g) (G' : GaussField₂ p g') (ι : Fin g → Fin g') (hι : Function.Injective ι)
    (φ : G.CC →+* G'.CC) (hn : ∀ a, ‖φ a‖ = ‖a‖) (hio : ∀ a, φ (G.io a) = G'.io a)
    (hθ : ∀ j, φ (G.θ j) = G'.θ (ι j)) : ∃ π : G'.De →* G.De, (∀ τ a, φ ((π τ).1 a) = τ.1 (φ a)) ∧
      (∀ W : Subgroup G.De, G.HoldsOnOpenGaussSubgroup (· ∈ W) → G'.HoldsOnOpenGaussSubgroup (· ∈ W.comap π) ∧ (W.comap π).index ≤ W.index) ∧
      ∀ (h : ℕ) (P : G.De → Fin h → ℤ_[p]), G.IsContinuousHomOnOpenSubgroup P → G'.IsContinuousHomOnOpenSubgroup (fun τ => P (π τ)) ∧
        ∀ i b, G'.hy (fun τ => P (π τ)) i (ι b) = φ (G.hy P i b) := by
  have H := fun h => hI.hyN g g' h G G' 1 (fun l k => if l = ι k then 1 else 0) φ hn
    (fun a => (hio a).trans (congrArg G'.io (one_smul (padicAbsGaloisGroup p) a).symm))
    fun k => by rw [hθ, Finset.sum_eq_single (ι k) (fun l _ hl => by simp [hl]) (by simp)]; simp
  obtain ⟨π, hπ⟩ := (H 0).1
  have hmul : ∀ τ τ', π (τ * τ') = π τ * π τ' := fun τ τ' => Subtype.ext (RingEquiv.ext fun a => φ.injective (by
    change _ = φ ((π τ).1 ((π τ').1 a))
    rw [hπ, hπ, hπ]; rfl))
  refine ⟨MonoidHom.mk' π hmul, hπ, fun W hW => ⟨PointsSpecialisationsForms.Xr.gaussField_ev_comap G G' φ
    (PointsSpecialisationsForms.Xr.map_mem_FF_of_isometric G G' ⟨ι, hι⟩ φ hn hio hθ) π hπ hW, ?_⟩, fun h P hP => ⟨((H h).2 π hπ P hP).1, fun i b => ?_⟩⟩
  · rw [Subgroup.index_comap]
    exact (Subgroup.relIndex_le_of_le_right le_top (by
      rw [Subgroup.relIndex_top_right]; exact (hI.fld.1 g G W hW).1)).trans (by rw [Subgroup.relIndex_top_right])
  · have h1 := ((H h).2 π hπ P hP).2 i (ι b)
    have h2 : chi p 1 = 1 := by simp [chi]
    rw [h2, map_one, one_mul, Finset.sum_eq_single b (fun k _ hk => by simp [hι.eq_iff, Ne.symm hk]) (by simp)] at h1
    simpa using h1

theorem norm_hy_le_of_pow_dvd (hI : In p) {g h : ℕ} (G : GaussField₂ p g) (W : Subgroup G.De) (P : G.De → Fin h → ℤ_[p]) (k N : ℕ)
    (hN : 0 < N) (hW : G.HoldsOnOpenGaussSubgroup (· ∈ W)) (hP : G.IsContinuousHomOnOpenSubgroup P) (ha : ∀ σ ∈ W, ∀ τ ∈ W, P (σ * τ) = P σ + P τ)
    (hd : ∀ σ ∈ W, ∀ i, (p : ℤ_[p]) ^ k ∣ (N : ℤ_[p]) * P σ i) (i : Fin h) (l : Fin g) :
    ‖G.hy P i l‖ ≤ (p : ℝ) ^ (9 * ((W.index : ℝ) - 1) - k + N) := by
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hp0 : (0 : ℝ) < p := by linarith
  let π : (Fin h → ℤ_[p]) →ₗ[ℤ_[p]] (Fin h → ℤ_[p]) := (N : ℤ_[p]) • LinearMap.id
  have hl := ((hI.hy g h G).2.1 P hP).2.2.2.1 h π
  have h1 := hI.fld.2 g h G W _ k hW hl.1 (fun σ hσ τ hτ => by simp only [ha σ hσ τ hτ, map_add])
    (fun σ hσ i => hd σ hσ i) i l
  have h2 : G.hy (fun σ => π (P σ)) i l = G.zp (N : ℤ_[p]) * G.hy P i l := by
    rw [hl.2, Finset.sum_eq_single i (fun k _ hk => by simp [π, Ne.symm hk]) (by simp)]
    simp [π]
  have h3 : (p : ℝ) ^ (-(N : ℝ)) ≤ ‖G.zp (N : ℤ_[p])‖ := by
    have e : ‖G.zp (N : ℤ_[p])‖ = ‖((N : ℤ) : ℤ_[p])‖ := by
      rw [GaussField₂.zp, RingHom.comp_apply, G.io_norm, GaussFieldAbelConverse.GaloisRestriction.norm_zc₂, Int.cast_natCast]
    rw [e, Real.rpow_neg hp0.le, Real.rpow_natCast, ← zpow_natCast, ← _root_.zpow_neg]
    by_contra hc
    have h4 := PadicInt.norm_int_le_pow_iff_dvd.1 (not_le.1 hc).le
    have h5 : p ^ N ∣ N := by exact_mod_cast h4
    exact absurd (Nat.le_of_dvd hN h5) (not_le.2 (Nat.lt_pow_self (Fact.out : p.Prime).one_lt))
  rw [h2, norm_mul] at h1
  have h6 := (mul_le_mul_of_nonneg_right h3 (norm_nonneg (G.hy P i l))).trans h1
  rw [Real.rpow_neg hp0.le, inv_mul_le_iff₀ (by positivity), ← Real.rpow_add hp0] at h6
  rwa [add_comm]

end
end AbsoluteGrothendieck.W77.ClassPeriods
