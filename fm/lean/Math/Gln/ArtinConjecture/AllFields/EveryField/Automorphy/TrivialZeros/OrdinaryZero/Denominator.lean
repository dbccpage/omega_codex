import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.TrivialZeros.OrdinaryZero.BanachPoints
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.Continuation.Rules
noncomputable section
namespace ArtinAllFields.EF.LocalAtP.TrivialZeros₂.OrdinaryZero
open ArtinSoluble ArtinSoluble.L ArtinSoluble.CA IsLocalRing Iwasawa Filter _root_.ArtinAllFields.EF.An
open ArtinSoluble.L.Loc (Z2)
open scoped MC
open MC (𝕆)
variable {p : ℕ} [hp : Fact p.Prime] {W R R' C : Type} [CommRing W] [IsDomain W] [IsPrincipalIdealRing W] [CommRing R] [IsCNL R] [Algebra (Z2 p) R]
  [NormedField C] [NormedAlgebra ℂ_[p] C] (e : W →+* C) (inj : Function.Injective e) (bdd : ∃ M, ∀ w, ‖e w‖ ≤ M) (i : W →+* R)
  (z2 : ∀ z : Z2 p, ∃ b, e b = algebraMap ℂ_[p] C (z : PadicAlgCl p) ∧ i b = algebraMap _ R z) {a : R} (reg : IsRegular a)
include inj bdd z2 reg

theorem exists_cover (x : BanachAlgebraPoint p R C) (fit : ∀ w, x.baseRingHom₂ (i w) = algebraMap _ _ (e w)) :
    ∃ (y : BanachAlgebraPoint p R C) (r : y.A →A[C] x.A), (∀ w, y.baseRingHom₂ (i w) = algebraMap _ _ (e w)) ∧ (∀ b, r (y.ι b) = x.ι b) ∧ Topology.IsClosedEmbedding (y.baseRingHom₂ a * ·) := by
  let _ : NontriviallyNormedField C := ⟨(NormedField.exists_one_lt_norm ℂ_[p]).elim fun c h => ⟨algebraMap _ _ c, by rwa [norm_algebraMap']⟩⟩
  have : IsUltrametricDist C := .of_normedAlgebra ℂ_[p]
  have np : ‖e p‖ = (p : ℝ)⁻¹ := by
    rw [map_natCast, ← map_natCast (algebraMap ℂ_[p] C), norm_algebraMap', ← map_natCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap', Padic.norm_p]
  have pos : 0 < (p : ℝ)⁻¹ := by simpa using hp.1.pos
  have lt : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by simpa using hp.1.one_lt)
  obtain ⟨M, ρ, p0, p1, bd⟩ := x.pt.point
  obtain ⟨k, hk, ne⟩ := ((((tendsto_pow_atTop_nhds_zero_of_lt_one p0 p1).const_mul M).eventually_le_const ((mul_zero M).trans_lt pos)).and (eventually_gt_atTop 0)).exists
  obtain ⟨X, j, s, sc, le, eq, cl⟩ := exists_nbhd e inj (fun w => not_lt.1 fun l => by
      obtain ⟨M, h⟩ := bdd
      obtain ⟨m, l⟩ := pow_unbounded_of_one_lt M l
      exact l.not_ge (by simpa using h (w ^ m))) (norm_pos_iff.1 (pos.trans_eq np.symm)) (np.trans_lt lt) ((algebraMap R (𝕆 R)).comp i) x.ι
    fit (M := M) (fun y => by simpa using bd 0 y) (a := algebraMap R _ a)
    (mem_nonZeroDivisors_iff_left.2 fun y z => Module.Flat.isSMulRegular_of_isRegular (M := 𝕆 R) reg (by simpa [Algebra.smul_def] using z))
    (maximalIdeal _ ^ k) fun y m => ((bd k y m).trans hk).trans np.ge
  let _ := NormedAlgebra.restrictScalars ℂ_[p] C X.X
  have : IsScalarTower ℂ_[p] C X.X := .of_algebraMap_eq' rfl
  refine ⟨⟨X.X, j, ?_, fun z => ?_⟩, s, sc, eq, cl⟩
  · obtain ⟨t, t0, t1, ht⟩ : ∃ t : ℝ, 0 < t ∧ t < 1 ∧ t ^ k = (p : ℝ)⁻¹ :=
      ⟨_, Real.rpow_pos_of_pos pos (k : ℝ)⁻¹, Real.rpow_lt_one pos.le lt (by positivity), Real.rpow_inv_natCast_pow pos.le ne.ne'⟩
    refine ⟨(t ^ k)⁻¹, t, t0.le, t1, fun m y h => (le (m / k) y ?_).trans ?_⟩
    · rw [← pow_mul]; exact Ideal.pow_le_pow_right (Nat.mul_div_le ..) h
    rw [np, ← ht, le_inv_mul_iff₀ (by positivity), ← pow_succ', ← pow_mul]
    exact pow_le_pow_of_le_one t0.le t1.le (Nat.lt_mul_div_succ _ ne).le
  obtain ⟨b, u, v⟩ := z2 z
  exact ((congrArg (fun r => j (algebraMap R _ r)) v).symm.trans (sc b)).trans (congrArg _ u)

variable [Fact (7 ≤ p)] [PComplete p R] [NormedAlgebra (PadicAlgCl p) C] [IsScalarTower (PadicAlgCl p) ℂ_[p] C] [CompleteSpace C]
  [CommRing R'] [IsCNL R'] [Algebra (Z2 p) R'] [PComplete p R']

theorem drop {N} [NeZero N] {𝔈} {K : PField p} [FiniteDimensional ℚ_[p] K] {𝒯 : An.Torus K} {F : L.Loc.Model 𝔈 K} {s b ω Θ} {h : Fin N → ℤ} (anti : StrictAnti h)
    (hb : ∀ i, 1 ≤ h i + b) (ε : 𝒯.Ext F s (ref R h) Θ) (Z : Set (Chars 𝒯.G C)) (hZ : Z ⊆ 𝒯.dom C s b)
    (H : ∀ x : BanachAlgebraPoint p R C, (∀ w, x.baseRingHom₂ (i w) = algebraMap _ _ (e w)) → ∃ f, 𝒯.Continues F s b (ref R h) ω (a • Θ) x f ∧ ∀ χ ∈ Z, f χ = 0)
    (j : R →+* R') [IsLocalHom j] (hj : ∀ z : Z2 p, j (algebraMap _ R z) = algebraMap _ R' z) (x : BanachAlgebraPoint p R' C) (fit : ∀ w, x.baseRingHom₂ (j (i w)) = algebraMap _ _ (e w)) :
    ∃ f, 𝒯.Continues F s b (ref R' h) (ω.map j) (MC.measureRingMap j Θ) x f ∧ ∀ χ ∈ Z, f χ = 0 := by
  have al r : x.ι (MC.𝕆.map j (algebraMap R _ r)) = x.baseRingHom₂ (j r) := by rw [← MC.𝕆.of_C, MC.𝕆.map_of, PowerSeries.map_C, MC.𝕆.of_C]; rfl
  obtain ⟨M, ρ, p0, p1, bd⟩ := x.pt.point
  obtain ⟨y, r, fy, eq, cl⟩ := exists_cover e inj bdd i z2 reg ⟨x.A, x.ι.comp (MC.𝕆.map j), ⟨M, ρ, p0, p1, fun k a m => bd k _
    (Ideal.le_comap_pow (MC.𝕆.map j) k (by rwa [maximalIdeal_comap]))⟩, fun z => (al _).trans ((congrArg _ (hj z)).trans (x.pt.z2 z))⟩ fun w => (al _).trans (fit w)
  obtain ⟨f, c, z⟩ := H y fy
  obtain ⟨g, c, q⟩ := c.of_smul rfl ε reg cl
  refine ⟨_, c.map anti hb j hj (x' := x) r eq, fun χ m => ?_⟩
  exact (congrArg r (cl.injective ((q χ (hZ m)).symm.trans ((z χ m).trans (mul_zero _).symm)))).trans (map_zero r)

end ArtinAllFields.EF.LocalAtP.TrivialZeros₂.OrdinaryZero
