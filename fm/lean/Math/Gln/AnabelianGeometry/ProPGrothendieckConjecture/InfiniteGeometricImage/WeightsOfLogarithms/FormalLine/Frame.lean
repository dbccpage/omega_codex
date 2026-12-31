import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.WeightsOfLogarithms.FormalLine.Brackets

noncomputable section
namespace ProPGrothendieck.SO.F
open PowerSeries Matrix Filter Topology ProPGrothendieck.VirtuallySolubleAction ProPGrothendieck.IR
open ProPGrothendieck.SurfaceActionWeightCriterion (ClosedProPSurfaceGroup)
open ProPGrothendieck.SurfaceGroupOuterActions (IteratedDifference₂)
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open ProPGrothendieck.HyperbolicCurves (lg lw)
open scoped MvPowerSeries.WithPiTopology
variable {p : ℕ} [Fact p.Prime] {Y : ClosedProPSurfaceGroup p}
section
variable {K Z ι : Type} [Field K] [AddCommGroup Z] [Module K⟦X⟧ Z] [Fintype ι] [DecidableEq ι]
def ulB (κ : Z →ₗ[K⟦X⟧] ι → K⟦X⟧) (b : ι → Z) (η : Z) : Prop := (∀ j, κ (b j) = Pi.single j 1) ∧ κ η = 0 ∧ ∀ c, ∃ g : K⟦X⟧, c = ∑ j, κ c j • b j + g • η
variable {κ : Z →ₗ[K⟦X⟧] ι → K⟦X⟧} {b : ι → Z} {η : Z} (B : ulB κ b η)
include B
theorem coord_end_eq_mulVec_coord (E : Module.End K⟦X⟧ Z) (h : κ (E η) = 0) (c) : κ (E c) = (of fun i j => κ (E (b j)) i) *ᵥ κ c := by
  obtain ⟨g, e⟩ := B.2.2 c
  generalize κ c = v at e
  subst e
  simp only [map_add, map_sum, map_smul, h, smul_zero, add_zero]
  funext i; simp [mulVec, dotProduct, mul_comm]
theorem coord_semilinear_eq_mulVec_add_eulerOperator [Module K Z] {e : K} (T : Module.End K Z) (hT : ∀ (r : K⟦X⟧) c, T (r • c) = ulD e r • c + r • T c) (h : κ (T η) = 0) (c) :
    κ (T c) = (of fun i j => κ (T (b j)) i) *ᵥ κ c + ulD e ∘ κ c := by
  obtain ⟨g, o⟩ := B.2.2 c
  generalize κ c = v at o
  subst o
  simp only [map_add, map_sum, hT, map_smul, h, B.1, B.2.1, smul_zero, add_zero]
  funext i; simp [mulVec, dotProduct, mul_comm, Finset.sum_add_distrib, Pi.single_apply, add_comm]
end
theorem tendsto_rescale_exp_sub_one {a : ℕ → ℂ_[p]} {α : ℂ_[p]} (b : Tendsto (fun n : ℕ => ((p : ℂ_[p]) ^ n)⁻¹ * a n) atTop (𝓝 α)) :
    Tendsto (fun n : ℕ => ((p : ℂ_[p]) ^ n)⁻¹ • (rescale (a n) (exp ℂ_[p]) - 1)) atTop (𝓝 (α • X)) := powerSeries_tendsto_of_tendsto_coeff fun d => by
  rcases d with _ | d
  · simp [-coeff_zero_eq_constantCoeff]
  · convert (b.mul ((le_lim (p := p) (A := ℂ_[p]) b).pow d)).mul_const (coeff (d + 1) (exp ℂ_[p])) using 2
    · simp only [map_smul, map_sub, coeff_rescale, coeff_one, d.succ_ne_zero, if_false, smul_eq_mul]; ring
    · cases d <;> simp [coeff_X]
section
variable {U : Subgroup Y.Q} {Ψ : U →* ℂ_[p]⟦X⟧}
theorem Dl_lec_eq_zero_of_le_length (h : ∀ t, constantCoeff (Ψ t) = 1) (c : ContinuousTwistedCocycles Ψ) (d) (l : List Y.Q) (e : d + 2 ≤ l.length) (m : ∀ y ∈ l, y ∈ U) : IteratedDifference₂ l (lec c.1 d) = 0 := by
  obtain ⟨f, g, s, r, q⟩ : ∃ f g : ℂ_[p]⟦X⟧, X ^ (l.length - 1) ∣ f ∧ X ^ l.length ∣ g ∧ IteratedDifference₂ l (lec c.1 d) = lec (fun y => f + g * c.1 y) d := by
    clear e
    induction l with
    | nil => exact ⟨0, 1, by simp, by simp, by simp [IteratedDifference₂]⟩
    | cons u l ih =>
      obtain ⟨f, g, -, s, e⟩ := ih fun y a => m y (by simp [a])
      have u1 := m u (by simp)
      refine ⟨g * c.1 ⟨u, u1⟩, g * (Ψ ⟨u, u1⟩ - 1), s.mul_right _, by
        rw [List.length_cons, pow_succ]; exact mul_dvd_mul s (X_dvd_iff.2 (by simp [h])), (lex_ext _ (fun y => ?_) fun y v => ?_).symm⟩
      · simp only [IteratedDifference₂, e]
        simp only [lec]
        rw [show u * y = ↑(⟨u, u1⟩ * y : U) from rfl, lex_in, lex_in, ← map_sub, (mem_Zc_iff_continuous_cocycle.1 c.2).2]
        congr 1; ring
      · simp only [IteratedDifference₂, e]
        simp only [lec]
        rw [lex_out _ v, lex_out _ (mt (mul_mem_cancel_left u1).1 v), sub_zero]
  rw [q]
  exact lex_ext _ (fun y => (X_pow_dvd_iff.1 (dvd_add s (((pow_dvd_pow _ (Nat.sub_le _ 1)).trans r).mul_right _)) d (by omega)).symm) fun _ _ => rfl
theorem eq_mk_of_lec_eq {c : U → ℂ_[p]⟦X⟧} {F : ℕ → Y.Q → ℂ_[p]} (h : ∀ d, lec c d = F d) (y : U) : c y = mk fun d => F d y := PowerSeries.ext fun d => by rw [coeff_mk, ← h, lec, lex_in]
variable {I ι : Type} [Fintype I] [Fintype ι] [DecidableEq ι] (z : I → U) (q : Matrix ι I ℂ_[p]⟦X⟧)
def cocycleCoordinates : ContinuousTwistedCocycles Ψ →ₗ[ℂ_[p]⟦X⟧] ι → ℂ_[p]⟦X⟧ := q.mulVecLin ∘ₗ leI z Ψ
omit [Fintype ι] [DecidableEq ι] in
theorem ulk_apply (c : ContinuousTwistedCocycles Ψ) (i) : cocycleCoordinates z q c i = ∑ j, q i j * c.1 (z j) := rfl
variable {z q}
omit [DecidableEq ι] in
theorem ulk_foldr_bracket {e : ℂ_[p]} {T : Module.End ℂ_[p] (ContinuousTwistedCocycles Ψ)} {t} (hT : ∀ c, cocycleCoordinates z q (T c) = t *ᵥ cocycleCoordinates z q c + ulD e ∘ cocycleCoordinates z q c) {A : Module.End ℂ_[p] (ContinuousTwistedCocycles Ψ)} {a} (h : ∀ c, cocycleCoordinates z q (A c) = a *ᵥ cocycleCoordinates z q c) (L : List ℂ_[p]) (c) :
    cocycleCoordinates z q (L.foldr (fun κ a => a * T - T * a - κ • a) A c) = L.foldr (fun κ a => a * t - t * a - a.map (ulD e) - κ • a) a *ᵥ cocycleCoordinates z q c := by
  induction L generalizing c with
  | nil => exact h c
  | cons κ L i =>
    have D : ∀ (a : Matrix ι ι ℂ_[p]⟦X⟧) v, ulD e ∘ (a *ᵥ v) = a.map (ulD e) *ᵥ v + a *ᵥ (ulD e ∘ v) := fun a v => funext fun i => (map_sum (eulerOperatorLinearMap₂ e) _ _).trans
      ((Finset.sum_congr rfl fun j _ => eulerOperator_mul₂ e _ _).trans Finset.sum_add_distrib)
    simp only [List.foldr_cons, LinearMap.sub_apply, Module.End.mul_apply, LinearMap.smul_apply, map_sub, LinearMap.map_smul_of_tower, i, hT, D, sub_mulVec, smul_mulVec, ← mulVec_mulVec, mulVec_add]
    abel
omit [Fintype ι] [DecidableEq ι] in
theorem tendsto_ulk_of_tendsto {c : ℕ → ContinuousTwistedCocycles Ψ} {c' : ContinuousTwistedCocycles Ψ} (h : ∀ y, Tendsto (fun n => (c n).1 y) atTop (𝓝 (c'.1 y))) (i) : Tendsto (fun n => cocycleCoordinates z q (c n) i) atTop (𝓝 (cocycleCoordinates z q c' i)) :=
  tendsto_finsetSum _ fun j _ => (h (z j)).const_mul (q i j)
omit [Fintype ι] [DecidableEq ι] in
theorem X_pow_dvd_ulk {c : ContinuousTwistedCocycles Ψ} {r : ℕ} (h : ∀ d < r, lec c.1 d = 0) (i) : X ^ r ∣ cocycleCoordinates z q c i :=
  Finset.dvd_sum fun j _ => Dvd.dvd.mul_left (X_pow_dvd_iff.2 fun d l => (lex_in (fun t => coeff d (c.1 t)) (z j)).symm.trans (congrFun (h d l) _)) _
end
end ProPGrothendieck.SO.F
