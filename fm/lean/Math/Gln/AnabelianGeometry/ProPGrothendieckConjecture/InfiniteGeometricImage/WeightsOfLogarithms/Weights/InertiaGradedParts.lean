import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.WeightsOfLogarithms.Weights.LogarithmWeights
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.ConstantsProjection

noncomputable section
namespace ProPGrothendieck.SO.F
open Filter Topology Matrix Module ProPGrothendieck.VirtuallySolubleAction ProPGrothendieck.MarkedExtensions₂.B AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open ProPGrothendieck.SurfaceActionWeightCriterion (ClosedProPSurfaceGroup Ac)
open ProPGrothendieck.SurfaceGroupOuterActions (bc Fam)
variable {n K : Type} [Fintype n] [DecidableEq n] [NormedField K] [IsUltrametricDist K]
@[reducible] def wbR : NormedRing (Matrix n n K) where
  toRing := instRing
  toNorm := Matrix.normedAddCommGroup.toNorm
  toMetricSpace := Matrix.normedAddCommGroup.toMetricSpace
  dist_eq := Matrix.normedAddCommGroup.dist_eq
  norm_mul_le := norm_mul_le (α := SenTheoryCharts.Mx n K)
attribute [local instance] wbR
theorem wbU : IsUltrametricDist (Matrix n n K) := (inferInstance : IsUltrametricDist (SenTheoryCharts.Mx n K))
@[reducible] def wbA {k : Type} [NormedField k] [NormedAlgebra k K] : NormedAlgebra k (Matrix n n K) where
  toAlgebra := instAlgebra
  norm_smul_le := norm_smul_le (β := SenTheoryCharts.Mx n K)
attribute [local instance] wbU wbA
abbrev matrixToEndAlgHom (K : Type) [Field K] (n : ℕ) : Matrix (Fin n) (Fin n) K →ₐ[K] End K (Fin n → K) := toLinAlgEquiv'.toAlgHom
theorem exists_pow_of_eventually_nhds_one_compact {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] (x : G) {P : G → Prop} (h : ∀ᶠ y in 𝓝 1, P y) : ∃ t ≠ 0, P (x ^ (t : ℕ)) :=
  ((eventually_ne_atTop 0).and_frequently ((mapClusterPt_one_atTop_pow x).frequently h)).exists
variable {p : ℕ} [Fact p.Prime] {Y : ClosedProPSurfaceGroup p} {Z : Ac Y} {𝓦 : Set (Subgroup Z.E)} {Θ : Fam p Z.E}
theorem hm_kappa_ch_of_h2 {e} (h : Z.H2 e) : HasMultiplier₂ (Z.κ e) (ch e) := ⟨(k_con Z).comp (.prodMk_right e), (SurfaceActionWeightCriterion.h2_action_iff_forall_om_comp_eq_mul ..).1 h⟩
theorem laL_zC_ch (h : ∀ e, Z.H2 e) {s} (m : HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ (Z.κ s)) : laL p (zC p (ch s)) (lm p (zC p (ch s))) := by
  obtain ⟨l, l', c, c', o⟩ := FinitelyGeneratedFields.et_ex_one Y.sf
  have t := tendsto_aut_pow_apply (fun N o _ => Y.pro ⟨N, o⟩) Y.sf m
  have u := fun y => ((continuous_toAdd.comp c).tendsto y).comp (t y)
  have u' := fun y => ((continuous_toAdd.comp c').tendsto y).comp (t y)
  have : Tendsto (fun k : ℕ => (ch s).1 ^ p ^ k) atTop (𝓝 (om p Y.a Y.b l l')) := (tendsto_finsetSum _ fun j _ => ((u _).mul (u' _)).sub ((u _).mul (u' _))).congr fun k => by
    have := (hm_kappa_ch_of_h2 (h (s ^ p ^ k))).2 l l' c c'
    rw [o, mul_one, ch, map_pow, map_pow, map_pow, Units.val_pow_eq_pow_val] at this
    exact this
  obtain ⟨A, e⟩ := exists_log_of_tendsto_pow_one (M := ℚ_[p]) (u := (ch s).1) (((continuous_subtype_val.tendsto _).comp (o ▸ this)).congr fun k => PadicInt.coe_pow ..)
  have := isLog_map_of_map_pow (Algebra.linearMap ℚ_[p] ℂ_[p]) (continuous_algebraMap _ _) (map_pow (algebraMap ℚ_[p] ℂ_[p]) _) e
  exact (log_eq_of_isLog this).symm ▸ this
variable (𝓦) in
abbrev kernelElementInFamily : Type := {e : Z.E // Z.pr e = 1 ∧ ∃ I ∈ 𝓦, e ∈ I}
theorem mem_longWordKernel_bc {n : ℕ} {ι : Type} {A : ι → Matrix (Fin n) (Fin n) ℚ_[p]} {i j : ℕ} {X} (h : ∀ v ∈ longWordKernel (matrixToEndAlgHom _ n) A i, matrixToEndAlgHom _ n X v ∈ longWordKernel (matrixToEndAlgHom _ n) A j) :
    ∀ v ∈ longWordKernel (matrixToEndAlgHom _ n) (fun k => bc (A k)) i, matrixToEndAlgHom _ n (bc X) v ∈ longWordKernel (matrixToEndAlgHom _ n) (fun k => bc (A k)) j := by
  have tm : ∀ (τ : Dual ℚ_[p] ℂ_[p]) X x, τ ∘ matrixToEndAlgHom _ n (bc X) x = matrixToEndAlgHom _ n X (τ ∘ x) := fun τ X x => funext fun a => by simp [mulVec, dotProduct, dual_apply_algebraMap_mul]
  have : ∀ i x, x ∈ longWordKernel (matrixToEndAlgHom _ n) (fun k => bc (A k)) i ↔ ∀ τ : Dual ℚ_[p] ℂ_[p], τ ∘ x ∈ longWordKernel (matrixToEndAlgHom _ n) A i := fun i x => by
    simp only [mem_longWordKernel_iff, ← tm]
    rw [forall_comm (α := Dual ℚ_[p] ℂ_[p])]
    refine forall_congr' fun w => ?_
    rw [forall_comm (α := Dual ℚ_[p] ℂ_[p])]
    refine imp_congr_right fun _ => ?_
    rw [show bc (w.map A).prod = (w.map fun k => bc (A k)).prod from (map_list_prod (algebraMap ℚ_[p] ℂ_[p]).mapMatrix _).trans (by rw [List.map_map]; rfl)]
    exact ⟨fun o τ => by rw [o]; ext; simp, fun o => funext fun a => (forall_dual_apply_eq_zero_iff ℚ_[p] _).1 fun τ => congrFun (o τ) a⟩
  exact fun v m => (this _ _).2 fun τ => tm τ _ _ ▸ h _ ((this _ _).1 m τ)
variable (sw : IsInertiaFamily 𝓦 Θ)
include sw
section
variable {M : Type} [NormedRing M] [NormedAlgebra ℚ_[p] M] {R : Z.E →* M} {L : Z.E → M} (h : ∀ I ∈ 𝓦, ∀ e ∈ I, laL p (R e⁻¹) (L e))
include h
theorem log_mul_rep_eq_rep_mul_log_conj (g) {I} (m : I ∈ 𝓦) {e} (o : e ∈ I) : L e * R g = R g * L (g⁻¹ * e * g) := by
  have := laL_conj₂ (R.toHomUnits g) (h _ ((sw.2.2.1 I m).2.2.1 g⁻¹) (g⁻¹ * e * g) ⟨e, o, by simp⟩)
  rw [show R.toHomUnits g * R (g⁻¹ * e * g)⁻¹ * (R.toHomUnits g)⁻¹.1 = R e⁻¹ from (Units.mul_inv_eq_iff_eq_mul _).2 (by simp [← map_mul, mul_assoc])] at this
  exact (Units.eq_mul_inv_iff_mul_eq _).1 (tendsto_nhds_unique (h I m e o) this)
theorem exists_log_mul_rep_eq_rep_mul_log (g) (k : kernelElementInFamily 𝓦) : ∃ k' : kernelElementInFamily 𝓦, L k * R g = R g * L k' :=
  let ⟨I, m, o⟩ := k.2.2
  ⟨⟨_, by simp [k.2.1], _, (sw.2.2.1 I m).2.2.1 g⁻¹, k, o, by simp⟩, log_mul_rep_eq_rep_mul_log_conj sw h g m o⟩
end
theorem inertia_logs_agree_on_graded_parts {n : ℕ} {ρ : Z.E →* Matrix (Fin n) (Fin n) ℚ_[p]} (r : IsVirtuallyOuterModule ρ) {A : Z.E → Matrix (Fin n) (Fin n) ℚ_[p]} (h : ∀ I ∈ 𝓦, ∀ e ∈ I, laL p (ρ e⁻¹) (A e)) (i : ℕ) {I I'} (m : I ∈ 𝓦) (m' : I' ∈ 𝓦) {s} (o : s ∈ I) :
    ∃ s' ∈ I', ∃ t ≠ 0, Z.pr s' = Z.pr s ^ (t : ℕ) ∧ ∀ v ∈ longWordKernel (matrixToEndAlgHom _ n) (fun k : kernelElementInFamily 𝓦 => A k) (i + 1), matrixToEndAlgHom _ n (A s' - t • A s) v ∈ longWordKernel (matrixToEndAlgHom _ n) (fun k : kernelElementInFamily 𝓦 => A k) i := by
  obtain ⟨d, Φ, f1, f2⟩ := exists_matrix_rep_subquotient (matrixToEndAlgHom _ n) (longWordKernel (matrixToEndAlgHom _ n) (fun k : kernelElementInFamily 𝓦 => A k) (i + 1)) (longWordKernel (matrixToEndAlgHom _ n) (fun k : kernelElementInFamily 𝓦 => A k) i)
  let S := wbS (matrixToEndAlgHom _ n) (longWordKernel (matrixToEndAlgHom _ n) (fun k : kernelElementInFamily 𝓦 => A k) (i + 1)) ⊓ wbS (matrixToEndAlgHom _ n) (longWordKernel (matrixToEndAlgHom _ n) (fun k : kernelElementInFamily 𝓦 => A k) i)
  have st : ∀ g, ρ g ∈ S := fun g => ⟨mem_wbS_longWordKernel (exists_log_mul_rep_eq_rep_mul_log sw h g), mem_wbS_longWordKernel (exists_log_mul_rep_eq_rep_mul_log sw h g)⟩
  have sa : ∀ I ∈ 𝓦, ∀ e ∈ I, A e ∈ S := fun I m e o => log_mem_of_pow_sub_one_mem (h I m e o) S.toSubmodule fun _ => S.sub_mem (pow_mem (st _) _) S.one_mem
  let μ : Z.E →* _ := ⟨⟨Φ ∘ ρ, by simp [f1]⟩, fun a b => by simp [(f2 _ (st a)).1 _ (st b)]⟩
  have cΦ := Φ.continuous_of_finiteDimensional
  have c : Continuous μ := cΦ.comp r.1
  have z : ∀ e, ρ e = 1 → μ e = 1 := fun e o => (congrArg Φ o).trans f1
  have l : ∀ I ∈ 𝓦, ∀ e ∈ I, laL p (μ e⁻¹) (Φ (A e)) := fun I m e o => isLog_map_of_map_pow Φ cΦ (fun t => by rw [← map_pow, ← map_pow]; rfl) (h I m e o)
  have a := ((sw.2.2.2 d μ ⟨c, fun e o => z e (r.2.1 o), r.2.2.mono fun _ => z _⟩).1 (fun I m => ((c.tendsto' 1 1 μ.map_one).eventually (eventually_norm_sub_one_le_inv_sq₂ (p := p))).mono fun e b o k => by
    have := l I m _ (inv_mem o)
    rw [inv_inv, (f2 _ (sa I m _ (inv_mem o))).2.2 fun v u => apply_mem_longWordKernel_of_succ u ⟨e⁻¹, by simp [k], I, m, inv_mem o⟩] at this
    exact eq_of_isLog_of_norm_sub_one_le b (by simp) this log_one_eq_zero) I m).2 I' m'
  have b := (sw.2.2.1 I' m').2.2.2.2
  rw [nhds_induced, eventually_comap] at b
  obtain ⟨t, t0, b⟩ := exists_pow_of_eventually_nhds_one_compact s ((Z.con.2.2.tendsto' 1 1 Z.pr.map_one).eventually b)
  obtain ⟨s', o', b⟩ := b ⟨_, ((sw.2.2.1 I m).2.2.2.1 _ (pow_mem o t)).2⟩ rfl
  replace b : Z.pr s' = Z.pr s ^ t := b.trans (map_pow ..)
  obtain ⟨u, u0, a⟩ := exists_pow_of_eventually_nhds_one_compact (s⁻¹ ^ t, s'⁻¹) a
  replace a : μ ((s⁻¹ ^ t) ^ u) = μ (s'⁻¹ ^ u) := a (pow_mem (pow_mem (inv_mem o) t) u) (pow_mem (inv_mem o') u) (by simp [b])
  refine ⟨s' ^ u, pow_mem o' u, t * u, mul_ne_zero t0 u0, by rw [map_pow, b, pow_mul], (f2 _ (S.sub_mem (sa _ m' _ (pow_mem o' u)) (nsmul_mem (sa _ m _ o) _))).2.1 ?_⟩
  have := isLog_pow (l I m s o) (t * u)
  rw [← map_pow, pow_mul, a, inv_pow] at this
  rw [map_sub, map_nsmul, sub_eq_zero]
  exact tendsto_nhds_unique (l _ m' _ (pow_mem o' u)) this
end ProPGrothendieck.SO.F
