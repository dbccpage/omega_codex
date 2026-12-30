import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WeightMultiplicities.MayerVietoris.LocalProperties
namespace AbsoluteGrothendieck.SenWeightsSurfaceGroups.MayerVietoris₂
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂ AbsoluteGrothendieck.InertiaProjectiveLifting AbsoluteGrothendieck.ProPTreeDecomposition Topology Filter
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {F : Type} [Group F] {A : Type} [AddCommGroup A] (V : Subgroup F) (φ : F → A)
  (hφ : ∀ x ∈ V, ∀ y ∈ V, φ (x * y) = φ x + φ y)
include hφ

theorem mv_add_one : φ 1 = 0 := by
  have h := hφ 1 V.one_mem 1 V.one_mem
  rw [mul_one] at h
  exact left_eq_add.1 h

theorem mv_add_inv {x : F} (hx : x ∈ V) : φ x⁻¹ = -φ x := by
  have h := hφ x hx x⁻¹ (V.inv_mem hx)
  rw [mul_inv_cancel, mv_add_one V φ hφ] at h
  exact (neg_eq_of_add_eq_zero_right h.symm).symm
end

theorem mv_alg {F : Type} [Group F] (R : MulAut F) (a a' g0 k k' u0 u0' z e1 : F)
    (he1 : R e1 = k'⁻¹ * u0' * (a'⁻¹ * z * a') * u0'⁻¹ * k') :
    a * (u0⁻¹ * (k * R (a⁻¹ * (a' * e1 * a'⁻¹) * a) * k⁻¹) * u0) * a⁻¹ =
      (g0⁻¹ * (((g0 * a) * u0 * (g0 * a)⁻¹)⁻¹ * ((g0 * a) * k * (R (g0 * a))⁻¹) *
        ((g0 * a') * k' * (R (g0 * a'))⁻¹)⁻¹ * ((g0 * a') * u0' * (g0 * a')⁻¹)) * g0) * z *
      (g0⁻¹ * (((g0 * a) * u0 * (g0 * a)⁻¹)⁻¹ * ((g0 * a) * k * (R (g0 * a))⁻¹) *
        ((g0 * a') * k' * (R (g0 * a'))⁻¹)⁻¹ * ((g0 * a') * u0' * (g0 * a')⁻¹)) * g0)⁻¹ := by
  simp only [map_mul, map_inv, he1]
  group

section
variable {H0 : Subgroup (padicInertiaSubgroup p)} {F : Type} [Group F]

def treeVertexCocycle {r : ℕ} (ρ : H0 →* MulAut F) (fe : Fin r → H0 → F) (q : Fin r × F) (σ : H0) : F :=
  q.2 * fe q.1 σ * (ρ σ q.2)⁻¹

variable [TopologicalSpace F] [IsTopologicalGroup F]

theorem mv_bdry_le (D : Subgroup F) (hD : IsClosed (D : Set F)) {n : ℕ} (y : Fin n → D) (c : F)
    (hc : Bdry D y c) : Cyc c ≤ D := by
  obtain ⟨e, w, hw, h⟩ := hc
  rw [h]
  exact Subgroup.topologicalClosure_minimal _
    ((Subgroup.zpowers_le).2 (D.mul_mem (D.mul_mem hw (y e).2) (D.inv_mem hw))) hD

variable (ρ : H0 →* MulAut F) {k r : ℕ} (z : Fin k → F) (D : Fin r → Subgroup F)
  (o t : Fin k → Fin r) (a a' : Fin k → F) {nv : Fin r → ℕ} (y : ∀ v, Fin (nv v) → D v)
  (fe : Fin r → H0 → F) (hL : ∀ v, mv_Loc p ρ (D v) (y v) (fe v))
  {A : Type} [AddCommGroup A] (V : Subgroup F) (hV : IsOpen (V : Set F)) (φ : F → A)
  (hφ : ∀ x ∈ V, ∀ y ∈ V, φ (x * y) = φ x + φ y)
  (hφ0 : ∀ v g, ∀ d ∈ V, g⁻¹ * d * g ∈ D v → φ d = 0)
include hL hV hφ hφ0

theorem mv_step_same (v : Fin r) (g d : F) (hd : d ∈ D v) :
    ∀ᶠ σ : H0 in 𝓝 (1 : H0), φ (treeVertexCocycle p ρ fe (v, g) σ) = φ (treeVertexCocycle p ρ fe (v, g * d) σ) := by
  filter_upwards [(hL v).1 g V hV, (hL v).2.1 d hd (conjComapSubgroup₂ V g) (isOpen_conjComapSubgroup V hV g)]
    with σ k1 ⟨m1, m2⟩
  have e : treeVertexCocycle p ρ fe (v, g * d) σ =
      (g * (d * (fe v σ * ρ σ d * (fe v σ)⁻¹)⁻¹) * g⁻¹) * treeVertexCocycle p ρ fe (v, g) σ := by
    simp only [treeVertexCocycle, map_mul]
    group
  have e2 : g⁻¹ * (g * (d * (fe v σ * ρ σ d * (fe v σ)⁻¹)⁻¹) * g⁻¹) * g =
      d * (fe v σ * ρ σ d * (fe v σ)⁻¹)⁻¹ := by group
  have m2' : g * (d * (fe v σ * ρ σ d * (fe v σ)⁻¹)⁻¹) * g⁻¹ ∈ V := m2
  have k1' : treeVertexCocycle p ρ fe (v, g) σ ∈ V := k1
  rw [e, hφ _ m2' _ k1', hφ0 v g _ m2' (by rw [e2]; exact m1), zero_add]

theorem mv_step_edge (hD : ∀ v, IsClosed (D v : Set F))
    (hB : ∀ s, Bdry (D (o s)) (y (o s)) ((a s)⁻¹ * z s * a s) ∧
      Bdry (D (t s)) (y (t s)) ((a' s)⁻¹ * z s * a' s))
    (hN : ∀ s u, Cyc (u * z s * u⁻¹) ≤ Cyc (z s) → u ∈ Cyc (z s)) (s : Fin k) (g0 : F) :
    ∀ᶠ σ : H0 in 𝓝 (1 : H0),
      φ (treeVertexCocycle p ρ fe (o s, g0 * a s) σ) = φ (treeVertexCocycle p ρ fe (t s, g0 * a' s) σ) := by
  obtain ⟨hBo, hBt⟩ := hB s
  filter_upwards [(hL (o s)).1 (g0 * a s) V hV, (hL (t s)).1 (g0 * a' s) V hV,
    (hL (o s)).2.2 _ hBo (conjComapSubgroup₂ V (g0 * a s)) (isOpen_conjComapSubgroup V hV _),
    (hL (t s)).2.2 _ hBt (conjComapSubgroup₂ V (g0 * a' s)) (isOpen_conjComapSubgroup V hV _)]
    with σ k1 k2 ⟨u0, hu0D, hu0W, hu0⟩ ⟨u0', hu0D', hu0W', hu0'⟩
  obtain ⟨e1, he1⟩ : ∃ e1, ρ σ e1 = (fe (t s) σ)⁻¹ * u0' * ((a' s)⁻¹ * z s * a' s) * u0'⁻¹ *
      fe (t s) σ := ⟨(ρ σ).symm _, MulEquiv.apply_symm_apply _ _⟩
  have m1 : e1 ∈ Cyc ((a' s)⁻¹ * z s * a' s) := by
    refine (hu0' e1).2 ?_
    have e : u0'⁻¹ * (fe (t s) σ * ((fe (t s) σ)⁻¹ * u0' * ((a' s)⁻¹ * z s * a' s) * u0'⁻¹ *
      fe (t s) σ) * (fe (t s) σ)⁻¹) * u0' = (a' s)⁻¹ * z s * a' s := by group
    rw [he1, e]
    exact grp_self _
  have m2 := (mv_cyc_conj _ _ _).1 m1
  have m3 : (a s)⁻¹ * (a' s * e1 * (a' s)⁻¹) * a s ∈ Cyc ((a s)⁻¹ * z s * a s) := by
    refine (mv_cyc_conj _ _ _).2 ?_
    have e : a s * ((a s)⁻¹ * (a' s * e1 * (a' s)⁻¹) * a s) * (a s)⁻¹ = a' s * e1 * (a' s)⁻¹ := by
      group
    rw [e]
    exact m2
  have m5 := (mv_cyc_conj _ _ _).1 ((hu0 _).1 m3)
  rw [mv_alg (ρ σ) (a s) (a' s) g0 (fe (o s) σ) (fe (t s) σ) u0 u0' (z s) e1 he1] at m5
  have m6 := hN s _ (grp_le_of_mem m5)
  have hu : φ ((g0 * a s) * u0 * (g0 * a s)⁻¹) = 0 := hφ0 (o s) (g0 * a s) _ hu0W (by
    have e : (g0 * a s)⁻¹ * ((g0 * a s) * u0 * (g0 * a s)⁻¹) * (g0 * a s) = u0 := by group
    rw [e]; exact hu0D)
  have hu' : φ ((g0 * a' s) * u0' * (g0 * a' s)⁻¹) = 0 := hφ0 (t s) (g0 * a' s) _ hu0W' (by
    have e : (g0 * a' s)⁻¹ * ((g0 * a' s) * u0' * (g0 * a' s)⁻¹) * (g0 * a' s) = u0' := by group
    rw [e]; exact hu0D')
  have k1' : treeVertexCocycle p ρ fe (o s, g0 * a s) σ ∈ V := k1
  have k2' : treeVertexCocycle p ρ fe (t s, g0 * a' s) σ ∈ V := k2
  have hu0V : (g0 * a s) * u0 * (g0 * a s)⁻¹ ∈ V := hu0W
  have hu0V' : (g0 * a' s) * u0' * (g0 * a' s)⁻¹ ∈ V := hu0W'
  have hε := hφ0 (o s) (g0 * a s) (((g0 * a s) * u0 * (g0 * a s)⁻¹)⁻¹ *
    treeVertexCocycle p ρ fe (o s, g0 * a s) σ * (treeVertexCocycle p ρ fe (t s, g0 * a' s) σ)⁻¹ *
    ((g0 * a' s) * u0' * (g0 * a' s)⁻¹))
    (V.mul_mem (V.mul_mem (V.mul_mem (V.inv_mem hu0V) k1') (V.inv_mem k2')) hu0V') (by
      refine mv_bdry_le (D (o s)) (hD _) (y _) _ hBo ((mv_cyc_conj _ _ _).2 ?_)
      convert m6 using 1
      simp only [treeVertexCocycle]
      group)
  rw [hφ _ (V.mul_mem (V.mul_mem (V.inv_mem hu0V) k1') (V.inv_mem k2')) _ hu0V',
    hφ _ (V.mul_mem (V.inv_mem hu0V) k1') _ (V.inv_mem k2'), hφ _ (V.inv_mem hu0V) _ k1',
    mv_add_inv V φ hφ hu0V, mv_add_inv V φ hφ k2', hu, hu', neg_zero, zero_add, add_zero] at hε
  exact (neg_add_eq_zero.1 (by rw [add_comm]; exact hε)).symm
end
end
end AbsoluteGrothendieck.SenWeightsSurfaceGroups.MayerVietoris₂
