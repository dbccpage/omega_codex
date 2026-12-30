import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.Towers.Measures.InvariantConstants

noncomputable section
namespace ProPGrothendieck.SO.A.B
open Module Function
open scoped Classical
section
variable {p : ℕ} [Fact p.Prime] {O : Type} [Group O] [TopologicalSpace O] {V : ℕ → Subgroup O} {s : MulAut O} {k : ℕ} (Γ : FloorPairingModule p O V s k)

theorem rho_mul_apply₂ (x y : O) (m : Γ.M) : Γ.ρ (x * y) m = Γ.ρ x (Γ.ρ y m) := by rw [map_mul]; rfl
theorem g1_r1 (m : Γ.M) : Γ.ρ 1 m = m := by rw [map_one]; rfl
theorem rho_inv_apply_rho (x : O) (m : Γ.M) : Γ.ρ x⁻¹ (Γ.ρ x m) = m := by rw [← rho_mul_apply₂, inv_mul_cancel, g1_r1]
theorem g1_ri' (x : O) (m : Γ.M) : Γ.ρ x (Γ.ρ x⁻¹ m) = m := by rw [← rho_mul_apply₂, mul_inv_cancel, g1_r1]
theorem form_rho_rho (i : ℕ) (x : O) (m m' : Γ.M) : Γ.I i (Γ.ρ x m) (Γ.ρ x m') = Γ.I i m m' := (Γ.iv.1 i x m m').1
theorem g1_mv (i : ℕ) (x : O) (m m' : Γ.M) : Γ.I i (Γ.ρ x m) m' = Γ.I i m (Γ.ρ x⁻¹ m') := by
  rw [← form_rho_rho Γ i x⁻¹ (Γ.ρ x m) m', rho_inv_apply_rho]
theorem form_antisymm (i : ℕ) (m m' : Γ.M) : Γ.I i m m' = - Γ.I i m' m := (Γ.iv.1 i 1 m m').2.1
theorem D_rho_comm (x : O) (m : Γ.M) : Γ.D (Γ.ρ x m) = Γ.ρ x (Γ.D m) := LinearMap.congr_fun (Γ.du.2.2.1 x).eq m
theorem D_pow_rho_comm (x : O) (m : Γ.M) : (Γ.D ^ k) (Γ.ρ x m) = Γ.ρ x ((Γ.D ^ k) m) :=
  LinearMap.congr_fun ((Γ.du.2.2.1 x).pow_left k).eq m
theorem g1_a1 (i : ℕ) (m m' : Γ.M) : Γ.I i (Γ.D m) (m' + Γ.D m') = - Γ.I i m (Γ.D m') := by
  have := (Γ.iv.1 i 1 m m').2.2.1
  simp only [map_add, LinearMap.add_apply] at this ⊢
  linear_combination this
theorem D_apply_D_pow_eq_zero (m : Γ.M) : Γ.D ((Γ.D ^ k) m) = 0 := by
  have := LinearMap.congr_fun Γ.du.2.1 m
  rwa [pow_succ', Module.End.mul_apply] at this
theorem g1_a2 (i : ℕ) (m w : Γ.M) : Γ.I i ((Γ.D ^ k) m) (Γ.D w) = 0 := by
  have := g1_a1 Γ i ((Γ.D ^ k) m) w
  rw [D_apply_D_pow_eq_zero, map_zero, LinearMap.zero_apply] at this
  linear_combination this
theorem g1_a3 (i n : ℕ) : ∀ m m' : Γ.M, Γ.I i ((Γ.D ^ n) m) (((1 + Γ.D) ^ n) m') = (-1) ^ n * Γ.I i m ((Γ.D ^ n) m') := by
  induction n with
  | zero => intro m m'; simp
  | succ n ih =>
    intro m m'
    have hc : Commute Γ.D ((1 + Γ.D) ^ n) := ((Commute.one_right Γ.D).add_right (Commute.refl Γ.D)).pow_right n
    have e1 : ((1 + Γ.D) ^ (n + 1)) m' = ((1 + Γ.D) ^ n) m' + Γ.D (((1 + Γ.D) ^ n) m') := by
      rw [pow_succ', Module.End.mul_apply]; rfl
    have e2 : Γ.D (((1 + Γ.D) ^ n) m') = ((1 + Γ.D) ^ n) (Γ.D m') := LinearMap.congr_fun hc.eq m'
    have e3 : (Γ.D ^ (n + 1)) m = Γ.D ((Γ.D ^ n) m) := by rw [pow_succ', Module.End.mul_apply]
    have e4 : (Γ.D ^ (n + 1)) m' = (Γ.D ^ n) (Γ.D m') := by rw [pow_succ, Module.End.mul_apply]
    rw [e1, e3, e4, g1_a1, e2, ih]
    ring
theorem g1_a4 (i n : ℕ) (m m' : Γ.M) : Γ.I i ((Γ.D ^ k) m) (((1 + Γ.D) ^ n) m') = Γ.I i ((Γ.D ^ k) m) m' := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e1 : ((1 + Γ.D) ^ (n + 1)) m' = ((1 + Γ.D) ^ n) m' + Γ.D (((1 + Γ.D) ^ n) m') := by
      rw [pow_succ', Module.End.mul_apply]; rfl
    rw [e1, map_add, g1_a2, add_zero, ih]
theorem g1_adj (i : ℕ) (m m' : Γ.M) : Γ.I i ((Γ.D ^ k) m) m' = (-1) ^ k * Γ.I i m ((Γ.D ^ k) m') := by
  rw [← g1_a4 Γ i k, g1_a3]
theorem g1_k0 (i : ℕ) {m : Γ.M} (hm : Γ.D m = 0) (w : Γ.M) : Γ.I i m (Γ.D w) = 0 := by
  have := g1_a1 Γ i m w
  rw [hm, map_zero, LinearMap.zero_apply] at this
  linear_combination this
theorem g1_ci (y : O) : Γ.c y⁻¹ = - Γ.ρ y⁻¹ (Γ.c y) := by
  have h1 := Γ.du.2.2.2.1 1 1
  have h2 := Γ.du.2.2.2.1 y⁻¹ y
  rw [mul_one, g1_r1] at h1
  rw [inv_mul_cancel] at h2
  have h3 : Γ.c 1 = 0 := by simpa using h1
  rw [h3] at h2
  exact eq_neg_of_add_eq_zero_left h2.symm

variable (hF : ∀ (μ : ℕ → O → ℤ_[p]) y, IsChainMeasure₂ V μ → y ∉ ⨅ i, V i → (∀ i x, μ i (y * x) = μ i x) ∨ (∀ i x, μ i (x * y) = μ i x) → μ = 0)
  {y₀ : O} (hy : y₀ ∉ ⨅ i, V i)
include hF hy
theorem g1_fix {m : Γ.M} (h : Γ.ρ y₀ m = m) : m = 0 := by
  refine Γ.iv.2.2 m fun i => LinearMap.ext fun m' => ?_
  have h1 := hF _ y₀ (Γ.iv.2.1 m m') hy (Or.inr fun i x => by simp only [rho_mul_apply₂, h])
  have h2 := congrFun (congrFun h1 i) 1
  simpa [g1_r1] using h2
variable {h : Γ.M} (hL : Γ.IsPowerCoboundary h)
include hL
omit hF hy in
theorem rho_eq_add_D_pow_cocycle (x : O) : Γ.ρ x h = h + (Γ.D ^ k) (Γ.c x) := by rw [hL x]; abel
theorem D_apply_eq_zero₂ : Γ.D h = 0 := by
  refine g1_fix Γ hF hy ?_
  rw [← D_rho_comm, rho_eq_add_D_pow_cocycle Γ hL, map_add, D_apply_D_pow_eq_zero, add_zero]
omit hF hy in
theorem g1_hk0 (i : ℕ) (x : O) {w : Γ.M} (hw : (Γ.D ^ k) w = 0) : Γ.I i (Γ.ρ x h) w = Γ.I i h w := by
  rw [rho_eq_add_D_pow_cocycle Γ hL, map_add, LinearMap.add_apply, g1_adj, hw, map_zero, mul_zero, add_zero]
theorem form_eq_zero_of_D_pow_eq_zero (i : ℕ) {w : Γ.M} (hw : (Γ.D ^ k) w = 0) : Γ.I i h w = 0 := by
  have h1 := hF _ y₀ (Γ.iv.2.1 h w) hy (Or.inl fun i x => by simp only [g1_hk0 Γ hL _ _ hw])
  have h2 := congrFun (congrFun h1 i) 1
  simpa [g1_r1] using h2
theorem twisted_vector_orthogonal_ker (i : ℕ) (x : O) (a : Γ.M) {w : Γ.M} (hw : (Γ.D ^ k) w = 0) : Γ.I i (Γ.ρ x (h + (Γ.D ^ k) a)) w = 0 := by
  rw [map_add, map_add, LinearMap.add_apply, g1_hk0 Γ hL _ _ hw, form_eq_zero_of_D_pow_eq_zero Γ hF hy hL i hw, ← D_pow_rho_comm, g1_adj, hw, map_zero, mul_zero, add_zero]
theorem g1_lam (h1 : H1 (p := p) V) : ∃ lam : ℕ → O → ℤ_[p], IsChainMeasure₂ V lam ∧ ∀ y i x, Γ.I i (Γ.ρ x h) (Γ.c y) = lam i (y⁻¹ * x) - lam i x := by
  refine h1 (fun y i x => Γ.I i (Γ.ρ x h) (Γ.c y)) (fun y => Γ.iv.2.1 h (Γ.c y)) (fun i x => (Γ.co.2.2.1 i _).comp Γ.co.2.2.2) ?_ ?_
  · intro y y' i x
    show Γ.I i (Γ.ρ x h) (Γ.c (y * y')) = Γ.I i (Γ.ρ x h) (Γ.c y) + Γ.I i (Γ.ρ (y⁻¹ * x) h) (Γ.c y')
    rw [Γ.du.2.2.2.1, map_add, rho_mul_apply₂ Γ y⁻¹, g1_mv Γ i y⁻¹, inv_inv]
  · intro y hy'
    obtain ⟨w, hw⟩ := Γ.du.2.2.2.2 y hy'
    funext i x
    show Γ.I i (Γ.ρ x h) (Γ.c y) = 0
    rw [← hw]
    exact g1_k0 Γ i (by rw [D_rho_comm, D_apply_eq_zero₂ Γ hF hy hL, map_zero]) w
end
end ProPGrothendieck.SO.A.B
