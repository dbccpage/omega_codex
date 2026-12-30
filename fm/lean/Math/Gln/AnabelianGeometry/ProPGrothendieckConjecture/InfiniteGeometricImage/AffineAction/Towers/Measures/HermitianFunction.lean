import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.Towers.Measures.CocycleBound

noncomputable section
namespace ProPGrothendieck.SO.A.B
open Module Function
open scoped Classical
section
variable {p : ℕ} [Fact p.Prime] {O : Type} [Group O]

theorem coset_constant_inv {N : Subgroup O} [N.Normal] {f : O → ℤ_[p]} (hf : g1R N f) : g1R N fun x => f x⁻¹ := fun x v hv => by
  show f (x * v)⁻¹ = f x⁻¹
  have h1 : x * v⁻¹ * x⁻¹ ∈ N := Subgroup.Normal.conj_mem inferInstance _ (N.inv_mem hv) x
  rw [← hf x⁻¹ _ h1]; congr 1; group

theorem g1_hom {N : Subgroup O} [N.Normal] [N.FiniteIndex] {ν T : O → ℤ_[p]} (h : ∀ x y, ν (x * y) - ν x = T y)
    (hN : g1R N ν) (x : O) : ν x = ν 1 := by
  have h1 : ∀ y, T y = ν y - ν 1 := fun y => by rw [← h 1 y, one_mul]
  have h2 : ∀ y y', T (y * y') = T y + T y' := fun y y' => by rw [h1 (y * y'), h1 y, ← h y y']; ring
  have h3 : ∀ (n : ℕ) y, T (y ^ n) = n * T y := by
    intro n y
    induction n with
    | zero => simp [h1]
    | succ n ih => rw [pow_succ, h2, ih]; push_cast; ring
  have h4 : T (x ^ N.index) = 0 := by
    have := hN 1 _ (N.pow_index_mem x)
    rw [one_mul] at this
    rw [h1, this, sub_self]
  rw [h3] at h4
  have h5 : T x = 0 := (mul_eq_zero.1 h4).resolve_left (Nat.cast_ne_zero.2 Subgroup.FiniteIndex.index_ne_zero)
  rw [h1] at h5
  exact sub_eq_zero.1 h5

variable [TopologicalSpace O] {V : ℕ → Subgroup O} {s : MulAut O} {k : ℕ} (Γ : FloorPairingModule p O V s k) {h : Γ.M} (hL : Γ.IsPowerCoboundary h)
  {lam : ℕ → O → ℤ_[p]} (hl : ∀ y i x, Γ.I i (Γ.ρ x h) (Γ.c y) = lam i (y⁻¹ * x) - lam i x)
include hL hl
theorem g1_T (i : ℕ) (x y : O) : ((-1) ^ (k + 1) * lam i (x * y)⁻¹ - 1 * lam i (x * y)) - ((-1) ^ (k + 1) * lam i x⁻¹ - 1 * lam i x)
    = Γ.I i (Γ.ρ y h) (Γ.c y) - (-1) ^ k * Γ.I i h (Γ.c y) := by
  have e1 := hl (x * y⁻¹ * x⁻¹) i x
  have e2 := hl y i x⁻¹
  have g1 : (x * y⁻¹ * x⁻¹)⁻¹ * x = x * y := by group
  rw [g1] at e1
  rw [← mul_inv_rev] at e2
  have c1 : Γ.c (x * y⁻¹ * x⁻¹) = Γ.c x - Γ.ρ x (Γ.ρ y⁻¹ (Γ.c y)) - Γ.ρ x (Γ.ρ y⁻¹ (Γ.ρ x⁻¹ (Γ.c x))) := by
    rw [Γ.du.2.2.2.1, Γ.du.2.2.2.1, g1_ci, g1_ci Γ x, rho_mul_apply₂, map_neg, map_neg, map_neg]; abel
  have t1 : Γ.I i (Γ.ρ x h) (Γ.ρ x (Γ.ρ y⁻¹ (Γ.c y))) = Γ.I i (Γ.ρ y h) (Γ.c y) := by rw [form_rho_rho, g1_mv Γ i y]
  have t0 : Γ.ρ x (Γ.ρ y h) = Γ.ρ x h + (Γ.D ^ k) (Γ.ρ x (Γ.c y)) := by rw [rho_eq_add_D_pow_cocycle Γ hL y, map_add, D_pow_rho_comm]
  have t2 : Γ.I i (Γ.ρ x h) (Γ.ρ x (Γ.ρ y⁻¹ (Γ.ρ x⁻¹ (Γ.c x)))) = Γ.I i (Γ.ρ x h) (Γ.c x)
      + (-1) ^ k * (- Γ.I i h (Γ.c y) + Γ.I i h (Γ.ρ x (Γ.c y))) := by
    rw [form_rho_rho, ← g1_mv, ← g1_mv, t0, map_add, LinearMap.add_apply, g1_adj, hL x, map_sub, form_rho_rho,
      form_antisymm Γ i (Γ.c y) h, form_antisymm Γ i (Γ.ρ x (Γ.c y)) h]
    ring
  have t3 : Γ.I i (Γ.ρ x⁻¹ h) (Γ.c y) = Γ.I i h (Γ.ρ x (Γ.c y)) := by rw [g1_mv, inv_inv]
  rw [c1, map_sub, map_sub, t1, t2] at e1
  rw [t3] at e2
  linear_combination (-(-1) ^ (k + 1)) * e2 + e1

theorem g1_sym [∀ i, (V i).FiniteIndex] [∀ i, (V i).Normal] (hV : Antitone V)
    (hF' : ∀ μ : ℕ → O → ℤ_[p], IsChainMeasure₂ V μ → (∀ y i x, μ i (y * x) = μ i x) → μ = 0) (hM : IsChainMeasure₂ V lam) (i : ℕ) (x : O) :
    lam i x = (-1) ^ (k + 1) * lam i x⁻¹ := by
  have hR : ∀ i, g1R (V i) (lam i) := fun i x v hv => (hM i x).1 v hv
  have hc : ∀ i x, (fun i x => (-1) ^ (k + 1) * lam i x⁻¹ - 1 * lam i x) i x = (fun i x => (-1) ^ (k + 1) * lam i x⁻¹ - 1 * lam i x) i 1 := by
    intro i x
    refine g1_hom (N := V i) (ν := fun x => (-1) ^ (k + 1) * lam i x⁻¹ - 1 * lam i x) (fun x y => g1_T Γ hL hl i x y) (fun x v hv => ?_) x
    show (-1) ^ (k + 1) * lam i (x * v)⁻¹ - 1 * lam i (x * v) = (-1) ^ (k + 1) * lam i x⁻¹ - 1 * lam i x
    have e1 : lam i (x * v)⁻¹ = lam i x⁻¹ := coset_constant_inv (hR i) x v hv
    rw [e1, hR i x v hv]
  have hm : ∀ i, g1E (V i) ((fun i x => (-1) ^ (k + 1) * lam i x⁻¹ - 1 * lam i x) i) = ((-1) ^ (k + 1) - 1) * g1E (V 0) (lam 0) := by
    intro i
    show g1E (V i) (fun x => (-1) ^ (k + 1) * lam i x⁻¹ - 1 * lam i x) = _
    rw [cosetSum_linear (V i) _ _ (fun x => lam i x⁻¹) (lam i), cosetSum_inv _ (hR i), cosetSum_eq_of_isChainMeasure hV hM (Nat.zero_le i)]; ring
  have h0 : (-1) ^ (k + 1) * lam i x⁻¹ - 1 * lam i x = 0 := g1Z hV hF' hc hm i x
  linear_combination -h0
omit hL hl
def g1g (h : Γ.M) (lam : ℕ → O → ℤ_[p]) (a b : Γ.M) (i : ℕ) (x : O) : ℤ_[p] :=
  lam i x + (-1) ^ k * Γ.I i (Γ.ρ x a) h + Γ.I i (Γ.ρ x (h + (Γ.D ^ k) a)) b

theorem isChainMeasure_hermitianFunction [∀ i, (V i).FiniteIndex] (hM : IsChainMeasure₂ V lam) (a b : Γ.M) : IsChainMeasure₂ V (g1g Γ h lam a b) := by
  have h1 : IsChainMeasure₂ V fun i x => (-1) ^ k * Γ.I i (Γ.ρ x a) h := by
    have := Γ.iv.2.1 (((-1 : ℤ_[p]) ^ k) • a) h
    simpa only [map_smul, LinearMap.smul_apply, smul_eq_mul] using this
  exact isChainMeasure_add (isChainMeasure_add hM h1) (Γ.iv.2.1 _ b)

theorem hermitianFunction_sub (a b b' : Γ.M) (i : ℕ) (x : O) :
    g1g Γ h lam a b i x - g1g Γ h lam a b' i x = Γ.I i (Γ.ρ x (h + (Γ.D ^ k) a)) (b - b') := by
  simp only [g1g, map_sub]; ring

theorem hermitianFunction_symm (hs : ∀ i x, lam i x = (-1) ^ (k + 1) * lam i x⁻¹) (a b : Γ.M) (i : ℕ) (x : O) :
    g1g Γ h lam a b i x = (-1) ^ (k + 1) * g1g Γ h lam b a i x⁻¹ := by
  simp only [g1g]
  have t1 : Γ.I i (Γ.ρ x⁻¹ b) h = - Γ.I i (Γ.ρ x h) b := by rw [g1_mv, inv_inv, form_antisymm]
  have t2 : Γ.I i (Γ.ρ x⁻¹ (h + (Γ.D ^ k) b)) a = - Γ.I i (Γ.ρ x a) h - (-1) ^ k * Γ.I i ((Γ.D ^ k) (Γ.ρ x a)) b := by
    rw [g1_mv, inv_inv, map_add, LinearMap.add_apply, g1_adj, form_antisymm Γ i h, form_antisymm Γ i b]; ring
  have t3 : Γ.I i (Γ.ρ x (h + (Γ.D ^ k) a)) b = Γ.I i (Γ.ρ x h) b + Γ.I i ((Γ.D ^ k) (Γ.ρ x a)) b := by
    rw [map_add, map_add, LinearMap.add_apply, D_pow_rho_comm]
  have e : ((-1 : ℤ_[p]) ^ k) * ((-1) ^ k) = 1 := by rw [← mul_pow]; simp
  rw [t1, t2, t3]
  linear_combination hs i x - (Γ.I i (Γ.ρ x h) b + Γ.I i ((Γ.D ^ k) (Γ.ρ x a)) b) * e

include hL hl in
theorem hermitianFunction_affine_action (a b : Γ.M) (y : O) (i : ℕ) (x : O) : g1g Γ h lam a (Γ.st y b) i x = g1g Γ h lam a b i (y⁻¹ * x) := by
  have e := hl y i x
  simp only [g1g, FloorPairingModule.st]
  have t1 : Γ.I i (Γ.ρ (y⁻¹ * x) (h + (Γ.D ^ k) a)) b = Γ.I i (Γ.ρ x (h + (Γ.D ^ k) a)) (Γ.ρ y b) := by
    rw [rho_mul_apply₂, g1_mv, inv_inv]
  have t2 : Γ.I i (Γ.ρ (y⁻¹ * x) a) h = Γ.I i (Γ.ρ x a) h + Γ.I i (Γ.ρ x a) ((Γ.D ^ k) (Γ.c y)) := by
    rw [rho_mul_apply₂, g1_mv, inv_inv, rho_eq_add_D_pow_cocycle Γ hL y, map_add]
  have t3 : Γ.I i (Γ.ρ x (h + (Γ.D ^ k) a)) (Γ.c y) = Γ.I i (Γ.ρ x h) (Γ.c y) + (-1) ^ k * Γ.I i (Γ.ρ x a) ((Γ.D ^ k) (Γ.c y)) := by
    rw [map_add, map_add, LinearMap.add_apply, ← D_pow_rho_comm, g1_adj]
  have t4 : Γ.I i (Γ.ρ x (h + (Γ.D ^ k) a)) (Γ.ρ y b + Γ.c y) = Γ.I i (Γ.ρ x (h + (Γ.D ^ k) a)) (Γ.ρ y b)
      + Γ.I i (Γ.ρ x (h + (Γ.D ^ k) a)) (Γ.c y) := map_add _ _ _
  rw [t1, t2, t4, t3]
  linear_combination e
end
end ProPGrothendieck.SO.A.B
