import Gln.AnabelianGeometry.ProPReciprocityLaw.Comparison.Model.Basic
import Gln.AnabelianGeometry.ProPReciprocityLaw.Family.Dictionary

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Comparison.Fontaine
open Matrix MumfordTateTateForms.LG Family

variable {K₀ : IntermediateField ℚ ℂ} {n g p N : ℕ} [Fact p.Prime] {Φ : Raw K₀ n g} {ι : ℂ →+* ℂ_[p]}
  {r : Option (Fin g) → Φ.ι → IntegersAwayFrom₂ K₀ Φ.b} {y w : Fin n → ℂ} {Z : LevelRing.Lin n g} {u v : Fin g → ℂ}
  {m m' : Fin (g + g) → ℤ}

variable (Φ y N) in
def divisionPoint : (Fin (g + g) → ℤ) →+ Fin g → ℂ :=
  .mk' (fun m => Φ.P y *ᵥ (8 / N : ℂ) • MumfordTateTateForms.zc m) fun m m' => by
    rw [← mulVec_add, ← smul_add]
    congr 2
    ext
    simp [MumfordTateTateForms.zc]

theorem divisionPoint_apply (m : Fin (g + g) → ℤ) :
    divisionPoint N Φ y m = Φ.P y *ᵥ (8 / N : ℂ) • MumfordTateTateForms.zc m := rfl

theorem divisionPoint_mul {k : ℕ} (hk : k ≠ 0) (m : Fin (g + g) → ℤ) :
    divisionPoint (N * k) Φ y (k • m) = divisionPoint N Φ y m := by
  have : (k : ℂ) ≠ 0 := by simpa
  rw [map_nsmul, divisionPoint_apply, divisionPoint_apply, ← Nat.cast_smul_eq_nsmul ℂ, ← mulVec_smul,
    smul_smul, Nat.cast_mul, ← div_div, mul_div_cancel₀ _ this]

theorem nsmul_divisionPoint (hN : N ≠ 0) (m : Fin (g + g) → ℤ) :
    N • divisionPoint N Φ y m = divisionPoint 1 Φ y m := by
  rw [← divisionPoint_mul (N := 1) hN, one_mul, map_nsmul]

theorem divisionPoint_mulVec (φ : Mx g ℤ) (m : Fin (g + g) → ℤ) :
    divisionPoint N Φ y (φ *ᵥ m) = Φ.P y *ᵥ φ.map (Int.cast : ℤ → ℂ) *ᵥ (8 / N : ℂ) • MumfordTateTateForms.zc m := by
  rw [divisionPoint_apply, mulVec_smul (φ.map _)]
  congr 2
  ext i
  exact (Int.castRingHom ℂ).map_mulVec φ m i

theorem form_eq_mul {c : ℂ} (h : ∀ i, Φ.θ i y u = c * Φ.θ i y v) (j : Option (Fin g)) :
    form Φ r y j u = c * form Φ r y j v := by
  simp only [form, h, Finset.mul_sum, mul_left_comm]

theorem theta_add_period (G : IsGoodFibre Φ ι r y Z) (m : Fin (g + g) → ℤ) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ u i, Φ.θ i y (u + divisionPoint 1 Φ y m) =
      c * Complex.exp (8 * (Φ.η y *ᵥ MumfordTateTateForms.zc m ⬝ᵥ u)) * Φ.θ i y u := by
  obtain ⟨l, -, fam⟩ := G.fam
  obtain ⟨Θ, -, -, hP, hη, hθ⟩ := fam.klein y G.integral.mem
  have e : MumfordTateTateForms.zc (8 • m) = (8 : ℂ) • MumfordTateTateForms.zc m := by ext; simp [MumfordTateTateForms.zc]
  refine ⟨_, Complex.exp_ne_zero (32 * (Φ.η y *ᵥ MumfordTateTateForms.zc m ⬝ᵥ Φ.P y *ᵥ MumfordTateTateForms.zc m)), fun u i => ?_⟩
  obtain ⟨ε, -, one, h⟩ := Θ.per i (8 • m)
  simp only [one fun a => by simp, hP, hη, hθ, e, one_mul] at h
  rw [divisionPoint_apply, Nat.cast_one, div_one, h, ← Complex.exp_add]
  congr 2
  simp only [mulVec_smul, smul_dotProduct, dotProduct_add, dotProduct_smul, smul_eq_mul]
  ring

theorem divisionPoint_congr (G : IsGoodFibre Φ ι r y Z) (hN : N ≠ 0)
    (h : ∀ i, (m i : ZMod N) = m' i) :
    (IsFormal Φ ι r y (divisionPoint N Φ y m') ↔ IsFormal Φ ι r y (divisionPoint N Φ y m)) ∧
      formalPoint Φ ι r y (divisionPoint N Φ y m') = formalPoint Φ ι r y (divisionPoint N Φ y m) := by
  choose k hk using fun i => (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 (h i)
  obtain rfl : m' = m + N • k := funext fun i => by simp [← hk]
  obtain ⟨c, hc, e⟩ := theta_add_period G k
  have ne (x : ℂ) := mul_ne_zero hc (Complex.exp_ne_zero x)
  rw [map_add, map_nsmul, nsmul_divisionPoint hN, funext_iff]
  simp only [IsFormal, formalPoint, ratio, parameter, form_eq_mul (e _), e, mul_div_mul_left _ _ (ne _),
    mul_ne_zero_iff_left (ne _), implies_true, and_self]

def weilRoot (N : ℕ) : ℂ := (Complex.exp (2 * Real.pi * Complex.I / N) ^ 64)⁻¹

theorem isPrimitiveRoot_weilRoot (hN : Odd N) : IsPrimitiveRoot (weilRoot N) N :=
  ((Complex.isPrimitiveRoot_exp N hN.pos.ne').pow_of_coprime _ (hN.coprime_two_left.pow_left 6)).inv

theorem weilRoot_mul_pow {k : ℕ} (hk : k ≠ 0) : weilRoot (N * k) ^ k = weilRoot N := by
  rw [weilRoot, inv_pow, pow_right_comm, ← Complex.exp_nat_mul, Nat.cast_mul, ← div_div,
    mul_div_cancel₀ _ (by simpa), weilRoot]

theorem form_weil (G : IsGoodFibre Φ ι r y Z) (hN : N ≠ 0) (m m' : Fin (g + g) → ℤ) :
    letI ϑ := form Φ r y none
    letI a := divisionPoint N Φ y m
    letI b := divisionPoint N Φ y m'
    ϑ (N • a + b) * ϑ a * ϑ (N • b) =
      ϑ (a + N • b) * ϑ b * ϑ (N • a) * weilRoot N ^ (m ⬝ᵥ riemannForm ℤ g *ᵥ m') := by
  have period (k u) : form Φ r y none (u + divisionPoint 1 Φ y k) =
      form Φ r y none (divisionPoint 1 Φ y k) * Complex.exp (8 * (Φ.η y *ᵥ MumfordTateTateForms.zc k ⬝ᵥ u)) *
        form Φ r y none u := by
    obtain ⟨c, -, e⟩ := theta_add_period G k
    have : form Φ r y none (divisionPoint 1 Φ y k) = c := by
      simpa [G.form_zero] using form_eq_mul (r := r) (e 0) none
    rw [this, form_eq_mul (e u)]
  obtain ⟨l, -, fam⟩ := G.fam
  obtain ⟨Θ, -, hE, hP, hη, -⟩ := fam.klein y G.integral.mem
  have legendre := Θ.leg (MumfordTateTateForms.zc m) (MumfordTateTateForms.zc m')
  have pairing : MumfordTateTateForms.IntMatrixBilinearForm (riemannForm ℤ g) (MumfordTateTateForms.zc m) (MumfordTateTateForms.zc m') = (m ⬝ᵥ riemannForm ℤ g *ᵥ m' : ℤ) := by
    simp [MumfordTateTateForms.IntMatrixBilinearForm, MumfordTateTateForms.zc, dotProduct, mulVec, Finset.mul_sum, mul_assoc]
  rw [hE, hP, hη, G.std.E_eq, standardRiemannForm_eq_riemannForm, pairing] at legendre
  have key : Complex.exp (8 * (Φ.η y *ᵥ MumfordTateTateForms.zc m ⬝ᵥ divisionPoint N Φ y m')) =
      Complex.exp (8 * (Φ.η y *ᵥ MumfordTateTateForms.zc m' ⬝ᵥ divisionPoint N Φ y m)) *
        weilRoot N ^ (m ⬝ᵥ riemannForm ℤ g *ᵥ m') := by
    rw [weilRoot, ← Complex.exp_nat_mul, ← Complex.exp_neg, ← Complex.exp_int_mul, ← Complex.exp_add]
    congr 1
    simp only [divisionPoint_apply, mulVec_smul, dotProduct_smul, smul_eq_mul, Nat.cast_ofNat]
    linear_combination (-64 / N : ℂ) * legendre
  rw [nsmul_divisionPoint hN, nsmul_divisionPoint hN, add_comm (divisionPoint 1 Φ y m), period, period,
    key]
  ring

section labels
variable {κ : Type} {k : ℕ} {m m' : κ → ℤ} {s t : κ → ℤ_[p]}

def Labels (k : ℕ) (m : κ → ℤ) (t : κ → ℤ_[p]) : Prop :=
  ∀ i, (m i : ZMod (p ^ k)) = PadicInt.toZModPow k (t i)

theorem exists_labels (k : ℕ) (t : κ → ℤ_[p]) : ∃ m, Labels k m t :=
  ⟨fun i => (PadicInt.toZModPow k (t i)).val, fun i => by simp⟩

theorem labels_zero : Labels k 0 (0 : κ → ℤ_[p]) := fun i => by simp

theorem Labels.add (h : Labels k m s) (h' : Labels k m' t) : Labels k (m + m') (s + t) := fun i => by
  simp [h i, h' i]

theorem Labels.sub (h : Labels k m s) (h' : Labels k m' t) : Labels k (m - m') (s - t) := fun i => by
  simp [h i, h' i]

theorem Labels.zsmul (h : Labels k m t) (c : ℤ) : Labels k (c • m) (c • t) := fun i => by simp [h i]

theorem Labels.smul (h : Labels k m t) (c : ℤ_[p]) :
    Labels k ((PadicInt.toZModPow k c).val • m) (c • t) := fun i => by simp [h i]

theorem Labels.of_succ (h : Labels (k + 1) m t) : Labels k m t := fun i => by
  rw [← PadicInt.cast_toZModPow k (k + 1) k.le_succ, ← h i, ZMod.cast_intCast (pow_dvd_pow p k.le_succ)]

theorem Labels.mulVec [Fintype κ] (h : Labels k m t) (φ : Matrix κ κ ℤ) :
    Labels k (φ *ᵥ m) (φ.map (Int.cast : ℤ → ℤ_[p]) *ᵥ t) := fun i => by
  simp [Matrix.mulVec, dotProduct, h _]

theorem Labels.dotProduct [Fintype κ] (h : Labels k m s) (h' : Labels k m' t) :
    ((m ⬝ᵥ m' : ℤ) : ZMod (p ^ k)) = PadicInt.toZModPow k (s ⬝ᵥ t) := by
  simp [_root_.dotProduct, h _, h' _]

end labels

variable (Φ y w u v) in
def Takes (σ : ℂ ≃+* ℂ) : Prop := ∃ c : ℂ, ∀ i, σ (Φ.θ i y u) = c * Φ.θ i w v

theorem takes_of_isTateMatrix (std : LevelRing.Std Φ Z 0) (hy : y ∈ Φ.T) (hw : w ∈ Φ.T) {σ : ℂ ≃+* ℂ}
    {γ : Mx g ℤ_[p]} (hγ : IsTateMatrix σ (Z y) (Z w) γ) {k : ℕ} {t : Fin (g + g) → ℤ_[p]}
    (h : Labels k m t) (h' : Labels k m' (γ *ᵥ t)) :
    Takes Φ y w (divisionPoint (p ^ k) Φ y m) (divisionPoint (p ^ k) Φ w m') σ := by
  obtain ⟨β, hβ⟩ := std.th
  have coords {y} (hy : y ∈ Φ.T) (N m) : ∃ c : ℂ, c ≠ 0 ∧
      ∀ i, torsionPoint (Z y) N m (β i) = c * Φ.θ i y (divisionPoint N Φ y m) := by
    obtain ⟨ν, hν, e⟩ := hβ y hy
    have real : MumfordTateTateForms.rc (fun i => 8 * m i / N) = (8 / N : ℂ) • MumfordTateTateForms.zc m := by
      ext
      simp [MumfordTateTateForms.rc, MumfordTateTateForms.zc, mul_div_right_comm]
    have e (i) := e i fun i => 8 * m i / N
    simp only [Raw.Ψ, real, add_zero, x0_eq_coord, ← inv_mul_eq_iff_eq_mul₀ hν, ← mul_assoc] at e
    exact ⟨_, mul_ne_zero (inv_ne_zero hν) (Complex.exp_ne_zero _), fun i => (e i).symm⟩
  obtain ⟨c, hc⟩ := hγ k m m' (funext fun i => by rw [h' i, RingHom.map_mulVec, funext h]; rfl)
  obtain ⟨a, a0, ha⟩ := coords hy (p ^ k) m
  obtain ⟨b, -, hb⟩ := coords hw (p ^ k) m'
  refine ⟨(σ a)⁻¹ * (c * b), fun i => ?_⟩
  rw [mul_assoc, eq_inv_mul_iff_mul_eq₀ (by simpa), ← map_mul, ← ha, mul_assoc, ← hb]
  exact congrFun hc (β i)

end MainClauses.AnabelianReciprocity.ProP.Comparison.Fontaine
