import Gln.AbelianVarieties.UniformBounds.LatticeMarkingStatements

set_option autoImplicit false
noncomputable section
namespace AbelianUniformBounds.P.ConjugateMarking
open Matrix Complex ComplexConjugate

variable {g : ℕ}

def sg (R : Type) [Ring R] (g : ℕ) : SiegelZilberPink.Mat g R := diagonal (Sum.elim (fun _ => -1) (fun _ => 1))

theorem signMatrix_mul_self (R : Type) [Ring R] : sg R g * sg R g = 1 := by
  unfold sg; rw [diagonal_mul_diagonal, ← diagonal_one]; congr 1; funext i; cases i <;> simp

theorem signMatrix_transpose (R : Type) [Ring R] : (sg R g)ᵀ = sg R g := diagonal_transpose _

theorem intCastMatrix_signMatrix (R : Type) [Ring R] : zc R (sg ℤ g) = sg R g := by
  unfold zc sg; rw [diagonal_map (by simp)]; congr 1; funext i; cases i <;> simp

theorem signMatrix_mul_J_mul_signMatrix (R : Type) [CommRing R] : sg R g * J (Fin g) R * sg R g = -J (Fin g) R := by
  unfold sg; ext (i | i) (j | j) <;> simp [Matrix.J, diagonal_mul, mul_diagonal]

def fl (w : SiegelZilberPink.SymplecticIndex g → ℚ) : SiegelZilberPink.SymplecticIndex g → ℚ := Sum.elim (fun j => -w (.inl j)) (fun j => w (.inr j))

theorem ex_conj (z : ℂ) : conj (SiegelZilberPink.ex z) = SiegelZilberPink.ex (-conj z) := by
  unfold SiegelZilberPink.ex; rw [← Complex.exp_conj]; congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]; ring

theorem ex_neg (z : ℂ) : SiegelZilberPink.ex (-z) = (SiegelZilberPink.ex z)⁻¹ := by
  unfold SiegelZilberPink.ex; rw [← Complex.exp_neg]; congr 1; ring

theorem conj_ex_of {z : ℂ} (h : conj z = z) : conj (SiegelZilberPink.ex z) = (SiegelZilberPink.ex z)⁻¹ := by
  rw [ex_conj, h, ex_neg]

theorem th_bar (τ : SiegelZilberPink.Pt g) (w : SiegelZilberPink.SymplecticIndex g → ℚ) : SiegelZilberPink.th (-(τ.map conj)) (fl w) = conj (SiegelZilberPink.th τ w) := by
  unfold SiegelZilberPink.th
  rw [Complex.conj_tsum]
  congr 1; funext n
  dsimp only
  rw [ex_conj]
  congr 1
  simp only [fl, Sum.elim_inl, Sum.elim_inr, dotProduct, mulVec, Matrix.neg_apply, Matrix.map_apply,
    map_sub, map_add, map_div₀, map_sum, map_mul, map_neg, map_intCast, map_ratCast, map_ofNat,
    Rat.cast_neg, neg_mul, mul_neg, Finset.sum_neg_distrib, neg_neg, neg_sub]
  ring

theorem re_bar (τ : SiegelZilberPink.Pt g) : (-(τ.map conj)).map re = -(τ.map re) := by ext; simp
theorem im_bar (τ : SiegelZilberPink.Pt g) : (-(τ.map conj)).map im = τ.map im := by ext; simp

theorem siegel_bar {τ : SiegelZilberPink.Pt g} (h : τ ∈ SiegelZilberPink.siegel g) : -(τ.map conj) ∈ SiegelZilberPink.siegel g := by
  refine ⟨?_, ?_⟩
  · have h1 := h.1
    unfold Matrix.IsSymm at h1 ⊢
    rw [transpose_neg, ← transpose_map, h1]
  · rw [im_bar]; exact h.2

theorem cx_neg_conj_eq_neg_signMatrix_conj (τ : SiegelZilberPink.Pt g) : SiegelZilberPink.cx (-(τ.map conj)) = -(sg ℝ g * SiegelZilberPink.cx τ * sg ℝ g) := by
  unfold SiegelZilberPink.cx; rw [re_bar, im_bar]
  unfold sg
  ext (i | i) (j | j) <;> simp [diagonal_mul, mul_diagonal]

theorem cong_mul {N : ℕ} {A B : SiegelZilberPink.Mat g ℤ} (h : SiegelZilberPink.Cong N A B) (X Y : SiegelZilberPink.Mat g ℤ) :
    SiegelZilberPink.Cong N (X * A * Y) (X * B * Y) := by
  intro i j
  have e : X * A * Y - X * B * Y = X * (A - B) * Y := by rw [Matrix.mul_sub, Matrix.sub_mul]
  rw [e]
  simp only [mul_apply]
  apply Finset.dvd_sum; intro k _
  apply Dvd.dvd.mul_right
  apply Finset.dvd_sum; intro l _
  exact Dvd.dvd.mul_left (h l k) _

theorem cong_neg {N : ℕ} {A B : SiegelZilberPink.Mat g ℤ} (h : SiegelZilberPink.Cong N A B) : SiegelZilberPink.Cong N (-A) (-B) := by
  intro i j
  rw [show -A - -B = -(A - B) by abel, Matrix.neg_apply]
  exact (dvd_neg).mpr (h i j)

theorem signMatrix_mulVec_div_eq_fl (N : ℕ) (v : SiegelZilberPink.SymplecticIndex g → ℤ) :
    (fun i => (((sg ℤ g *ᵥ v) i : ℤ) : ℚ) / (N : ℚ)) = fl (fun i => ((v i : ℤ) : ℚ) / (N : ℚ)) := by
  funext i; cases i <;> simp [fl, sg, mulVec_diagonal, neg_div]

theorem mark_bar {σ σ₀ : ℂ ≃+* ℂ} (hc : ∀ z, σ₀ z = conj (σ (conj z))) {τ : SiegelZilberPink.Pt g}
    {u : ℕ → SiegelZilberPink.Mat g ℤ} (m : SiegelZilberPink.Mark σ₀ τ τ u) :
    SiegelZilberPink.Mark σ (-(τ.map conj)) (-(τ.map conj)) (fun N => sg ℤ g * u N * sg ℤ g) where
  src := siegel_bar m.src
  tgt := siegel_bar m.src
  coh N N' h0 hd := cong_mul (m.coh N N' h0 hd) _ _
  mul N hN := by
    have hs : ∀ w, σ w = conj (σ₀ (conj w)) := fun w => by
      rw [hc, Complex.conj_conj, Complex.conj_conj]
    obtain ⟨k, hk, hk'⟩ := m.mul N hN
    refine ⟨k, ?_, ?_⟩
    · rw [hs, conj_ex_of (by simp), map_inv₀, hk, map_inv₀, conj_ex_of (by simp), inv_inv]
    · have e1 : (sg ℤ g * u N * sg ℤ g)ᵀ * J (Fin g) ℤ * (sg ℤ g * u N * sg ℤ g) =
          -(sg ℤ g * ((u N)ᵀ * J (Fin g) ℤ * u N) * sg ℤ g) := by
        rw [transpose_mul, transpose_mul, signMatrix_transpose]
        have e2 : sg ℤ g * ((u N)ᵀ * sg ℤ g) * J (Fin g) ℤ * (sg ℤ g * u N * sg ℤ g) =
            sg ℤ g * (u N)ᵀ * (sg ℤ g * J (Fin g) ℤ * sg ℤ g) * u N * sg ℤ g := by
          simp only [Matrix.mul_assoc]
        rw [e2, signMatrix_mul_J_mul_signMatrix]
        simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
      have e3 : -(sg ℤ g * (k • J (Fin g) ℤ) * sg ℤ g) = k • J (Fin g) ℤ := by
        rw [Matrix.mul_smul, Matrix.smul_mul, signMatrix_mul_J_mul_signMatrix, smul_neg, neg_neg]
      rw [e1, ← e3]
      exact cong_neg (cong_mul hk' _ _)
  val := by
    obtain ⟨κ, hκ, hv⟩ := m.val
    refine ⟨conj κ, by simpa using hκ, fun N N' hN' hd y => ?_⟩
    have hs : ∀ w, σ w = conj (σ₀ (conj w)) := fun w => by
      rw [hc, Complex.conj_conj, Complex.conj_conj]
    have hy : y = sg ℤ g *ᵥ (sg ℤ g *ᵥ y) := by rw [mulVec_mulVec, signMatrix_mul_self, one_mulVec]
    have hu : (sg ℤ g * u N' * sg ℤ g) *ᵥ y = sg ℤ g *ᵥ (u N' *ᵥ (sg ℤ g *ᵥ y)) := by
      rw [mulVec_mulVec, mulVec_mulVec]
    have l1 : (fun i => ((y i : ℤ) : ℚ) / (N : ℚ)) = fl (fun i => (((sg ℤ g *ᵥ y) i : ℤ) : ℚ) / (N : ℚ)) := by
      conv_lhs => rw [hy]
      exact signMatrix_mulVec_div_eq_fl N _
    rw [hu, signMatrix_mulVec_div_eq_fl, l1, th_bar, hs, Complex.conj_conj, hv N N' hN' hd, map_mul, th_bar]

theorem reduceMod_mul_rectangular {κ ι μ : Type} [Fintype ι] (n : ℕ+) (a : Matrix κ ι AbelianUniformBounds.ProfiniteIntegerRing) (b : Matrix ι μ AbelianUniformBounds.ProfiniteIntegerRing) :
    AbelianUniformBounds.rd n (a * b) = AbelianUniformBounds.rd n a * AbelianUniformBounds.rd n b := by
  ext i j; simp [AbelianUniformBounds.rd, mul_apply]

theorem reduceMod_intCast_eq_intCast_zmod {κ ι : Type} (n : ℕ+) (a : Matrix κ ι ℤ) : AbelianUniformBounds.rd n (zc AbelianUniformBounds.ProfiniteIntegerRing a) = zc (ZMod n) a := by
  ext i j; simp [AbelianUniformBounds.rd, zc]

end AbelianUniformBounds.P.ConjugateMarking

open Matrix ComplexConjugate AbelianUniformBounds.P.ConjugateMarking in
theorem AbelianUniformBounds.P.markingConjugate_holds₂ : AbelianUniformBounds.MarkingConjugate := by
  intro k ι _ _ L c hc hL
  obtain ⟨h, τ, E, φ, hh, hτ, hE, hJ, hj, hm⟩ := hL
  refine ⟨h, -(τ.map conj), -E, fun i => φ i * sg ℤ h, hh, siegel_bar hτ, by rw [transpose_neg, hE], ?_, ?_, ?_⟩
  · have e : ∀ i, (AbelianUniformBounds.zc ℚ (φ i * sg ℤ h))ᵀ * -E * AbelianUniformBounds.zc ℚ (φ i * sg ℤ h) =
        -(sg ℚ h * ((AbelianUniformBounds.zc ℚ (φ i))ᵀ * E * AbelianUniformBounds.zc ℚ (φ i)) * sg ℚ h) := by
      intro i; rw [AbelianUniformBounds.intCastMatrix_mul₃, intCastMatrix_signMatrix, transpose_mul, signMatrix_transpose]
      simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
    rw [Finset.sum_congr rfl (fun i _ => e i), Finset.sum_neg_distrib, ← Finset.sum_mul, ← Finset.mul_sum, hJ,
      signMatrix_mul_J_mul_signMatrix, neg_neg]
  · intro i
    dsimp only
    rw [show (L.bar c).j = -L.j from rfl]
    rw [AbelianUniformBounds.intCastMatrix_mul₃, intCastMatrix_signMatrix, cx_neg_conj_eq_neg_signMatrix_conj, neg_neg]
    have e := hj i
    calc AbelianUniformBounds.zc ℝ (φ i) * sg ℝ h * (sg ℝ h * SiegelZilberPink.cx τ * sg ℝ h)
        = -(AbelianUniformBounds.zc ℝ (φ i) * -SiegelZilberPink.cx τ) * sg ℝ h := by
          rw [Matrix.mul_neg, neg_neg]
          simp only [← Matrix.mul_assoc]
          rw [Matrix.mul_assoc (AbelianUniformBounds.zc ℝ (φ i)) (sg ℝ h) (sg ℝ h), signMatrix_mul_self, Matrix.mul_one]
      _ = -L.j * (AbelianUniformBounds.zc ℝ (φ i) * sg ℝ h) := by
          rw [e]; simp only [Matrix.neg_mul, Matrix.mul_assoc]
  · intro σ
    obtain ⟨u, ⟨u', hmk, hrd⟩, hu⟩ := hm (c σ)
    refine ⟨AbelianUniformBounds.zc AbelianUniformBounds.ProfiniteIntegerRing (sg ℤ h) * u * AbelianUniformBounds.zc AbelianUniformBounds.ProfiniteIntegerRing (sg ℤ h), ⟨fun N => sg ℤ h * u' N * sg ℤ h, mark_bar (hc σ) hmk, ?_⟩, ?_⟩
    · intro N
      rw [reduceMod_mul_rectangular, reduceMod_mul_rectangular, reduceMod_intCast_eq_intCast_zmod, hrd N]
      dsimp only
      rw [AbelianUniformBounds.intCastMatrix_mul₃, AbelianUniformBounds.intCastMatrix_mul₃]
    · intro i
      dsimp only
      rw [show (L.bar c).ρ σ = L.ρ (c σ) from rfl]
      rw [AbelianUniformBounds.intCastMatrix_mul₃, intCastMatrix_signMatrix]
      simp only [← Matrix.mul_assoc]
      rw [Matrix.mul_assoc (AbelianUniformBounds.zc AbelianUniformBounds.ProfiniteIntegerRing (φ i)) (sg AbelianUniformBounds.ProfiniteIntegerRing h) (sg AbelianUniformBounds.ProfiniteIntegerRing h), signMatrix_mul_self, Matrix.mul_one, hu i]
