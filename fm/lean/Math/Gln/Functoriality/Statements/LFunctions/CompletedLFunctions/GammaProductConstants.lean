import Gln.Functoriality.SmallRank.Statements.CMFields.InductionDescent
import Gln.Functoriality.Statements.Statements.CompletedLFunctions.ModelDefs
import Gln.Functoriality.SmallRank.AutomorphicForms.TotallyRealBaseChange.ArchimedeanData
section
open NumberField Filter Complex
open scoped Topology
noncomputable section
namespace CompletedLFunctionTheory.GammaProductConstants
open BaseChangeAndInduction SymmetricPowerDeduction TotallyRealFunctoriality TotallyRealFunctoriality.Rx
theorem gRT (e : ℕ) (u s : ℂ) (h : Complex.sin (Real.pi * (s + u)) ≠ 0) :
    gR e u s * (Gammaℂ (s + u) * T e (s + u)) = I ^ e := by
  have one : ∀ x : ℂ, Complex.sin (Real.pi * x) ≠ 0 → ∀ n : ℕ, x ≠ -(n : ℂ) := fun x h n e =>
    not_int h (-(n : ℤ)) (by rw [e]; push_cast; rfl)
  obtain ⟨m, rfl | rfl⟩ : ∃ m, e = 2 * m ∨ e = 2 * m + 1 := ⟨e / 2, by omega⟩
  · rw [show I ^ (2 * m) = (-1) ^ m by rw [pow_mul, I_sq]]
    set x := s + u with hx
    have b := Complex.inv_Gammaℝ_one_sub (one x h)
    have nb : (Gammaℝ (1 - x))⁻¹ ≠ 0 := inv_ne_zero fun z => by
      obtain ⟨n, e⟩ := Complex.Gammaℝ_eq_zero_iff.1 z
      exact not_int h (2 * n + 1 : ℤ) (by push_cast; linear_combination -e)
    have e2 : (2 * m) % 2 = 0 := by omega
    have : gR (2 * m) u s = (Gammaℝ x)⁻¹ / (Gammaℝ (1 - x))⁻¹ := by
      simp only [gR, RankinSelbergTheory.iR, e2, pow_zero, one_mul, Nat.cast_zero, add_zero, ← hx]
      rw [show 1 - s - u = 1 - x by rw [hx]; ring]
    rw [this, T_ev]
    rw [div_mul_eq_mul_div, div_eq_iff nb, b]
    ring
  · rw [show I ^ (2 * m + 1) = I * (-1) ^ m by rw [pow_succ, pow_mul, I_sq, mul_comm]]
    set x := s + u with hx
    have b := Complex.inv_Gammaℝ_two_sub (one x h)
    have nb : (Gammaℝ (2 - x))⁻¹ ≠ 0 := inv_ne_zero fun z => by
      obtain ⟨n, e⟩ := Complex.Gammaℝ_eq_zero_iff.1 z
      exact not_int h (2 * n + 2 : ℤ) (by push_cast; linear_combination -e)
    have e2 : (2 * m + 1) % 2 = 1 := by omega
    have : gR (2 * m + 1) u s = I * ((Gammaℝ (x + 1))⁻¹ / (Gammaℝ (2 - x))⁻¹) := by
      simp only [gR, RankinSelbergTheory.iR, e2, pow_one, Nat.cast_one, ← hx, mul_div_assoc]
      rw [show 1 - s - u + 1 = 2 - x by rw [hx]; ring]
    rw [this, trigFactor_odd]
    rw [mul_assoc, div_mul_eq_mul_div, ← mul_div_assoc, div_eq_iff nb, b]
    ring
theorem realGammaFactor_mul_eq_discreteSeries (k e₁ e₂ : ℕ) (u₁ u₂ U : ℂ) (h : e₁ = k + 1 + e₂) (h₁ : u₁ = U + (k : ℂ) / 2) (h₂ : u₂ = U - (k : ℂ) / 2) :
    MeromorphicEq (fun s => gR e₁ u₁ s * gR e₂ u₂ s) fun s => I ^ (k + 1) * ComplexGammaRatio ((k : ℂ) / 2) U s := by
  subst h h₁ h₂
  set c₁ : ℂ := I ^ (k + 1 + e₂) with hc₁
  set c₂ : ℂ := I ^ e₂ with hc₂
  have σ : ((-1 : ℂ) ^ e₂) * (-1) ^ e₂ = 1 := by rw [← mul_pow]; simp
  have hc : (-1) ^ e₂ * (c₁ * c₂) = I ^ (k + 1) := by
    have t : (I ^ e₂ * I ^ e₂ : ℂ) = (-1) ^ e₂ := by rw [← mul_pow, I_mul_I]
    rw [hc₁, hc₂, pow_add I (k + 1)]
    linear_combination ((-1) ^ e₂ * I ^ (k + 1)) * t + I ^ (k + 1) * σ
  rw [← hc]
  filter_upwards [InductionCentralCharacter.sin_ev (U + (k : ℂ) / 2), InductionCentralCharacter.sin_ev (U - (k : ℂ) / 2)] with s a b
  have h1 := gRT (k + 1 + e₂) _ _ a
  have h2 := gRT e₂ _ _ b
  rw [← hc₁] at h1
  rw [← hc₂] at h2
  set x := s + (U - (k : ℂ) / 2) with hx
  have hx1 : s + (U + (k : ℂ) / 2) = x + k := by rw [hx]; ring
  rw [hx1] at h1 a
  have y1 : T (k + 1 + e₂) (x + k) = Complex.sin (Real.pi * (x - e₂) / 2) := by
    rw [T, ← Complex.cos_sub_pi_div_two]
    congr 1; push_cast; ring
  have y2 : T e₂ x = Complex.cos (Real.pi * (x - e₂) / 2) := rfl
  have sn : Complex.sin (Real.pi * x) = (-1) ^ e₂ * (2 * Complex.sin (Real.pi * (x - e₂) / 2) * Complex.cos (Real.pi * (x - e₂) / 2)) := by
    rw [← Complex.sin_two_mul, show 2 * ((Real.pi : ℂ) * (x - e₂) / 2) = Real.pi * x - e₂ * Real.pi by ring,
      Complex.sin_antiperiodic.sub_nat_mul_eq e₂, ← mul_assoc, ← mul_pow]
    simp
  rw [y1] at h1
  rw [y2] at h2
  have g2 := InductionCentralCharacter.gammaComplex_mul_gammaComplex_one_sub₂ x
  have g1 := InductionCentralCharacter.gammaComplex_mul_gammaComplex_one_sub₂ (x + k)
  have G1 : Gammaℂ (x + k) ≠ 0 := fun e => by
    rw [e, zero_mul] at g1; exact (div_ne_zero two_ne_zero a) g1.symm
  have g2' : Gammaℂ x * Gammaℂ (1 - x) * Complex.sin (Real.pi * x) = 2 := by
    rw [g2]; field_simp
  have G2 : Gammaℂ x ≠ 0 := fun e => by
    rw [e] at g2'; simp at g2'
  rw [ComplexGammaRatio, show s + U + (k : ℂ) / 2 = x + k by rw [← hx1]; ring, show 1 - s - U + (k : ℂ) / 2 = 1 - x by rw [hx]; ring,
    eq_comm, mul_div_assoc', div_eq_iff G1]
  apply mul_left_cancel₀ (mul_ne_zero G2 b)
  have M : gR (k + 1 + e₂) (U + (k : ℂ) / 2) s * gR e₂ (U - (k : ℂ) / 2) s * (Gammaℂ (x + k) * Gammaℂ x) *
      (Complex.sin (Real.pi * (x - e₂) / 2) * Complex.cos (Real.pi * (x - e₂) / 2)) = c₁ * c₂ := by
    rw [← h1, ← h2]; ring
  linear_combination ((-1) ^ e₂ * (c₁ * c₂)) * g2' - (Gammaℂ x * (gR (k + 1 + e₂) (U + (k : ℂ) / 2) s * gR e₂ (U - (k : ℂ) / 2) s) * Gammaℂ (x + k)) * sn - (2 * (-1) ^ e₂) * M
end CompletedLFunctionTheory.GammaProductConstants
end
end
section
open NumberField Filter Complex
open scoped Topology
noncomputable section
namespace CompletedLFunctionTheory.GammaProductConstants
open BaseChangeAndInduction SymmetricPowerDeduction TotallyRealFunctoriality TotallyRealFunctoriality.Rx
def blockGammaFactor₂ (a : RI × ℝ) (s : ℂ) : ℂ :=
  match a.1 with
  | .inl c => gR c.1.toNat ((a.2 : ℂ) + c.2 * I) s
  | .inr c => I ^ ((c.1 : ℕ) + 1) * ComplexGammaRatio (((c.1 : ℕ) : ℂ) / 2) ((a.2 : ℂ) + c.2 * I) s
def multisetGammaFactor₂ (m : Multiset (RI × ℝ)) (s : ℂ) : ℂ := (m.map fun a => blockGammaFactor₂ a s).prod
theorem qM_zero_eq_one (s) : multisetGammaFactor₂ 0 s = 1 := by simp [multisetGammaFactor₂]
theorem qM_add_eq_mul (m m' s) : multisetGammaFactor₂ (m + m') s = multisetGammaFactor₂ m s * multisetGammaFactor₂ m' s := by simp [multisetGammaFactor₂]
theorem qM_singleton_eq_qB (a s) : multisetGammaFactor₂ {a} s = blockGammaFactor₂ a s := by simp [multisetGammaFactor₂]
theorem qM_bind_eq_prod_map {ι : Type} (A : Multiset ι) (f : ι → Multiset (RI × ℝ)) (s) :
    multisetGammaFactor₂ (A.bind f) s = (A.map fun a => multisetGammaFactor₂ (f a) s).prod := by
  induction A using Multiset.induction_on with
  | empty => simp [qM_zero_eq_one]
  | cons a A ih => simp only [Multiset.cons_bind, Multiset.map_cons, Multiset.prod_cons, ← ih, qM_add_eq_mul]
theorem realGammaFactor_eq_of_mod_two_eq {e e' : ℕ} (h : e % 2 = e' % 2) (u s : ℂ) : gR e u s = gR e' u s := by
  simp only [gR, RankinSelbergTheory.iR, h]
theorem qM_map_D_eq_I_pow_mul_Kc (m : ℕ) (t x : ℝ) (s) : multisetGammaFactor₂ ((RI.D m t).map fun c => (c, x)) s =
    I ^ (m + 1) * ComplexGammaRatio ((m : ℂ) / 2) ((x : ℂ) + t * I) s := by
  rw [RI.D]
  split_ifs with h
  · rw [Multiset.map_singleton, qM_singleton_eq_qB]
    rfl
  · obtain rfl : m = 0 := by omega
    rw [show ({.inl (false, t), .inl (true, t)} : Multiset RI).map (fun c => (c, x)) =
      {(.inl (false, t), x)} + {(.inl (true, t), x)} from rfl, qM_add_eq_mul, qM_singleton_eq_qB, qM_singleton_eq_qB, ComplexGammaRatio]
    set U := (x : ℂ) + t * I with hU
    show gR 0 U s * gR 1 U s = _
    have a : gR 0 U s = Gammaℝ (1 - s - U) / Gammaℝ (s + U) := by simp [gR, RankinSelbergTheory.iR]; ring
    have b : gR 1 U s = I * (Gammaℝ (1 - s - U + 1) / Gammaℝ (s + U + 1)) := by simp [gR, RankinSelbergTheory.iR]; ring
    rw [a, b]
    simp only [Nat.cast_zero, zero_div, add_zero, zero_add, pow_one]
    rw [← Complex.Gammaℝ_mul_Gammaℝ_add_one, ← Complex.Gammaℝ_mul_Gammaℝ_add_one]
    ring
theorem gammaProduct_tensor_character_character (c d : Bool × ℝ) (x y : ℝ) (ε ε' : ℕ) :
    MeromorphicEq (G (tn (Ex (.inl c, x) ε) (Ex (.inl d, y) ε')) 0)
      (multisetGammaFactor₂ ((RI.realWeilTensorDecomposition (.inl c) (.inl d)).map fun r => (r, x + y))) := MeromorphicEq.of_eq fun s => by
  have e : G (tn (Ex (.inl c, x) ε) (Ex (.inl d, y) ε')) 0 s =
    gR (c.1.toNat + d.1.toNat) ((x : ℂ) + c.2 * I + ((y : ℂ) + d.2 * I)) s := by simp [G, tn, Ex_l]
  rw [e, RI.realWeilTensorDecomposition, Multiset.map_singleton, qM_singleton_eq_qB]
  show _ = gR (xor c.1 d.1).toNat (((x + y : ℝ) : ℂ) + ((c.2 + d.2 : ℝ) : ℂ) * I) s
  rw [realGammaFactor_eq_of_mod_two_eq (e' := (xor c.1 d.1).toNat) (by cases c.1 <;> cases d.1 <;> rfl)]
  congr 1
  push_cast; ring
theorem gammaProduct_tensor_character_discrete (c : Bool × ℝ) (d : ℕ+ × ℝ) (x y : ℝ) (ε ε' : ℕ) :
    MeromorphicEq (G (tn (Ex (.inl c, x) ε) (Ex (.inr d, y) ε')) 0)
      (multisetGammaFactor₂ ((RI.realWeilTensorDecomposition (.inl c) (.inr d)).map fun r => (r, x + y))) := by
  refine (MeromorphicEq.of_eq (g := fun s => gR (c.1.toNat + ((d.1 : ℕ) + 1 + ε')) ((x : ℂ) + c.2 * I + ((y : ℂ) + d.2 * I + ((d.1 : ℕ) : ℂ) / 2)) s *
      gR (c.1.toNat + ε') ((x : ℂ) + c.2 * I + ((y : ℂ) + d.2 * I - ((d.1 : ℕ) : ℂ) / 2)) s)
    fun s => by simp [G, tn, Ex_l, Ex_r]).trans ?_
  refine (realGammaFactor_mul_eq_discreteSeries (d.1 : ℕ) _ _ _ (((x + y : ℝ) : ℂ) + ((c.2 + d.2 : ℝ) : ℂ) * I) (e₂ := c.1.toNat + ε') (by omega) ?_ ?_).trans
    (MeromorphicEq.of_eq fun s => ?_)
  · push_cast; ring
  · push_cast; ring
  · rw [RI.realWeilTensorDecomposition, Multiset.map_singleton, qM_singleton_eq_qB]; rfl
theorem gammaProduct_tensor_discrete_character (c : ℕ+ × ℝ) (d : Bool × ℝ) (x y : ℝ) (ε ε' : ℕ) :
    MeromorphicEq (G (tn (Ex (.inr c, x) ε) (Ex (.inl d, y) ε')) 0)
      (multisetGammaFactor₂ ((RI.realWeilTensorDecomposition (.inr c) (.inl d)).map fun r => (r, x + y))) := by
  refine (MeromorphicEq.of_eq (g := fun s => gR ((c.1 : ℕ) + 1 + ε + d.1.toNat) ((x : ℂ) + c.2 * I + ((c.1 : ℕ) : ℂ) / 2 + ((y : ℂ) + d.2 * I)) s *
      gR (ε + d.1.toNat) ((x : ℂ) + c.2 * I - ((c.1 : ℕ) : ℂ) / 2 + ((y : ℂ) + d.2 * I)) s)
    fun s => by simp [G, tn, Ex_l, Ex_r]).trans ?_
  refine (realGammaFactor_mul_eq_discreteSeries (c.1 : ℕ) _ _ _ (((x + y : ℝ) : ℂ) + ((c.2 + d.2 : ℝ) : ℂ) * I) (e₂ := ε + d.1.toNat) (by omega) ?_ ?_).trans
    (MeromorphicEq.of_eq fun s => ?_)
  · push_cast; ring
  · push_cast; ring
  · rw [RI.realWeilTensorDecomposition, Multiset.map_singleton, qM_singleton_eq_qB]; rfl
theorem gammaProduct_tensor_discrete_discrete (c d : ℕ+ × ℝ) (x y : ℝ) (ε ε' : ℕ) :
    MeromorphicEq (G (tn (Ex (.inr c, x) ε) (Ex (.inr d, y) ε')) 0)
      (multisetGammaFactor₂ ((RI.realWeilTensorDecomposition (.inr c) (.inr d)).map fun r => (r, x + y))) := by
  set k : ℕ := ↑c.1 with hk
  set l : ℕ := ↑d.1 with hl
  set U : ℂ := (x : ℂ) + c.2 * I with hU
  set V : ℂ := (y : ℂ) + d.2 * I with hV
  set Y : ℂ := ((x + y : ℝ) : ℂ) + ((c.2 + d.2 : ℝ) : ℂ) * I with hY
  have hYe : Y = U + V := by rw [hY, hU, hV]; push_cast; ring
  have E : ∀ s, multisetGammaFactor₂ ((RI.realWeilTensorDecomposition (.inr c) (.inr d)).map fun r => (r, x + y)) s =
      (I ^ (k + l + 1) * ComplexGammaRatio (((k + l : ℕ) : ℂ) / 2) Y s) *
        (I ^ (((k : ℤ) - l).natAbs + 1) * ComplexGammaRatio (((((k : ℤ) - l).natAbs : ℕ) : ℂ) / 2) Y s) := fun s => by
    rw [show RI.realWeilTensorDecomposition (.inr c) (.inr d) = RI.D (k + l) (c.2 + d.2) + RI.D (((k : ℤ) - l).natAbs) (c.2 + d.2) from rfl,
      Multiset.map_add, qM_add_eq_mul, qM_map_D_eq_I_pow_mul_Kc, qM_map_D_eq_I_pow_mul_Kc]
  let g1 := gR (k + 1 + ε + (l + 1 + ε')) (U + (k : ℂ) / 2 + (V + (l : ℂ) / 2))
  let g2 := gR (k + 1 + ε + ε') (U + (k : ℂ) / 2 + (V - (l : ℂ) / 2))
  let g3 := gR (ε + (l + 1 + ε')) (U - (k : ℂ) / 2 + (V + (l : ℂ) / 2))
  let g4 := gR (ε + ε') (U - (k : ℂ) / 2 + (V - (l : ℂ) / 2))
  have F : ∀ s, G (tn (Ex (.inr c, x) ε) (Ex (.inr d, y) ε')) 0 s = g1 s * (g2 s * (g3 s * g4 s)) := fun s => by
    simp [G, tn, Ex_r, g1, g2, g3, g4, ← hk, ← hl, ← hU, ← hV]
    ring
  rcases le_total l k with h | h
  · have p1 := realGammaFactor_mul_eq_discreteSeries k (e₁ := k + 1 + ε + (l + 1 + ε')) (e₂ := ε + (l + 1 + ε')) (U := Y + (l : ℂ) / 2) (by omega)
      (u₁ := U + (k : ℂ) / 2 + (V + (l : ℂ) / 2)) (u₂ := U - (k : ℂ) / 2 + (V + (l : ℂ) / 2)) (by rw [hYe]; ring) (by rw [hYe]; ring)
    have p2 := realGammaFactor_mul_eq_discreteSeries k (e₁ := k + 1 + ε + ε') (e₂ := ε + ε') (U := Y - (l : ℂ) / 2) (by omega)
      (u₁ := U + (k : ℂ) / 2 + (V - (l : ℂ) / 2)) (u₂ := U - (k : ℂ) / 2 + (V - (l : ℂ) / 2)) (by rw [hYe]; ring) (by rw [hYe]; ring)
    refine (MeromorphicEq.of_eq F).trans ((MeromorphicEq.of_eq fun s => ?_).trans ((p1.mul p2).trans (MeromorphicEq.of_eq fun s => ?_)))
    · show g1 s * (g2 s * (g3 s * g4 s)) = g1 s * g3 s * (g2 s * g4 s)
      ring
    · have m := Kc_add_mul_Kc_sub_swap ((k : ℂ) / 2) ((l : ℂ) / 2) Y s
      have n : ((k : ℤ) - l).natAbs = k - l := by omega
      have i : (I ^ (k + l + 1) * I ^ (k - l + 1) : ℂ) = I ^ (k + 1) * I ^ (k + 1) := by
        rw [← pow_add, ← pow_add]; congr 1; omega
      rw [E, n, Nat.cast_sub h, show (((k + l : ℕ) : ℂ) / 2) = (k : ℂ) / 2 + (l : ℂ) / 2 by push_cast; ring,
        show (((k : ℂ) - l) / 2) = (k : ℂ) / 2 - (l : ℂ) / 2 by ring]
      linear_combination (I ^ (k + 1) * I ^ (k + 1)) * m - (ComplexGammaRatio ((k : ℂ) / 2 + (l : ℂ) / 2) Y s * ComplexGammaRatio ((k : ℂ) / 2 - (l : ℂ) / 2) Y s) * i
  · have p1 := realGammaFactor_mul_eq_discreteSeries l (e₁ := k + 1 + ε + (l + 1 + ε')) (e₂ := k + 1 + ε + ε') (U := Y + (k : ℂ) / 2) (by omega)
      (u₁ := U + (k : ℂ) / 2 + (V + (l : ℂ) / 2)) (u₂ := U + (k : ℂ) / 2 + (V - (l : ℂ) / 2)) (by rw [hYe]; ring) (by rw [hYe]; ring)
    have p2 := realGammaFactor_mul_eq_discreteSeries l (e₁ := ε + (l + 1 + ε')) (e₂ := ε + ε') (U := Y - (k : ℂ) / 2) (by omega)
      (u₁ := U - (k : ℂ) / 2 + (V + (l : ℂ) / 2)) (u₂ := U - (k : ℂ) / 2 + (V - (l : ℂ) / 2)) (by rw [hYe]; ring) (by rw [hYe]; ring)
    refine (MeromorphicEq.of_eq F).trans ((MeromorphicEq.of_eq fun s => ?_).trans ((p1.mul p2).trans (MeromorphicEq.of_eq fun s => ?_)))
    · show g1 s * (g2 s * (g3 s * g4 s)) = g1 s * g2 s * (g3 s * g4 s)
      ring
    · have m := Kc_add_mul_Kc_sub_swap ((l : ℂ) / 2) ((k : ℂ) / 2) Y s
      have n : ((k : ℤ) - l).natAbs = l - k := by omega
      have i : (I ^ (k + l + 1) * I ^ (l - k + 1) : ℂ) = I ^ (l + 1) * I ^ (l + 1) := by
        rw [← pow_add, ← pow_add]; congr 1; omega
      rw [E, n, Nat.cast_sub h, show (((k + l : ℕ) : ℂ) / 2) = (l : ℂ) / 2 + (k : ℂ) / 2 by push_cast; ring,
        show (((l : ℂ) - k) / 2) = (l : ℂ) / 2 - (k : ℂ) / 2 by ring]
      linear_combination (I ^ (l + 1) * I ^ (l + 1)) * m - (ComplexGammaRatio ((l : ℂ) / 2 + (k : ℂ) / 2) Y s * ComplexGammaRatio ((l : ℂ) / 2 - (k : ℂ) / 2) Y s) * i
theorem gammaProduct_tensor_irreducible (a b : RI × ℝ) (ε ε' : ℕ) :
    MeromorphicEq (G (tn (Ex a ε) (Ex b ε')) 0) (multisetGammaFactor₂ ((RI.realWeilTensorDecomposition a.1 b.1).map fun c => (c, a.2 + b.2))) := by
  obtain ⟨c | c, x⟩ := a <;> obtain ⟨d | d, y⟩ := b
  · exact gammaProduct_tensor_character_character ..
  · exact gammaProduct_tensor_character_discrete ..
  · exact gammaProduct_tensor_discrete_character ..
  · exact gammaProduct_tensor_discrete_discrete ..
theorem gammaProduct_tensor_blocks (M M' : Bk) : MeromorphicEq (G (tn (ex M) (ex M')) 0)
    (multisetGammaFactor₂ (Loc.tenP (l := WeilDeligneTheory.locR) (M.map Prod.fst) (M'.map Prod.fst))) := by
  have e : Loc.tenP (l := WeilDeligneTheory.locR) (M.map Prod.fst) (M'.map Prod.fst) =
      M.bind fun m => M'.bind fun m' => (RI.realWeilTensorDecomposition m.1.1 m'.1.1).map fun c => (c, m.1.2 + m'.1.2) := by
    show (M.map Prod.fst : Multiset (RI × ℝ)).bind (fun a => (M'.map Prod.fst : Multiset (RI × ℝ)).bind fun b =>
      (RI.realWeilTensorDecomposition a.1 b.1).map fun c => (c, a.2 + b.2)) = _
    simp only [Multiset.bind, Multiset.map_map, Function.comp_def]
  rw [e]
  refine (MeromorphicEq.of_eq fun s => ?_).trans ((MeromorphicEq.mprod M fun m _ => MeromorphicEq.mprod M' fun m' _ => gammaProduct_tensor_irreducible m.1 m'.1 m.2 m'.2).trans (MeromorphicEq.of_eq fun s => ?_))
  · rw [ex, tn_bind_left, G_bind]
    refine congrArg _ (Multiset.map_congr rfl fun m _ => ?_)
    rw [ex, tn_bind_right, G_bind]
  · rw [qM_bind_eq_prod_map]
    refine congrArg _ (Multiset.map_congr rfl fun m _ => ?_)
    rw [qM_bind_eq_prod_map]
end CompletedLFunctionTheory.GammaProductConstants
end
end
section
open NumberField Filter Complex
open scoped Classical
noncomputable section
namespace CompletedLFunctionTheory.GammaProductConstants
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk Langlands
open BaseChangeAndInduction
def realRootNumber (a : SymmetricPowerDeduction.RI × ℝ) : ℂ :=
  Sum.elim (fun p : Bool × ℝ => I ^ p.1.toNat) (fun p : ℕ+ × ℝ => I ^ ((p.1 : ℕ) + 1)) a.1
theorem realEpsilon_one_eq_prod_realRootNumber (φ : ArchimedeanWeilGroup.RealParameter₃) (s : ℂ) : eR 1 φ s = (φ.map realRootNumber).prod := by
  simp only [eR]
  refine congrArg _ (Multiset.map_congr rfl fun a _ => ?_)
  rcases a with ⟨p | p, x⟩ <;> simp [chR, realRootNumber]
theorem LR_eq (φ : ArchimedeanWeilGroup.RealParameter₃) (s : ℂ) : LR φ s = (φ.map fun a => SymmetricPowerDeduction.RI.RealWeilLFactorInv a.1 (s + a.2)).prod := rfl
theorem LR_dual (φ : ArchimedeanWeilGroup.RealParameter₃) (s : ℂ) : LR (SymmetricPowerDeduction.Loc.dualP (l := WeilDeligneTheory.locR) φ) s =
    (φ.map fun a => SymmetricPowerDeduction.RI.RealWeilLFactorInv (SymmetricPowerDeduction.RI.dual a.1) (s + ((-a.2 : ℝ) : ℂ))).prod :=
  congrArg Multiset.prod (Multiset.map_map (fun a : SymmetricPowerDeduction.RI × ℝ => SymmetricPowerDeduction.RI.RealWeilLFactorInv a.1 (s + a.2))
    (fun a : SymmetricPowerDeduction.RI × ℝ => (SymmetricPowerDeduction.RI.dual a.1, -a.2)) φ)
theorem gamma_quotient_real_block (a : SymmetricPowerDeduction.RI × ℝ) (s : ℂ) :
    realRootNumber a * SymmetricPowerDeduction.RI.RealWeilLFactorInv a.1 (s + a.2) / SymmetricPowerDeduction.RI.RealWeilLFactorInv (SymmetricPowerDeduction.RI.dual a.1) (1 - s + ((-a.2 : ℝ) : ℂ)) = blockGammaFactor₂ a s := by
  rcases a with ⟨c | c, x⟩
  · show I ^ c.1.toNat * (Gammaℝ (s + x + c.2 * I + c.1.toNat))⁻¹ /
      (Gammaℝ (1 - s + ((-x : ℝ) : ℂ) + ((-c.2 : ℝ) : ℂ) * I + c.1.toNat))⁻¹ = gR c.1.toNat ((x : ℂ) + c.2 * I) s
    have t : c.1.toNat % 2 = c.1.toNat := by cases c.1 <;> rfl
    simp only [gR, RankinSelbergTheory.iR, t]
    rw [show s + (x : ℂ) + c.2 * I = s + ((x : ℂ) + c.2 * I) by ring,
      show 1 - s + ((-x : ℝ) : ℂ) + ((-c.2 : ℝ) : ℂ) * I = 1 - s - ((x : ℂ) + c.2 * I) by push_cast; ring]
  · show I ^ ((c.1 : ℕ) + 1) * (Gammaℂ (s + x + c.2 * I + ((c.1 : ℕ) : ℂ) / 2))⁻¹ /
      (Gammaℂ (1 - s + ((-x : ℝ) : ℂ) + ((-c.2 : ℝ) : ℂ) * I + ((c.1 : ℕ) : ℂ) / 2))⁻¹ =
      I ^ ((c.1 : ℕ) + 1) * TotallyRealFunctoriality.Rx.ComplexGammaRatio (((c.1 : ℕ) : ℂ) / 2) ((x : ℂ) + c.2 * I) s
    rw [TotallyRealFunctoriality.Rx.ComplexGammaRatio, mul_div_assoc, inv_div_inv,
      show s + (x : ℂ) + c.2 * I = s + ((x : ℂ) + c.2 * I) by ring,
      show 1 - s + ((-x : ℝ) : ℂ) + ((-c.2 : ℝ) : ℂ) * I = 1 - s - ((x : ℂ) + c.2 * I) by push_cast; ring]
theorem re_loc (φ : ArchimedeanWeilGroup.RealParameter₃) (s : ℂ) :
    eR 1 φ s * LR φ s / LR (SymmetricPowerDeduction.Loc.dualP (l := WeilDeligneTheory.locR) φ) (1 - s) = multisetGammaFactor₂ φ s := by
  rw [realEpsilon_one_eq_prod_realRootNumber, LR_eq, LR_dual, ← Multiset.prod_map_mul, ← Multiset.prod_map_div, multisetGammaFactor₂]
  exact congrArg _ (Multiset.map_congr rfl fun a _ => gamma_quotient_real_block a s)
theorem co_loc (φ : ArchimedeanWeilGroup.ComplexParameter₄) (s : ℂ) :
    eC 1 φ s * LC φ s / LC (φ.map fun a => (-a.1, -a.2)) (1 - s) = (φ.map fun a => gC a.1 a.2 s).prod := by
  simp only [eC, LC, Multiset.map_map, Function.comp_def]
  rw [← Multiset.prod_map_mul, ← Multiset.prod_map_div]
  refine congrArg _ (Multiset.map_congr rfl fun a _ => ?_)
  have t : RankinSelbergTheory.iC (-a.1) (1 - s + -a.2) = RankinSelbergTheory.iC a.1 (1 - s - a.2) := by
    simp [RankinSelbergTheory.iC, sub_eq_add_neg]
  simp [chC, gC, t]
theorem realGammaProduct_tensor_eq_prod {n m : ℕ} (a : Fin n → ℕ × ℂ) (b : Fin m → ℕ × ℂ) (s : ℂ) :
    TotallyRealFunctoriality.Rx.G (TotallyRealFunctoriality.Rx.tn (Finset.univ.val.map a) (Finset.univ.val.map b)) 0 s =
      ∏ i, ∏ j, gR ((a i).1 + (b j).1) ((a i).2 + (b j).2) s := by
  rw [TotallyRealFunctoriality.Rx.tn, TotallyRealFunctoriality.Rx.G_bind, Multiset.map_map]
  refine congrArg _ (Multiset.map_congr rfl fun i _ => ?_)
  simp only [TotallyRealFunctoriality.Rx.G, Multiset.map_map, Function.comp_def, add_zero]
  rfl
theorem complexGammaProduct_tensor_eq_prod {n m : ℕ} (a : Fin n → ℤ × ℂ) (b : Fin m → ℤ × ℂ) (s : ℂ) :
    ((AdmissibleField.In.tenC (Finset.univ.val.map a) (Finset.univ.val.map b)).map fun c => gC c.1 c.2 s).prod =
      ∏ i, ∏ j, gC ((a i).1 + (b j).1) ((a i).2 + (b j).2) s := by
  rw [AdmissibleField.In.tenC, Multiset.map_bind, Multiset.prod_bind, Multiset.map_map]
  refine congrArg _ (Multiset.map_congr rfl fun i _ => ?_)
  simp only [Multiset.map_map, Function.comp_def]
  rfl
theorem split {k : CharactersWithLocalConditions.Fld} [NumberField k] (f : InfinitePlace k → ℂ) :
    ∏ w, f w = (∏ w : RP k, f w.1) * ∏ w : CP k, f w.1 := by
  convert InfinitePlace.prod_eq_prod_mul_prod f
end CompletedLFunctionTheory.GammaProductConstants
namespace CompletedLFunctionTheory
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk Langlands
open BaseChangeAndInduction GammaProductConstants
theorem archimedeanGammaFactorExact_holds : ArchimedeanGammaFactorExact := by
  intro k _ n m π π' hn hm _ _
  obtain ⟨d, hd, hR, hK⟩ := TotallyRealFunctoriality.RealPlaceInduction.ind_all π
  obtain ⟨d', hd', hR', hK'⟩ := TotallyRealFunctoriality.RealPlaceInduction.ind_all π'
  refine ⟨d.e, d.u, d.l, d.z, d'.e, d'.u, d'.l, d'.z, hd, hd', ?_⟩
  set χ := tenF (AutomorphicRepComparison.famC π) (AutomorphicRepComparison.famC π') with hχ
  have R : ∀ w : RP k, MeromorphicEq (fun s => ∏ i, ∏ j, gR (d.e w i + d'.e w j) (d.u w i + d'.u w j) s)
      (multisetGammaFactor₂ (χ.re w)) := fun w => by
    obtain ⟨M, hM, hc⟩ := hR w
    obtain ⟨M', hM', hc'⟩ := hR' w
    show MeromorphicEq _ (multisetGammaFactor₂ (SymmetricPowerDeduction.Loc.tenP (l := WeilDeligneTheory.locR) (π.parR w) (π'.parR w)))
    rw [← hM, ← hM']
    refine (MeromorphicEq.of_eq fun s => ?_).trans (GammaProductConstants.gammaProduct_tensor_blocks M M')
    rw [← hc, ← hc']
    exact (realGammaProduct_tensor_eq_prod (fun i => (d.e w i, d.u w i)) (fun i => (d'.e w i, d'.u w i)) s).symm
  have C : ∀ (w : CP k) s, ∏ i, ∏ j, gC (d.l w i + d'.l w j) (d.z w i + d'.z w j) s =
      ((χ.co w).map fun c => gC c.1 c.2 s).prod := fun w s => by
    show _ = ((AdmissibleField.In.tenC (π.parC w) (π'.parC w)).map fun c => gC c.1 c.2 s).prod
    rw [← hK, ← hK']
    exact (complexGammaProduct_tensor_eq_prod (fun i => (d.l w i, d.z w i)) (fun i => (d'.l w i, d'.z w i)) s).symm
  have hI : ∀ s, eI 1 χ s * LI χ s / LI (dualF χ) (1 - s) =
      ∏ w, eW 1 χ w s * InfinitePlaceLFactor χ w s / InfinitePlaceLFactor (dualF χ) w (1 - s) := fun s => by
    simp only [eI, LI, Finset.prod_mul_distrib, Finset.prod_div_distrib]
  have hr : ∀ (w : RP k) s, eW 1 χ w.1 s * InfinitePlaceLFactor χ w.1 s / InfinitePlaceLFactor (dualF χ) w.1 (1 - s) = multisetGammaFactor₂ (χ.re w) s := fun w s => by
    have e := re_loc (χ.re w) s
    simp only [eW, InfinitePlaceLFactor, dif_pos w.2]
    simpa [dualF] using e
  have hc : ∀ (w : CP k) s, eW 1 χ w.1 s * InfinitePlaceLFactor χ w.1 s / InfinitePlaceLFactor (dualF χ) w.1 (1 - s) =
      ((χ.co w).map fun c => gC c.1 c.2 s).prod := fun w s => by
    have e := co_loc (χ.co w) s
    have h : ¬ w.1.IsReal := InfinitePlace.not_isReal_iff_isComplex.2 w.2
    simp only [eW, InfinitePlaceLFactor, dif_neg h]
    simpa [dualF] using e
  filter_upwards [MeromorphicEq.prod (Finset.univ : Finset (RP k)) fun w _ => R w] with s h
  rw [hI, split]
  simp only [hr, hc]
  simp only [TotallyRealFunctoriality.gP, ← C]
  congr 1
end CompletedLFunctionTheory
end
end
