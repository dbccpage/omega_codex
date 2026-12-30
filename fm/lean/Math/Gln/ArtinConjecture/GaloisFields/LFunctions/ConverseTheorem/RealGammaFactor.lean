import Gln.Functoriality.SmallRank.Statements.CMFields.InductionDescent
import Gln.Functoriality.SmallRank.AutomorphicForms.QuadraticInduction.MeromorphicStrip
import Gln.Functoriality.Statements.Statements.CompletedLFunctions.ComparisonStatements
set_option autoImplicit false
open NumberField Filter Complex
open scoped Topology
noncomputable section
namespace ArtinGaloisProofs.ConverseTheoremSupercuspidal
open BaseChangeAndInduction SymmetricPowerDeduction TotallyRealFunctoriality.Rx

theorem gRT (e : ℕ) (u s : ℂ) (h : Complex.sin (Real.pi * (s + u)) ≠ 0) :
    gR e u s * (Gammaℂ (s + u) * T e (s + u)) = I ^ e := by
  have one : ∀ x : ℂ, Complex.sin (Real.pi * x) ≠ 0 → ∀ n : ℕ, x ≠ -(n : ℂ) := fun x h n e =>
    not_int h (-(n : ℤ)) (by rw [e]; push_cast; rfl)
  obtain ⟨m, rfl | rfl⟩ : ∃ m, e = 2 * m ∨ e = 2 * m + 1 := ⟨e / 2, by omega⟩
  · set x := s + u with hx
    have b := Complex.inv_Gammaℝ_one_sub (one x h)
    have nb : (Gammaℝ (1 - x))⁻¹ ≠ 0 := inv_ne_zero fun z => by
      obtain ⟨n, e⟩ := Complex.Gammaℝ_eq_zero_iff.1 z
      exact not_int h (2 * n + 1 : ℤ) (by push_cast; linear_combination -e)
    have e2 : (2 * m) % 2 = 0 := by omega
    have : gR (2 * m) u s = (Gammaℝ x)⁻¹ / (Gammaℝ (1 - x))⁻¹ := by
      simp only [gR, RankinSelbergTheory.iR, e2, pow_zero, one_mul, Nat.cast_zero, add_zero, ← hx]
      rw [show 1 - s - u = 1 - x by rw [hx]; ring]
    rw [this, T_ev, pow_mul, I_sq]
    rw [div_mul_eq_mul_div, div_eq_iff nb, b]
    ring
  · set x := s + u with hx
    have b := Complex.inv_Gammaℝ_two_sub (one x h)
    have nb : (Gammaℝ (2 - x))⁻¹ ≠ 0 := inv_ne_zero fun z => by
      obtain ⟨n, e⟩ := Complex.Gammaℝ_eq_zero_iff.1 z
      exact not_int h (2 * n + 2 : ℤ) (by push_cast; linear_combination -e)
    have e2 : (2 * m + 1) % 2 = 1 := by omega
    have : gR (2 * m + 1) u s = I * ((Gammaℝ (x + 1))⁻¹ / (Gammaℝ (2 - x))⁻¹) := by
      simp only [gR, RankinSelbergTheory.iR, e2, pow_one, Nat.cast_one, ← hx, mul_div_assoc]
      rw [show 1 - s - u + 1 = 2 - x by rw [hx]; ring]
    rw [this, trigFactor_odd, pow_succ, pow_mul, I_sq]
    rw [mul_assoc, div_mul_eq_mul_div, ← mul_div_assoc, div_eq_iff nb, b]
    ring

theorem gamma_pair_discrete_series_eq (k e₂ : ℕ) (U : ℂ) :
    MeromorphicEq (fun s => gR (k + 1 + e₂) (U + (k : ℂ) / 2) s * gR e₂ (U - (k : ℂ) / 2) s)
      (fun s => I ^ (k + 1) * ComplexGammaRatio ((k : ℂ) / 2) U s) := by
  have c0 : ((-1 : ℂ) ^ e₂ * (I ^ (k + 1 + e₂) * I ^ e₂)) = I ^ (k + 1) := by
    rw [show I ^ (k + 1 + e₂) * I ^ e₂ = I ^ (k + 1) * (I ^ 2) ^ e₂ by rw [← pow_mul, ← pow_add]; ring_nf, I_sq]
    rw [← mul_assoc, mul_comm ((-1 : ℂ) ^ e₂), mul_assoc, ← mul_pow]; simp
  rw [← c0]
  set c₁ := I ^ (k + 1 + e₂)
  set c₂ := I ^ e₂
  filter_upwards [TotallyRealFunctoriality.InductionCentralCharacter.sin_ev (U + (k : ℂ) / 2), TotallyRealFunctoriality.InductionCentralCharacter.sin_ev (U - (k : ℂ) / 2)] with s a b
  have h1 := gRT (k + 1 + e₂) _ _ a
  have h2 := gRT e₂ _ _ b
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
  have g2 := TotallyRealFunctoriality.InductionCentralCharacter.gammaComplex_mul_gammaComplex_one_sub₂ x
  have g1 := TotallyRealFunctoriality.InductionCentralCharacter.gammaComplex_mul_gammaComplex_one_sub₂ (x + k)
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
    rw [show c₁ * c₂ = I ^ (k + 1 + e₂) * I ^ e₂ from rfl, ← h1, ← h2]; ring
  linear_combination ((-1) ^ e₂ * (c₁ * c₂)) * g2' - (Gammaℂ x * (gR (k + 1 + e₂) (U + (k : ℂ) / 2) s * gR e₂ (U - (k : ℂ) / 2) s) * Gammaℂ (x + k)) * sn - (2 * (-1) ^ e₂) * M

theorem realGammaTerm_mod_two (e : ℕ) (u s : ℂ) : gR e u s = gR (e % 2) u s := by
  simp only [gR, RankinSelbergTheory.iR, Nat.mod_mod]

def eA (a : SymmetricPowerDeduction.RI × ℝ) : ℂ := Sum.elim (fun p : Bool × ℝ => I ^ p.1.toNat) (fun p : ℕ+ × ℝ => I ^ ((p.1 : ℕ) + 1)) a.1
def g1 (a : SymmetricPowerDeduction.RI × ℝ) (s : ℂ) : ℂ :=
  eA a * SymmetricPowerDeduction.RI.RealWeilLFactorInv a.1 (s + a.2) / SymmetricPowerDeduction.RI.RealWeilLFactorInv (SymmetricPowerDeduction.RI.dual a.1) (1 - s + ((-a.2 : ℝ) : ℂ))
def realGammaFactor (P : ArchimedeanWeilGroup.RealParameter₃) (s : ℂ) : ℂ := (P.map fun a => g1 a s).prod

theorem LR_eq (P : ArchimedeanWeilGroup.RealParameter₃) (s : ℂ) : CompletedLFunctionTheory.LR P s = (P.map fun a => SymmetricPowerDeduction.RI.RealWeilLFactorInv a.1 (s + a.2)).prod := rfl

theorem LRd_eq (P : ArchimedeanWeilGroup.RealParameter₃) (s : ℂ) : CompletedLFunctionTheory.LR (SymmetricPowerDeduction.Loc.dualP (l := WeilDeligneTheory.locR) P) s =
    (P.map fun a => SymmetricPowerDeduction.RI.RealWeilLFactorInv (SymmetricPowerDeduction.RI.dual a.1) (s + ((-a.2 : ℝ) : ℂ))).prod := by
  show (Multiset.map (fun a : SymmetricPowerDeduction.RI × ℝ => SymmetricPowerDeduction.RI.RealWeilLFactorInv a.1 (s + a.2)) (P.map fun a => (SymmetricPowerDeduction.RI.dual a.1, -a.2))).prod = _
  rw [Multiset.map_map]; rfl

theorem realEpsilon_eq_prod₂ (P : ArchimedeanWeilGroup.RealParameter₃) (s : ℂ) : CompletedLFunctionTheory.eR 1 P s = (P.map eA).prod := by
  unfold CompletedLFunctionTheory.eR
  congr 1
  refine Multiset.map_congr rfl fun a _ => ?_
  rcases a with ⟨⟨b, t⟩ | ⟨k, t⟩, x⟩ <;> simp [eA, AutomorphicRepresentationsGL.chR]

theorem epsilon_mul_L_div_dual_eq_realGammaFactor (P : ArchimedeanWeilGroup.RealParameter₃) (s : ℂ) :
    CompletedLFunctionTheory.eR 1 P s * CompletedLFunctionTheory.LR P s / CompletedLFunctionTheory.LR (SymmetricPowerDeduction.Loc.dualP (l := WeilDeligneTheory.locR) P) (1 - s) = realGammaFactor P s := by
  rw [realEpsilon_eq_prod₂, LR_eq, LRd_eq, ← Multiset.prod_map_mul, ← Multiset.prod_map_div]; rfl

theorem realGammaFactor_add (P Q : ArchimedeanWeilGroup.RealParameter₃) (s : ℂ) : realGammaFactor (P + Q) s = realGammaFactor P s * realGammaFactor Q s := by
  simp only [realGammaFactor, Multiset.map_add, Multiset.prod_add]

theorem realGammaFactor_zero (s : ℂ) : realGammaFactor 0 s = 1 := by simp [realGammaFactor]

theorem realGammaFactor_bind {ι : Type} (A : Multiset ι) (f : ι → ArchimedeanWeilGroup.RealParameter₃) (s : ℂ) :
    realGammaFactor (A.bind f) s = (A.map fun a => realGammaFactor (f a) s).prod := by
  induction A using Multiset.induction_on with
  | empty => simp [realGammaFactor_zero]
  | cons a A ih => simp [Multiset.cons_bind, realGammaFactor_add, ih]

theorem realGammaFactor_singleton (a : SymmetricPowerDeduction.RI × ℝ) (s : ℂ) : realGammaFactor {a} s = g1 a s := by simp [realGammaFactor]

theorem g1_inl (β : Bool) (t x : ℝ) (s : ℂ) : g1 (Sum.inl (β, t), x) s = gR β.toNat ((x : ℂ) + t * I) s := by
  have e : ∀ z : ℂ, RankinSelbergTheory.iR β.toNat z = (Gammaℝ (z + β.toNat))⁻¹ := fun z => by
    cases β <;> simp [RankinSelbergTheory.iR]
  simp only [g1, eA, Sum.elim_inl, SymmetricPowerDeduction.RI.RealWeilLFactorInv, SymmetricPowerDeduction.RI.dual, Sum.map_inl, gR, e]
  have h2 : β.toNat % 2 = β.toNat := by cases β <;> rfl
  rw [h2]
  have a1 : s + (x : ℂ) + (t : ℂ) * I + (β.toNat : ℂ) = s + ((x : ℂ) + t * I) + (β.toNat : ℂ) := by ring
  have a2 : 1 - s + ((-x : ℝ) : ℂ) + ((-t : ℝ) : ℂ) * I + (β.toNat : ℂ) = 1 - s - ((x : ℂ) + t * I) + (β.toNat : ℂ) := by
    push_cast; ring
  rw [a1, a2]

theorem g1_inr (k : ℕ+) (t x : ℝ) (s : ℂ) :
    g1 (Sum.inr (k, t), x) s = I ^ ((k : ℕ) + 1) * ComplexGammaRatio ((k : ℕ) / 2 : ℂ) ((x : ℂ) + t * I) s := by
  simp only [g1, eA, Sum.elim_inr, SymmetricPowerDeduction.RI.RealWeilLFactorInv, SymmetricPowerDeduction.RI.dual, Sum.map_inr, ComplexGammaRatio]
  have a1 : s + (x : ℂ) + (t : ℂ) * I + ((k : ℕ) : ℂ) / 2 = s + ((x : ℂ) + t * I) + ((k : ℕ) : ℂ) / 2 := by ring
  have a2 : 1 - s + ((-x : ℝ) : ℂ) + ((-t : ℝ) : ℂ) * I + ((k : ℕ) : ℂ) / 2 = 1 - s - ((x : ℂ) + t * I) + ((k : ℕ) : ℂ) / 2 := by
    push_cast; ring
  rw [a1, a2, div_inv_eq_mul, div_eq_mul_inv]; ring

theorem tensorParameter_singleton₂ (b a : SymmetricPowerDeduction.RI × ℝ) :
    (SymmetricPowerDeduction.Loc.tenP (l := WeilDeligneTheory.locR) {b} {a} : ArchimedeanWeilGroup.RealParameter₃) = (SymmetricPowerDeduction.RI.realWeilTensorDecomposition b.1 a.1).map fun c => (c, b.2 + a.2) := by
  show ({b} : Multiset (SymmetricPowerDeduction.RI × ℝ)).bind (fun a' => ({a} : Multiset (SymmetricPowerDeduction.RI × ℝ)).bind fun b' =>
    (SymmetricPowerDeduction.RI.realWeilTensorDecomposition a'.1 b'.1).map fun c => (c, a'.2 + b'.2)) = _
  simp

def Valid (a : SymmetricPowerDeduction.RI × ℝ) (ch : List (ℕ × ℂ)) : Prop :=
  (∃ (β : Bool) (t : ℝ) (e : ℕ), a = (Sum.inl (β, t), a.2) ∧ e % 2 = β.toNat ∧ ch = [(e, (a.2 : ℂ) + t * I)]) ∨
  ∃ (k : ℕ+) (t : ℝ) (e₁ e₂ : ℕ), a = (Sum.inr (k, t), a.2) ∧ (e₁ + e₂ + k + 1) % 2 = 0 ∧
    ch = [(e₁, (a.2 : ℂ) + t * I + ((k : ℕ) : ℂ) / 2), (e₂, (a.2 : ℂ) + t * I - ((k : ℕ) : ℂ) / 2)]

theorem realGammaFactor_discreteSeries (j : ℕ) (t x : ℝ) :
    MeromorphicEq (fun s => realGammaFactor ((SymmetricPowerDeduction.RI.D j t).map fun c => (c, x)) s)
      (fun s => I ^ (j + 1) * ComplexGammaRatio ((j : ℂ) / 2) ((x : ℂ) + t * I) s) := by
  by_cases hj : 0 < j
  · refine MeromorphicEq.of_eq fun s => ?_
    simp only [SymmetricPowerDeduction.RI.D, hj, dite_true, Multiset.map_singleton, realGammaFactor_singleton]
    exact g1_inr ⟨j, hj⟩ t x s
  · obtain rfl : j = 0 := by omega
    refine MeromorphicEq.of_eq fun s => ?_
    simp only [SymmetricPowerDeduction.RI.D, lt_irrefl, dite_false]
    rw [show ({Sum.inl (false, t), Sum.inl (true, t)} : Multiset SymmetricPowerDeduction.RI) = Sum.inl (false, t) ::ₘ {Sum.inl (true, t)} from rfl,
      Multiset.map_cons, Multiset.map_singleton, realGammaFactor, Multiset.map_cons, Multiset.map_singleton, Multiset.prod_cons,
      Multiset.prod_singleton, g1_inl, g1_inl]
    simp only [Bool.toNat_false, Bool.toNat_true, gR, RankinSelbergTheory.iR, ComplexGammaRatio, Nat.zero_mod, Nat.one_mod, pow_zero, pow_one, one_mul,
      Nat.cast_zero, Nat.cast_one, add_zero, zero_add, zero_div]
    set V : ℂ := (x : ℂ) + t * I
    rw [← Gammaℝ_mul_Gammaℝ_add_one (1 - s - V), ← Gammaℝ_mul_Gammaℝ_add_one (s + V),
      show 1 - s - V + 1 = 1 - s - V + 1 from rfl]
    simp only [div_eq_mul_inv, mul_inv, inv_inv]
    ring_nf

end ArtinGaloisProofs.ConverseTheoremSupercuspidal
