import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.Endomorphisms.FourTermRelation
import Gln.AbelianVarieties.MumfordTate.TateForms.AbelianVarieties.ThetaFrames.ThetaDifferentiable

open Complex Matrix
noncomputable section
namespace MumfordTateTateForms.LG.LevelRing
namespace D
variable {g : ℕ}

theorem prod_sum {A : Type} {n : ℕ} {f : Fin n → A → ℂ} {s : Fin n → ℂ} (h : ∀ k, HasSum (f k) (s k)) :
    HasSum (fun L : Fin n → A => ∏ k, f k (L k)) (∏ k, s k) := by
  induction n with
  | zero => simpa using hasSum_unique fun _ : Fin 0 → A => (1 : ℂ)
  | succ n ih =>
    have a := ih fun k => h k.succ
    rw [← (Fin.consEquiv fun _ => A).hasSum_iff, Fin.prod_univ_succ]
    have s := summable_mul_of_summable_norm (h 0).summable.norm a.summable.norm
    have := HasSum.mul (h 0) a s
    convert this using 2 with p
    simp [Fin.prod_univ_succ, Fin.consEquiv]

def gx (Ω : Mat ℂ g) (μ a b : Fin g → ℂ) : ℂ := (μ + a) ⬝ᵥ Ω *ᵥ (μ + a) + ((2 : ℂ) • μ + a) ⬝ᵥ b
def hc (x : Fin 4 → Fin g → ℂ) : Fin 4 → Fin g → ℂ :=
  fun k => (1 / 2 : ℂ) • ![x 0 + x 1 + x 2 + x 3, x 0 + x 1 - x 2 - x 3, x 0 - x 1 + x 2 - x 3, x 0 - x 1 - x 2 + x 3] k

theorem sum_gaussExponent_hadamard (Ω : Mat ℂ g) (μ a b) : ∑ k, gx Ω (hc μ k) (hc a k) (hc b k) = ∑ k, gx Ω (μ k) (a k) (b k) := by
  simp [Fin.sum_univ_four, hc, gx, mulVec_add, mulVec_sub, mulVec_smul]
  ring

theorem hasSum_theta₂ {Ω : Mat ℂ g} (h : Sieg Ω) (x) :
    HasSum (fun l => exp (Real.pi * I * gx Ω (zc l) (rc (fs x)) (rc (sn x)))) (thetaConstantWithChar Ω x) := by
  obtain ⟨H, hH, hr⟩ := h.exists_reg
  exact (Summable.of_norm_bounded (gaussian_sum_bound hH (fs x)).1.summable
    fun l => norm_theta_term_le_prod_gaussianWeight (by linarith) hr (fs x) (sn x) l).hasSum

def nc (p : Fin g → Fin 2) : Fin g → ℂ := fun i => (p i : ℕ)

theorem tr_sum {Ω : Mat ℂ g} (h : Sieg Ω) (x) (p q : Fin g → Fin 2) :
    HasSum (fun l => exp (Real.pi * I * (gx Ω (zc l + (1 / 2 : ℂ) • nc p) (rc (fs x)) (rc (sn x)) + zc l ⬝ᵥ nc q + nc p ⬝ᵥ nc q / 4)))
      (tr (rr 2 (iz (Fin.append p q))) (thetaConstantWithChar Ω) x) := by
  have e1 : rc (fs (rr 2 (iz (Fin.append p q)))) = (1 / 2 : ℂ) • nc p := by funext i; simp [rc, fs, rr, iz, nc]; ring
  have e2 : rc (sn (rr 2 (iz (Fin.append p q)))) = (1 / 2 : ℂ) • nc q := by
    funext i; simp [rc, sn, rr, iz, nc, -Fin.natAdd_eq_addNat]; ring
  convert (hasSum_theta₂ h (x + rr 2 (iz (Fin.append p q)))).mul_left (ee (RealAlternatingForm (rr 2 (iz (Fin.append p q))) x / 2)) using 2 with l
  swap
  · rfl
  rw [ee, ← exp_add]
  congr 1
  push_cast
  simp only [AH.ofReal_symplecticForm, AH.firstHalf_realCast, AH.secondHalf_ofReal, AH.firstHalf_add₂, AH.secondHalf_add₂, AH.realCast_vector_add, e1, e2, gx,
    add_assoc (zc l), add_comm ((1 / 2 : ℂ) • nc p)]
  generalize _ ⬝ᵥ Ω *ᵥ _ = t
  simp only [smul_add, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul, dotProduct_comm (nc q)]
  ring

def φ4 (M : Fin 4 → Fin g → ℤ) : (Fin 4 → Fin g → ℤ) × (Fin g → Fin 2) :=
  (fun k i => ![M 0 i + M 1 i + M 2 i + M 3 i, M 0 i + M 1 i - M 2 i - M 3 i, M 0 i - M 1 i + M 2 i - M 3 i,
    M 0 i - M 1 i - M 2 i + M 3 i] k / 2, fun i => ⟨((M 0 i + M 1 i + M 2 i + M 3 i) % 2).toNat, by omega⟩)

theorem φ4_iff (M L : Fin 4 → Fin g → ℤ) (p : Fin g → Fin 2) : φ4 M = (L, p) ↔ ∀ i,
    M 0 i + M 1 i + M 2 i + M 3 i = 2 * L 0 i + (p i : ℕ) ∧ M 0 i + M 1 i - M 2 i - M 3 i = 2 * L 1 i + (p i : ℕ) ∧
    M 0 i - M 1 i + M 2 i - M 3 i = 2 * L 2 i + (p i : ℕ) ∧ M 0 i - M 1 i - M 2 i + M 3 i = 2 * L 3 i + (p i : ℕ) := by
  simp only [φ4, Prod.mk.injEq, funext_iff, Fin.ext_iff]
  rw [forall_comm, ← forall_and]
  refine forall_congr' fun i => ?_
  have := (p i).2
  have f4 : ∀ P : Fin 4 → Prop, (∀ k, P k) ↔ P 0 ∧ P 1 ∧ P 2 ∧ P 3 := fun P =>
    ⟨fun h => ⟨h _, h _, h _, h _⟩, fun ⟨a, b, c, d⟩ k => by fin_cases k <;> assumption⟩
  rw [f4]
  simp only [cons_val]
  constructor
  · rintro ⟨⟨a, b, c, d⟩, e⟩
    refine ⟨by omega, ?_, ?_, ?_⟩
    · clear a c d; omega
    · clear a b d; omega
    · clear a b c; omega
  · rintro ⟨a, b, c, d⟩
    rw [a, b, c, d]
    clear a b c d
    omega

theorem par (s : ℤ) : ∑ q : Fin 2, exp (Real.pi * I * (s * (q : ℕ))) = if s % 2 = 0 then 2 else 0 := by
  have : exp (Real.pi * I * s) = (-1) ^ s := by rw [mul_comm, exp_int_mul, exp_pi_mul_I]
  simp only [Fin.sum_univ_two, Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one, mul_zero, mul_one, exp_zero, this]
  split_ifs with h
  · rw [(Int.even_iff.2 h).neg_one_zpow]; norm_num
  · rw [(Int.odd_iff.2 (by omega)).neg_one_zpow]; norm_num

end D
open D
theorem rieRow_of : RieRow := by
  intro g Ω h x
  let c : (Fin 4 → Fin g → ℤ) → ℂ := fun L => ∏ i, if (∑ k, L k i) % 2 = 0 then 2 else 0
  let u : (Fin 4 → Fin g → ℤ) × (Fin g → Fin 2) → ℂ := fun w =>
    c w.1 * exp (Real.pi * I * ∑ k, gx Ω (zc (w.1 k) + (1 / 2 : ℂ) • nc w.2) (rc (fs (hd x k))) (rc (sn (hd x k))))
  have inj : Function.Injective (φ4 (g := g)) := fun M M' e => by
    have a := (φ4_iff M (φ4 M').1 (φ4 M').2).1 e
    have b := (φ4_iff M' (φ4 M').1 (φ4 M').2).1 rfl
    funext k i
    have := a i
    have := b i
    fin_cases k <;> simp <;> omega
  have A : HasSum u (2 ^ g * ∏ k, thetaConstantWithChar Ω (x k)) := by
    refine (inj.hasSum_iff fun w hw => ?_).1 ?_
    · refine mul_eq_zero_of_left (by_contra fun k => hw ?_) _
      have k := fun i => Finset.prod_ne_zero_iff.1 k i (Finset.mem_univ _)
      simp only [Fin.sum_univ_four, ne_eq, ite_eq_right_iff, OfNat.ofNat_ne_zero, imp_false, not_not] at k
      refine ⟨fun j i => (φ4 w.1).1 j i + if j = 0 then (w.2 i : ℕ) else 0, (φ4_iff _ _ _).2 fun i => ?_⟩
      have := k i
      simp [φ4]
      omega
    · convert (prod_sum fun k => hasSum_theta₂ h (x k)).mul_left (2 ^ g) using 2 with M
      have b := (φ4_iff M (φ4 M).1 (φ4 M).2).1 rfl
      simp only [u, Function.comp]
      generalize (φ4 M).1 = L at b
      generalize (φ4 M).2 = p at b
      rw [← Complex.exp_sum, ← Finset.mul_sum, ← sum_gaussExponent_hadamard Ω fun k => zc (M k)]
      congr 1
      · rw [show (2 : ℂ) ^ g = ∏ _i : Fin g, 2 by simp]
        exact Finset.prod_congr rfl fun i _ => if_pos (by have := b i; rw [Fin.sum_univ_four]; omega)
      congr 3
      funext k
      congr 1 <;> funext i
      · obtain ⟨b0, b1, b2, b3⟩ := b i
        apply_fun (Int.cast : ℤ → ℂ) at b0 b1 b2 b3
        push_cast at b0 b1 b2 b3
        fin_cases k <;> simp [hc, zc, nc]
        exacts [by linear_combination -b0 / 2, by linear_combination -b1 / 2, by linear_combination -b2 / 2, by linear_combination -b3 / 2]
      · fin_cases k <;> simp [hc, hd, rc, fs]
      · fin_cases k <;> simp [hc, hd, rc, sn]
  refine (A.prod_fiberwise fun L => hasSum_fintype _).unique ?_
  rw [← (Fin.appendEquiv g g).sum_comp, Fintype.sum_prod_type]
  refine hasSum_sum fun p _ => ?_
  convert hasSum_sum (s := Finset.univ) fun q _ => (prod_sum fun k => tr_sum h (hd x k) p q).mul_left
    ((-1 : ℂ) ^ (fs (iz (Fin.append p q)) ⬝ᵥ sn (iz (Fin.append p q)))) using 2 with L
  swap
  · rfl
  simp only [u, c, ← par, Finset.prod_univ_sum, Fintype.piFinset_univ, Finset.sum_mul]
  refine Finset.sum_congr rfl fun q _ => ?_
  have e : ((fs (iz (Fin.append p q)) ⬝ᵥ sn (iz (Fin.append p q)) : ℤ) : ℂ) = nc p ⬝ᵥ nc q := by
    simp [dotProduct, fs, sn, iz, nc, -Fin.natAdd_eq_addNat]
  rw [← exp_neg_pi_mul_I, ← exp_int_mul, e, ← Complex.exp_sum, ← Complex.exp_sum, ← exp_add, ← exp_add]
  congr 1
  simp only [← Finset.mul_sum, Finset.sum_add_distrib, Int.cast_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  change _ * ∑ k, zc (L k) ⬝ᵥ nc q + _ = _
  simp only [Fin.sum_univ_four]
  ring

end MumfordTateTateForms.LG.LevelRing
