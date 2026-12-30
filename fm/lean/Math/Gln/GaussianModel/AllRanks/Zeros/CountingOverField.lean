import Gln.GaussianModel.AllRanks.Zeros.SparseCounting
import Gln.GaussianModel.AllRanks.Column.Basic
import Gln.GaussianModel.AllRanks.RestrictionOfScalars.Adeles

noncomputable section

namespace Grand.Zero
open Matrix Filter Topology 𝔸 Limit Tube Series
open RamanujanBound.Cusp (GA)

variable {n k d M : ℕ} {ι α β κ B : Type} [NormedAddCommGroup B] {q r : ℚ}

def Over (q : ℚ) (X : Matrix α β 𝔸) : Prop := ∀ a c, (X a c).2 ∈ multiples q

theorem Over.mul [Fintype β] {X : Matrix α β 𝔸} {Y : Matrix β κ 𝔸} (h : Over q X) (k : Over r Y) : Over (q * r) (X * Y) := fun a c => by
  rw [mul_apply, Prod.snd_sum]
  exact sum_mem fun j _ => mul_mem_multiples (h a j) (k j c)

theorem Over.sum [Fintype κ] {X : κ → Matrix α β 𝔸} (h : ∀ b, Over q (X b)) : Over q (∑ b, X b) := fun a c => by
  rw [Matrix.sum_apply, Prod.snd_sum]
  exact sum_mem fun b _ => h b a c

theorem over_rat {X : Matrix α β ℚ} : Over q (X.map (algebraMap ℚ 𝔸)) ↔ ∀ a c, ∃ m : ℤ, q * m = X a c := forall₂_congr fun _ _ => algebraMap_mem_multiples

theorem exists_over_rat [Finite α] [Finite β] [Finite κ] (X : κ → Matrix α β ℚ) : ∃ q ≠ 0, ∀ b, Over q ((X b).map (algebraMap ℚ 𝔸)) := by
  obtain ⟨D, h⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) fun p : κ × α × β => X p.1 p.2.1 p.2.2
  have z : (D.1 : ℚ) ≠ 0 := Int.cast_ne_zero.2 (nonZeroDivisors.coe_ne_zero D)
  exact ⟨_, inv_ne_zero z, fun b => over_rat.2 fun a c => (h (b, a, c)).imp fun m e => (inv_mul_eq_iff_eq_mul₀ z).2 (by simpa using e)⟩

section
variable {Q : Matrix (Fin n) (Fin n) ℝ} {C : ℝ}

def matrixLength (Q : Matrix (Fin n) (Fin n) ℝ) (X : Matrix (Fin n) (Fin k) ℝ) : ℝ := len Q fun p : Fin n × Fin k => X p.1 p.2

theorem mlen_nonneg_of_posSemidef (h : Q.PosSemidef) (X : Matrix (Fin n) (Fin k) ℝ) : 0 ≤ matrixLength Q X := len_nonneg h _

theorem mlen_sum_le_sq_mul (h : Q.PosSemidef) {X : Fin d → Matrix (Fin n) (Fin k) ℝ} (l : ∀ b, matrixLength Q (X b) ≤ C) : matrixLength Q (∑ b, X b) ≤ d * (d * C) := by
  obtain ⟨P, rfl⟩ := exists_gram h
  have e (X : Matrix (Fin n) (Fin k) ℝ) : matrixLength (Pᵀ * P) X = ∑ p : Fin k × Fin n, (P * X) p.2 p.1 ^ 2 := by
    simp only [matrixLength, len, quad_gram, Fintype.sum_prod_type, sq]; rfl
  simp only [e, Matrix.mul_sum, Matrix.sum_apply] at l ⊢
  refine (Finset.sum_le_sum fun _ _ => sq_sum_le_card_mul_sum_sq).trans ?_
  rw [← Finset.mul_sum, Finset.sum_comm, Finset.card_fin]
  exact mul_le_mul_of_nonneg_left (by simpa using Finset.sum_le_card_nsmul .univ _ C fun b _ => l b) d.cast_nonneg

theorem mlen_mul_left_le {μ : Matrix (Fin n) (Fin n) ℝ} (l : ∀ v, quad Q (μ *ᵥ v) ≤ C * quad Q v) (X : Matrix (Fin n) (Fin k) ℝ) : matrixLength Q (μ * X) ≤ C * matrixLength Q X :=
  by simp only [matrixLength, len, Finset.mul_sum]; exact Finset.sum_le_sum fun c _ => l (X · c)

theorem quad_inv_le (p : Q.PosDef) (c : 0 ≤ C) {μ : Matrix (Fin n) (Fin n) ℝ} (l : ∀ v, quad Q (μ *ᵥ v) ≤ C * quad Q v) (w) : quad Q⁻¹ (μᵀ *ᵥ w) ≤ C * quad Q⁻¹ w := by
  have e (t) : Q *ᵥ Q⁻¹ *ᵥ t = t := by rw [mulVec_mulVec, mul_nonsing_inv _ p.det_pos.ne'.isUnit, one_mulVec]
  have f (t) : quad Q (Q⁻¹ *ᵥ t) = quad Q⁻¹ t := by rw [quad, e, dotProduct_comm, quad]
  have a := dot_sq_le p.posSemidef (μ *ᵥ Q⁻¹ *ᵥ μᵀ *ᵥ w) (Q⁻¹ *ᵥ w)
  have b := l (Q⁻¹ *ᵥ μᵀ *ᵥ w)
  rw [e, f, dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, ← quad] at a
  rw [f] at b
  have q := quad_nonneg p.inv.posSemidef w
  by_contra! l
  nlinarith [mul_le_mul_of_nonneg_right b q, mul_nonneg c q]

end

variable [HasField n] {H b : ι → ℝ} {Q : ι → Matrix (Fin n) (Fin n) ℝ} {A : ι → GL (Fin n) ℚ}

def Regular (F : Matrix (Fin n) (Fin k) 𝔸 → B) : Prop := ∀ X, ∀ v ≠ 0, (∀ a, rat v ᵥ* (multIn n 𝔸 a * X) = 0) → F X = 0

def onAtoms (A : GL (Fin n) ℚ) (b : Fin (fdeg n)) : Matrix (Fin n) (Fin n) ℚ := A.1 * mult n (fieldBasis n b) * A⁻¹.1

structure Acts (A : ι → GL (Fin n) ℚ) (Q : ι → Matrix (Fin n) (Fin n) ℝ) : Prop where
  den : ∃ q ≠ 0, ∀ i b, Over q ((onAtoms (A i) b).map (algebraMap ℚ 𝔸))
  le : ∃ C ≥ 0, ∀ i b v, quad (Q i) ((onAtoms (A i) b).map (algebraMap ℚ ℝ) *ᵥ v) ≤ C * quad (Q i) v

def dualGL {A : Type} [CommRing A] (γ : GL (Fin k) A) : GL (Fin k) A :=
  ⟨γ⁻¹.1ᵀ, γ.1ᵀ, by rw [← transpose_mul, γ.mul_inv, transpose_one], by rw [← transpose_mul, γ.inv_mul, transpose_one]⟩

def dualFrame (A : GL (Fin n) ℚ) : GL (Fin n) ℚ := dualGL A * twistIn n ℚ

theorem val_dualFrame (A : GL (Fin n) ℚ) : (dualFrame A).1 = A⁻¹.1ᵀ * (twistIn n ℚ).1 := rfl

theorem onAtoms_dual (A : GL (Fin n) ℚ) (b) : onAtoms (dualFrame A) b = (onAtoms A b)ᵀ := by
  simp only [onAtoms, val_dualFrame, show (dualFrame A)⁻¹.1 = (twistIn n ℚ).1 * A.1ᵀ by rw [dualFrame, _root_.mul_inv_rev, twistIn_inv]; rfl,
    transpose_mul, transpose_mult, mul_assoc]

theorem Acts.dual (h : Acts A Q) (p : ∀ i, (Q i).PosDef) : Acts (dualFrame <| A ·) fun i => (Q i)⁻¹ :=
  ⟨h.1.imp fun _ q => ⟨q.1, fun i b => onAtoms_dual (A i) b ▸ fun x y => q.2 i b y x⟩,
    h.2.imp fun _ c => ⟨c.1, fun i b => onAtoms_dual (A i) b ▸ quad_inv_le (p i) c.1 (c.2 i b)⟩⟩

theorem rmul_eq_sum {R S : Type} [CommRing R] [CommRing S] [Algebra ℚ R] [Fintype α] (e : Restriction n R S) (X : Matrix (Fin n) α R) (Γ : Matrix α β S) :
    e.rmul X Γ = ∑ b, multIn n R (fieldBasis n b) * X * Γ.map (e.repr · b) := by
  have s (x) : e.scal x = ∑ b, e.repr x b • multIn n R (fieldBasis n b) := by
    conv_lhs => rw [← e.sum_repr x]
    simp only [map_sum, map_mul, e.scal_lift, e.scal_emb, scalar_apply, smul_eq_diagonal_mul]
  ext i c
  simp only [e.rmul_apply, s, Matrix.sum_apply, mul_apply, Finset.sum_mul, Matrix.smul_apply, smul_eq_mul, map_apply]
  rw [eq_comm, Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring)

theorem atoms_eq (A : GL (Fin n) ℚ) (t : Matrix (Fin n) (Fin k) ℚ) (γ : GA k (Fld n)) : (A.1 * t).map (algebraMap ℚ 𝔸) =
    ∑ b, (onAtoms A b).map (algebraMap ℚ 𝔸) * ((ratGL A).1 * (Restriction.adele n).rmul (t.map (algebraMap ℚ 𝔸)) γ.1) * γ⁻¹.1.map (adeleCoordEquiv n · b) := by
  have e (b) : (onAtoms A b).map (algebraMap ℚ 𝔸) * (ratGL A).1 = (ratGL A).1 * multIn n 𝔸 (fieldBasis n b) := by
    rw [multIn_eq, show (ratGL A).1 = A.1.map (algebraMap ℚ 𝔸) from rfl, ← Matrix.map_mul, ← Matrix.map_mul, onAtoms, Units.inv_mul_cancel_right]
  have := rmul_eq_sum (Restriction.adele n) ((Restriction.adele n).rmul (t.map (algebraMap ℚ 𝔸)) γ.1) γ⁻¹.1
  rw [Restriction.rmul_rmul, γ.mul_inv, Restriction.rmul_one] at this
  refine Matrix.map_mul.trans ((congrArg ((ratGL A).1 * ·) this).trans ?_)
  simp only [Matrix.mul_sum, ← Matrix.mul_assoc, e]; rfl

theorem Regular.spans {F : Matrix (Fin n) (Fin k) 𝔸 → B} (r : Regular F) {t : Matrix (Fin n) (Fin k) ℚ} {Γ : Matrix (Fin k) (Fin k) _}
    (z : F ((Restriction.adele n).rmul (t.map (algebraMap ℚ 𝔸)) Γ) ≠ 0) {v} (e : ∀ b, v ᵥ* (mult n (fieldBasis n b) * t) = 0) : v = 0 := by
  have e (a) : rat v ᵥ* (multIn n 𝔸 a * t.map (algebraMap ℚ 𝔸)) = 0 := by
    have : v ᵥ* (mult n a * t) = 0 := by
      rw [← (fieldBasis n).sum_repr a]
      simp only [map_sum, map_smul, Matrix.sum_mul, Matrix.smul_mul, vecMul_sum, vecMul_smul, e, smul_zero, Finset.sum_const_zero]
    rw [multIn_eq, ← Matrix.map_mul]
    exact funext fun c => ((algebraMap ℚ 𝔸).map_vecMul _ v c).symm.trans (by simp [this])
  refine by_contra fun ne => z (r _ v ne fun a => ?_)
  simp only [rmul_eq_sum, Matrix.mul_sum, ← Matrix.mul_assoc, ← map_mul, vecMul_sum]
  exact Finset.sum_eq_zero fun b _ => by rw [← vecMul_vecMul, e, zero_vecMul]

set_option maxHeartbeats 400000 in
theorem Short.rmul_le (S : Short H b Q) (a : Acts A Q) (m : r ≠ 0) {F : ι → Matrix (Fin n) (Fin k) 𝔸 → B}
    (reg : ∀ i, Regular fun X : Matrix (Fin n) (Fin k) 𝔸 => F i ((ratGL (A i)).1 * X)) (s : ∀ i X, F i X ≠ 0 → Over r X)
    (d : Rapid (H ·.1) (fun p : ι × Matrix (Fin n) (Fin k) 𝔸 => b p.1 + len (Q p.1) fun a => (p.2 a.1 a.2).1) fun p => F p.1 p.2) (q0 : q ≠ 0) :
    ∀ᶠ K : ℕ in atTop, ∃ c : ι → ℝ, Summable c ∧ ∀ i (γ : GA k (Fld n)) R, (∀ b, Over q (γ⁻¹.1.map (adeleCoordEquiv n · b))) → (∀ b x y, |(adeleCoordEquiv n (γ⁻¹.1 x y) b).1| ≤ R) →
      ‖∑' t : Matrix (Fin n) (Fin k) ℚ, F i ((ratGL (A i)).1 * (Restriction.adele n).rmul (t.map (algebraMap ℚ 𝔸)) γ.1)‖ ≤ c i * R ^ (2 * K) := by
  obtain ⟨⟨p, p0, den⟩, C, C0, le⟩ := a
  obtain ⟨ρ, eρ⟩ : ∃ ρ, p * (p * r * q) = ρ := ⟨_, rfl⟩
  have ρ0 : ρ ≠ 0 := by rw [← eρ]; positivity
  refine (S.tsum_le (fdeg n * k) (L := fun i (X : Matrix (Fin n) (Fin k) 𝔸) => matrixLength (Q i) (X.map Prod.fst)) (fun i _ => mlen_nonneg_of_posSemidef (S.posDef i).posSemidef _) d).mono
    fun K ⟨c, u, l⟩ => ⟨_, u.mul_right ((fdeg n * ((ρ : ℝ)⁻¹ ^ 2 * C * fdeg n ^ 2 * k ^ 2 * C)) ^ K), fun i γ R ov bd => ?_⟩
  let ε := (finProdFinEquiv (m := fdeg n) (n := k)).symm
  refine (l i (fdeg n * ((ρ : ℝ)⁻¹ ^ 2 * C * fdeg n ^ 2 * k ^ 2 * C) * R ^ 2) (by positivity) _
    (e := fun t : Matrix (Fin n) (Fin k) ℚ => of fun x c => ρ⁻¹ * (onAtoms (A i) (ε c).1 * ((A i).1 * t)) x (ε c).2) (fun s t e => ?_) fun t z => ⟨fun v e => ?_, ?_⟩).trans_eq
    (by rw [mul_pow _ (R ^ 2), pow_mul, mul_assoc (c i)])
  · refine (A i)⁻¹.1.mul_right_injective_of_inv _ (A i).inv_mul (Matrix.ext fun x c => ?_)
    simpa [onAtoms, ρ0] using congrFun₂ e x (ε.symm (0, c))
  · have := (reg i).spans z (v := v ᵥ* (A i).1) fun b => funext fun c => by
      have := congrFun e (ε.symm (b, c))
      simp only [vecMul, dotProduct, of_apply, ε.apply_symm_apply, mul_left_comm (v _), ← Finset.mul_sum, Pi.zero_apply, mul_eq_zero, inv_eq_zero, ρ0, false_or] at this
      rw [← Matrix.mul_assoc, onAtoms, Units.inv_mul_cancel_right, Matrix.mul_assoc] at this
      rwa [vecMul_vecMul]
    simpa only [vecMul_vecMul, Units.mul_inv, vecMul_one, zero_vecMul] using congrArg (· ᵥ* (A i)⁻¹.1) this
  have e := atoms_eq (A i) t γ
  generalize (ratGL (A i)).1 * (Restriction.adele n).rmul (t.map (algebraMap ℚ 𝔸)) γ.1 = X at e z ⊢
  generalize (A i).1 * t = Y at e ⊢
  have this (b) : Over ρ ((onAtoms (A i) b * Y).map (algebraMap ℚ 𝔸)) := by
    rw [Matrix.map_mul, e, ← eρ]; exact (den i b).mul (.sum fun b => ((den i b).mul (s i X z)).mul (ov b))
  choose Z eZ using fun b => over_rat.1 (this b)
  refine ⟨fun p => Z (ε p.2).1 p.1 (ε p.2).2, Matrix.ext fun x c => by simp [← eZ, ρ0], ?_⟩
  have pos := (S.posDef i).posSemidef
  have re : Y.map (algebraMap ℚ ℝ) = ∑ b, (onAtoms (A i) b).map (algebraMap ℚ ℝ) * X.map Prod.fst * γ⁻¹.1.map fun x => (adeleCoordEquiv n x b).1 := Matrix.ext fun x c =>
    congr(($e x c).1).trans (by simp only [Matrix.sum_apply, mul_apply, Prod.fst_sum, Prod.fst_mul]; rfl)
  have lY : matrixLength (Q i) (Y.map (algebraMap ℚ ℝ)) ≤ _ := re ▸ mlen_sum_le_sq_mul pos fun b =>
    (len_mul_le pos (fun p => ((onAtoms (A i) b).map (algebraMap ℚ ℝ) * X.map Prod.fst) p.1 p.2) (bd b)).trans
      (mul_le_mul_of_nonneg_left (mlen_mul_left_le (le i b) (X.map Prod.fst)) (sq_nonneg _))
  calc _ = ∑ b, (ρ : ℝ)⁻¹ ^ 2 * matrixLength (Q i) ((onAtoms (A i) b * Y).map (algebraMap ℚ ℝ)) := by
        simp only [matrixLength, len, Finset.mul_sum, ← Fintype.sum_prod_type']
        refine Fintype.sum_equiv ε _ _ fun c => .trans (congrArg _ (funext fun x => ?_)) (quad_smul_vec ..)
        simp [← eZ, ρ0]
    _ ≤ ∑ _ : Fin (fdeg n), (ρ : ℝ)⁻¹ ^ 2 * (C * matrixLength (Q i) (Y.map (algebraMap ℚ ℝ))) :=
        Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (by rw [Matrix.map_mul]; exact mlen_mul_left_le (le i b) _) (sq_nonneg _)
    _ ≤ _ := by grw [lY, Fin.sum_const]; exact le_of_eq (by ring)

end Grand.Zero
