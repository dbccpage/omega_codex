import Gln.AutomorphicForms.GeneralLinear.SphericalVectors.ArchimedeanLocal

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.ArchimedeanSphericalSigns
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.JacquetFunctionals GeneralLinearForms.SphericalVectors

theorem exists_bound_of_realGL {n : ℕ} (g : GL (Fin n) ℝ) : ∃ C, HasEntriesBoundedBy C g := by
  refine ⟨∑ a, ∑ b, (‖g.val a b‖ + ‖g.inv a b‖), fun a b => ?_⟩
  have h1 : ‖g.val a b‖ + ‖g.inv a b‖ ≤ ∑ b, (‖g.val a b‖ + ‖g.inv a b‖) :=
    Finset.single_le_sum (f := fun b => ‖g.val a b‖ + ‖g.inv a b‖) (fun _ _ => by positivity) (Finset.mem_univ b)
  have h2 : ∑ b, (‖g.val a b‖ + ‖g.inv a b‖) ≤ ∑ a, ∑ b, (‖g.val a b‖ + ‖g.inv a b‖) :=
    Finset.single_le_sum (f := fun a => ∑ b, (‖g.val a b‖ + ‖g.inv a b‖)) (fun _ _ => by positivity) (Finset.mem_univ a)
  constructor <;> linarith [norm_nonneg (g.val a b), norm_nonneg (g.inv a b)]

def sg {n : ℕ} (S : Finset (Fin n)) : Fin n → ℝˣ := fun a => if a ∈ S then -1 else 1

theorem sign_mul_self₄ {n : ℕ} (S : Finset (Fin n)) (a : Fin n) : ((sg S a : ℝˣ) : ℝ) * (sg S a : ℝˣ) = 1 := by
  unfold sg; split_ifs <;> simp

theorem unitary_diagonal_sign {n : ℕ} (S : Finset (Fin n)) : IsUnitaryGL (dg (sg S) : GL (Fin n) ℝ) := by
  show (diagonal fun i => ((sg S i : ℝˣ) : ℝ)) * (diagonal fun i => ((sg S i : ℝˣ) : ℝ)).conjTranspose = 1
  rw [diagonal_conjTranspose, diagonal_mul_diagonal, ← diagonal_one]
  congr 1; funext i
  simpa using sign_mul_self₄ S i

theorem signDiagonal_mul_self₂ {n : ℕ} (S : Finset (Fin n)) : (dg (sg S) : GL (Fin n) ℝ) * dg (sg S) = 1 := by
  apply Units.ext
  show (diagonal fun i => ((sg S i : ℝˣ) : ℝ)) * (diagonal fun i => ((sg S i : ℝˣ) : ℝ)) = 1
  rw [diagonal_mul_diagonal, ← diagonal_one]
  congr 1; funext i
  exact sign_mul_self₄ S i

theorem det_diagonal_sign {n : ℕ} (S : Finset (Fin n)) : (dg (sg S) : GL (Fin n) ℝ).val.det = (-1) ^ S.card := by
  show (diagonal fun i => ((sg S i : ℝˣ) : ℝ)).det = _
  rw [det_diagonal]
  have : ∀ i, ((sg S i : ℝˣ) : ℝ) = if i ∈ S then -1 else 1 := fun i => by unfold sg; split_ifs <;> simp
  simp only [this]
  rw [Finset.prod_ite_mem]; simp

theorem uni_one {n : ℕ} : Uni (1 : GL (Fin n) ℝ) := fun a b _ => by simp [Matrix.one_apply]

theorem fac {n : ℕ} (S : Finset (Fin n)) (x : CharacterEntry) (s : ℂ) (a : Fin n) :
    ArchimedeanWhittaker.ch x (sg S a) * mp (sg S a).val s = if a ∈ S then (-1 : ℂ) ^ x.1 else 1 := by
  unfold sg; split_ifs <;> simp [ArchimedeanWhittaker.ch, mp, md, cc]

theorem apply_signDiagonal {n : ℕ} {L : List CharacterEntry} {f : GL (Fin n) ℝ → ℂ} (hf : f ∈ NormalisedPrincipalSeries (𝕜 := ℝ) (n := n) L) (S : Finset (Fin n)) :
    f (dg (sg S)) = (∏ a ∈ S, (-1 : ℂ) ^ (L.getD a 0).1) * f 1 := by
  have h := hf.2 1 (sg S) 1 uni_one
  simp only [fac] at h
  rw [Finset.prod_ite_mem] at h
  simpa using h

theorem det_eq_one_or_neg_one_of_orthogonal {n : ℕ} {x : GL (Fin n) ℝ} (h : IsUnitaryGL x) : x.val.det = 1 ∨ x.val.det = -1 := by
  have h1 := congrArg Matrix.det h
  rw [det_mul, det_conjTranspose, det_one] at h1
  exact mul_self_eq_one_iff.1 (by simpa using h1)

theorem par {a b : ℤ} (h : (-1 : ℂ) ^ a * (-1) ^ b = 1) : a % 2 = b % 2 := by
  rw [← zpow_add₀ (by norm_num)] at h
  rcases Int.even_or_odd (a + b) with h1 | h1
  · rw [Int.even_iff] at h1; omega
  · rw [h1.neg_one_zpow] at h; norm_num at h

theorem main : JacquetFunctionals.St_k2 → SphericalVectorValueAtOne := by
  intro hk n L f hf hx
  have hdd : dd ℝ = 1 := by simp [dd]
  constructor
  · intro h0
    funext g
    obtain ⟨C, hC⟩ := exists_bound_of_realGL g
    obtain ⟨y, t, x, hy, hu, rfl, -⟩ := (hk ℝ n).2.2 g C hC
    rcases det_eq_one_or_neg_one_of_orthogonal hu with hd | hd
    · have := hx x hu (fun _ => hd) (y * dg t)
      simp only [MonoidHom.id_apply] at this
      rw [this, ← mul_one (y * dg t), hf.2 y t 1 hy, h0]; simp
    · have hn : 0 < n := by
        rcases Nat.eq_zero_or_pos n with rfl | h
        · simp [det_isEmpty] at hd; norm_num at hd
        · exact h
      set s : GL (Fin n) ℝ := dg (sg {⟨0, hn⟩}) with hs
      have hsu : IsUnitaryGL (s * x) := ((hk ℝ n).2.1 s x (unitary_diagonal_sign _) hu).2.2
      have hsd : (s * x).val.det = 1 := by
        rw [Units.val_mul, det_mul, hd, hs, det_diagonal_sign]; simp
      have := hx (s * x) hsu (fun _ => hsd) (y * dg t * s)
      simp only [MonoidHom.id_apply] at this
      have e : y * dg t * s * (s * x) = y * dg t * x := by
        rw [mul_assoc (y * dg t), ← mul_assoc s s x, hs, signDiagonal_mul_self₂, one_mul]
      rw [e] at this
      rw [this, hf.2 y t s hy, hs, apply_signDiagonal hf, h0]; simp
  · intro h1 i j
    by_cases hij : i = j
    · rw [hij]
    have hd : (dg (sg {i, j}) : GL (Fin n) ℝ).val.det = 1 := by
      rw [det_diagonal_sign, Finset.card_pair hij]; norm_num
    have := hx _ (unitary_diagonal_sign {i, j}) (fun _ => hd) 1
    simp only [MonoidHom.id_apply, one_mul] at this
    rw [apply_signDiagonal hf, Finset.prod_pair hij] at this
    exact par (mul_right_cancel₀ h1 (this.trans (one_mul _).symm))

end GeneralLinearForms.Proofs₂.ArchimedeanSphericalSigns
