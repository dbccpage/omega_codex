import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.ComplexFibre.ThetaDivisorPoles

open Complex Matrix Filter Topology
noncomputable section
namespace MumfordTateTateForms.LG.LevelRing.J
variable {g : ℕ} {ι : Type} [Fintype ι] {P : Matrix (Fin g) (Fin (g + g)) ℂ} {θ : ι → (Fin g → ℂ) → ℂ} {φ E E' : (Fin g → ℂ) → ℂ}
def Hol (θ : ι → (Fin g → ℂ) → ℂ) (φ : (Fin g → ℂ) → ℂ) : Prop := ∀ v ∈ U θ, ∀ k, dbar k φ v = 0
namespace ThetaSystemData
variable (T : ThetaSystemData P θ)
include T
theorem rho (e : ℕ) : ∃ c : ι → (Fin g → ℂ) → ℂ, (∀ j, IsRealSmooth (c j)) ∧ (∀ v, ∑ j, θ j v ^ e * c j v = 1) ∧
    ∀ j m v, θ j (v + P *ᵥ zc m) ^ e * c j (v + P *ᵥ zc m) = θ j v ^ e * c j v := by
  have cj : ∀ j, IsRealSmooth fun v => (starRingEnd ℂ) (θ j v) := fun j => conjCLE.contDiff.comp (T.cs j)
  have n : ∀ v, ∑ j, θ j v ^ e * (starRingEnd ℂ) (θ j v) ^ e ≠ 0 := fun v => by
    obtain ⟨i, hi⟩ := T.nz v
    simp only [← mul_pow, mul_conj]
    exact_mod_cast (Finset.sum_pos' (fun j _ => pow_nonneg (normSq_nonneg (θ j v)) e) ⟨i, Finset.mem_univ i, pow_pos (normSq_pos.2 hi) e⟩).ne'
  refine ⟨fun j v => (starRingEnd ℂ) (θ j v) ^ e * (∑ j, θ j v ^ e * (starRingEnd ℂ) (θ j v) ^ e)⁻¹, fun j => ((cj j).pow e).mul
    ((ContDiff.sum fun j _ => ((T.cs j).pow e).mul ((cj j).pow e)).inv n), fun v => ?_, fun j m v => ?_⟩
  · simp only [← mul_assoc, ← Finset.sum_mul, mul_inv_cancel₀ (n v)]
  · obtain ⟨a, a0, h⟩ := T.fac m v
    have b0 : (starRingEnd ℂ) a ≠ 0 := by simpa using a0
    have s : ∑ j, (a * θ j v) ^ e * (starRingEnd ℂ) (a * θ j v) ^ e = (a * (starRingEnd ℂ) a) ^ e * ∑ j, θ j v ^ e * (starRingEnd ℂ) (θ j v) ^ e := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by rw [map_mul]; ring
    simp only [h]
    rw [s, map_mul, mul_inv]
    generalize (∑ j, θ j v ^ e * (starRingEnd ℂ) (θ j v) ^ e)⁻¹ = y
    simp only [mul_pow]
    field_simp
variable {T}
theorem part {v : ι → (Fin g → ℂ) → ℂ} (h : ∀ i j, v i - v j ∈ T.Pl i j) : ∃ w, ∀ i, v i - w ∈ T.Pl i i := by
  choose e he using fun p : ι × ι => up (h p.1 p.2)
  obtain ⟨c, c1, c2, c3⟩ := T.rho (Finset.univ.sup e)
  refine ⟨fun x => ∑ j, θ j x ^ Finset.univ.sup e * c j x * v j x, fun i => congr (sum_mem (t := Finset.univ)
    (f := fun j x => θ j x ^ Finset.univ.sup e * c j x * (v i - v j) x) fun j _ => ?_) fun x _ => ?_⟩
  · obtain ⟨G, a, b⟩ := he (i, j) _ (Finset.le_sup (Finset.mem_univ _))
    exact ⟨⟨Finset.univ.sup e, _, (((T.cs i).pow (Finset.univ.sup e)).mul (c1 j)).mul a, fun x t => by rw [← b x t]; ring⟩,
      fun m x t => by beta_reduce; rw [c3, (h i j).2 m x t]⟩
  · simp only [Finset.sum_apply, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, c2, one_mul]
theorem glue (h : ∀ i, φ ∈ T.Pl i i) : ∃ G, LatticePeriodicityCondition P G ∧ Set.EqOn φ G (U θ) := by
  choose e he using fun i => up (h i)
  obtain ⟨c, c1, c2, -⟩ := T.rho (2 * Finset.univ.sup e)
  choose G a b using fun i => he i _ (Finset.le_sup (Finset.mem_univ i))
  have s : IsRealSmooth fun x => ∑ j, c j x * G j x := ContDiff.sum fun j _ => (c1 j).mul (a j)
  have q : Set.EqOn φ (fun x => ∑ j, c j x * G j x) (U θ) := fun x t => by
    rw [← one_mul (φ x), ← c2 x, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by rw [← b j x t]; ring
  obtain ⟨o, -⟩ := T.nz 0
  exact ⟨_, ⟨s, fun m => congrFun (T.ext (s.continuous.comp (continuous_id.add continuous_const)) s.continuous fun x t =>
    (q (T.sh t m)).symm.trans (((h o).2 m x t).trans (q t)))⟩, q⟩
variable (T)
theorem diff (a : IsRealSmooth E) (h : Hol θ E) : Differentiable ℂ E := fun v => hol_of a.contDiffAt fun k =>
  congrFun (T.ext (a.db k).continuous continuous_zero fun x t => h x t k) v
theorem mean (a : LatticePeriodicityCondition P E) (a' : LatticePeriodicityCondition P E') (n m) {c : ℂ} (h : ∀ v ∈ U θ, dbar n E v - dbar m E' v = c) : c = 0 := by
  have i : ∀ {E} (p : Prop) [Decidable p], LatticePeriodicityCondition P E → LatticePeriodicityCondition P (if p then E else 0) := fun p _ a => by
    split_ifs
    exacts [a, ⟨contDiff_const, fun _ _ => rfl⟩]
  refine (dbarRow_of g P T.onto (fun k => (if k = n then E else 0) - if k = m then E' else 0) fun k => ⟨(i _ a).1.sub (i _ a').1,
    fun l v => by rw [Pi.sub_apply, (i _ a).2, (i _ a').2]; rfl⟩).1 c fun v => ?_
  have z : ∀ k, dbar k (0 : (Fin g → ℂ) → ℂ) v = 0 := fun k => dbar_eq_zero_of_differentiableAt₃ (differentiableAt_const 0)
  have y : ∀ (E : (Fin g → ℂ) → ℂ) n x, dbar x (if x = n then E else 0) v = if x = n then dbar x E v else 0 := fun E n x => by
    split_ifs
    exacts [rfl, z x]
  simp only [dbar_sub₂ (i _ a).1.contDiffAt (i _ a').1.contDiffAt, y, Finset.sum_sub_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]
  exact congrFun (T.ext ((a.1.db n).sub (a'.1.db m)).continuous continuous_const h) v
variable {T}
theorem h0 (h : ∀ i, φ ∈ T.Pl i i) (o : Hol θ φ) : ∃ c, ∀ v ∈ U θ, φ v = c := by
  obtain ⟨G, a, b⟩ := glue h
  obtain ⟨e, he⟩ := exists_iso T.onto
  let F : SmoothPeriodicFunctions (g + g) := ⟨G ∘ e, a.1.comp e.contDiff, fun m x => by simp only [Function.comp, map_add, he (zr m), realToComplexVec_intToRealVec, a.2]⟩
  refine ⟨G 0, fun v t => (b t).trans ((T.diff a.1 fun x s k => (dbar_congr₂ (T.ev b s)).symm.trans (o x s k)).apply_eq_apply_of_bounded
    (isBounded_iff_forall_norm_le.2 ⟨‖ds F‖, ?_⟩) _ _)⟩
  rintro _ ⟨x, rfl⟩
  simpa [F] using norm_apply_le_norm_descend F (e.symm x)

variable {ph : ι → Fin g → (Fin g → ℂ) → ℂ} {β : Mat ℂ g} (p : ∀ i k, ph i k ∈ T.Pl i i) (q : ∀ i k l, ∀ v ∈ U θ, dbar l (ph i k) v = β k l)
include p q
theorem sum_smul_phi_mem_and_dbar_eq (a : Fin g → ℂ) (i) : ∑ k, a k • ph i k ∈ T.Pl i i ∧ ∀ l, ∀ v ∈ U θ, dbar l (∑ k, a k • ph i k) v = (a ᵥ* β) l :=
  ⟨sum_mem fun k _ => (T.Pl i i).smul_mem (p i k) _, fun l v t => by
    rw [dbar_sum₂ fun k => ca ((T.Pl i i).smul_mem (p i k) _) t]
    simp only [dbar_smul₂ _ (ca (p i _) t), q i _ l v t]; rfl⟩
variable (r : β.det ≠ 0)
include r
theorem h1 {v : ι → (Fin g → ℂ) → ℂ} (h : ∀ i j, v i - v j ∈ T.Pl i j ∧ Hol θ (v i - v j)) :
    ∃ (a : Fin g → ℂ) (w : _), ∀ i, v i - w - ∑ k, a k • ph i k ∈ T.Pl i i ∧ Hol θ (v i - w - ∑ k, a k • ph i k) := by
  obtain ⟨w, hw⟩ := part fun i j => (h i j).1
  obtain ⟨o, -⟩ := T.nz 0
  have e : ∀ i k, Set.EqOn (dbar k (v o - w)) (dbar k (v i - w)) (U θ) := fun i k x t => by
    rw [← sub_eq_zero, ← dbar_sub₂ (ca (hw o) t) (ca (hw i) t), sub_sub_sub_cancel_right, (h o i).2 x t]
  choose G a b using fun k => glue fun i => congr (db (hw i) k) (e i k)
  obtain ⟨c, H, d, s⟩ := (dbarRow_of g P T.onto G a).2 fun k l => T.ext ((a l).1.db k).continuous ((a k).1.db l).continuous fun x t => by
    rw [← dbar_congr₂ (T.ev (b l) t), ← dbar_congr₂ (T.ev (b k) t), dbar_comm (ca (hw o) t)]
  refine ⟨c ᵥ* β⁻¹, w + H, fun i => ?_⟩
  obtain ⟨u, u'⟩ := sum_smul_phi_mem_and_dbar_eq p q (c ᵥ* β⁻¹) i
  have y : v i - w - H ∈ T.Pl i i := sub_mem (hw i) (of_q d)
  rw [← sub_sub]
  refine ⟨sub_mem y u, fun x t k => ?_⟩
  rw [dbar_sub₂ (ca y t) (ca u t), dbar_sub₂ (ca (hw i) t) d.1.contDiffAt, u' k x t, ← e i k t, b k t, s, vecMul_vecMul, nonsing_inv_mul _ r.isUnit,
    vecMul_one]
  ring
theorem i1 (a : Fin g → ℂ) (h : ∀ i, φ + ∑ k, a k • ph i k ∈ T.Pl i i ∧ Hol θ (φ + ∑ k, a k • ph i k)) : a = 0 := by
  have y : ∀ i, φ ∈ T.Pl i i := fun i => by simpa using sub_mem (h i).1 (sum_smul_phi_mem_and_dbar_eq p q a i).1
  obtain ⟨G, b, c⟩ := glue y
  obtain ⟨o, -⟩ := T.nz 0
  refine eq_zero_of_vecMul_eq_zero r (funext fun l => T.mean (E := 0) ⟨contDiff_const, fun _ _ => rfl⟩ b l l fun x t => ?_)
  have := (h o).2 x t l
  rw [dbar_add₃ (ca (y o) t) (ca (sum_smul_phi_mem_and_dbar_eq p q a o).1 t), (sum_smul_phi_mem_and_dbar_eq p q a o).2 l x t, dbar_congr₂ (T.ev c t)] at this
  rw [dbar_eq_zero_of_differentiableAt₃ (f := 0) (differentiableAt_const 0)]
  linear_combination -this
theorem i2 (N : Mat ℂ g) (s : Nᵀ = -N) {v : ι → (Fin g → ℂ) → ℂ} (h : ∀ i j, v i - v j + ∑ l, (∑ k, N k l • ph i k) * (ph i l - ph j l) ∈ T.Pl i j ∧
    Hol θ (v i - v j + ∑ l, (∑ k, N k l • ph i k) * (ph i l - ph j l))) : N = 0 := by
  have z : ∀ i j l, ph i l - ph j l ∈ T.Pl i j := fun i j l => sub_mem (left (p i l) j).1 (left (p j l) i).2
  have y : ∀ i j l, (∑ k, N k l • ph i k) * (ph i l - ph j l) ∈ T.Pl i j := fun i j l => mul_mem (left (sum_smul_phi_mem_and_dbar_eq p q _ i).1 j).1 (z i j l)
  have x : ∀ i j, v i - v j ∈ T.Pl i j := fun i j => by simpa using sub_mem (h i j).1 (sum_mem (t := Finset.univ) fun l _ => y i j l)
  obtain ⟨w, hw⟩ := part x
  obtain ⟨o, -⟩ := T.nz 0
  let γ := fun i m => dbar m (v i - w) + ∑ l, (βᵀ * N) m l • ph i l
  have e : ∀ i m, Set.EqOn (γ o m) (γ i m) (U θ) := fun i m u t => by
    have a := (h o i).2 u t m
    rw [dbar_add₃ (ca (x o i) t) (ca (sum_mem (t := Finset.univ) fun l _ => y o i l) t), dbar_sum₂ fun l => ca (y o i l) t,
      ← sub_sub_sub_cancel_right _ _ w, dbar_sub₂ (ca (hw o) t) (ca (hw i) t)] at a
    have b : ∀ l, dbar m ((∑ k, N k l • ph o k) * (ph o l - ph i l)) u = (βᵀ * N) m l * ph o l u - (βᵀ * N) m l * ph i l u := fun l => by
      rw [dbar_mul₂ (ca (sum_smul_phi_mem_and_dbar_eq p q _ o).1 t) (ca (z o i l) t), dbar_sub₂ (ca (p o l) t) (ca (p i l) t), q _ _ _ _ t, q _ _ _ _ t,
        (sum_smul_phi_mem_and_dbar_eq p q (N · l) o).2 m u t, ← mulVec_transpose]
      change _ + (ph o l u - ph i l u) * (βᵀ * N) m l = _
      ring
    simp only [b, Finset.sum_sub_distrib] at a
    simp only [γ, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination a
  choose G a b using fun m => glue fun i => congr (add_mem (db (hw i) m) (sum_smul_phi_mem_and_dbar_eq p q _ i).1) (e i m)
  have c : ∀ m n, ∀ u ∈ U θ, dbar n (G m) u = dbar n (dbar m (v o - w)) u + (βᵀ * N * β) m n := fun m n u t => by
    rw [← dbar_congr₂ (T.ev (b m) t), dbar_add₃ (ca (db (hw o) m) t) (ca (sum_smul_phi_mem_and_dbar_eq p q _ o).1 t), (sum_smul_phi_mem_and_dbar_eq p q _ o).2 n u t]; rfl
  have d : βᵀ * N * β = 0 := by
    ext m n
    have f := T.mean (a m) (a n) n m (c := (βᵀ * N * β) m n - (βᵀ * N * β) n m) fun u t => by
      rw [c m n u t, c n m u t, dbar_comm (ca (hw o) t)]; ring
    have : (βᵀ * N * β)ᵀ = -(βᵀ * N * β) := by
      rw [transpose_mul, transpose_mul, transpose_transpose, s, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
    have := congrFun (congrFun this m) n
    rw [transpose_apply, Matrix.neg_apply] at this
    rw [Matrix.zero_apply]
    linear_combination f / 2 + this / 2
  have u := (isUnit_iff_isUnit_det β).2 r.isUnit
  rwa [u.mul_left_eq_zero, ((isUnit_transpose β).2 u).mul_right_eq_zero] at d
end ThetaSystemData

end MumfordTateTateForms.LG.LevelRing.J
