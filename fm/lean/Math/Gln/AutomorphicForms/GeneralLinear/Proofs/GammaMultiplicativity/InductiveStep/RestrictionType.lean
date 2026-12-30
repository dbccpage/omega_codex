import Gln.AutomorphicForms.GeneralLinear.Proofs.GammaMultiplicativity.InductiveStep.ShellVanishing

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.GammaInductiveStep
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ReductionTheory GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.LocalZetaFunction GeneralLinearForms.RecurrencesAndSeparation GeneralLinearForms.IwahoriForms GeneralLinearForms.GammaMultiplicativity
open GeneralLinearForms.Proofs₂.SupportCuttingStep GeneralLinearForms.Proofs₂.RecurrencesAndSeparation_Lib_klS

variable {k : Type} [Field k] [NumberField k] {v : Pl k} {n : ℕ}

abbrev nd {m : ℕ} (x : GL (Fin m) (v.adicCompletion k)) : ℝ := ‖(GeneralLinearGroup.det x).val‖

theorem normDet_mul₃ {m : ℕ} (x y : GL (Fin m) (v.adicCompletion k)) : nd (x * y) = nd x * nd y := by simp [nd]
theorem normDet_pos₃ {m : ℕ} (x : GL (Fin m) (v.adicCompletion k)) : 0 < nd x := norm_pos_iff.2 (Units.ne_zero _)
theorem nd_lo_eq_nd {i l : ℕ} (h : i + l = n) (x : GL (Fin l) (v.adicCompletion k)) : nd (lo h x) = nd x := by
  simp only [nd, GeneralLinearGroup.val_det_apply]; rw [lo_det]

theorem lev_F {φ : G k n → ℂ} {F : GL (Fin n) (v.adicCompletion k) → ℂ} {t : v.adicCompletion k}
    (rel : ∀ m : GL (Fin n) (v.adicCompletion k) →₀ ℂ, (∀ g, m.sum (fun x a => a * φ (g * finitePlaceEmbedding v x)) = 0) → ∀ g, m.sum (fun x a => a * F (g * x)) = 0)
    (hφ : HasLevelAlong v (finitePlaceEmbedding v) t φ) : HasLevelAlong v (MonoidHom.id _) t F := by
  intro κ hκ g
  have e : ∀ (X : Type) (ψ : GL (Fin n) (v.adicCompletion k) → ℂ), (Finsupp.single κ (1 : ℂ) - Finsupp.single 1 1).sum (fun x a => a * ψ x) = ψ κ - ψ 1 := by
    intro _ ψ
    rw [Finsupp.sum_sub_index (fun a b c => by ring), Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp)]
    ring
  have := rel (Finsupp.single κ 1 - Finsupp.single 1 1) (fun g => by
    rw [e Unit fun x => φ (g * finitePlaceEmbedding v x), hφ κ hκ g, map_one, mul_one, sub_self]) g
  rw [e Unit fun x => F (g * x), mul_one] at this
  exact sub_eq_zero.1 this

theorem exists_level_restriction (hb : St_bas) {ϖ : (v.adicCompletion k)ˣ} (hϖ : Unif v ϖ) {i l : ℕ} (h : i + l = n) {F : GL (Fin n) (v.adicCompletion k) → ℂ} {t₀ : v.adicCompletion k} (h0 : t₀ ≠ 0)
    (hF : HasLevelAlong v (MonoidHom.id _) t₀ F) (g : GL (Fin n) (v.adicCompletion k)) : ∃ t : v.adicCompletion k, t ≠ 0 ∧ ‖t‖ < 1 ∧ HasLevelAlong v (MonoidHom.id _) t (NormalizedBlockRestriction v h F g) := by
  obtain ⟨t, t0, t1, -, hc⟩ := conj_kl' (hb k) hϖ g h0
  refine ⟨t, t0, t1, fun κ hκ x => ?_⟩
  have h1 := hF _ (hc _ (lo_kl (hb k) h hκ t1.le)) (lo h x * g)
  have h2 : nd κ = 1 := GeneralLinearForms.Proofs₂.TorusLaurentExpansion.norm_det_eq_one_of_mem_maximalCompact₆ hb v hκ.1
  simp only [MonoidHom.id_apply] at h1 ⊢
  have h3 : lo h x * g * (g⁻¹ * lo h κ * g) = lo h (x * κ) * g := by rw [lo_mul]; group
  rw [h3] at h1
  show ((nd (x * κ) ^ ((i : ℝ) / 2) : ℝ) : ℂ) * F (lo h (x * κ) * g) = ((nd x ^ ((i : ℝ) / 2) : ℝ) : ℂ) * F (lo h x * g)
  rw [h1, normDet_mul₃, h2, mul_one]

theorem La_apply_one {i l : ℕ} (h : i + l = n) (F : GL (Fin n) (v.adicCompletion k) → ℂ) (g : GL (Fin n) (v.adicCompletion k)) : NormalizedBlockRestriction v h F g 1 = F g := by
  simp [NormalizedBlockRestriction, lo_one]

theorem La_La_one_eq_La {i l : ℕ} (h : i + (l + 1) = n) (h' : i + 1 + l = n) (F : GL (Fin n) (v.adicCompletion k) → ℂ) (g : GL (Fin n) (v.adicCompletion k)) :
    NormalizedBlockRestriction v (Nat.add_comm 1 l) (NormalizedBlockRestriction v h F g) 1 = NormalizedBlockRestriction v h' F g := by
  funext x
  show ((nd x ^ (((1 : ℕ) : ℝ) / 2) : ℝ) : ℂ) * (((nd (lo (Nat.add_comm 1 l) x * 1) ^ ((i : ℝ) / 2) : ℝ) : ℂ) * F (lo h (lo (Nat.add_comm 1 l) x * 1) * g)) =
    ((nd x ^ (((i + 1 : ℕ) : ℝ) / 2) : ℝ) : ℂ) * F (lo h' x * g)
  rw [mul_one, lo_lo h h', nd_lo_eq_nd, ← mul_assoc, ← ofReal_mul, ← Real.rpow_add (normDet_pos₃ x)]
  congr 3; push_cast; ring

theorem La_mul_eq_nd_rpow_mul_La {i l : ℕ} (h : i + l = n) (F : GL (Fin n) (v.adicCompletion k) → ℂ) (g : GL (Fin n) (v.adicCompletion k)) (x y : GL (Fin l) (v.adicCompletion k)) :
    NormalizedBlockRestriction v h F g (y * x) = ((nd x ^ ((i : ℝ) / 2) : ℝ) : ℂ) * NormalizedBlockRestriction v h F (lo h x * g) y := by
  show ((nd (y * x) ^ ((i : ℝ) / 2) : ℝ) : ℂ) * F (lo h (y * x) * g) = ((nd x ^ ((i : ℝ) / 2) : ℝ) : ℂ) * (((nd y ^ ((i : ℝ) / 2) : ℝ) : ℂ) * F (lo h y * (lo h x * g)))
  rw [normDet_mul₃, Real.mul_rpow (normDet_pos₃ y).le (normDet_pos₃ x).le, lo_mul, mul_assoc (lo h y)]
  push_cast; ring

theorem restriction_unipotent_diagonal_mul (hm : St_mat) {i l : ℕ} (h : i + (l + 1) = n) {F : GL (Fin n) (v.adicCompletion k) → ℂ} {α : List ℂ} {z : ℂ} (hz : α.getD i 1 = z)
    (p0 : psi (ev v (0 : v.adicCompletion k)) = 1)
    (ty : ∀ y g, Uni y → F (y * g) = psi (ev v (sup (i + 1) y)) * F g)
    (tor : ∀ (t : Fin n → (v.adicCompletion k)ˣ) g, (∀ j, i + 1 ≤ j.val → t j = 1) → F (dg t * g) = (∏ j : Fin n, chU v α j (t j) * ((‖(t j).val‖ ^ (((n : ℝ) - 1) / 2 - j.val) : ℝ) : ℂ)) * F g)
    (g : GL (Fin n) (v.adicCompletion k)) (x : Blk (l + 1) 1 → v.adicCompletion k) (τ : (v.adicCompletion k)ˣ) (y : GL (Fin (l + 1)) (v.adicCompletion k)) :
    NormalizedBlockRestriction v h F g (uni x * blockScalarDiagonal 1 τ * y) = chU v [z] 0 τ * ((‖τ.val‖ ^ ((l : ℝ) / 2) : ℝ) : ℂ) * NormalizedBlockRestriction v h F g y := by
  have u1 : nd (uni x : GL (Fin (l + 1)) (v.adicCompletion k)) = 1 := by
    rw [← nd_lo_eq_nd h, nd, ((hm _ n).z0 _).2.2.2.2.2.2 (lo_uni h x).1]; simp
  have u2 : nd (blockScalarDiagonal 1 τ : GL (Fin (l + 1)) (v.adicCompletion k)) = ‖τ.val‖ := by
    rw [nd, GeneralLinearForms.Proofs₂.TorusLaurentExpansion.det_partialScalar₃ hm (by omega), pow_one]
  have τ0 : 0 < ‖τ.val‖ := norm_pos_iff.2 τ.ne_zero
  have pr : (∏ j : Fin n, chU v α j ((fun j : Fin n => if j.val = i then τ else 1) j) * ((‖((fun j : Fin n => if j.val = i then τ else 1) j).val‖ ^ (((n : ℝ) - 1) / 2 - j.val) : ℝ) : ℂ)) =
      chU v [z] 0 τ * ((‖τ.val‖ ^ (((n : ℝ) - 1) / 2 - i) : ℝ) : ℂ) := by
    rw [Finset.prod_eq_single (⟨i, by omega⟩ : Fin n)]
    · subst hz; simp [chU]
    · intro j _ hj
      have : ¬ j.val = i := fun e => hj (Fin.ext e)
      simp [chU, this]
    · intro h1; exact absurd (Finset.mem_univ _) h1
  show ((nd (uni x * blockScalarDiagonal 1 τ * y) ^ ((i : ℝ) / 2) : ℝ) : ℂ) * F (lo h (uni x * blockScalarDiagonal 1 τ * y) * g) = chU v [z] 0 τ * ((‖τ.val‖ ^ ((l : ℝ) / 2) : ℝ) : ℂ) * (((nd y ^ ((i : ℝ) / 2) : ℝ) : ℂ) * F (lo h y * g))
  have e : lo h (uni x * blockScalarDiagonal 1 τ * y) * g = lo h (uni x) * (lo h (blockScalarDiagonal 1 τ) * (lo h y * g)) := by rw [lo_mul, lo_mul]; simp only [mul_assoc]
  rw [e, ty _ _ (lo_uni h x).1, (lo_uni h x).2, p0, one_mul, lowerBlock_diagonal_eq, tor _ _ (fun j hj => if_neg (by omega)), pr, normDet_mul₃, normDet_mul₃, u1, u2, one_mul,
    Real.mul_rpow τ0.le (normDet_pos₃ y).le]
  have key : ‖τ.val‖ ^ ((i : ℝ) / 2) * ‖τ.val‖ ^ (((n : ℝ) - 1) / 2 - i) = ‖τ.val‖ ^ ((l : ℝ) / 2) := by
    rw [← Real.rpow_add τ0]; congr 1; rw [← h]; push_cast; ring
  have key' := congrArg (fun r : ℝ => (r : ℂ)) key
  simp only [ofReal_mul] at key' ⊢
  linear_combination (chU v [z] 0 τ * ((nd y ^ ((i : ℝ) / 2) : ℝ) : ℂ) * F (lo h y * g)) * key'

end GeneralLinearForms.Proofs₂.GammaInductiveStep
