import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DifferentialModules.GaussPoints.ConvergentSeries

namespace AbsoluteGrothendieck.DifferentialModuleFamily
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.T0 AbsoluteGrothendieck.LeafAlmostInvariantDescent AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm
noncomputable section

variable {CC : Type} [NontriviallyNormedField CC] {m : ℕ}

theorem sp_eq_kill_dead_face (a : Fin m → ℕ∞) (f : PS m CC) : sp a f = kill (dead a) f := by
  classical
  ext I
  rw [kill_coeff]
  have e : (∀ i : Fin m, a i = ⊤ → I i.succ = 0) ↔ (∀ j, dead a j → I j = 0) :=
    ⟨fun h j hj => by obtain ⟨i, rfl, hi⟩ := hj; exact h i hi, fun h i hi => h _ ⟨i, rfl, hi⟩⟩
  change sp a f I = _
  unfold sp
  by_cases h : ∀ i : Fin m, a i = ⊤ → I i.succ = 0
  · rw [if_pos h, if_pos (e.1 h)]
  · rw [if_neg h, if_neg (fun h' => h (e.2 h'))]

theorem kill_dead_zero (f : PS m CC) : kill (dead (0 : Fin m → ℕ∞)) f = f := by
  classical
  ext I
  rw [kill_coeff, if_pos]
  rintro j ⟨i, -, hi⟩
  simp at hi

theorem sp_zero_eq_self (f : PS m CC) : sp (0 : Fin m → ℕ∞) f = f := by rw [sp_eq_kill_dead_face, kill_dead_zero]

theorem kill_dead_top_kill_dead (a : Fin m → ℕ∞) (f : PS m CC) :
    kill (dead (⊤ : Fin m → ℕ∞)) (kill (dead a) f) = kill (dead (⊤ : Fin m → ℕ∞)) f := by
  classical
  ext I
  rw [kill_coeff, kill_coeff, kill_coeff]
  by_cases h : ∀ j, dead (⊤ : Fin m → ℕ∞) j → I j = 0
  · rw [if_pos h, if_pos h, if_pos]
    rintro j ⟨i, hj, -⟩
    exact h j ⟨i, hj, rfl⟩
  · rw [if_neg h, if_neg h]

theorem not_dead_fin_zero (a : Fin m → ℕ∞) : ¬ dead a 0 := by
  rintro ⟨i, h, -⟩
  exact Fin.succ_ne_zero i h.symm

theorem coeff_eq_zero_of_kill_eq_self {T : Fin (m + 1) → Prop} {f : PS m CC} (hf : kill T f = f) {t : Fin (m + 1) →₀ ℕ}
    (h : ¬ ∀ j, T j → t j = 0) : MvPowerSeries.coeff t f = 0 := by
  classical
  have e := kill_coeff T f t
  rw [hf, if_neg h] at e
  exact e

theorem kill_pderiv_of_kill_eq_self {T : Fin (m + 1) → Prop} {f : PS m CC} (hf : kill T f = f) (i : Fin (m + 1)) :
    kill T (MvPowerSeries.pderiv (R := CC) i f) = MvPowerSeries.pderiv (R := CC) i f := by
  classical
  ext t
  rw [kill_coeff]
  split_ifs with h
  · rfl
  · rw [MvPowerSeries.coeff_pderiv, coeff_eq_zero_of_kill_eq_self hf, zero_mul]
    intro h'
    refine h fun j hj => ?_
    have := h' j hj
    rw [Finsupp.add_apply] at this
    omega

theorem pderiv_of_kill_eq_self_of_dead {T : Fin (m + 1) → Prop} {f : PS m CC} (hf : kill T f = f) {i : Fin (m + 1)} (hi : T i) :
    MvPowerSeries.pderiv (R := CC) i f = 0 := by
  classical
  ext t
  rw [MvPowerSeries.coeff_pderiv, coeff_eq_zero_of_kill_eq_self hf, zero_mul, map_zero]
  intro h'
  have := h' i hi
  rw [Finsupp.add_apply, Finsupp.single_eq_same] at this
  omega

theorem ik_ne_zero {g : PS m CC} (g0 : g ≠ 0) : (ik g : LeafSeriesFractionField m CC) ≠ 0 :=
  (map_ne_zero_iff _ (IsFractionRing.injective (PS m CC) (LeafSeriesFractionField m CC))).2 g0

theorem rad_pos_and_lt_one {p : ℕ} (Q : Grp p CC m) (n : ℕ) (a : Fin m → ℕ∞) (i : Fin (m + 1)) :
    0 < Q.rad n a i ∧ Q.rad n a i < 1 := by
  refine Fin.cases ?_ (fun i => ?_) i
  · exact ⟨Q.ρ_pos _ _, Q.ρ_lt _ _⟩
  · exact ⟨Q.ρ_pos _ _, Q.ρ_lt _ _⟩

theorem norm_mulVec_le_sum_norm_mul {Ψ : Type} [NormedField Ψ] {a b : ℕ} (M : Matrix (Fin a) (Fin b) Ψ) (v : Fin b → Ψ) {R : ℝ}
    (hR : 0 ≤ R) (hv : ∀ j, ‖v j‖ ≤ R) : ‖M.mulVec v‖ ≤ (∑ i, ∑ j, ‖M i j‖) * R := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
  calc ‖M.mulVec v i‖ = ‖∑ j, M i j * v j‖ := rfl
    _ ≤ ∑ j, ‖M i j * v j‖ := norm_sum_le _ _
    _ ≤ ∑ j, ‖M i j‖ * R := Finset.sum_le_sum fun j _ => by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hv j) (norm_nonneg _)
    _ = (∑ j, ‖M i j‖) * R := (Finset.sum_mul _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right (Finset.single_le_sum (f := fun i => ∑ j, ‖M i j‖)
        (fun i _ => Finset.sum_nonneg fun j _ => norm_nonneg _) (Finset.mem_univ i)) hR

end
end AbsoluteGrothendieck.DifferentialModuleFamily
