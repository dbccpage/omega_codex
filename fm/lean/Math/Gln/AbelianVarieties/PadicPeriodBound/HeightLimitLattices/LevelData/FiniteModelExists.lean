import Gln.AbelianVarieties.PadicPeriodBound.HeightLimitLattices.Parts.Stage

open Matrix Fintype
noncomputable section
namespace HeightLimitLattices
open AbcFoundations HCone Stg

namespace Stg
variable {n m J N₀ : ℕ} [NeZero N₀] {Mb : CommutatorLevel m → ℕ}
theorem card_omega_bounds (hM : ∀ p, Mb p ∣ N₀) (h2 : 2 ≤ N₀) :
    2 ≤ card (CellActionSpace Mb n J N₀) ∧ card (CellActionSpace Mb n J N₀) ≤ N₀ ^ (card (Idx n m) + card (Idx n m) * J) := by
  have pos := fun p => Nat.pos_of_dvd_of_pos (hM p) (NeZero.pos N₀)
  constructor
  · haveI : Fact (1 < N₀) := ⟨h2⟩
    refine Fintype.one_lt_card_iff.2 ⟨(fun _ => 0, fun _ _ => ⟨0, pos _⟩), (fun _ => 1, fun _ _ => ⟨0, pos _⟩), fun e => ?_⟩
    exact zero_ne_one (congrFun (congrArg Prod.fst e) (base n m true))
  · rw [card_prod, pow_add, Fintype.card_fun, ZMod.card, Fintype.card_fun, Fintype.card_fin, pow_mul, card_pi]
    refine Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ _)
    exact Finset.prod_le_pow_card _ _ _ fun ρ _ => by
      rw [Fintype.card_fin]; exact Nat.le_of_dvd (NeZero.pos N₀) (hM _)
theorem log_le_of_pow {a k : ℕ} (h0 : 0 < a) (h : a ≤ N₀ ^ k) : Real.log a ≤ k * Real.log N₀ := by
  rw [← Real.log_pow]
  exact Real.log_le_log (by exact_mod_cast h0) (by exact_mod_cast h)
theorem sqrt_le {J a b c : ℝ} (hJ : 0 < J) (h : a + b / J ≤ c) : √(J ^ 2 * a + J * b) ≤ J * √c := by
  have e : J ^ 2 * a + J * b = J ^ 2 * (a + b / J) := by field_simp
  rw [e, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hJ.le]
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h) hJ.le
end Stg

theorem oneLevelDataStatement_of_partitionSystem (hP : PartitionSystemStatement) (_hS : BoundedCellShift) (hU : ShiftedSumNormUpperBound) (hE : FinalConeStatement) : OneLevelDataStatement := by
  intro n m Ψ hΨ
  obtain ⟨CE, hCE⟩ := hE _ Ψ hΨ
  set R := card (Idx n m) with hR
  refine ⟨R * (m + 1) + 1, by positivity, fun J hJ => ?_⟩
  obtain ⟨w, hw⟩ := exists_words n m J
  obtain ⟨C₀, c₁, c₂, c₃, c₄, c₅⟩ : ∃ C₀ : ℝ, ((R * R + card (Fin J × Idx n m) * R : ℕ) : ℝ) ≤ C₀ ∧
      ((R + R * J : ℕ) : ℝ) ≤ C₀ ∧ 4 * √(R : ℝ) ≤ C₀ ∧ 2 * √(Real.log (5 ^ R : ℕ)) ≤ C₀ ∧ CE ≤ C₀ :=
    ⟨max _ (max _ (max _ (max _ _))), le_max_left _ _, le_max_of_le_right (le_max_left _ _),
      le_max_of_le_right (le_max_of_le_right (le_max_left _ _)),
      le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_left _ _))),
      le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_right _ _)))⟩
  refine ⟨_, _, inferInstance, inferInstance, w, C₀, ?_⟩
  intro A e N lam I N₀ ϱ q q' hN h2 hq hq' ⟨t, ht⟩ ⟨t', ht'⟩ hϱ hϱ' he
  haveI : NeZero N₀ := ⟨by omega⟩
  let Mb : CommutatorLevel m → ℕ := fun p => cond p.1 q q' ^ (p.2 : ℕ) * cond p.1 t t'
  have M₁ : Mb (true, Fin.last m) = N := ht.symm
  have M₂ : Mb (false, Fin.last m) = lam ^ I := ht'.symm
  have hM : ∀ p, Mb p ∣ N₀ := fun ⟨b, i⟩ => by
    refine (mul_dvd_mul_right (pow_dvd_pow _ i.is_le) _).trans ?_
    cases b
    · exact ht' ▸ hN ▸ dvd_mul_left _ _
    · exact (dvd_of_eq ht.symm).trans (hN ▸ dvd_mul_right _ _)
  have pos := fun p => Nat.pos_of_dvd_of_pos (hM p) (NeZero.pos N₀)
  have hs : ∀ i : Bool × Fin m, ϱ * Mb (i.1, i.2.castSucc) ≤ Mb (i.1, i.2.succ) := fun ⟨b, i⟩ => by
    change ϱ * (cond b q q' ^ (i : ℕ) * _) ≤ cond b q q' ^ ((i : ℕ) + 1) * _
    rw [pow_succ', mul_assoc]
    exact Nat.mul_le_mul_right _ (by cases b <;> assumption)
  obtain ⟨o₁, o₂⟩ := card_omega_bounds (n := n) (J := J) hM h2
  obtain ⟨Ps⟩ := hP A (CellActionSpace Mb n J N₀) o₁
  have l0 : 0 ≤ Real.log N₀ := Real.log_natCast_nonneg _
  have nr : ∀ Y, nrm (Ps.F Y) ^ 2 ≤ C₀ * Real.log N₀ := fun Y =>
    (Ps.nrm_le Y).trans ((log_le_of_pow (by omega) o₂).trans (mul_le_mul_of_nonneg_right c₂ l0))
  letI : Fintype (CommutatorAmbientGroup n m J (ZMod N₀)) := Fintype.ofFinite _
  refine ⟨{
    G := CommutatorAmbientGroup n m J (ZMod N₀), π := Ps.π.comp (affinePermOnPairs (ev Mb N₀)), s := sG J, s_add := affineElement_add, s_inj := affineElement_injective
    τ := τG _, Θ := fun g => lin (ΘU m g), Θ_s := Θ_s, Θ_τ := Θ_τ
    ς := lin (ςU (fun w => e w) fun w => Ψ w), F := Ps.F (Setoid.ker fun ω => id ω.1), b := Ps.F (cK Mb n J N₀)
    Pi := fun i => Ps.F (Setoid.ker fun ω => piF (fun w => e w) (fun w => Ψ w) (N * lam ^ i) (lam ^ i) ω.1)
    par := ⟨Ps.par _, Ps.par _, fun _ => Ps.par _⟩, nrm_le := ⟨nr _, nr _, fun _ => nr _⟩
    ip_b := Ps.ip_le _ _ (ker_le_ker fun _ _ => congrArg (cl Mb))
    move_s := fun i a ha => (move_s Ps hM i (hs i) a ha).trans c₄
    move_τ := fun k => (move_τ Ps hM k).trans c₄
    card_le := ?_, Θ_F := fun g => ?_, upper := ?_, last := fun g η ⟨u, h, h'⟩ => ?_ }⟩
  · refine (log_le_of_pow card_pos ?_).trans (mul_le_mul_of_nonneg_right c₁ l0)
    simpa only [ZMod.card] using card_aff (R := Idx n m) (K := Fin J × Idx n m) (S := ZMod N₀)
  · rw [MonoidHom.comp_apply, Ps.mv, comap_lin]
    refine congrArg Ps.F (ker_eq_ker fun x y => ⟨fun e => ?_, congrArg _⟩)
    simpa only [id, mulVec_mulVec, Units.mul_inv, one_mulVec] using congrArg ((ΘU m g).1 *ᵥ ·) e
  · refine (hU A _ _ Ps N₀ (fun ρ : Idx n m => Mb (ρ.1.1, 0)) (fun _ => hM _) J (·.1) (·.2)
      (unif_of_bijective Function.bijective_id) _ fun j => ?_).trans ?_
    · obtain ⟨B, hB, hv⟩ := hw N₀ j
      change A.mv (Ps.π (affinePermOnPairs (ev Mb N₀) (gens n m J (ZMod N₀) (w j)))) _ = _
      rw [hB, Ps.mv, comap_tr]
      congr 2
      funext ω ρ
      simp only [id, Pi.sub_apply, hv, ev, sub_neg_eq_add]
    · have J0 : (0 : ℝ) < J := by exact_mod_cast hJ
      rw [mul_add]
      refine add_le_add (sqrt_le J0 ?_) (mul_le_mul_of_nonneg_left c₃ J0.le)
      rw [nrm_cell Ps (M := fun ρ : Idx n m => Mb ρ.1) (Z := (·.1)) unif_fst fun _ => hM _]
      have lq : 0 ≤ Real.log q := Real.log_natCast_nonneg _
      have lq' : 0 ≤ Real.log q' := Real.log_natCast_nonneg _
      have a₁ : ∀ ρ : Idx n m, Real.log (N₀ / Mb (ρ.1.1, 0)) ≤
          Real.log (N₀ / Mb ρ.1) + m * (Real.log q + Real.log q') := fun ⟨⟨b, i⟩, _⟩ => by
        have n0 : (N₀ : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne _)
        have p0 : ((Mb (b, 0) : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (pos _).ne'
        have q0 : ((cond b q q' : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by cases b <;> simp <;> omega)
        have e : Mb (b, i) = cond b q q' ^ (i : ℕ) * Mb (b, 0) := by simp [Mb]
        have l : Real.log (cond b q q' : ℕ) ≤ Real.log q + Real.log q' := by cases b <;> simp [lq, lq']
        have im : ((i : ℕ) : ℝ) ≤ m := by exact_mod_cast i.is_le
        have := mul_le_mul im l (Real.log_natCast_nonneg _) (Nat.cast_nonneg _)
        dsimp only
        rw [e, Nat.cast_mul _ (Mb (b, 0)), Nat.cast_pow, Real.log_div n0 p0, Real.log_div n0 (mul_ne_zero (pow_ne_zero _ q0) p0),
          Real.log_mul (pow_ne_zero _ q0) p0, Real.log_pow]
        linarith
      have a₂ : ∀ ρ : Idx n m, Real.log (Mb (ρ.1.1, 0)) ≤ Real.log N₀ := fun ρ =>
        Real.log_le_log (by exact_mod_cast pos _) (by exact_mod_cast Nat.le_of_dvd (NeZero.pos N₀) (hM _))
      have b₁ := Finset.sum_le_sum fun ρ (_ : ρ ∈ Finset.univ) => a₁ ρ
      have b₂ := div_le_div_of_nonneg_right (Finset.sum_le_sum fun ρ (_ : ρ ∈ Finset.univ) => a₂ ρ) J0.le
      rw [Finset.sum_add_distrib] at b₁
      rw [Finset.sum_const, Finset.card_univ, ← hR, nsmul_eq_mul] at b₁ b₂
      rw [mul_div_assoc] at b₂
      have d0 : 0 ≤ Real.log N₀ / J := by positivity
      have k₁ : 0 ≤ R * (Real.log q + Real.log q') := by positivity
      have k₂ : 0 ≤ R * m * (Real.log N₀ / J) := by positivity
      nlinarith
  · have hd : ∀ i < I, N * lam ^ i ∣ N₀ ∧ lam ^ i ∣ N₀ := fun i hi =>
      have := hN ▸ mul_dvd_mul_left N (pow_dvd_pow lam hi.le)
      ⟨this, (dvd_mul_left _ _).trans this⟩
    simp only [MonoidHom.comp_apply]
    rw [last_eq Ps hM g h h' hd, M₁, M₂]
    obtain ⟨r₁, r₂⟩ := hCE A _ _ Ps N lam I N₀ hN _ _ _ (unif_top hM) e η he (fun ω => yy (fun w => Ψ w) ω.1)
      (fun ω => ee (fun w => ((e w - N * η w : ℤ) : ZMod N₀)) (fun w => Ψ w) ω.1) (fun _ => rfl) (fun _ _ => rfl)
      _ _ _ rfl rfl rfl
    exact ⟨fun h => (r₁ h).trans c₅, fun h => (sub_le_sub_left c₅ _).trans (r₂ h)⟩

end HeightLimitLattices
