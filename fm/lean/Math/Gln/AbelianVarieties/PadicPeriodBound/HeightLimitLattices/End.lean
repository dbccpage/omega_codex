import Gln.AbelianVarieties.PadicPeriodBound.HeightLimitLattices.Partitions.ChangeOfBasis

open Fintype Matrix
noncomputable section
namespace HeightLimitLattices
open AbcFoundations HCone Ending

theorem endStmt : FinalConeStatement := by
  classical
  rintro R _ ψ ⟨v, hv⟩
  obtain ⟨B, B', ρ₀, hB, hψ⟩ := exists_unimod ψ v hv
  obtain ⟨c, hc⟩ := exists_nat_ge (2 + ∑ ρ, ∑ σ, |B ρ σ| + ∑ ρ, ∑ σ, |B' ρ σ|)
  have nn : ∀ (T : Matrix R R ℤ) ρ, 0 ≤ ∑ σ, |T ρ σ| := fun T ρ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have row : ∀ (T : Matrix R R ℤ) ρ, ∑ σ, |T ρ σ| ≤ ∑ ρ, ∑ σ, |T ρ σ| := fun T ρ =>
    Finset.single_le_sum (f := fun ρ => ∑ σ, |T ρ σ|) (fun ρ _ => nn T ρ) (Finset.mem_univ ρ)
  have c₁ : ∀ ρ, 1 + ∑ σ, |B ρ σ| ≤ c := fun ρ => by linarith [row B ρ, row B' ρ, nn B' ρ]
  have c₂ : ∀ ρ, ∑ σ, |B' ρ σ| ≤ c := fun ρ => by linarith [row B ρ, row B' ρ, nn B ρ]
  have c₃ : 1 + ∑ σ, |(Pi.single ρ₀ 1 : R → ℤ) σ| ≤ c := by
    have : ∑ σ, |(Pi.single ρ₀ 1 : R → ℤ) σ| = 1 := by simp [Pi.single_apply, apply_ite abs]
    linarith [row B ρ₀, row B' ρ₀, nn B ρ₀, nn B' ρ₀]
  obtain ⟨m, hm⟩ : ∃ m, m = (2 * c + 1) ^ card R * ((2 * c + 1) ^ card R * 1) := ⟨_, rfl⟩
  refine ⟨4 * √(Real.log m), ?_⟩
  intro A Ω Γ _ _ Ps N lam I N₀ _ hN E Z w hu e η he Y E'' hY hE Pi x x'' hPi hx hx''
  have s0 := Real.sqrt_nonneg (Real.log m)
  rcases eq_or_ne lam 0 with hl | hl
  · have hI : I = 0 := by
      by_contra l
      exact NeZero.ne N₀ (by rw [hN, hl, zero_pow l, mul_zero])
    have z : ∀ F : R → ZMod N₀, cell (fun _ => N) F = 0 := fun F => funext fun ρ =>
      Nat.div_eq_of_lt ((ZMod.val_lt _).trans_eq (by rw [hN, hI, pow_zero, mul_one]))
    have : x = x'' := by rw [hx, hx'']; simp only [z]
    rw [this, dist_self, hI]
    exact ⟨fun _ => by linarith, fun _ => by simpa using s0⟩
  haveI : NeZero lam := ⟨hl⟩
  haveI : NeZero N := ⟨fun l => NeZero.ne N₀ (by rw [hN, l, zero_mul])⟩
  have d₁ : N ∣ N₀ := ⟨_, hN⟩
  have d₂ : lam ^ I ∣ N₀ := Dvd.intro_left _ hN.symm
  have hY' : ∀ ω, actZ B (Z ω) ρ₀ = Y ω := fun ω => by rw [hY, ← hψ]; rfl
  have near : ∀ (E₁ E₂ : Ω → R → ZMod N₀) (e : R → ℤ), (∀ ρ, |e ρ| * lam ^ I ≤ N) →
      (∀ ω ρ, E₂ ω ρ = E₁ ω ρ - e ρ * Y ω) →
      dist (Ps.F (Setoid.ker fun ω => (cell (fun _ => N) (E₁ ω), cell (fun _ => lam ^ I) (Z ω), w ω)))
        (Ps.F (Setoid.ker fun ω => (Ending.hE N lam I (E₂ ω), (topE N lam I (actZ B (Z ω)), w ω)))) ≤
        2 * √(Real.log m) := by
    intro E₁ E₂ e he h
    have k : (Setoid.ker fun ω => (Ending.hE N lam I (E₂ ω), (topE N lam I (actZ B (Z ω)), w ω))) =
        Setoid.ker fun ω => (cell (fun _ => N) (E₂ ω), cell (fun _ => lam ^ I) (actZ B (Z ω)), w ω) :=
      ker_eq_ker fun a b => by simp only [Prod.mk.injEq, parts_lemma84 hN, topE_iff hN]
    rw [k]
    refine Ps.det m _ _ ?_ ?_ <;> rw [hm]
    · refine det_step d₁ d₂ B ψ (-e) (fun ρ => by linarith [c₁ ρ]) (hψ ▸ c₁ ρ₀) (fun ρ => by simpa using he ρ)
        _ _ _ _ w (fun _ _ => rfl) fun ω ρ => ?_
      rw [h, hY]; simp [sub_eq_add_neg]
    · refine det_step d₁ d₂ B' (_root_.Pi.single ρ₀ 1) e c₂ c₃ (fun ρ => by simpa using he ρ) _ _ _ _ w
        (fun ω ρ => (congrFun (intMatrixAction_left_inv hB (Z ω)) ρ).symm) fun ω ρ => ?_
      rw [h]; simp [_root_.Pi.single_apply, hY']
  obtain ⟨Θ, hΘ⟩ : ∃ Θ : Ω → R → ZMod N₀, ∀ ω ρ, Θ ω ρ = E ω ρ - e ρ * Y ω := ⟨_, fun _ _ => rfl⟩
  have n₁ := near E Θ e he hΘ
  have n₂ := near E'' E'' 0 (by simp) (by simp)
  rw [← hx] at n₁
  rw [← hx''] at n₂
  have un : ∀ (E₂ : Ω → R → ZMod N₀) (e : R → ℤ), (∀ ω ρ, E₂ ω ρ = E ω ρ - e ρ * Y ω) →
      Unif fun ω => (loE N (E₂ ω), Ending.hE N lam I (E₂ ω), yE lam I (Y ω), (topE N lam I (actZ B (Z ω)), w ω)) := by
    intro E₂ e h
    have := unif_digits hN ρ₀ (unif_shear hB (fun z ρ => (e ρ : ZMod N₀) * actZ B z ρ₀) hu)
    have k : ∀ ω, (E ω - fun ρ => (e ρ : ZMod N₀) * Y ω) = E₂ ω := fun ω => funext fun ρ => (h ω ρ).symm
    simpa only [hY', k] using this
  have r₁ : ∀ ω ρ, E'' ω ρ = Θ ω ρ + (N * η ρ : ℤ) * Y ω := fun ω ρ => by rw [hE, hΘ]; push_cast; ring
  have r₂ : ∀ ω ρ, Θ ω ρ = E'' ω ρ + (N * (-η ρ) : ℤ) * Y ω := fun ω ρ => by rw [r₁]; push_cast; ring
  have hI : ∀ b < I, K2 (fun ω => loE N (E'' ω)) (fun ω => Ending.hE N lam I (E'' ω)) (fun ω => yE lam I (Y ω)) b b =
      K2 (fun ω => loE N (Θ ω)) (fun ω => Ending.hE N lam I (Θ ω)) (fun ω => yE lam I (Y ω)) b b := fun b l =>
    Setoid.ext fun ω ω' => by
      rw [K2_res _ _ l.le, K2_res _ _ l.le]
      refine and_congr_left fun y => forall_congr' fun ρ => ⟨fun z => ?_, fun z => ?_⟩
      · rw [r₂, r₂]; exact (carry hN l _ _ _ _ _ y z).1
      · rw [r₁, r₁]; exact (carry hN l _ _ _ _ _ y z).1
  have main := letters Ps _ _ _ _ _ _ (fun ρ => (η ρ : ZMod lam)) (un Θ e hΘ) (un E'' _ hE) hI
    (fun b ω ω' k ρ => by
      rw [K2_res _ _ b.2.le] at k
      have := (carry hN b.2 (η ρ) _ _ _ _ k.2 (k.1 ρ)).2
      rw [← r₁, ← r₁] at this
      exact this) Pi
    (hPi.trans (boxSum_congr I fun b l => congrArg Ps.F (.trans (Setoid.ext fun ω ω' => by
      rw [K2_res _ _ l.le, Setoid.ker_def, Prod.mk.injEq, funext_iff]; rfl) (hI b l))))
  generalize Ps.F (Setoid.ker fun ω => (Ending.hE N lam I (Θ ω), (topE N lam I (actZ B (Z ω)), w ω))) = x₁ at n₁ main
  generalize Ps.F (Setoid.ker fun ω => (Ending.hE N lam I (E'' ω), (topE N lam I (actZ B (Z ω)), w ω))) = x₂
    at n₂ main
  have b₁ := dist_box x Pi x₁ Pi
  have b₂ := dist_box x'' Pi x₂ Pi
  rw [dist_self] at b₁ b₂
  constructor
  · intro h
    have := main.1 (funext fun ρ => (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 (h ρ))
    rw [this] at b₁
    linarith [dist_triangle_right (x ⊞₂ Pi) (x'' ⊞₂ Pi) (x₂ ⊞₂ Pi)]
  · rintro ⟨ρ, a, b, h⟩
    have := main.2 ⟨ρ, IsUnit.of_mul_eq_one_right (a : ZMod lam) (by
      simpa using congrArg (Int.cast : ℤ → ZMod lam) h)⟩
    rw [ZMod.card] at this
    rw [← this, Real.sqrt_sq dist_nonneg]
    linarith [dist_triangle4 (x₁ ⊞₂ Pi) (x ⊞₂ Pi) (x'' ⊞₂ Pi) (x₂ ⊞₂ Pi), dist_comm (x₁ ⊞₂ Pi) (x ⊞₂ Pi)]

end HeightLimitLattices
