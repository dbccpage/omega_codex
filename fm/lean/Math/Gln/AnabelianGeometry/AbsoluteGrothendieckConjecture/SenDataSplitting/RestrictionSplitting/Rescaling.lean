import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZero.Statements

namespace AbsoluteGrothendieck.W71.Ti
open AbsoluteGrothendieck.L0 Filter Topology
noncomputable section

variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] [CharZero CC] {h R : ℕ}

theorem rescaling_rescale_es (l y : CC) : PowerSeries.rescale l (es y) = es (l * y) := by
  unfold es
  rw [PowerSeries.rescale_rescale, mul_comm y l]

theorem powerSeries_rescale_C₂ (l c : CC) : PowerSeries.rescale l (PowerSeries.C c) = PowerSeries.C c := by
  ext n
  rw [PowerSeries.coeff_rescale, PowerSeries.coeff_C]
  split_ifs with hn
  · subst hn; simp
  · simp

theorem deriv_rescale (l : CC) (f : PowerSeries CC) :
    PowerSeries.derivative (R := CC) (PowerSeries.rescale l f) =
      PowerSeries.C l * PowerSeries.rescale l (PowerSeries.derivative (R := CC) f) := by
  ext n
  rw [PowerSeries.coeff_derivative, PowerSeries.coeff_C_mul, PowerSeries.coeff_rescale,
    PowerSeries.coeff_rescale, PowerSeries.coeff_derivative]
  ring

theorem conv_rescale {l : CC} {r : ℝ} {g : PowerSeries CC} (hg : Conv (‖l‖ * r) g) :
    Conv r (PowerSeries.rescale l g) := by
  unfold Conv at *
  refine hg.congr fun n => ?_
  rw [PowerSeries.coeff_rescale, norm_mul, norm_pow, mul_pow]
  ring

theorem conv_C_mul {r : ℝ} (c : CC) {g : PowerSeries CC} (hg : Conv r g) :
    Conv r (PowerSeries.C c * g) := by
  unfold Conv at *
  have hc := hg.const_mul ‖c‖
  rw [mul_zero] at hc
  refine hc.congr fun n => ?_
  rw [PowerSeries.coeff_C_mul, norm_mul]
  ring

theorem holR_rescale {β : (Fin h → ℤ_[p]) → CC} {l : CC} {r : ℝ} {f : PowerSeries CC}
    (hf : IsHolomorphicOverRadius β (‖l‖ * r) f) : IsHolomorphicOverRadius (fun a => l * β a) r (PowerSeries.rescale l f) := by
  obtain ⟨T, g, hg⟩ := hf
  unfold AbsoluteGrothendieck.L0.Rep at hg
  refine ⟨T, fun a => PowerSeries.rescale l (g a), ?_⟩
  unfold AbsoluteGrothendieck.L0.Rep
  refine ⟨?_, fun a ha => conv_rescale (hg.2 a ha)⟩
  rw [hg.1, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_mul, rescaling_rescale_es]

theorem hol_rescale_of_ne_zero {β : (Fin h → ℤ_[p]) → CC} {l : CC} (hl : l ≠ 0) {f : PowerSeries CC}
    (hf : Hol β f) : Hol (fun a => l * β a) (PowerSeries.rescale l f) :=
  fun r hr => holR_rescale (hf _ (mul_pos (norm_pos_iff.mpr hl) hr))

theorem hol_C_mul {β : (Fin h → ℤ_[p]) → CC} (c : CC) {f : PowerSeries CC} (hf : Hol β f) :
    Hol β (PowerSeries.C c * f) := by
  intro r hr
  obtain ⟨T, g, hg⟩ := hf r hr
  unfold AbsoluteGrothendieck.L0.Rep at hg
  refine ⟨T, fun a => PowerSeries.C c * g a, ?_⟩
  unfold AbsoluteGrothendieck.L0.Rep
  refine ⟨?_, fun a ha => conv_C_mul c (hg.2 a ha)⟩
  rw [hg.1, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => by ring

theorem th_rescale (l : CC) (T : Matrix (Fin R) (Fin R) (PowerSeries CC)) (w : Fin R → PowerSeries CC)
    (i : Fin R) : ThetaConnection (T.map (PowerSeries.rescale l)) (fun k => PowerSeries.rescale l (w k)) i =
      PowerSeries.rescale l (ThetaConnection T w i) := by
  simp only [ThetaConnection, deriv_rescale, map_add, map_mul, PowerSeries.rescale_X, Matrix.mulVec, dotProduct,
    map_sum, Matrix.map_apply]
  ring

theorem matrix_map_rescale_mul (l : CC) (M N : Matrix (Fin R) (Fin R) (PowerSeries CC)) :
    (M * N).map (PowerSeries.rescale l) = M.map (PowerSeries.rescale l) * N.map (PowerSeries.rescale l) := by
  ext i j
  simp only [Matrix.map_apply, Matrix.mul_apply, map_sum, map_mul]

theorem rescale_subst {k : ℕ} (l : CC) (a : Fin k → PowerSeries CC)
    (ha : ∀ i, PowerSeries.constantCoeff (a i) = 0) (F : MvPowerSeries (Fin k) CC) :
    PowerSeries.rescale l (MvPowerSeries.subst a F) =
      MvPowerSeries.subst (fun i => PowerSeries.rescale l (a i)) F := by
  have hA : MvPowerSeries.HasSubst a := MvPowerSeries.hasSubst_of_constantCoeff_zero ha
  have hB : MvPowerSeries.HasSubst (fun _ : Unit => (l • PowerSeries.X : PowerSeries CC)) :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero (fun _ => by
      simp
      exact Or.inr (MvPowerSeries.constantCoeff_X ()))
  simp only [PowerSeries.rescale_eq_subst]
  exact MvPowerSeries.subst_comp_subst_apply hA hB F

theorem split_castH {h' : ℕ} (hh : h = h') {β : (Fin h → ℤ_[p]) → CC}
    {T : Matrix (Fin R) (Fin R) (PowerSeries CC)} {x : Fin R → CC} {w : Fin R → Fin R → PowerSeries CC}
    (hs : Split p β T x w) : Split p (fun a : Fin h' → ℤ_[p] => β (a ∘ Fin.cast hh)) T x w := by
  subst hh
  have hb : (fun a : Fin h → ℤ_[p] => β (a ∘ Fin.cast rfl)) = β := by
    funext a
    rfl
  rw [hb]
  exact hs

theorem split_castR {R' : ℕ} (hR : R = R') {β : (Fin h → ℤ_[p]) → CC}
    {T : Matrix (Fin R) (Fin R) (PowerSeries CC)} {x : Fin R → CC} {w : Fin R → Fin R → PowerSeries CC}
    (hs : Split p β T x w) : Split p β (Matrix.of fun i j : Fin R' => T (Fin.cast hR.symm i) (Fin.cast hR.symm j))
      (fun i => x (Fin.cast hR.symm i)) (fun i j => w (Fin.cast hR.symm i) (Fin.cast hR.symm j)) := by
  subst hR
  exact hs

theorem split_rescale {β : (Fin h → ℤ_[p]) → CC} {T : Matrix (Fin R) (Fin R) (PowerSeries CC)} {x : Fin R → CC}
    {w : Fin R → Fin R → PowerSeries CC} {l : CC} (hl : l ≠ 0) (hs : Split p β T x w) :
    Split p (fun a => l * β a) (T.map (PowerSeries.rescale l)) (fun i => l * x i)
      (fun i j => PowerSeries.rescale l (w i j)) := by
  unfold Split at hs ⊢
  obtain ⟨hT, ⟨C0, hC0, hTC⟩, hE, A1, A2, hA, h1, h2⟩ := hs
  have hW : ((Matrix.of w).transpose).map (PowerSeries.rescale l) =
      (Matrix.of fun i j => PowerSeries.rescale l (w i j)).transpose := by
    ext i j; rfl
  refine ⟨fun i j => hol_rescale_of_ne_zero hl (hT i j), ⟨fun i j => PowerSeries.C l * PowerSeries.rescale l (C0 i j),
    fun i j => hol_C_mul l (hol_rescale_of_ne_zero hl (hC0 i j)), ?_⟩, fun i => ?_,
    A1.map (PowerSeries.rescale l), PowerSeries.C l⁻¹ • A2.map (PowerSeries.rescale l),
    fun i j => ⟨hol_rescale_of_ne_zero hl (hA i j).1, hol_C_mul _ (hol_rescale_of_ne_zero hl (hA i j).2)⟩, ?_, ?_⟩
  · have e1 : (1 - T).map (PowerSeries.rescale l) = 1 - T.map (PowerSeries.rescale l) := by
      ext i j
      simp only [Matrix.map_apply, Matrix.sub_apply, Matrix.one_apply, map_sub]
      split_ifs <;> simp
    rw [← e1, ← matrix_map_rescale_mul, hTC]
    refine Matrix.ext fun i j => ?_
    simp only [Matrix.map_apply, Matrix.smul_apply, Pi.smul_apply, Matrix.of_apply, smul_eq_mul, map_mul,
      PowerSeries.rescale_X]
    show _ = PowerSeries.X * (PowerSeries.C l * PowerSeries.rescale l (C0 i j))
    ring
  · obtain ⟨hh, he⟩ := hE i
    refine ⟨fun j => hol_rescale_of_ne_zero hl (hh j), fun j => ?_⟩
    rw [th_rescale, he j, map_mul, map_add, map_one, map_mul, PowerSeries.rescale_X, powerSeries_rescale_C₂,
      map_mul PowerSeries.C]
    ring
  · rw [h1, matrix_map_rescale_mul, hW]
  · rw [Matrix.mul_smul, ← hW, ← matrix_map_rescale_mul, ← h2]
    refine Matrix.ext fun i j => ?_
    simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
    split_ifs
    · simp only [mul_one]
      rw [PowerSeries.rescale_X, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hl, map_one,
        one_mul]
    · simp

end
end AbsoluteGrothendieck.W71.Ti
