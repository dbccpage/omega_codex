import Gln.AutomorphicForms.GeneralLinear.RankinSelbergIntegrals.TestVectorFamilies
import Gln.AutomorphicForms.GeneralLinear.IsobaricUniqueness.IdeleOrders

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Matrix.Norms.Operator Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.PairIntegralUnequalRank
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.SmoothVectors₃ GeneralLinearForms.RankinSelbergIntegrals

variable {k : Type} [Field k] [NumberField k] {m n : ℕ}

theorem good_mono {S : Finset (Pl k)} {E : Pl k → ℂ → ℂ} {s₀ : ℂ} {σ₀ R B B' : ℝ} {P P' : Prop}
    (h : Good S E s₀ σ₀ R B P) (hB : B ≤ B') (hP : P → P') : Good S E s₀ σ₀ R B' P' := by
  obtain ⟨H, h1, h2, h3, h4⟩ := h
  exact ⟨H, h1, fun s a b => (h2 s a b).trans hB, h3, fun a b => hP (h4 a b)⟩

theorem placesOver_self_unequalRankBounds (S : Set (Pl k)) : placesOver₉ k S = S := by
  ext w
  have key : ∀ x : Pl k, x = w → (x ∈ S ↔ w ∈ S) := fun x e => by rw [e]
  refine key _ (HeightOneSpectrum.ext (Ideal.ext fun x => ?_))
  rfl

theorem parUp {f : Form k} {S : Finset (Pl k)} {a : Sys k} (h : Par f S a) : ParUp f S a := by
  intro w hw
  refine h w fun hn => hw ?_
  have : w ∈ placesOver₉ k (S : Set (Pl k)) := by rw [placesOver_self_unequalRankBounds]; exact hn
  exact this

theorem ideleEmbedding_eq_id (X : Ext k k) (h : X.ι = RingHom.id _) : X.ιu = MonoidHom.id _ := by
  ext z; simp [Ext.ιu, h]

theorem mul_modulus {S : Set (Pl k)} {M M' : (Ad k)ˣ} (h : IsModulus₂ S M) (h' : IsModulus₂ S M') : IsModulus₂ S (M * M') := by
  refine ⟨by simp [h.1, h'.1], fun v => ?_, fun v hv => ?_⟩
  · rw [Units.val_mul, map_mul, norm_mul]; exact mul_le_one₀ (h.2.1 v) (norm_nonneg _) (h'.2.1 v)
  · rw [Units.val_mul, map_mul, norm_mul, h.2.2 v hv, h'.2.2 v hv, one_mul]

theorem pow_modulus {S : Set (Pl k)} {M : (Ad k)ˣ} (h : IsModulus₂ S M) (e : ℕ) : IsModulus₂ S (M ^ e) := by
  refine ⟨by simp [h.1], fun v => ?_, fun v hv => ?_⟩
  · rw [Units.val_pow_eq_pow_val, map_pow, norm_pow]; exact pow_le_one₀ (norm_nonneg _) (h.2.1 v)
  · rw [Units.val_pow_eq_pow_val, map_pow, norm_pow, h.2.2 v hv, one_pow]

theorem near_one (S : Set (Pl k)) {ε : ℝ} (hε : 0 ≤ ε) (M : (Ad k)ˣ) : Near S ε M (1 : G k n) := by
  refine ⟨by simpa using hε, fun v _ => map_one _, fun v => ⟨by rw [map_one]; exact one_mem _, fun a b => ?_⟩⟩
  rw [map_one]; simp

theorem near_univ {S : Set (Pl k)} {ε : ℝ} {M M' : (Ad k)ˣ} {y : G k n} (h : Near S ε M y)
    (hM : ∀ v ∈ S, ‖pv v M.val‖ ≤ ‖pv v M'.val‖) : Near Set.univ ε M' y := by
  refine ⟨h.1, fun v hv => absurd (Set.mem_univ v) hv, fun v => ⟨(h.2.2 v).1, fun a b => ?_⟩⟩
  by_cases hv : v ∈ S
  · exact ((h.2.2 v).2 a b).trans (hM v hv)
  · rw [h.2.1 v hv]; simp

theorem base_res {D : (Ad k)ˣ} {S : Set (Pl k)} {t' : Fin n → (Ad k)ˣ} (h : m ≤ n) (hb : Base 1 D S t') :
    Base (-1) D S (t' ∘ Fin.castLE h) := by
  intro i
  refine ⟨(hb _).1, (hb _).2.1, fun hi v hv => ?_⟩
  have e : rt (t' ∘ Fin.castLE h) i = rt t' (Fin.castLE h i) := by
    have h2 : (Fin.castLE h i).val + 1 < n := by show i.val + 1 < n; omega
    unfold rt
    rw [dif_pos hi, dif_pos h2]
    rfl
  rw [← (hb (Fin.castLE h i)).2.2 (by show i.val + 1 < n; omega) v hv, e]
  simp

theorem ln_modulus_eq_log_finprod_norm {S : Finset (Pl k)} {M : (Ad k)ˣ} (h : IsModulus₂ (S : Set (Pl k)) M) :
    ln M = Real.log (∏ᶠ v, ‖pv v M.val‖) := by
  unfold ln; rw [h.1, map_one, one_mul]

theorem ideleLogNorm_modulus_nonpos {S : Finset (Pl k)} {M : (Ad k)ˣ} (h : IsModulus₂ (S : Set (Pl k)) M) : ln M ≤ 0 := by
  rw [ln_modulus_eq_log_finprod_norm h]
  have : 0 ≤ (∏ᶠ v, ‖pv v M.val‖) ∧ (∏ᶠ v, ‖pv v M.val‖) ≤ 1 :=
    finprod_induction (fun x : ℝ => 0 ≤ x ∧ x ≤ 1) ⟨zero_le_one, le_rfl⟩
      (fun x y hx hy => ⟨mul_nonneg hx.1 hy.1, mul_le_one₀ hx.2 hy.1 hy.2⟩) (fun v => ⟨norm_nonneg _, h.2.1 v⟩)
  exact Real.log_nonpos this.1 this.2

theorem ln_modulus_pow {S : Finset (Pl k)} {M : (Ad k)ˣ} (h : IsModulus₂ (S : Set (Pl k)) M) (e : ℕ) : ln (M ^ e) = e * ln M := by
  rw [ln_modulus_eq_log_finprod_norm h, ln_modulus_eq_log_finprod_norm (pow_modulus h e), ← Real.log_pow, finprod_pow]
  · simp only [Units.val_pow_eq_pow_val, map_pow, norm_pow]
  · refine S.finite_toSet.subset fun v hv => ?_
    by_contra hn
    exact hv (h.2.2 v hn)

theorem one_le_logSize_finset (hq : GeneralLinearForms.NumberFieldPlaces.St_q1) (S : Finset (Pl k)) : 1 ≤ lg S := by
  unfold lg
  have : 0 ≤ ∑ v ∈ S, Real.log (q v) := Finset.sum_nonneg fun v _ => Real.log_nonneg (by linarith [(hq k).1 v])
  linarith

theorem last_bound (Ce C3 CB Kf Cf L l : ℝ) (e : ℕ) (hCB : 0 ≤ CB) (hKf : 0 ≤ Kf) (hL : 0 ≤ L) (hLl : L ≤ Cf * l) (hl : 1 ≤ l) :
    Ce * (1 + C3 * (CB * Real.exp (CB * L) * Kf)) * Real.exp (Ce * (e * L)) ≤
      Real.exp ((|Ce| * (1 + |C3| * CB * Kf) + (CB + |Ce| * e) * |Cf|) * l) := by
  set c₀ : ℝ := |Ce| * (1 + |C3| * CB * Kf) with hc
  have hc0 : 0 ≤ c₀ := by positivity
  have hE : 1 ≤ Real.exp (CB * L) := Real.one_le_exp (by positivity)
  have h1 : Ce * (1 + C3 * (CB * Real.exp (CB * L) * Kf)) ≤ c₀ * Real.exp (CB * L) := by
    have a1 : Ce * (1 + C3 * (CB * Real.exp (CB * L) * Kf)) ≤ |Ce| * |1 + C3 * (CB * Real.exp (CB * L) * Kf)| := by
      rw [← abs_mul]; exact le_abs_self _
    have a2 : |1 + C3 * (CB * Real.exp (CB * L) * Kf)| ≤ 1 + |C3| * (CB * Real.exp (CB * L) * Kf) := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_one, abs_mul, abs_of_nonneg (by positivity : 0 ≤ CB * Real.exp (CB * L) * Kf)]
    have a3 : 1 + |C3| * (CB * Real.exp (CB * L) * Kf) ≤ (1 + |C3| * CB * Kf) * Real.exp (CB * L) := by
      nlinarith [abs_nonneg C3]
    calc _ ≤ |Ce| * ((1 + |C3| * CB * Kf) * Real.exp (CB * L)) :=
          a1.trans (mul_le_mul_of_nonneg_left (a2.trans a3) (abs_nonneg _))
      _ = c₀ * Real.exp (CB * L) := by rw [hc]; ring
  have h2 : Real.exp (Ce * (e * L)) ≤ Real.exp (|Ce| * (e * L)) :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))
  have h3 : c₀ ≤ Real.exp c₀ := by linarith [Real.add_one_le_exp c₀]
  have hLl' : L ≤ |Cf| * l := hLl.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith))
  calc _ ≤ c₀ * Real.exp (CB * L) * Real.exp (Ce * (e * L)) := mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    _ ≤ Real.exp c₀ * Real.exp (CB * L) * Real.exp (|Ce| * (e * L)) := by gcongr
    _ = Real.exp (c₀ + (CB + |Ce| * e) * L) := by rw [← Real.exp_add, ← Real.exp_add]; ring_nf
    _ ≤ _ := by
      apply Real.exp_le_exp.2
      have b1 : c₀ ≤ c₀ * l := le_mul_of_one_le_right hc0 hl
      have b2 : (CB + |Ce| * e) * L ≤ (CB + |Ce| * e) * (|Cf| * l) := mul_le_mul_of_nonneg_left hLl' (by positivity)
      nlinarith

end GeneralLinearForms.Proofs₂.PairIntegralUnequalRank
