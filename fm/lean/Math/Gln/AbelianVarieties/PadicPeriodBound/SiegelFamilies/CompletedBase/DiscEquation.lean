import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.Rows
import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.DiscMatrix.BoundedSeries
import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.CompletedBase.FrobeniusLift

open MvPowerSeries Matrix
noncomputable section
namespace MumfordTateTateForms.LG.LevelRing.K
variable {n g q : ℕ} [Fact q.Prime]

theorem q0 : q ≠ 0 := (Fact.out : q.Prime).ne_zero
def fS (s : ℂ_[q] →+* ℂ_[q]) : PS n q →+* PS n q := (expand q q0).toRingHom.comp (MvPowerSeries.map s)
variable (s : ℂ_[q] →+* ℂ_[q])
theorem coeff_smul_frobeniusSeries (f : PS n q) (d) : coeff (q • d) (fS s f) = s (coeff d f) := coeff_expand_smul q q0 _ d
theorem fS_off (f : PS n q) {d} (h : ∀ d', d ≠ q • d') : coeff d (fS s f) = 0 := by_contra fun k => by
  obtain ⟨d', -, e⟩ := support_expand_subset q q0 (MvPowerSeries.map s f) k
  exact h d' e.symm
theorem frobeniusSeries_X (i : Fin n) : fS s (X i) = X i ^ q := by simp [fS]
theorem coeff_zero_frobeniusSeries (f : PS n q) : coeff 0 (fS s f) = s (coeff 0 f) := by simpa using coeff_smul_frobeniusSeries s f 0
theorem frobeniusSeries_mem_integral (hs : ∀ y, ‖s y‖ = ‖y‖) {f : PS n q} (h : f ∈ IntS q n) : fS s f ∈ IntS q n := fun d => by
  by_cases k : ∃ d', d = q • d'
  · obtain ⟨d', rfl⟩ := k
    rw [coeff_smul_frobeniusSeries, hs]; exact h d'
  · rw [fS_off s f fun d' e => k ⟨d', e⟩]; simp

theorem coeff_X_mul (ν : Fin n) (f : PS n q) (d) : coeff d (X ν * pderiv (R := ℂ_[q]) ν f) = d ν * coeff d f := by
  classical
  by_cases h : d ν = 0
  · rw [h, (X_dvd_iff.1 (dvd_mul_right _ _)) d h]; simp
  · obtain ⟨e, rfl⟩ : ∃ e, d = Finsupp.single ν 1 + e :=
      exists_add_of_le (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 h))
    rw [X_def, coeff_add_monomial_mul, coeff_pderiv, add_comm e]
    simp only [Finsupp.add_apply, Finsupp.single_eq_same]
    push_cast; ring

theorem pderiv_frobeniusSeries (ν : Fin n) (f : PS n q) :
    pderiv (R := ℂ_[q]) ν (fS s f) = (q : PS n q) * X ν ^ (q - 1) * fS s (pderiv (R := ℂ_[q]) ν f) := by
  classical
  refine mul_left_cancel₀ (a := (X ν : PS n q)) (fun h => one_ne_zero
    ((coeff_index_single_self_X ν).symm.trans ((congrArg (coeff (Finsupp.single ν 1)) h).trans (map_zero _)))) ?_
  rw [← mul_assoc, mul_left_comm, mul_pow_sub_one q0, ← frobeniusSeries_X s, mul_assoc, ← map_mul, ← nsmul_eq_mul]
  ext d
  rw [coeff_X_mul, map_nsmul]
  by_cases k : ∃ d', d = q • d'
  · obtain ⟨d', rfl⟩ := k
    rw [coeff_smul_frobeniusSeries, coeff_smul_frobeniusSeries, coeff_X_mul]
    simp [mul_assoc]
  · rw [fS_off s _ fun d' e => k ⟨d', e⟩, fS_off s _ fun d' e => k ⟨d', e⟩]; simp

theorem low {m : Type} [Fintype m] (U : m → PS n q) (c : Fin n → m → m → PS n q) (hc : ∀ ν i t, c ν i t ∈ IntS q n)
    (h : ∀ ν i, pderiv (R := ℂ_[q]) ν (U i) = ∑ t, c ν i t * U t) (h0 : ∀ i, ‖coeff 0 (U i)‖ ≤ 1) :
    ∀ k < q, ∀ d : Fin n →₀ ℕ, d.degree ≤ k → ∀ i, coeff d (U i) ∈ ball ℂ_[q] := by
  classical
  intro k
  induction k with
  | zero => intro _ d hd i; rw [(Finsupp.degree_eq_zero_iff d).1 (Nat.le_zero.1 hd)]; exact h0 i
  | succ k ih =>
    intro hk d hd i
    by_cases d0 : d = 0
    · rw [d0]; exact h0 i
    obtain ⟨ν, hν⟩ := Finsupp.ne_iff.1 d0
    obtain ⟨e, rfl⟩ : ∃ e, d = Finsupp.single ν 1 + e :=
      exists_add_of_le (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 hν))
    rw [map_add, Finsupp.degree_single] at hd
    have l := Finsupp.le_degree ν e
    have : coeff e (pderiv (R := ℂ_[q]) ν (U i)) ∈ ball ℂ_[q] := by
      rw [h, map_sum]
      refine sum_mem fun t _ => ?_
      rw [coeff_mul]
      refine sum_mem fun p hp => mul_mem (hc ν i t _) (ih (by omega) _ ?_ t)
      have := congrArg Finsupp.degree (Finset.HasAntidiagonal.mem_antidiagonal.1 hp)
      rw [map_add] at this
      omega
    rw [mem_ball, coeff_pderiv, norm_mul, ← Nat.cast_succ, nat_one (Nat.not_dvd_of_pos_of_lt (Nat.succ_pos _) (by omega)),
      mul_one, add_comm] at this
    exact this

theorem der_mul {R A m : Type} [CommRing R] [CommRing A] [Algebra R A] [Fintype m] (δ : Derivation R A A) (M N : Matrix m m A) :
    (M * N).map δ = M.map δ * N + M * N.map δ := by
  ext i j
  simp only [Matrix.map_apply, Matrix.mul_apply, Matrix.add_apply, map_sum, δ.leibniz, smul_eq_mul, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem fin (hs : ∀ y, ‖s y‖ = ‖y‖) (T J : Mx g (PS n q)) (c : Fin n → Mx g (PS n q)) (hc : ∀ ν i t, c ν i t ∈ IntS q n)
    (hT : ∀ i t, T i t ∈ IntS q n) (hJ : ∀ ν, J.map (pderiv (R := ℂ_[q]) ν) = c ν * J) (h0 : J.map constantCoeff = 1)
    (hm : Tᵀ * StandardAlternatingMatrix₂ _ g * T = q • StandardAlternatingMatrix₂ _ g)
    (hd : ∀ ν, T.map (pderiv (R := ℂ_[q]) ν) + T * c ν = ((q : PS n q) * X ν ^ (q - 1)) • ((c ν).map (fS s) * T)) : Dsc J := by
  refine ⟨T, J.map (fS s), s, hs, fun i j d => ⟨hT i j d, coeff_smul_frobeniusSeries s _ d, fS_off s _, fun h => ?_⟩, hm, ?_⟩
  · refine low (fun i => J i j) c hc (fun ν i => congrFun₂ (hJ ν) i j) (fun i => ?_) _ h d le_rfl i
    rw [show coeff 0 (J i j) = _ from congrFun₂ h0 i j, one_apply]
    split_ifs <;> simp
  set T₀ := T.map fun f => (C (coeff 0 f) : PS n q) with h₀
  have e : ∀ ν, (T * J - J.map (fS s) * T₀).map (pderiv (R := ℂ_[q]) ν)
      = (((q : PS n q) * X ν ^ (q - 1)) • (c ν).map (fS s)) * (T * J - J.map (fS s) * T₀) := fun ν => by
    have e1 : T₀.map (pderiv (R := ℂ_[q]) ν) = 0 := Matrix.ext fun i j => pderiv_C (r := coeff 0 (T i j))
    have e2 : (J.map (fS s)).map (pderiv (R := ℂ_[q]) ν) = ((q : PS n q) * X ν ^ (q - 1)) • ((c ν).map (fS s) * J.map (fS s)) := by
      rw [← Matrix.map_mul, ← hJ]
      exact Matrix.ext fun i j => pderiv_frobeniusSeries s ν _
    rw [Matrix.map_sub _ (map_sub _), der_mul, der_mul, e1, e2, hJ, ← Matrix.mul_assoc, ← Matrix.add_mul, hd]
    simp only [Matrix.mul_zero, add_zero, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_assoc]
  have e0 : (T * J - J.map (fS s) * T₀).map constantCoeff = 0 := by
    have e1 : (J.map (fS s)).map constantCoeff = (J.map constantCoeff).map s := Matrix.ext fun i j => coeff_zero_frobeniusSeries s _
    have e2 : T₀.map constantCoeff = T.map constantCoeff := Matrix.ext fun i j => by simp [h₀]
    rw [Matrix.map_sub _ (map_sub _), Matrix.map_mul, Matrix.map_mul, e1, e2, h0, Matrix.map_one _ (map_zero s) (map_one s),
      Matrix.mul_one, Matrix.one_mul, sub_self]
  refine sub_eq_zero.1 (Matrix.ext fun i j => S.ode (fun i => (T * J - J.map (fS s) * T₀) i j) _
    (fun ν i => congrFun₂ (e ν) i j) (fun i => congrFun₂ e0 i j) i)

end MumfordTateTateForms.LG.LevelRing.K
