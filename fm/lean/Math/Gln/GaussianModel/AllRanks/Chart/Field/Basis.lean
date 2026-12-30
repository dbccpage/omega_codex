import Gln.GaussianModel.AllRanks.Chart.Field.Rigid
import Gln.GaussianModel.AllRanks.Chart.ReductionTheory.SuccessiveMinima
import Gln.GaussianModel.AllRanks.Limit.BoundedFamilies

namespace Grand.Tube.OverField
open Matrix Module 𝔸 Limit Filter
variable {n : ℕ}

theorem eventually_int (q : ℚ) : ∀ᶠ D : ℕ in divisible, ∃ m : ℤ, D * q = m :=
  (divisible_dvd q.den_ne_zero).mono fun _ ⟨k, e⟩ => ⟨q.num * k, by rw [e]; push_cast; rw [← q.mul_den_eq_num]; ring⟩

theorem exists_greedy {F V : Type} [Field F] [NumberField F] [AddCommGroup V] [Module ℚ V] [Module F V] {e : Fin n → V} (h : LinearIndependent ℚ e) :
    ∀ k, k * finrank ℚ F ≤ n → ∃ i : Fin k → Fin n, (∀ r, (i r).1 ≤ finrank ℚ F * r) ∧ LinearIndependent F (e ∘ i)
  | 0, _ => ⟨Fin.elim0, nofun, linearIndependent_empty_type⟩
  | k + 1, l => by
    have l : finrank ℚ F * k + 1 ≤ n := by nlinarith [finrank_pos (R := ℚ) (M := F)]
    obtain ⟨i, a, b⟩ := exists_greedy (F := F) h k (by linarith)
    have ⟨j, z⟩ : ∃ j, e (Fin.castLE l j) ∉ Submodule.span F (.range (e ∘ i)) := not_forall.1 fun m => by
      choose v hv using fun j => (Submodule.mem_span_range_iff_exists_fun F).1 (m j)
      have : LinearIndependent ℚ v := .of_comp ((Fintype.linearCombination F (e ∘ i)).restrictScalars ℚ) <| by
        convert h.comp _ (Fin.castLE_injective l) using 1; exact funext hv
      simpa [finrank_pi_fintype, mul_comm] using this.fintype_card_le_finrank
    exact ⟨Fin.snoc i (Fin.castLE l j), Fin.lastCases (by simpa using j.is_le) (by simpa using a), by rw [Fin.comp_snoc]; exact linearIndependent_finSnoc.2 ⟨b, z⟩⟩

theorem abs_det_le {B : Matrix (Fin n) (Fin n) ℝ} {w : Fin n → ℝ} {C : ℝ} (p : ∀ i, 0 < w i) (o : 0 ≤ C) (σ : Equiv.Perm (Fin n))
    (h : ∀ i j, w i * B i j ^ 2 ≤ C ^ 2 * w (σ j)) : |B.det| ≤ n.factorial * C ^ n := by
  rw [det_apply']
  refine (Finset.abs_sum_le_sum_abs _ _).trans <| (Finset.sum_le_card_nsmul _ _ (C ^ n) fun π _ => ?_).trans_eq (by simp [Fintype.card_perm])
  have k := Finset.prod_le_prod₀ (s := .univ) (fun j _ => mul_nonneg (p (π j)).le (sq_nonneg (B (π j) j))) fun j _ => h (π j) j
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Equiv.prod_comp π w, Equiv.prod_comp σ w, mul_comm, Finset.prod_pow, Finset.prod_pow] at k
  rw [abs_mul, abs_unit_intCast, one_mul]
  exact abs_le_of_sq_le_sq (by simpa using le_of_mul_le_mul_right k (Finset.prod_pos fun i _ => p i)) (by positivity)

theorem abs_adjugate_le {B : Matrix (Fin n) (Fin n) ℤ} {T : ℝ} (o : 1 ≤ T) (h : ∀ i j, |(B i j : ℝ)| ≤ T) (i j) : |(B.adjugate i j : ℝ)| ≤ n.factorial * T ^ n := by
  rw [adjugate_apply, ← det_ofInt]
  refine (det_le (abv := AbsoluteValue.abs) (x := T) fun a b => ?_).trans_eq (by simp)
  rw [ofInt_apply, updateRow_apply, Pi.single_apply]; split_ifs <;> simp [o, zero_le_one.trans o, h]

def Small (D : ℕ) (T : ℝ) (β : GL (Fin n) ℚ) : Prop := ∀ i j, (∃ m : ℤ, D * β.1 i j = m) ∧ |(β.1 i j : ℝ)| ≤ T

variable [HasField n]

theorem eventually_mult (a : Fld n) : ∀ᶠ D : ℕ in divisible, ∃ A : Matrix (Fin n) (Fin n) ℤ, A.map Int.cast = mult n ((D : ℚ) • a) := by
  filter_upwards [eventually_all.2 fun i => eventually_all.2 fun j => eventually_int (mult n a i j)] with D h
  choose A h using h
  exact ⟨of A, by ext; simp [← h]⟩

noncomputable abbrev _root_.Grand.Tube.FieldAction.module (ρ : FieldAction n) : Module (Fld n) (Fin n → ℚ) := .compHom _ (toLinAlgEquiv'.toAlgHom.comp ρ).toRingHom

def Integral (ρ : FieldAction n) : Prop := ∀ {a} {A : Matrix (Fin n) (Fin n) ℤ}, A.map Int.cast = mult n a → ∃ B : Matrix (Fin n) (Fin n) ℤ, B.map Int.cast = ρ a

theorem exists_columns (ρ : FieldAction n) {e : Fin n → Fin n → ℚ} (h : LinearIndependent ℚ e) (w : Fin n → ℝ) :
    ∃ (B : Matrix (Fin n) (Fin n) ℚ) (σ : Equiv.Perm (Fin n)), IsUnit B ∧ (∀ a, ρ a * B = B * mult n a) ∧ ∀ j, ∃ a i, w i ≤ w (σ j) ∧ B.col j = ρ (fieldBasis n a) *ᵥ e i := by
  let _ := ρ.module
  obtain ⟨i, l, ind⟩ := exists_greedy (F := Fld n) (h.comp _ (Tuple.sort w).injective) _ (fieldRank_mul_finrank n).le
  let f := Fintype.linearCombination (Fld n) ((e ∘ Tuple.sort w) ∘ i)
  obtain ⟨B, hB⟩ : ∃ B : Matrix (Fin n) (Fin n) ℚ, ∀ t, B *ᵥ t = f ((restrictionCoordinates n).symm t) :=
    ⟨LinearMap.toMatrix' (f.toAddMonoidHom.toRatLinearMap ∘ₗ (restrictionCoordinates n).symm.toLinearMap), fun t => LinearMap.toMatrix'_mulVec ..⟩
  refine ⟨B, (restrictionIndexEquiv n).symm.trans (finProdFinEquiv.trans ((finCongr (fieldRank_mul_finrank n)).trans (Tuple.sort w))), mulVec_injective_iff_isUnit.1 fun s t e => ?_,
    fun a => ext_of_mulVec_single fun j => ?_, (restrictionIndexEquiv n).surjective.forall.2 fun p => ⟨p.2, Tuple.sort w (i p.1), Tuple.monotone_sort w ?_, ?_⟩⟩
  · exact (restrictionCoordinates n).symm.injective (ind.fintypeLinearCombination_injective ((hB s).symm.trans (e.trans (hB t))))
  · rw [← mulVec_mulVec, ← mulVec_mulVec, hB, hB, restrictionCoordinates_symm_mult, f.map_smul]; rfl
  · exact (l p.1).trans (by simp)
  · rw [← mulVec_single_one, hB, restrictionCoordinates_symm_single, restrictionBasis_restrictionIndexEquiv, Fintype.linearCombination_apply_single]; rfl

variable (n) in
theorem exists_basis : ∃ C ≥ (1 : ℝ), ∀ {b : Box n} {x : Coord n} {ρ}, x ∈ b → x.Over ρ → Integral ρ → ∃ B : Matrix (Fin n) (Fin n) ℤ, B.det ≠ 0 ∧
    (∀ a, ρ a * B.map Int.cast = B.map Int.cast * mult n a) ∧ |(B.det : ℝ)| ≤ n.factorial * C ^ n ∧ ∀ i j, |(B i j : ℝ)| ≤ C * b.height := by
  obtain ⟨D, z, hD⟩ := (divisible_ne_zero.and (eventually_all.2 fun a => eventually_mult (fieldBasis n a))).exists
  choose K _ hK using fun a => exists_quad_le ((D : ℚ) • fieldBasis n a)
  obtain ⟨C₀, o, red⟩ := exists_reduced n
  obtain ⟨C, l, hC⟩ := ((eventually_ge_atTop C₀).and (eventually_all.2 fun a => eventually_ge_atTop (K a))).exists
  have C1 : 1 ≤ C := le_trans o l
  refine ⟨C, C1, fun {b x ρ} m v int => ?_⟩
  have s := b.center_le.toShapeLE
  have H := s.pos
  obtain ⟨γ, hγ⟩ := red _ s.posDef
  obtain ⟨w, hw⟩ : ∃ w : Fin n → ℝ, ∀ i, quad b.center.Q (pt (γ.1 *ᵥ Pi.single i 1)) = w i := ⟨_, fun _ => rfl⟩
  have red (t i) : w i * pt (γ⁻¹.1 *ᵥ t) i ^ 2 ≤ C * quad b.center.Q (pt t) := by
    have := hγ (pt (γ⁻¹.1 *ᵥ t)) i
    rw [← quad_single (_ * _) i, ← pt_single, quad_conj, quad_conj, ofInt_mulVec, ofInt_mulVec, hw, mulVec_mulVec, γ.mul_inv, one_mulVec] at this
    exact this.trans (mul_le_mul_of_nonneg_right l (s.nonneg _))
  have pos (i) : 0 < w i := hw i ▸ quad_pos s.posDef (pt_eq_zero.not.2 fun e => by simpa using mulVec_injective_of_isUnit γ.isUnit (e.trans (mulVec_zero γ.1).symm))
  have up (i) : w i ≤ C * b.height := by
    obtain ⟨j, z⟩ := not_forall.1 (mt (det_eq_zero_of_row_eq_zero (A := γ⁻¹.1) i) (isUnits_det_units _).ne_zero)
    have k := red (Pi.single j 1) i
    grw [s.upper] at k
    refine (le_mul_of_one_le_right (pos i).le ?_).trans (k.trans_eq (by simp))
    rw [mulVec_single_one, pt_apply, col_apply, one_le_sq_iff_one_le_abs]; exact_mod_cast Int.one_le_abs z
  have ind := (linearIndependent_cols_iff_isUnit.2 (GeneralLinearGroup.map (Int.castRingHom ℚ) γ).isUnit).units_smul fun _ => Units.mk0 (D : ℚ) (mod_cast z)
  obtain ⟨B, σ, u, lin, col⟩ := exists_columns ρ ind w
  have this (j) : ∃ v : Fin n → ℤ, (∀ i, B i j = v i) ∧ quad b.center.Q (pt v) ≤ C * w (σ j) := by
    obtain ⟨a, i, l, e⟩ := col j
    obtain ⟨A, hA⟩ := int (hD a).choose_spec
    refine ⟨A *ᵥ γ.1 *ᵥ Pi.single i 1, fun r => (congrFun e r).trans ?_, ?_⟩
    · rw [Pi.smul_apply', Units.smul_mk0, mulVec_smul, ← smul_mulVec, ← map_smul, ← hA, mulVec_single_one]; simp [mulVec, dotProduct]
    · rw [← ofInt_mulVec, show ofInt A = ρ.on ℝ ((D : ℚ) • fieldBasis n a) by rw [FieldAction.on_eq, ← hA]; ext; simp]
      exact (hK a m v b.center_mem _).trans (hw i ▸ mul_le_mul (hC a) l (pos i).le (by positivity))
  choose v e le using this
  obtain rfl : B = (of v)ᵀ.map Int.cast := Matrix.ext fun i j => e j i
  refine ⟨_, fun z => ((isUnit_iff_isUnit_det _).1 u).ne_zero (by rw [← Int.cast_det, z, Int.cast_zero]), lin, ?_, fun i j => abs_le_of_sq_le_sq ?_ (by positivity)⟩
  · have := abs_det_le (B := ofInt (γ⁻¹.1 * (of v)ᵀ)) (C := C) pos (by positivity) σ fun i j => (red (v j) i).trans (by grw [le]; linarith)
    rwa [det_ofInt, det_mul, Int.cast_mul, abs_mul, ← GeneralLinearGroup.val_det_apply, abs_unit_intCast, one_mul] at this
  · exact (sq_le_dot (pt (v j)) i).trans (by grw [s.lower, le, up]; linarith)

variable (n) in
theorem exists_small : ∃ D C : ℕ, D ≠ 0 ∧ ∀ {b : Box n} {x : Coord n} {ρ}, x ∈ b → x.Over ρ → Integral ρ → ∃ β : GL (Fin n) ℚ,
    (∀ a, ρ a * β = β * mult n a) ∧ Small D (big b.height ^ C) β ∧ Small D (big b.height ^ C) β⁻¹ := by
  obtain ⟨K, o, h⟩ := exists_basis n
  obtain ⟨C, hC⟩ := Bounded.exists_le (show Bounded (fun R => R) fun R : ℝ => n.factorial * (K * R) ^ n by bounded)
  refine ⟨⌊n.factorial * K ^ n⌋₊.factorial, C, Nat.factorial_ne_zero _, fun {b x ρ} m v int => ?_⟩
  obtain ⟨B, z, lin, d, l⟩ := h m v int
  have one := one_le_mul_of_one_le_of_one_le o b.one_le
  have z' : (B.det : ℚ) ≠ 0 := Int.cast_ne_zero.2 z
  have inv : B.map Int.cast * (B.det : ℚ)⁻¹ • B.adjugate.map (Int.cast : ℤ → ℚ) = 1 := by
    rw [Matrix.mul_smul, inv_smul_eq_iff₀ z']
    refine (Matrix.map_mul (f := Int.castRingHom ℚ)).symm.trans ?_
    rw [mul_adjugate]; ext i j; rw [map_apply, Matrix.smul_apply, Matrix.smul_apply]; simp [one_apply]
  obtain ⟨k, e⟩ := Int.dvd_natCast.2 (Nat.dvd_factorial (n := ⌊n.factorial * K ^ n⌋₊) (Int.natAbs_pos.2 z) (Nat.le_floor (by rwa [Nat.cast_natAbs, Int.cast_abs])))
  generalize ⌊n.factorial * K ^ n⌋₊.factorial = D at e ⊢
  refine ⟨⟨_, _, inv, mul_eq_one_comm.1 inv⟩, lin, fun i j => ⟨⟨D * B i j, by simp⟩, .trans ?_ (hC _)⟩, fun i j => ⟨⟨k * B.adjugate i j, ?_⟩, .trans ?_ (hC _)⟩⟩
  · exact (l i j).trans ((le_self_pow₀ one (HasField.pos n).ne').trans (le_mul_of_one_le_left (by positivity) (mod_cast n.factorial_pos)))
  · change _ * (_ * (B.adjugate i j : ℚ)) = _
    rw [← Int.cast_natCast, e, Int.cast_mul, Int.cast_mul]; field_simp
  · change |((_ * (B.adjugate i j : ℚ) : ℚ) : ℝ)| ≤ _
    rw [Rat.cast_mul, Rat.cast_inv, Rat.cast_intCast, Rat.cast_intCast, abs_mul, abs_inv]
    exact (mul_le_of_le_one_left (abs_nonneg _) (inv_le_one_of_one_le₀ (by rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs z))).trans (abs_adjugate_le one l i j)

end Grand.Tube.OverField
