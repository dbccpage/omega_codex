import Gln.AbelianVarieties.MumfordTate.TateForms.Families.AnalyticFunctions.ResidueDisc

open Complex Matrix
noncomputable section
namespace MumfordTateTateForms.LG
variable {𝔉 : Families}
open Raw
variable {K₀ : IntermediateField ℚ ℂ} {n g l : ℕ} {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ}
variable {p N : ℕ} [Fact p.Prime]

theorem pt_norm (h : Std Φ K l) (io : ℂ →+* ℂ_[p]) (z : Φ.T) (hg : Φ.Good io z) {f : BaseFunction Φ} (hf : IsIntegral (RegK Φ K) f) :
    ‖io (f z)‖ ≤ 1 := by
  let φ : BaseFunction Φ →+* ℂ_[p] := io.comp (Pi.evalRingHom _ z)
  let A : Subring (BaseFunction Φ) :=
    { carrier := {f | ‖φ f‖ ≤ 1}
      mul_mem' := fun {a b} ha hb => by
        change ‖φ _‖ ≤ 1
        rw [map_mul, norm_mul]; exact mul_le_one₀ ha (norm_nonneg _) hb
      one_mem' := by simp
      add_mem' := fun {a b} ha hb => by
        change ‖φ _‖ ≤ 1
        rw [map_add]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ha hb)
      zero_mem' := by simp
      neg_mem' := fun {a} ha => by simpa using ha }
  have hb : ‖(Φ.b : ℂ_[p])‖ = 1 := by
    rw [← map_natCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap']
    exact Padic.norm_natCast_eq_one_iff.2 ((Nat.Prime.coprime_iff_not_dvd Fact.out).2 hg.1)
  have hP : Pol Φ K ≤ A := by
    refine pol_ind (fun c hc => ?_) fun i => ?_
    · exact int_norm io (fun r : ℤ => by simpa using IsUltrametricDist.norm_intCast_le_one ℂ_[p] r) (mem_localizedIntegers_one_iff.1 hc).2
    · exact hg.2.1 i
  have hR : RegK Φ K ≤ A := by
    refine reg_le hP ?_ ?_ ?_
    · obtain ⟨k, C, B, w, m, e0, -⟩ := a_root h
      have : ‖io (Φ.b ^ k * Φ.a z)‖ ≤ 1 := int_norm φ (fun r : Pol Φ K => hP r.2) ⟨B, m, e0⟩
      rwa [map_mul, map_pow, map_natCast, norm_mul, norm_pow, hb, one_pow, one_mul] at this
    · change ‖io (Φ.b ^ _ * _)⁻¹‖ ≤ 1
      rw [map_inv₀, norm_inv, map_mul, map_pow, map_natCast, norm_mul, norm_pow, hb, hg.2.2.1]; simp
    · change ‖io (Φ.b : ℂ)⁻¹‖ ≤ 1
      rw [map_inv₀, norm_inv, map_natCast, hb]; simp
  exact int_norm φ (fun r : RegK Φ K => hR r.2) hf
theorem val_eq (io : ℂ →+* ℂ_[p]) (z x) (F : Fn n) :
    Φ.val io z x F = evS (fun i => x i - io (Φ.y z i)) (MvPowerSeries.map io (Φ.ser z F)) := rfl
theorem ser_const (h : Φ.Fam l) (z : Φ.T) (f : BaseFunction Φ) : MvPowerSeries.constantCoeff (Φ.ser z (ext Φ f)) = f z := by
  simpa [dy] using congrFun (coordDeriv_index_zero h f) z
def regSer (h : Φ.Fam l) (io : ℂ →+* ℂ_[p]) (z : Φ.T) : RegK Φ K →+* MvPowerSeries (Fin n) ℂ_[p] :=
  (MvPowerSeries.map io).comp ((serHom h z).comp (Subring.inclusion (regularSubring_le_analyticSubring h)))
theorem reg_ser (h : Std Φ K l) (io : ℂ →+* ℂ_[p]) (z : Φ.T) (hg : Φ.Good io z) {f : BaseFunction Φ} (hf : f ∈ RegK Φ K) :
    MvPowerSeries.map io (Φ.ser z (ext Φ f)) ∈ IntS p n := by
  have e : ∀ f : RegK Φ K, regSer h.fam io z f = MvPowerSeries.map io (Φ.ser z (ext Φ f)) := fun _ => rfl
  refine map_regular_mem_integralSeries h (regSer h.fam io z) (fun f => ?_) (fun c k => ⟨io c, ?_⟩) (fun i => ⟨io (Φ.y z i), ?_⟩) ⟨f, hf⟩
  · rw [e, MvPowerSeries.constantCoeff_map, ser_const h.fam]; exact pt_norm h io z hg (isIntegral_algebraMap (x := f))
  · rw [e, ser_cst h.fam, MvPowerSeries.map_C]
  · rw [e, chartSeries_coordinate h.fam, map_add, MvPowerSeries.map_C, MvPowerSeries.map_X]
theorem val_res (h : Φ.Fam l) (io : ℂ →+* ℂ_[p]) {z} (hz : z ∈ Φ.T) (x) (F : Fn n) :
    Φ.val io z x (ext Φ fun τ => F τ) = Φ.val io z x F := by rw [val_eq, ser_res h F hz, val_eq]
theorem val_cst (h : Φ.Fam l) (io : ℂ →+* ℂ_[p]) {z} (hz : z ∈ Φ.T) (x c) : Φ.val io z x (ext Φ (cst Φ c)) = io c := by
  rw [val_eq, ser_cst h c ⟨z, hz⟩, MvPowerSeries.map_C, evalSeries_C]
theorem value_extendZero_coordinate (h : Φ.Fam l) (io : ℂ →+* ℂ_[p]) {z} (hz : z ∈ Φ.T) (x i) : Φ.val io z x (ext Φ (yy Φ i)) = x i := by
  rw [val_eq, chartSeries_coordinate h i ⟨z, hz⟩, map_add, MvPowerSeries.map_C, MvPowerSeries.map_X, evalSeries_C_add_X, add_sub_cancel]
theorem val_Y (h : Φ.Fam l) (io : ℂ →+* ℂ_[p]) {z} (hz : z ∈ Φ.T) (x m i) :
    Φ.val io z x (ext Φ (dz Φ N m i 0)) = Φ.val io z x (Φ.Y N m i) := by
  rw [← val_res h io hz x (Φ.Y N m i)]
  congr 2
  funext τ
  rw [dz, taylorCoeff_zero₄]; simp [Raw.Y]
theorem val_reg (h : Std Φ K l) (io : ℂ →+* ℂ_[p]) {z x} (hz : z ∈ Φ.T) (hg : Φ.Good io z) (hx : Φ.Near io z x) :
    ∃ ψ : RegK Φ K →+* ℂ_[p], ∀ f, ψ f = Φ.val io z x (ext Φ f) ∧ ‖ψ f‖ ≤ 1 ∧ ψ f ∈ Φ.Kx io K z x := by
  let ψ := (evHom hx).comp ((regSer h.fam io ⟨z, hz⟩).codRestrict _ fun f => reg_ser h io ⟨z, hz⟩ hg f.2)
  have e : ∀ f, ψ f = Φ.val io z x (ext Φ f) := fun _ => rfl
  refine ⟨ψ, fun f => ⟨rfl, ?_, ?_⟩⟩
  · have k := reg_ser h io ⟨z, hz⟩ hg f.2
    have := (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (ev_near hx k).le (k 0))
    rwa [MvPowerSeries.coeff_zero_eq_constantCoeff_apply, sub_add_cancel] at this
  let A := ((Φ.Kx io K z x).toSubfield.toSubring.comap ψ).map (RegK Φ K).subtype
  have m : ∀ f : RegK Φ K, f.1 ∈ A ↔ ψ f ∈ Φ.Kx io K z x := fun f => mem_map_sub f
  have hP : Pol Φ K ≤ A := pol_ind
    (fun c hc => (m ⟨_, pol_le (cst_pol hc)⟩).2 (IntermediateField.subset_adjoin _ _
      (.inr (.inl ⟨c, (mem_localizedIntegers_one_iff.1 hc).1, (val_cst h.fam io hz x c).symm⟩))))
    fun i => (m ⟨_, pol_le (coordinate_mem_polynomialSubring i)⟩).2 (IntermediateField.subset_adjoin _ _ (.inr (.inr ⟨i, (value_extendZero_coordinate h.fam io hz x i).symm⟩)))
  refine (m f).1 (reg_le hP ?_ ?_ ?_ f.2)
  · exact (m ⟨_, a_mem⟩).2 (IntermediateField.subset_adjoin _ _ (.inl (val_res h.fam io hz x Φ.a)))
  · refine (m ⟨_, inv_mem_regularFunctions⟩).2 ?_
    rw [eq_inv_of_mul_eq_one_right ((map_mul ψ _ _).symm.trans ((congrArg ψ (bd_unit h)).trans (map_one ψ)))]
    exact inv_mem ((m _).1 (hP (bd_mem h)))
  · refine (m ⟨_, bi_mem⟩).2 ?_
    rw [e, val_cst h.fam io hz, map_inv₀, map_natCast]
    exact inv_mem (natCast_mem _ _)
theorem val_hom (h : Std Φ K l) (X : Tow Φ K N) (io : ℂ →+* ℂ_[p]) {z x} (hz : z ∈ Φ.T) (hg : Φ.Good io z) (hx : Φ.Near io z x) :
    ∃ ψ : X.S →+* ℂ_[p], ∀ f, ψ f = Φ.val io z x (ext Φ f) ∧ ‖ψ f‖ ≤ 1 := by
  obtain ⟨ψ, a1, -, -, a4⟩ := X.exists_ringHom_residueDisc_point ((io.comp (Pi.evalRingHom (fun _ : Φ.T => ℂ) ⟨z, hz⟩)).comp X.S.subtype) h
    (fun f => pt_norm h io ⟨z, hz⟩ hg (X.int _ f.2)) x hx
  refine ⟨ψ, fun f => ⟨(a1 f).1.trans (tsum_congr fun β => ?_), a4 f⟩⟩
  congr 1
  change io (((∏ i, (β i).factorial : ℕ) : ℂ) * _) / _ = _
  rw [map_mul, map_natCast, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun i _ => Nat.factorial_ne_zero _))]

end MumfordTateTateForms.LG
