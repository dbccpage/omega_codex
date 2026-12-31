import Gln.ZilberPink.Siegel.WeaklySpecial.ComplexStructure
import Gln.ZilberPink.Siegel.GaloisAction.Basic
import Gln.ZilberPink.MumfordTateComplexity.PeriodTheorem.Nondegeneracy
import Gln.AbelianVarieties.ThetaFunctions.ThetaModels.Averaging

set_option autoImplicit false
noncomputable section
namespace AbelianUniformBounds.P.MarkingMatrices
open Matrix ThetaAlgebraization AnalyticThetaSeries.K ConjugateThetaModels
open SiegelZilberPink (SymplecticIndex Mark siegel)
open Five (Qb)
variable {h : ℕ}

def co : (SymplecticIndex h → ℚ) ≃ₗ[ℚ] RationalVectorPair (Fin h) where
  toFun y := (-(y ∘ .inr), y ∘ .inl)
  invFun a := Sum.elim a.2 (-a.1)
  map_add' x y := by ext <;> simp [add_comm]
  map_smul' c x := by ext <;> simp
  left_inv y := by ext (i | i) <;> simp
  right_inv a := by ext <;> simp
theorem co_apply (y : SymplecticIndex h → ℚ) : co y = (-(y ∘ .inr), y ∘ .inl) := rfl

theorem mem_lattice_iff_exists_int {y : SymplecticIndex h → ℚ} : co y ∈ IntegralVectors₂ (Fin h) ↔ ∃ m : SymplecticIndex h → ℤ, y = fun i => (m i : ℚ) := by
  simp only [IntegralVectors₂, AddSubgroup.mem_prod, co_apply, neg_mem_iff, AddSubgroup.mem_pi, Set.mem_univ, true_imp_iff,
    AddSubgroup.mem_zmultiples_iff, zsmul_one, Function.comp]
  refine ⟨fun ⟨a, b⟩ => ?_, fun ⟨m, e⟩ => e ▸ ⟨fun i => ⟨_, rfl⟩, fun i => ⟨_, rfl⟩⟩⟩
  choose a ha using a
  choose b hb using b
  exact ⟨Sum.elim b a, by ext (i | i) <;> simp [ha, hb]⟩
theorem symplecticForm_eq_neg_dotProduct (x y : SymplecticIndex h → ℚ) : sy (co x) (co y) = -(x ⬝ᵥ J (Fin h) ℚ *ᵥ y) := by
  simp [sy, co_apply, J, dotProduct, mulVec, one_apply]
theorem per_co (W : SiegelZilberPink.Pt h) (y : SymplecticIndex h → ℚ) : per W (re (co y)) = SiegelZilberPink.omL W *ᵥ fun i => (y i : ℂ) := by
  ext i
  simp [per, re, co_apply, SiegelZilberPink.omL, AnalyticThetaSeries.K.cx, mulVec, dotProduct, one_apply, add_comm]
theorem ex_two (z : ℂ) : SiegelZilberPink.ex z = AnalyticThetaSeries.K.ex (2 * z) := by rw [SiegelZilberPink.ex, AnalyticThetaSeries.K.ex]; congr 1; ring
theorem th_co {W : SiegelZilberPink.Pt h} (s : W.IsSymm) (y : SymplecticIndex h → ℚ) : SiegelZilberPink.th W y = ThetaSeriesValue W (re (co y)) := by
  rw [SiegelZilberPink.th, ThetaSeriesValue, theta, ← tsum_mul_left]
  refine tsum_congr fun n => ?_
  have e₁ : AnalyticThetaSeries.K.cx (re (co y)).1 = fun j => -(y (.inr j) : ℂ) := by ext; simp [AnalyticThetaSeries.K.cx, re, co_apply]
  have e₂ : AnalyticThetaSeries.K.cx (re (co y)).2 = fun j => (y (.inl j) : ℂ) := by ext; simp [AnalyticThetaSeries.K.cx, re, co_apply]
  rw [per, e₁, e₂, AnalyticThetaSeries.K.ex, AnalyticThetaSeries.K.ex, ← Complex.exp_add]
  generalize (fun j => -(y (.inr j) : ℂ)) = a
  generalize (fun j => (y (.inl j) : ℂ)) = b
  change SiegelZilberPink.ex (((fun j => (n j : ℂ)) + a) ⬝ᵥ W *ᵥ ((fun j => (n j : ℂ)) + a) / 2 + ((fun j => (n j : ℂ)) + a) ⬝ᵥ b -
    a ⬝ᵥ b / 2) = _
  generalize (fun j => (n j : ℂ)) = l
  have e : a ⬝ᵥ W *ᵥ l = l ⬝ᵥ W *ᵥ a := by rw [dotProduct_mulVec, ← mulVec_transpose, s.eq, dotProduct_comm]
  rw [SiegelZilberPink.ex]
  congr 1
  simp only [mulVec_add, add_dotProduct, dotProduct_add, two_smul, e]
  ring
theorem period_mul_neg_complexStructure {W : SiegelZilberPink.Pt h} (s : W ∈ siegel h) :
    SiegelZilberPink.omL W * (-SiegelZilberPink.cx W).map Complex.ofReal = Complex.I • SiegelZilberPink.omL W := by
  obtain ⟨-, a, -, -, b⟩ := (SiegelZilberPink.L1_holds h).1 W s
  have c : (SiegelZilberPink.cx W).map Complex.ofReal * fromRows W (1 : SiegelZilberPink.Pt h) = _ := (b _).2 rfl
  have e : SiegelZilberPink.omL W = (fromRows W (1 : SiegelZilberPink.Pt h))ᵀ * J (Fin h) ℂ := by
    ext a (b | b) <;> simp [SiegelZilberPink.omL, J, Matrix.mul_apply, one_apply, s.1.apply, eq_comm]
  have d : J (Fin h) ℂ * (-SiegelZilberPink.cx W).map Complex.ofReal = ((SiegelZilberPink.cx W).map Complex.ofReal)ᵀ * J (Fin h) ℂ := by
    have := congrArg Complex.ofRealHom.mapMatrix (eq_neg_of_add_eq_zero_left a)
    have j : Complex.ofRealHom.mapMatrix (J (Fin h) ℝ) = J (Fin h) ℂ := by
      ext (i | i) (j | j) <;> simp [J, one_apply, apply_ite Complex.ofReal]
    rw [← Matrix.mul_neg, map_mul, map_mul, j] at this
    exact this.symm
  rw [e, Matrix.mul_assoc, d, ← Matrix.mul_assoc, ← transpose_mul, c, transpose_smul, Matrix.smul_mul]

theorem cast_vec {α β : Type} [Fintype β] (u : Matrix α β ℤ) (y : β → ℤ) (N : ℚ) :
    (fun i => ((u *ᵥ y) i : ℚ) / N) = u.map (Int.cast : ℤ → ℚ) *ᵥ fun i => (y i : ℚ) / N := by
  ext i; simp [mulVec, dotProduct, Finset.sum_div, mul_div_assoc]
theorem neg_dotProduct_J_mulVec_div (x y : SymplecticIndex h → ℤ) (N : ℕ) : -((fun i => (x i : ℚ) / N) ⬝ᵥ J (Fin h) ℚ *ᵥ
    fun i => (((-2 : ℤ) • y) i : ℚ) / (1 : ℕ)) = 2 * ((x ⬝ᵥ J (Fin h) ℤ *ᵥ y : ℤ) * (1 / N)) := by
  have j : J (Fin h) ℚ = (J (Fin h) ℤ).map Int.cast := by ext (i | i) (j | j) <;> simp [J, one_apply]
  rw [j, ← cast_vec, mulVec_smul]
  generalize J (Fin h) ℤ *ᵥ y = w
  simp only [dotProduct, Int.cast_sum, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => by simp; ring
theorem cong {N : ℕ} (a : 0 < N) {k : ℤ} {u : SiegelZilberPink.Mat h ℤ} {i l : SymplecticIndex h}
    (q : SiegelZilberPink.ex ((Pi.single i 1 ⬝ᵥ J (Fin h) ℤ *ᵥ Pi.single l 1 : ℤ) * (k / N)) =
      SiegelZilberPink.ex (((u *ᵥ Pi.single i 1) ⬝ᵥ J (Fin h) ℤ *ᵥ u *ᵥ Pi.single l 1 : ℤ) * (1 / N))) :
    (N : ℤ) ∣ (uᵀ * J (Fin h) ℤ * u - k • J (Fin h) ℤ) i l := by
  have n' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 a.ne'
  obtain ⟨m, hm⟩ := SiegelZilberPink.ThetaGaloisAction.ex_eq q.symm
  rw [← vecMul_transpose u (Pi.single i 1), ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec] at hm
  simp only [mulVec_single_one, single_one_dotProduct, col_apply] at hm
  field_simp at hm
  refine ⟨m, ?_⟩
  rw [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, sub_eq_iff_eq_add', mul_comm k]
  exact_mod_cast hm
theorem half {a : ℚ} (n : a ≠ 0) (m : ℤ) : (2 * a)⁻¹ * a ≠ m := fun this => by
  field_simp at this
  have : (1 : ℤ) = 2 * m := by exact_mod_cast this
  omega
theorem nsmul_div_mem_lattice_of_dvd {N N' : ℕ} (d : N ∣ N') (n : N' ≠ 0) (y : SymplecticIndex h → ℤ) : N' • co (fun i => (y i : ℚ) / N) ∈ IntegralVectors₂ (Fin h) := by
  obtain ⟨k, rfl⟩ := d
  have : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (left_ne_zero_of_mul n)
  rw [← map_nsmul, mem_lattice_iff_exists_int]
  exact ⟨k • y, by ext i; simp; field_simp⟩

theorem mark {e : Qb →+* ℂ} {ε θ c} {W : SiegelZilberPink.Pt h} (md : ComplexPlaceModel e W c ε θ) {σ : ℂ ≃+* ℂ} {γ : Qb → Qb}
    (hσ : ∀ x, e (γ x) = σ (e x)) (U : ℕ → RationalVectorPair (Fin h) →ₗ[ℚ] RationalVectorPair (Fin h)) (act : ∀ N ≠ 0, TorusPolarisation.Acts ε θ γ N (U N))
    (coh : ∀ N N', N' ≠ 0 → N ∣ N' → ∀ a, N • a ∈ IntegralVectors₂ _ → U N a - U N' a ∈ IntegralVectors₂ _) :
    ∃ u, Mark σ W W u ∧ ∀ N ≠ 0, ∀ y, co ((u N).map (Int.cast : ℤ → ℚ) *ᵥ y) = U N (co y) := by
  have key : ∀ N, ∃ u : SiegelZilberPink.Mat h ℤ, N ≠ 0 → ∀ y, co (u.map (Int.cast : ℤ → ℚ) *ᵥ y) = U N (co y) := fun N => by
    by_cases n : N = 0
    · exact ⟨0, fun a => absurd n a⟩
    choose m hm using fun k : SymplecticIndex h => mem_lattice_iff_exists_int.1 (show co (co.symm (U N (co (Pi.single k 1)))) ∈ _ by
      rw [co.apply_symm_apply]
      exact (act N n).1 _ (mem_lattice_iff_exists_int.2 ⟨Pi.single k 1, by ext i; simp [Pi.single_apply]⟩))
    refine ⟨(of m)ᵀ, fun _ y => ?_⟩
    have : (of m)ᵀ.map (Int.cast : ℤ → ℚ) = LinearMap.toMatrix' (co.symm.toLinearMap ∘ₗ U N ∘ₗ co.toLinearMap) := by
      ext i k
      simpa [LinearMap.toMatrix'_apply] using (congrFun (hm k) i).symm
    rw [this, LinearMap.toMatrix'_mulVec]
    exact co.apply_symm_apply _
  choose u hu using key
  have c0 : c ≠ 0 := (exists_ratThetaTranslate_ne_zero md 0).elim fun _ => left_ne_zero_of_mul
  refine ⟨u, ⟨md.sg, md.sg, fun N N' a b i k => ?_, fun N a => ?_, σ c / c, div_ne_zero ((map_ne_zero σ).2 c0) c0,
    fun N N' a b y => ?_⟩, hu⟩
  · have n := (Nat.pos_of_dvd_of_pos b a).ne'
    have := coh N N' a.ne' b _ (nsmul_div_mem_lattice_of_dvd dvd_rfl n (Pi.single k 1))
    rw [← hu N n, ← hu N' a.ne', ← map_sub, ← cast_vec, ← cast_vec, mem_lattice_iff_exists_int] at this
    obtain ⟨m, hm⟩ := this
    have := congrFun hm i
    simp only [Pi.sub_apply, mulVec_single_one, col_apply] at this
    have n' : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.2 n
    field_simp at this
    exact ⟨m i, by exact_mod_cast this⟩
  · have : NeZero N := ⟨a.ne'⟩
    have pr := SiegelZilberPink.MumfordTateComplexityBound.ex_prim (n := N) a
    obtain ⟨k, -, hk⟩ := pr.eq_pow_of_pow_eq_one (ξ := σ (SiegelZilberPink.ex (1 / N))) (by rw [← map_pow, pr.pow_eq_one, map_one])
    have hk' : σ (SiegelZilberPink.ex (1 / N)) = SiegelZilberPink.ex ((k : ℤ) / N) := by
      rw [← hk, ← zpow_natCast, ← SiegelZilberPink.ThetaGaloisAction.ex_zpow, mul_one_div]
    refine ⟨k, hk', fun i l => ?_⟩
    have q := congrArg e (((act N a.ne').2 _ (nsmul_div_mem_lattice_of_dvd dvd_rfl a.ne' (Pi.single i 1))).2 _
      (nsmul_div_mem_lattice_of_dvd (N := 1) (one_dvd N) a.ne' (Pi.single l (-2))))
    have v : ∀ x y : SymplecticIndex h → ℤ, e (ε (sy (co fun i => (x i : ℚ) / N) (co fun i => (((-2 : ℤ) • y) i : ℚ) / (1 : ℕ)))) =
        SiegelZilberPink.ex ((x ⬝ᵥ J (Fin h) ℤ *ᵥ y : ℤ) * (1 / N)) := fun x y => by
      rw [md.ex, ex_two, symplecticForm_eq_neg_dotProduct, neg_dotProduct_J_mulVec_div]
      simp only [Rat.cast_mul, Rat.cast_ofNat, Rat.cast_intCast, Rat.cast_div, Rat.cast_one, Rat.cast_natCast]
    have s2 : (Pi.single l (-2) : SymplecticIndex h → ℤ) = (-2 : ℤ) • Pi.single l 1 := by rw [← Pi.single_smul]; simp
    rw [hσ, ← hu N a.ne', ← hu N a.ne', ← cast_vec, ← cast_vec, s2, mulVec_smul, v, v, SiegelZilberPink.ThetaGaloisAction.ex_zpow, map_zpow₀, hk',
      ← SiegelZilberPink.ThetaGaloisAction.ex_zpow] at q
    exact cong a q
  · rw [th_co md.sg.1, th_co md.sg.1, cast_vec, hu N' a.ne', md.th, md.th, map_mul, ← hσ,
      ((act N' a.ne').2 _ (nsmul_div_mem_lattice_of_dvd (Dvd.dvd.trans ⟨2 * N, by ring⟩ b) a.ne' y)).1]
    field_simp

end AbelianUniformBounds.P.MarkingMatrices
