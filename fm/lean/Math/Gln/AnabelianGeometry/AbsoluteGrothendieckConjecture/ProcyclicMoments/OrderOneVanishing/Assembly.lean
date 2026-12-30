import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProcyclicMoments.OrderOneVanishing.LocalConstruction
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProcyclicMoments.OrderOneVanishing.Estimate
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProcyclicMoments.LatticeSliceGrowth.Theorem
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProcyclicMoments.GrowthDescent.OrderOneBoundStatements

namespace AbsoluteGrothendieck.ScaledProcyclicMoments.S
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.ScaledProcyclicMoments AbsoluteGrothendieck.ScaledProcyclicMoments.ChartLinearAlgebra AbsoluteGrothendieck.ScaledProcyclicMoments.GrowthDescent
noncomputable section
variable {p : ℕ} [hp : Fact p.Prime]

lemma le_inv_of_lt_one (x : ℤ_[p]) (hx : ‖x‖ < 1) : ‖x‖ ≤ (p : ℝ) ^ (-1 : ℤ) := by
  have := (PadicInt.norm_le_pow_iff_norm_lt_pow_add_one x (-1)).mpr
  apply this; simpa using hx

lemma norm_one_of_near (q : ℤ_[p]) (hq : ‖q - 1‖ < 1) : ‖q‖ = 1 := by
  have e := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (x := (1 : ℤ_[p])) (y := q - 1)
    (by rw [norm_one]; exact hq.ne')
  rw [add_sub_cancel, norm_one, max_eq_left hq.le] at e
  exact e

lemma hom_split {F : Type} [Group F] [TopologicalSpace F] {W : Subgroup F} {lam : F → ℤ_[p]}
    (hl : ∀ x ∈ W, ∀ y ∈ W, lam (x * y) = lam x + lam y) {a b : F} (ha : a ∈ W)
    (hab : a⁻¹ * b ∈ W) : lam b = lam a + lam (a⁻¹ * b) := by
  rw [← hl a ha _ hab, mul_inv_cancel_left]

lemma prim_near {h : ℕ} {a b : Lat p (Fin h)} (ha : Prim p a) (hb : b ∈ cell p 1 a) : Prim p b := by
  obtain ⟨i0, hi0⟩ := ha
  refine ⟨i0, ?_⟩
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  have h1 : ‖b i0 - a i0‖ < 1 := lt_of_le_of_lt (hb i0) (zpow_lt_one_of_neg₀ hp1 (by omega))
  have e := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (x := a i0) (y := b i0 - a i0)
    (by rw [hi0]; exact h1.ne')
  rw [add_sub_cancel, hi0, max_eq_left h1.le] at e
  exact e

lemma form_cell {h : ℕ} (s : Lat p (Fin h) →ₗ[ℤ_[p]] ℤ_[p]) (n : ℕ) (a y : Lat p (Fin h))
    (hy : y ∈ cell p n a) : ‖s y - s a‖ ≤ (p : ℝ) ^ (-(n : ℤ)) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  rw [← map_sub, LinearMap.pi_apply_eq_sum_univ]
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity)
  intro i _
  rw [smul_eq_mul, norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) (PadicInt.norm_le_one _)).trans (hy i)

theorem s_of (hINV : InvarianceStep p) (hSC : LocalConstruction p) : S_Cut p := by
  intro F _ _ _ _ _ _ φ χ Q j hTH h1 V z hV hzV hzN hne
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  obtain ⟨hφ, -, hχ, hall, -⟩ := hTH
  obtain ⟨⟨⟨h, π, hπ, hsurj, hrep⟩, -⟩, -, -, -, -, hO0V⟩ := hall V hV
  obtain ⟨c, hK, hsm⟩ := hO0V
  have hT : Continuous (φ ^ p ^ c : MulAut F) := continuous_mulAut_pow₆ hφ _
  obtain ⟨L, hL⟩ := exists_chart_eq_one_add_sq_smul p hπ hsurj hrep (φ ^ p ^ c) hT hK
    (fun i x hx => hsm (π i) (hπ i) x hx)
  have hprim : Prim p (fun i => π i z) := by
    by_contra hc
    apply hzN
    refine ⟨hzV, fun lam hlam => ?_⟩
    obtain ⟨cc, hcc⟩ := hrep lam hlam
    rw [hcc z hzV]
    apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity)
    intro i _
    have hlt : ‖π i z‖ < 1 := lt_of_le_of_ne (PadicInt.norm_le_one _) (fun e => hc ⟨i, e⟩)
    rw [norm_mul]
    refine (mul_le_of_le_one_left (norm_nonneg _) (PadicInt.norm_le_one _)).trans ?_
    have := le_inv_of_lt_one _ hlt
    simpa using this
  have hnE : ¬ Eig p (One p 2 L) (fun i => π i z) := by
    rintro ⟨u, hu⟩
    apply hne
    refine ⟨c, u, hK, fun lam hlam => ?_⟩
    obtain ⟨cc, hcc⟩ := hrep lam hlam
    rw [hcc _ ((hK z).mpr hzV), hcc z hzV, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h2 := congrFun (hL z hzV) i
    rw [hu, Pi.smul_apply, smul_eq_mul] at h2
    rw [h2]; ring
  obtain ⟨n₀, C₁, estimateOfInputs₂⟩ := est p h L _ hprim hnE
  refine ⟨n₀ + 1, fun n hn z' hz' f hf => ?_⟩
  have hzN' : z⁻¹ * z' ∈ V := hz'.1
  have hz'V : z' ∈ V := by
    have := V.mul_mem hzV hzN'
    rwa [mul_inv_cancel_left] at this
  have hv' : (fun i => π i z') ∈ cell p (n₀ + 1) (fun i => π i z) := by
    intro i
    show ‖π i z' - π i z‖ ≤ _
    have e := hom_split (hπ i).2 hzV hzN'
    rw [e, add_sub_cancel_left]
    exact hz'.2 (π i) (hπ i)
  have hv : (fun i => π i z') ∈ cell p n₀ (fun i => π i z) := fun i =>
    (hv' i).trans (zpow_le_zpow_right₀ hp1.le (by omega))
  have hv1 : (fun i => π i z') ∈ cell p 1 (fun i => π i z) := fun i =>
    (hv' i).trans (zpow_le_zpow_right₀ hp1.le (by omega))
  have hprimv := prim_near hprim hv1
  obtain ⟨W, hW, h', J, hJ, P, ΦY, hWV, hJhom, hPJ, himg, hsurjP, hKW, hJΦ, hPΦ, hΦs, hmass⟩ :=
    hSC F φ Q V h π c L hφ hV ⟨hπ, hsurj, hrep⟩ hK hL n z' (by omega) hz'V hprimv
  obtain ⟨hAbW, -, -, hIW, hEW, -⟩ := hall W hW
  have hχ1 : ‖χ - 1‖ < 1 := lt_of_le_of_lt (show ‖χ - 1‖ ≤ (p : ℝ) ^ (-2 : ℤ) from hχ) (zpow_lt_one_of_neg₀ hp1 (by norm_num))
  obtain ⟨U, hU⟩ := PadicInt.isUnit_iff.mpr (norm_one_of_near χ hχ1)
  obtain ⟨b, hbdef⟩ : ∃ b : ℤ_[p], b = ((U⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) ^ p ^ (n + c) := ⟨_, rfl⟩
  have hbχ : b * χ ^ p ^ (n + c) = 1 := by
    rw [hbdef, ← hU, ← mul_pow, Units.inv_mul, one_pow]
  have hχt : ‖χ ^ p ^ (n + c) - 1‖ ≤ (p : ℝ) ^ (-((n : ℤ) + 2)) := by
    have hχ0 : ‖χ - 1‖ ≤ (p : ℝ) ^ (-2 : ℤ) := hχ
    have hχ' : ‖χ - 1‖ ≤ (p : ℝ) ^ (-(((0 : ℕ) : ℤ) + 2)) := by simpa using hχ0
    have h2 := pow_near_one 0 (p ^ (n + c)) χ hχ'
    rw [Nat.cast_pow, PadicInt.norm_p_pow] at h2
    refine h2.trans ?_
    rw [← zpow_add₀ hp0.ne']
    exact zpow_le_zpow_right₀ hp1.le (by push_cast; omega)
  have hb : ‖b - 1‖ ≤ (p : ℝ) ^ (-((n : ℤ) + 2)) := by
    have e : b - 1 = -(b * (χ ^ p ^ (n + c) - 1)) := by rw [mul_sub, hbχ, mul_one]; ring
    rw [e, norm_neg, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (PadicInt.norm_le_one _)).trans hχt
  obtain ⟨s, s'', C₀, -, h2C, hCn, he12, hest, hUU, -⟩ :=
    estimateOfInputs₂ n (by omega) _ hv h' P ΦY b hPΦ himg hsurjP hb
  set μ := latticePushforward p Q W hW J hJ with hμ
  have hInv : Inv p μ (b • ΦY) := hINV F φ χ Q W hW h' J hJ (n + c) ΦY b hJhom hKW hJΦ hEW hbχ
  have hsmall : ∀ x i, ‖(b • ΦY) x i - x i‖ < 1 := by
    intro x i
    have e : (b • ΦY) x i - x i = (b - 1) * ΦY x i + (ΦY x i - x i) := by
      simp only [LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [e]
    refine lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt ?_ ?_)
    · rw [norm_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) (PadicInt.norm_le_one _))
        (lt_of_le_of_lt hb (zpow_lt_one_of_neg₀ hp1 (by omega)))
    · exact lt_of_le_of_lt (hΦs x i) (zpow_lt_one_of_neg₀ hp1 (by norm_num))
  have hD : LatticePassData p μ (b • ΦY) s s'' n C₀ :=
    ⟨pushD_hasPadicIntFourier p Q W hW J hJ hJhom hIW, hsmall, hInv, h2C, hCn, he12, hest⟩
  have hUUc : IsClosed (FormCongruentOneSet p s n) :=
    isClosed_le (continuous_norm.comp ((LinearMap.continuous_on_pi s).sub continuous_const))
      continuous_const
  have hUUk : ∀ a ∈ FormCongruentOneSet p s n, cell p n a ⊆ FormCongruentOneSet p s n := by
    intro a ha y hy
    show ‖s y - 1‖ ≤ _
    have e : s y - 1 = (s y - s a) + (s a - 1) := by ring
    rw [e]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (form_cell s n a y hy) ha)
  have hloc : ∀ y : F, y ∈ W ∧ J y ∈ FormCongruentOneSet p s n → HasGrowthOrderAt p Q 1 W y := by
    rintro y ⟨hyW, hyU⟩
    refine ⟨1, (p : ℝ) ^ (2 * j), fun k hk z'' hz'' g hg => ?_⟩
    have hz''W : z'' ∈ W := by
      have := W.mul_mem hyW hz''.1
      rwa [mul_inv_cancel_left] at this
    have hlam : IsHom p W (fun x => s (J x)) :=
      ⟨(LinearMap.continuous_on_pi s).comp_continuousOn hJ, fun x hx y hy => by
        show s (J (x * y)) = s (J x) + s (J y)
        rw [hJhom x hx y hy, map_add]⟩
    have hnot : z'' ∉ NN p 1 W := by
      intro hN
      have hy1 : ‖s (J y)‖ = 1 :=
        norm_one_of_near _ (lt_of_le_of_lt hyU (zpow_lt_one_of_neg₀ hp1 (by omega)))
      have e := hom_split (lam := fun x => s (J x)) hlam.2 hyW hz''.1
      have hA := hN.2 _ hlam
      have hB := hz''.2 _ hlam
      have hlt : ‖s (J z'') - s (J (y⁻¹ * z''))‖ ≤ (p : ℝ) ^ (-((1 : ℕ) : ℤ)) :=
        (padicInt_norm_sub_le_max₂ _ _).trans (max_le hA hB)
      rw [e, add_sub_cancel_right, hy1] at hlt
      have : (p : ℝ) ^ (-((1 : ℕ) : ℤ)) < 1 := zpow_lt_one_of_neg₀ hp1 (by norm_num)
      linarith
    have := h1 W z'' hW hz''W hnot k (by omega) g hg
    calc _ ≤ (p : ℝ) ^ (k + 2 * j) := this
      _ = (p : ℝ) ^ (2 * j) * (p : ℝ) ^ (1 * k) := by rw [one_mul, ← pow_add, add_comm]
  have hOrd : OrdOn p μ (FormCongruentOneSet p s n) 1 :=
    ordOn_latticePushforward_of_hasGrowthOrderAt p W hW hAbW J hJ hJhom (FormCongruentOneSet p s n) hUUc n hUUk hloc
  apply hmass f hf
  intro x g hg
  have hset : {y | P y ∈ cell p n (fun i => π i z')} = FormCongruentOneSet p s n := by
    ext y; exact (hUU y).symm
  rw [hset] at hg
  exact AbsoluteGrothendieck.ScaledProcyclicMoments.LatticeSliceGrowth.mass_eq_zero_of_ordOn_one (Fin h') μ (b • ΦY) s s'' n C₀ hD x g hg hOrd

end
end AbsoluteGrothendieck.ScaledProcyclicMoments.S
