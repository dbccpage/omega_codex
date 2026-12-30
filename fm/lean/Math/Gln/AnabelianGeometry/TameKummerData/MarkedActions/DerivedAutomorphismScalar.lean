import Gln.AnabelianGeometry.TameKummerData.MarkedActions.PowerSubstitution
import Gln.AnabelianGeometry.TameKummerData.MetabelianModel.Main
import Gln.AnabelianGeometry.TameKummerData.MagnusAlgebra.FreeProPGroup

namespace TameKummerData

noncomputable section

open Classical NoncommPadicPowerSeries S6Cusps MvPowerSeries

variable {p : ℕ} [Fact p.Prime]


theorem aUm_inv_inv {f : NoncommPadicPowerSeries p (Fin 2)} (hf : f [] = 1) : inv (inv f) = f :=
  (ncSeries_eq_inv_of_mul_eq_one (tr_mul_inv hf) (tr_inv_const hf)).symm

theorem aUm_mul_const {f g : NoncommPadicPowerSeries p (Fin 2)} (hf : f [] = 1) (hg : g [] = 1) : mul f g [] = 1 := by
  rw [tr_mul_const, hf, hg, one_mul]

theorem aUm_conj_const {a g : NoncommPadicPowerSeries p (Fin 2)} (ha : a [] = 1) (hg : g [] = 1) : conj a g [] = 1 :=
  aUm_mul_const (tr_inv_const ha) (aUm_mul_const hg ha)

theorem aUm_inv_mul {a b : NoncommPadicPowerSeries p (Fin 2)} (ha : a [] = 1) (hb : b [] = 1) :
    inv (mul a b) = mul (inv b) (inv a) := by
  symm
  apply ncSeries_eq_inv_of_mul_eq_one _ (aUm_mul_const ha hb)
  rw [tr_mul_assoc, ← tr_mul_assoc (inv a), tr_inv_mul ha, tr_one_mul, tr_inv_mul hb]

theorem aUm_inv_comm {a b : NoncommPadicPowerSeries p (Fin 2)} (ha : a [] = 1) (hb : b [] = 1)
    (h : mul a b = mul b a) : mul (inv a) (inv b) = mul (inv b) (inv a) := by
  rw [← aUm_inv_mul hb ha, ← aUm_inv_mul ha hb, h]

variable {D : G5Data (MvPowerSeries (Fin 2) ℤ_[p])}

theorem aUm_Mc_add (m m' : Fin 2 → MvPowerSeries (Fin 2) ℤ_[p]) : D.QuotientCoordinate₂ (m + m') = D.QuotientCoordinate₂ m + D.QuotientCoordinate₂ m' := by
  simp only [G5Data.QuotientCoordinate₂, Pi.add_apply]; ring

theorem aUm_Mc_smul (r : MvPowerSeries (Fin 2) ℤ_[p]) (m : Fin 2 → MvPowerSeries (Fin 2) ℤ_[p]) : D.QuotientCoordinate₂ (r • m) = r * D.QuotientCoordinate₂ m := by
  simp only [G5Data.QuotientCoordinate₂, Pi.smul_apply, smul_eq_mul]; ring

theorem quotientCoordinate_dx_eq_one : D.QuotientCoordinate₂ (G5Data.dx : Fin 2 → MvPowerSeries (Fin 2) ℤ_[p]) = 1 := by
  simp [G5Data.QuotientCoordinate₂, G5Data.dx]

theorem powerSeries_xy_snd_zero : D.xy.2 0 = 1 := by
  simp [G5Data.xy, G5Data.mul, G5Data.x, G5Data.y, G5Data.dx, G5Data.dy]

theorem powerSeries_xy_snd_one : D.xy.2 1 = (D.T0 : MvPowerSeries (Fin 2) ℤ_[p]) := by
  simp [G5Data.xy, G5Data.mul, G5Data.x, G5Data.y, G5Data.dx, G5Data.dy]

theorem aUm_Mc_xy : D.QuotientCoordinate₂ D.xy.2 = 0 := by
  rw [G5Data.QuotientCoordinate₂, powerSeries_xy_snd_zero, powerSeries_xy_snd_one, Units.inv_mul, sub_self]

theorem xy_fst_eq_T0_mul_T1 : (D.xy.1 : MvPowerSeries (Fin 2) ℤ_[p]) = (D.T0 : MvPowerSeries (Fin 2) ℤ_[p]) * D.T1 := by
  simp [G5Data.xy, G5Data.mul, G5Data.x, G5Data.y]

theorem aUm_Mc_comm (hT : (D.T0 : MvPowerSeries (Fin 2) ℤ_[p]) * D.T1 - 1 ≠ 0) {n : D.Pr}
    (h : D.mul n D.xy = D.mul D.xy n) : D.QuotientCoordinate₂ n.2 = 0 := by
  have h2 := congrArg (fun q : D.Pr => D.QuotientCoordinate₂ q.2) h
  simp only [G5Data.mul, aUm_Mc_add, aUm_Mc_smul, aUm_Mc_xy, mul_zero, add_zero, zero_add,
    xy_fst_eq_T0_mul_T1] at h2
  have : ((D.T0 : MvPowerSeries (Fin 2) ℤ_[p]) * D.T1 - 1) * D.QuotientCoordinate₂ n.2 = 0 := by linear_combination -h2
  exact (mul_eq_zero.mp this).resolve_left hT

variable (h0 : (D.T0 : MvPowerSeries (Fin 2) ℤ_[p]) = 1 + MvPowerSeries.X 0)
  (h1 : (D.T1 : MvPowerSeries (Fin 2) ℤ_[p]) = 1 + MvPowerSeries.X 1)

include h0 h1 in
theorem isMetabelianImage_conj_gen_zero_via_magnus {b : NoncommPadicPowerSeries p (Fin 2)} (hb : b [] = 1) {m : D.Pr} (hm : isMagnusMetabelianImage D b m)
    (hu : m.1 = 1) : isMagnusMetabelianImage D (conj b (gen 0)) (D.T0, G5Data.dx + D.e0 • m.2) := by
  have h := isMetabelianImage_mul_via_magnus (aUm_mul_const (ncSeries_gen_apply_nil_aux 0) hb) (isMetabelianImage_inv_via_magnus hb hm)
    (isMetabelianImage_mul_via_magnus hb (isMetabelianImage_gen_via_magnus h0 h1).1 hm)
  convert h using 1
  · rfl
  refine Prod.ext ?_ ?_
  · simp [G5Data.mul, G5Data.inv, G5Data.x, hu]
  · funext j
    simp [G5Data.mul, G5Data.inv, G5Data.x, G5Data.e0, hu]
    ring

include h0 h1 in
theorem isMetabelianImage_conj_gen_one_via_magnus {b : NoncommPadicPowerSeries p (Fin 2)} (hb : b [] = 1) {m : D.Pr} (hm : isMagnusMetabelianImage D b m)
    (hu : m.1 = 1) : isMagnusMetabelianImage D (conj b (gen 1)) (D.T1, G5Data.dy + D.e1 • m.2) := by
  have h := isMetabelianImage_mul_via_magnus (aUm_mul_const (ncSeries_gen_apply_nil_aux 1) hb) (isMetabelianImage_inv_via_magnus hb hm)
    (isMetabelianImage_mul_via_magnus hb (isMetabelianImage_gen_via_magnus h0 h1).2 hm)
  convert h using 1
  · rfl
  refine Prod.ext ?_ ?_
  · simp [G5Data.mul, G5Data.inv, G5Data.y, hu]
  · funext j
    simp [G5Data.mul, G5Data.inv, G5Data.y, G5Data.e1, hu]
    ring

theorem aUm_ab_conj_gen {b : NoncommPadicPowerSeries p (Fin 2)} (hb : b [] = 1) (i : Fin 2) :
    commutativeImage (conj b (gen i)) = 1 + binomialSeriesSubOne₂ 1 i := by
  rw [aUm_ab_conj hb, aUm_ab_gen, aUm_P_one]

include h0 h1 in
theorem isMetabelianImage_derivedAut_via_magnus {b : Fin 2 → NoncommPadicPowerSeries p (Fin 2)} (hb : ∀ i, b i [] = 1) {M : D.Pr × D.Pr}
    (hM0 : isMagnusMetabelianImage D (b 0) M.1) (hM1 : isMagnusMetabelianImage D (b 1) M.2) (hu0 : M.1.1 = 1) (hu1 : M.2.1 = 1)
    {g : NoncommPadicPowerSeries p (Fin 2)} {m m' : D.Pr} (hm : isMagnusMetabelianImage D g m) (hm' : isMagnusMetabelianImage D (twoFiniteCusps.aut b g) m') :
    m' = D.be M m := by
  have hn : ∀ i, isMagnusMetabelianImage D ((fun c => conj (b c) (gen c)) i)
      (![(D.T0, G5Data.dx + D.e0 • M.1.2), (D.T1, G5Data.dy + D.e1 • M.2.2)] i) := by
    rw [Fin.forall_fin_two]
    exact ⟨isMetabelianImage_conj_gen_zero_via_magnus h0 h1 (hb 0) hM0 hu0, isMetabelianImage_conj_gen_one_via_magnus h0 h1 (hb 1) hM1 hu1⟩
  have hs := isMetabelianImage_subst_via_magnus (D := D) 1 (img := fun c => conj (b c) (gen c))
    (fun i => aUm_ab_conj_gen (hb i) i) (fun i => aUm_conj_const (hb i) (ncSeries_gen_apply_nil_aux i)) hm hn hm'
  refine Prod.ext (Units.ext ?_) (funext fun j => ?_)
  · rw [hs.1, aUm_sig_id]; rfl
  · rw [hs.2 j, aUm_sig_id, aUm_sig_id]
    simp [G5Data.be, G5Data.lin]
    ring

def genZeroMulGenOne : NoncommPadicPowerSeries p (Fin 2) := mul (gen 0) (mul (gen 1) one)

theorem aUm_P0_const : (genZeroMulGenOne : NoncommPadicPowerSeries p (Fin 2)) [] = 1 :=
  aUm_mul_const (ncSeries_gen_apply_nil_aux 0) (aUm_mul_const (ncSeries_gen_apply_nil_aux 1) ncSeries_one_apply_nil)

theorem xoo_eq_inv_genZeroMulGenOne : twoFiniteCusps.xoo p = inv (genZeroMulGenOne : NoncommPadicPowerSeries p (Fin 2)) := rfl

include h0 h1 in
theorem isMetabelianImage_genZeroMulGenOne_via_magnus : isMagnusMetabelianImage D (genZeroMulGenOne : NoncommPadicPowerSeries p (Fin 2)) D.xy := by
  have h := isMetabelianImage_mul_via_magnus (aUm_mul_const (ncSeries_gen_apply_nil_aux 1) ncSeries_one_apply_nil) (isMetabelianImage_gen_via_magnus h0 h1).1
    (isMetabelianImage_mul_via_magnus ncSeries_one_apply_nil (isMetabelianImage_gen_via_magnus h0 h1).2 isMetabelianImage_one_via_magnus)
  have e : D.mul D.x (D.mul D.y D.one) = D.xy := by
    simp [G5Data.xy, G5Data.mul, G5Data.one]
  rw [e] at h
  exact h

theorem aUm_fix_P0 {img : Fin 2 → NoncommPadicPowerSeries p (Fin 2)} (h : subst img (twoFiniteCusps.xoo p) = twoFiniteCusps.xoo p) :
    subst img (genZeroMulGenOne : NoncommPadicPowerSeries p (Fin 2)) = genZeroMulGenOne := by
  rw [xoo_eq_inv_genZeroMulGenOne, ncSeries_subst_inv img aUm_P0_const] at h
  rw [← aUm_inv_inv (f := subst img genZeroMulGenOne) (by rw [ncSeries_subst_apply_nil]; exact aUm_P0_const), h,
    aUm_inv_inv aUm_P0_const]

include h0 h1 in
theorem fixesProductOfGenerators_of_isMetabelianImage {b : Fin 2 → NoncommPadicPowerSeries p (Fin 2)} (hb : ∀ i, b i ∈ gam p (Fin 2) 2)
    (hfix : twoFiniteCusps.aut b (twoFiniteCusps.xoo p) = twoFiniteCusps.xoo p) {M : D.Pr × D.Pr} (hM0 : isMagnusMetabelianImage D (b 0) M.1)
    (hM1 : isMagnusMetabelianImage D (b 1) M.2) : D.FixesProductOfGenerators M := by
  have d0 : D.Mem' M.1 := mem_derived_of_isMetabelianImage h0 h1 (hb 0) hM0
  have d1 : D.Mem' M.2 := mem_derived_of_isMetabelianImage h0 h1 (hb 1) hM1
  refine ⟨d0, d1, ?_⟩
  have hc : ∀ i, b i [] = 1 := fun i => subst_F_const (hb i).1
  have hf := aUm_fix_P0 (img := fun c => conj (b c) (gen c)) hfix
  have hm' : isMagnusMetabelianImage D (twoFiniteCusps.aut b genZeroMulGenOne) D.xy := by
    show isMagnusMetabelianImage D (subst (fun c => conj (b c) (gen c)) genZeroMulGenOne) D.xy
    rw [hf]
    exact isMetabelianImage_genZeroMulGenOne_via_magnus h0 h1
  exact (isMetabelianImage_derivedAut_via_magnus h0 h1 hc hM0 hM1 d0.1 d1.1 (isMetabelianImage_genZeroMulGenOne_via_magnus h0 h1) hm').symm

include h0 h1 in
theorem metabelianData_coprime : D.Coprime := by
  have hT0 : D.T0 = (powerSeriesCoeffData p).T0 := Units.ext (h0.trans (powerSeriesCoeffData_T0 p).symm)
  have hT1 : D.T1 = (powerSeriesCoeffData p).T1 := Units.ext (h1.trans (powerSeriesCoeffData_T1 p).symm)
  have he0 : D.e0 = (powerSeriesCoeffData p).e0 := by simp only [G5Data.e0, hT0]
  have he1 : D.e1 = (powerSeriesCoeffData p).e1 := by simp only [G5Data.e1, hT1]
  have he2 : D.e2 = (powerSeriesCoeffData p).e2 := by simp only [G5Data.e2, hT0, hT1]
  have hc := powerSeriesCoeffData_coprime p
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [he0]; exact hc.e0_ne
  · rw [he1]; exact hc.e1_ne
  · rw [he2]; exact hc.e2_ne
  · rw [he2, he0]; exact hc.e2_e0
  · rw [he1, he0]; exact hc.e1_e0
  · rw [he0, he1, he2]; exact hc.nn_unit

include h0 h1 in
theorem NN_mu_and_quotientCoordinate_lin {M : D.Pr × D.Pr} (hM : D.FixesProductOfGenerators M) :
    D.NN (D.mu M) ∧ ∀ m, D.QuotientCoordinate₂ (D.lin M m) = D.mu M * D.QuotientCoordinate₂ m := by
  have := isDomain_bivariate_powerSeries p
  obtain ⟨-, -, -, -, -, hNN, -⟩ := g_block5G (MvPowerSeries (Fin 2) ℤ_[p]) D (metabelianData_coprime h0 h1)
  exact hNN M hM

theorem aUm_T_ne (h0' : (D.T0 : MvPowerSeries (Fin 2) ℤ_[p]) = 1 + MvPowerSeries.X 0)
    (h1' : (D.T1 : MvPowerSeries (Fin 2) ℤ_[p]) = 1 + MvPowerSeries.X 1) :
    (D.T0 : MvPowerSeries (Fin 2) ℤ_[p]) * D.T1 - 1 ≠ 0 := by
  rw [h0', h1']
  have := X_add_X_add_X_mul_X_ne_zero p
  intro h; apply this; linear_combination h

theorem aUm_Mc_L (c : ℤ_[p]) (J0 J1 : Fin 2 → MvPowerSeries (Fin 2) ℤ_[p])
    (hK : D.QuotientCoordinate₂ J0 + padicIntPowerSubst c (D.T0 : MvPowerSeries (Fin 2) ℤ_[p]) * D.QuotientCoordinate₂ J1 = 0)
    (m : Fin 2 → MvPowerSeries (Fin 2) ℤ_[p]) :
    D.QuotientCoordinate₂ (fun j => padicIntPowerSubst c (m 0) * J0 j + padicIntPowerSubst c (m 1) * J1 j) =
      padicIntPowerSubst c (D.QuotientCoordinate₂ m) * D.QuotientCoordinate₂ J0 := by
  have hst : padicIntPowerSubst c (((D.T0⁻¹ : _ˣ)) : MvPowerSeries (Fin 2) ℤ_[p]) *
      padicIntPowerSubst c (D.T0 : MvPowerSeries (Fin 2) ℤ_[p]) = 1 := by
    rw [← aUm_sig_mul, Units.inv_mul, aUm_sig_one]
  have e : padicIntPowerSubst c (D.QuotientCoordinate₂ m) = padicIntPowerSubst c (m 0) -
      padicIntPowerSubst c (((D.T0⁻¹ : _ˣ)) : MvPowerSeries (Fin 2) ℤ_[p]) * padicIntPowerSubst c (m 1) := by
    rw [G5Data.QuotientCoordinate₂, aUm_sig_sub, aUm_sig_mul]
  rw [e]
  simp only [G5Data.QuotientCoordinate₂] at hK ⊢
  linear_combination (padicIntPowerSubst c (m 1)) * (padicIntPowerSubst c (((D.T0⁻¹ : _ˣ)) : MvPowerSeries (Fin 2) ℤ_[p]) * hK -
    (J1 0 - ((D.T0⁻¹ : _ˣ) : MvPowerSeries (Fin 2) ℤ_[p]) * J1 1) * hst)

section sigma

variable {c : ℤ_[p]} {σ : NoncommPadicPowerSeries p (Fin 2) → NoncommPadicPowerSeries p (Fin 2)}

theorem aUm_sig_gen_ab (ha : ∀ i, ∃ a ∈ F p (Fin 2), σ (gen i) = conj a (padicIntPow (gen i) c))
    (i : Fin 2) : commutativeImage (σ (gen i)) = 1 + binomialSeriesSubOne₂ c i := by
  obtain ⟨a, haF, he⟩ := ha i
  rw [he, aUm_ab_conj (subst_F_const haF), aUm_ab_padicIntPow_gen]

theorem aUm_sig_gen_const (ha : ∀ i, ∃ a ∈ F p (Fin 2), σ (gen i) = conj a (padicIntPow (gen i) c))
    (i : Fin 2) : σ (gen i) [] = 1 := by
  obtain ⟨a, haF, he⟩ := ha i
  rw [he]
  exact aUm_conj_const (subst_F_const haF) (padicIntPow_apply_nil (ncSeries_gen_apply_nil_aux i) c)

theorem isMetabelianImage_powerSubst_via_magnus (hσ : σ = subst (fun i => σ (gen i)))
    (ha : ∀ i, ∃ a ∈ F p (Fin 2), σ (gen i) = conj a (padicIntPow (gen i) c)) {n : Fin 2 → D.Pr}
    (hn : ∀ i, isMagnusMetabelianImage D (σ (gen i)) (n i)) {g : NoncommPadicPowerSeries p (Fin 2)} {m m' : D.Pr}
    (hm : isMagnusMetabelianImage D g m) (hm' : isMagnusMetabelianImage D (σ g) m') :
    (m'.1 : MvPowerSeries (Fin 2) ℤ_[p]) = padicIntPowerSubst c (m.1 : MvPowerSeries (Fin 2) ℤ_[p]) ∧
      ∀ j, m'.2 j = padicIntPowerSubst c (m.2 0) * (n 0).2 j + padicIntPowerSubst c (m.2 1) * (n 1).2 j := by
  have e : σ g = subst (fun i => σ (gen i)) g := congrFun hσ g
  rw [e] at hm'
  exact isMetabelianImage_subst_via_magnus c (aUm_sig_gen_ab ha) (aUm_sig_gen_const ha) hm hn hm'

include h0 h1 in
theorem aUm_K (hσ : σ = subst (fun i => σ (gen i)))
    (ha : ∀ i, ∃ a ∈ F p (Fin 2), σ (gen i) = conj a (padicIntPow (gen i) c))
    (hoo : σ (inv genZeroMulGenOne) = padicIntPow (inv genZeroMulGenOne) c) {n : Fin 2 → D.Pr}
    (hn : ∀ i, isMagnusMetabelianImage D (σ (gen i)) (n i)) :
    D.QuotientCoordinate₂ (n 0).2 + padicIntPowerSubst c (D.T0 : MvPowerSeries (Fin 2) ℤ_[p]) * D.QuotientCoordinate₂ (n 1).2 = 0 := by
  set Xo : NoncommPadicPowerSeries p (Fin 2) := inv genZeroMulGenOne with hXo
  have hX : Xo [] = 1 := tr_inv_const aUm_P0_const
  have e1 : (genZeroMulGenOne : NoncommPadicPowerSeries p (Fin 2)) = inv Xo := by
    rw [hXo, aUm_inv_inv aUm_P0_const]
  have e2 : σ (inv Xo) = inv (σ Xo) := by
    rw [congrFun hσ (inv Xo), congrFun hσ Xo]
    exact ncSeries_subst_inv _ hX
  have hZ : (padicIntPow Xo c : NoncommPadicPowerSeries p (Fin 2)) [] = 1 := padicIntPow_apply_nil hX c
  have hZX : mul (padicIntPow Xo c) Xo = mul Xo (padicIntPow Xo c) := by
    calc mul (padicIntPow Xo c) Xo
        = mul (padicIntPow Xo c) (padicIntPow Xo 1) := by rw [padicIntPow_one hX]
      _ = padicIntPow Xo (c + 1) := (padicIntPow_add hX c 1).symm
      _ = padicIntPow Xo (1 + c) := by rw [add_comm]
      _ = mul (padicIntPow Xo 1) (padicIntPow Xo c) := padicIntPow_add hX 1 c
      _ = mul Xo (padicIntPow Xo c) := by rw [padicIntPow_one hX]
  have hcomm : mul (σ genZeroMulGenOne) genZeroMulGenOne = mul genZeroMulGenOne (σ genZeroMulGenOne) := by
    rw [e1, e2, hoo]
    exact aUm_inv_comm hZ hX hZX
  have hsc : (σ genZeroMulGenOne) [] = 1 := by
    rw [congrFun hσ genZeroMulGenOne, ncSeries_subst_apply_nil]; exact aUm_P0_const
  obtain ⟨q, hq⟩ := magnus_exists_isMetabelianImage (D := D) hsc
  have hq1 := isMetabelianImage_mul_via_magnus aUm_P0_const hq (isMetabelianImage_genZeroMulGenOne_via_magnus h0 h1)
  have hq2 := isMetabelianImage_mul_via_magnus hsc (isMetabelianImage_genZeroMulGenOne_via_magnus h0 h1) hq
  rw [hcomm] at hq1
  have hMc := aUm_Mc_comm (aUm_T_ne h0 h1) (isMetabelianImage_unique_via_magnus hq1 hq2)
  have hs := (isMetabelianImage_powerSubst_via_magnus hσ ha hn (isMetabelianImage_genZeroMulGenOne_via_magnus h0 h1) hq).2
  have e3 : q.2 = (n 0).2 + padicIntPowerSubst c (D.T0 : MvPowerSeries (Fin 2) ℤ_[p]) • (n 1).2 := by
    funext j
    rw [hs j, powerSeries_xy_snd_zero, powerSeries_xy_snd_one, aUm_sig_one, one_mul]
    rfl
  rw [e3, aUm_Mc_add, aUm_Mc_smul] at hMc
  exact hMc

end sigma

include h0 h1 in
theorem mu_chain {c : ℤ_[p]} {σ : NoncommPadicPowerSeries p (Fin 2) → NoncommPadicPowerSeries p (Fin 2)}
    (hσ : σ = subst (fun i => σ (gen i)))
    (ha : ∀ i, ∃ a ∈ F p (Fin 2), σ (gen i) = conj a (padicIntPow (gen i) c))
    (hoo : σ (twoFiniteCusps.xoo p) = padicIntPow (twoFiniteCusps.xoo p) c) (hy : ∃ y ∈ F p (Fin 2), σ y = gen 0)
    {b b1 b2 : Fin 2 → NoncommPadicPowerSeries p (Fin 2)} (hb : ∀ i, b i ∈ gam p (Fin 2) 2)
    (hb1 : ∀ i, b1 i ∈ gam p (Fin 2) 2) (hb2 : ∀ i, b2 i ∈ gam p (Fin 2) 2)
    (hf : twoFiniteCusps.aut b (twoFiniteCusps.xoo p) = twoFiniteCusps.xoo p) (hf1 : twoFiniteCusps.aut b1 (twoFiniteCusps.xoo p) = twoFiniteCusps.xoo p)
    (hf2 : twoFiniteCusps.aut b2 (twoFiniteCusps.xoo p) = twoFiniteCusps.xoo p)
    (hrel : ∀ g ∈ F p (Fin 2), twoFiniteCusps.aut b (σ g) = twoFiniteCusps.aut b1 (σ (twoFiniteCusps.aut b2 g)))
    {M M1 M2 : D.Pr × D.Pr} (hM : isMagnusMetabelianImage D (b 0) M.1 ∧ isMagnusMetabelianImage D (b 1) M.2)
    (hM1 : isMagnusMetabelianImage D (b1 0) M1.1 ∧ isMagnusMetabelianImage D (b1 1) M1.2)
    (hM2 : isMagnusMetabelianImage D (b2 0) M2.1 ∧ isMagnusMetabelianImage D (b2 1) M2.2) :
    D.mu M = D.mu M1 * padicIntPowerSubst c (D.mu M2) := by
  obtain ⟨y, hyF, hyx⟩ := hy
  have hyc : y [] = 1 := subst_F_const hyF
  have hnex := fun i => magnus_exists_isMetabelianImage (D := D) (aUm_sig_gen_const ha i)
  choose n hn using hnex
  have hK := aUm_K h0 h1 hσ ha hoo hn
  have hX := fixesProductOfGenerators_of_isMetabelianImage h0 h1 hb hf hM.1 hM.2
  have hX1 := fixesProductOfGenerators_of_isMetabelianImage h0 h1 hb1 hf1 hM1.1 hM1.2
  have hX2 := fixesProductOfGenerators_of_isMetabelianImage h0 h1 hb2 hf2 hM2.1 hM2.2
  have hbc : ∀ i, b i [] = 1 := fun i => subst_F_const (hb i).1
  have hbc1 : ∀ i, b1 i [] = 1 := fun i => subst_F_const (hb1 i).1
  have hbc2 : ∀ i, b2 i [] = 1 := fun i => subst_F_const (hb2 i).1
  have autc : ∀ (b' : Fin 2 → NoncommPadicPowerSeries p (Fin 2)), (∀ i, b' i [] = 1) → ∀ g : NoncommPadicPowerSeries p (Fin 2),
      g [] = 1 → twoFiniteCusps.aut b' g [] = 1 := by
    intro b' _ g hg
    show subst (fun c => conj (b' c) (gen c)) g [] = 1
    rw [ncSeries_subst_apply_nil]; exact hg
  have sigc : ∀ g : NoncommPadicPowerSeries p (Fin 2), g [] = 1 → σ g [] = 1 := by
    intro g hg
    rw [congrFun hσ g, ncSeries_subst_apply_nil]; exact hg
  obtain ⟨my, hmy⟩ := magnus_exists_isMetabelianImage (D := D) hyc
  obtain ⟨m2, hm2⟩ := magnus_exists_isMetabelianImage (D := D) (autc b2 hbc2 y hyc)
  have e2 : m2 = D.be M2 my := isMetabelianImage_derivedAut_via_magnus h0 h1 hbc2 hM2.1 hM2.2 hX2.1.1 hX2.2.1.1 hmy hm2
  obtain ⟨m3, hm3⟩ := magnus_exists_isMetabelianImage (D := D) (sigc _ (autc b2 hbc2 y hyc))
  have e3 := (isMetabelianImage_powerSubst_via_magnus hσ ha hn hm2 hm3).2
  obtain ⟨m4, hm4⟩ := magnus_exists_isMetabelianImage (D := D) (autc b1 hbc1 _ (sigc _ (autc b2 hbc2 y hyc)))
  have e4 : m4 = D.be M1 m3 := isMetabelianImage_derivedAut_via_magnus h0 h1 hbc1 hM1.1 hM1.2 hX1.1.1 hX1.2.1.1 hm3 hm4
  have hx := (isMetabelianImage_gen_via_magnus (D := D) h0 h1).1
  have h5 : isMagnusMetabelianImage D (twoFiniteCusps.aut b (gen (0 : Fin 2) : NoncommPadicPowerSeries p (Fin 2))) m4 := by
    have := hrel y hyF
    rw [hyx] at this
    rw [this]; exact hm4
  have e5 : m4 = D.be M D.x := isMetabelianImage_derivedAut_via_magnus h0 h1 hbc hM.1 hM.2 hX.1.1 hX.2.1.1 hx h5
  have hxs : isMagnusMetabelianImage D (σ y) D.x := by rw [hyx]; exact hx
  have e6 := (isMetabelianImage_powerSubst_via_magnus hσ ha hn hmy hxs).2
  obtain ⟨-, hL⟩ := NN_mu_and_quotientCoordinate_lin h0 h1 hX
  obtain ⟨-, hL1⟩ := NN_mu_and_quotientCoordinate_lin h0 h1 hX1
  obtain ⟨-, hL2⟩ := NN_mu_and_quotientCoordinate_lin h0 h1 hX2
  have f3 : m3.2 = fun j => padicIntPowerSubst c (m2.2 0) * (n 0).2 j + padicIntPowerSubst c (m2.2 1) * (n 1).2 j :=
    funext e3
  have f6 : (G5Data.dx : Fin 2 → MvPowerSeries (Fin 2) ℤ_[p]) =
      fun j => padicIntPowerSubst c (my.2 0) * (n 0).2 j + padicIntPowerSubst c (my.2 1) * (n 1).2 j := funext e6
  have k6 : padicIntPowerSubst c (D.QuotientCoordinate₂ my.2) * D.QuotientCoordinate₂ (n 0).2 = 1 := by
    rw [← aUm_Mc_L c _ _ hK, ← f6, quotientCoordinate_dx_eq_one]
  have lhs : D.QuotientCoordinate₂ (D.be M D.x).2 = D.mu M := by
    show D.QuotientCoordinate₂ (D.lin M G5Data.dx) = D.mu M
    rw [hL, quotientCoordinate_dx_eq_one, mul_one]
  have rhs : D.QuotientCoordinate₂ (D.be M1 m3).2 = D.mu M1 * padicIntPowerSubst c (D.mu M2) := by
    show D.QuotientCoordinate₂ (D.lin M1 m3.2) = _
    rw [hL1, f3, aUm_Mc_L c _ _ hK, e2]
    show D.mu M1 * (padicIntPowerSubst c (D.QuotientCoordinate₂ (D.lin M2 my.2)) * D.QuotientCoordinate₂ (n 0).2) = _
    rw [hL2, aUm_sig_mul, mul_assoc, k6, mul_one]
  rw [← lhs, ← rhs, ← e5, ← e4]

theorem mu_one_one_eq_one : D.mu (D.one, D.one) = 1 := by
  simp [G5Data.mu, G5Data.lin, G5Data.one, G5Data.QuotientCoordinate₂, G5Data.dx, G5Data.dy]

theorem xoo_mem_freeProP : (twoFiniteCusps.xoo p : NoncommPadicPowerSeries p (Fin 2)) ∈ F p (Fin 2) :=
  inv_mem_freeProP_aux (mul_mem_freeProP_aux (gen_mem_freeProP_aux 0) (mul_mem_freeProP_aux (gen_mem_freeProP_aux 1) one_mem_freeProP_aux))

theorem fix_of_rel {G : Type} [Group G] {chi : G →* ℤ_[p]ˣ} {H : Subgroup G}
    {ρ ρ0 : G → twoFiniteCusps.End' p} (hρ : twoFiniteCusps.Marked chi H ρ) (hρ0 : twoFiniteCusps.Marked chi H ρ0) {si : G}
    (hsi : si ∈ H) {b : Fin 2 → NoncommPadicPowerSeries p (Fin 2)}
    (hrel : ∀ g ∈ F p twoFiniteCusps.ι, ρ si g = twoFiniteCusps.aut b (ρ0 si g)) :
    twoFiniteCusps.aut b (twoFiniteCusps.xoo p) = twoFiniteCusps.xoo p := by
  have hX : (twoFiniteCusps.xoo p : NoncommPadicPowerSeries p (Fin 2)) [] = 1 := tr_inv_const aUm_P0_const
  have h := hrel _ xoo_mem_freeProP
  rw [hρ.2.2.2.1 si hsi, hρ0.2.2.2.1 si hsi] at h
  have h' : padicIntPow (twoFiniteCusps.xoo p) (chi si : ℤ_[p]) =
      padicIntPow (twoFiniteCusps.aut b (twoFiniteCusps.xoo p)) (chi si : ℤ_[p]) := by
    refine h.trans ?_
    exact subst_padicIntPow _ hX _
  have hY : (twoFiniteCusps.aut b (twoFiniteCusps.xoo p) : NoncommPadicPowerSeries p (Fin 2)) [] = 1 :=
    (ncSeries_subst_apply_nil (fun c => conj (b c) (gen c)) (twoFiniteCusps.xoo p : NoncommPadicPowerSeries p (Fin 2))).trans hX
  have hu : (chi si : ℤ_[p]) * (((chi si)⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) = 1 := by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have eX : padicIntPow (padicIntPow (twoFiniteCusps.xoo p : NoncommPadicPowerSeries p (Fin 2)) (chi si : ℤ_[p]))
      (((chi si)⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) = twoFiniteCusps.xoo p := by
    rw [padicIntPow_padicIntPow hX, hu, padicIntPow_one hX]
  have eY : padicIntPow (padicIntPow (twoFiniteCusps.aut b (twoFiniteCusps.xoo p) : NoncommPadicPowerSeries p (Fin 2)) (chi si : ℤ_[p]))
      (((chi si)⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) = twoFiniteCusps.aut b (twoFiniteCusps.xoo p) := by
    rw [padicIntPow_padicIntPow hY, hu, padicIntPow_one hY]
  calc (twoFiniteCusps.aut b (twoFiniteCusps.xoo p) : NoncommPadicPowerSeries p (Fin 2))
      = padicIntPow (padicIntPow (twoFiniteCusps.aut b (twoFiniteCusps.xoo p) : NoncommPadicPowerSeries p (Fin 2)) (chi si : ℤ_[p]))
        (((chi si)⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) := eY.symm
    _ = padicIntPow (padicIntPow (twoFiniteCusps.xoo p : NoncommPadicPowerSeries p (Fin 2)) (chi si : ℤ_[p]))
        (((chi si)⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) :=
      congrArg (fun g : NoncommPadicPowerSeries p (Fin 2) => padicIntPow g (((chi si)⁻¹ : ℤ_[p]ˣ) : ℤ_[p])) h'.symm
    _ = twoFiniteCusps.xoo p := eX

end

end TameKummerData
