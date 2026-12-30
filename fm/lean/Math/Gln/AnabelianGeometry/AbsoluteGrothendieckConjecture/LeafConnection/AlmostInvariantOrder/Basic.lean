import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafConnection.AlmostInvariantOrder.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafConnection.CoordinateNorm.ExponentialSumRing
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.EulerOperator.GaussPointLeaf
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.ThickLeafFunctions.Collected
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedLine.HodgeTateDescent.CyclotomicCharacter

namespace AbsoluteGrothendieck.LeafAlmostInvariantDescent.AlmostInvariantOrder
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.L0 AbsoluteGrothendieck.T0 AbsoluteGrothendieck.LeafAlmostInvariantDescent Filter Topology
noncomputable section
variable {p : ℕ} [Fact p.Prime] {g m : ℕ} {G : GaussField₂ p g}
open AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm AbsoluteGrothendieck.PuncturedLineInertia.HodgeTateDescent MvPowerSeries

theorem padic_form_add {h : ℕ} (c : Fin h → ℂ_[p]) (a b : Fin h → ℤ_[p]) : form c (a + b) = form c a + form c b := by
  simp [form, add_mul, Finset.sum_add_distrib]

theorem padic_form_smul {h : ℕ} (c : Fin h → ℂ_[p]) (t : ℤ_[p]) (a : Fin h → ℤ_[p]) :
    form c (t • a) = GaussFieldAbelConverse.zc p t * form c a := by
  simp [form, Finset.mul_sum, mul_assoc]

theorem beta_zero_eq_sum_theta (B : LatticeWithFormBasis G m) (a : Fin B.h → ℤ_[p]) :
    B.β 0 a = ∑ k, G.θ k * G.io (form (B.c k) a) := rfl

theorem beta_succ_eq_form (B : LatticeWithFormBasis G m) (i : Fin m) (a : Fin B.h → ℤ_[p]) :
    B.β i.succ a = G.io (form (B.b i) a) := rfl

theorem beta_eq_sum_single (B : LatticeWithFormBasis G m) (i : Fin (m + 1)) (a : Fin B.h → ℤ_[p]) :
    B.β i a = ∑ l, G.io (GaussFieldAbelConverse.zc p (a l)) * B.β i (Pi.single l 1) := by
  refine Fin.cases ?_ (fun i => ?_) i
  · simp only [beta_zero_eq_sum_theta, form_pi_single_one₂, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [form, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [map_mul]; ring
  · simp only [beta_succ_eq_form, form_pi_single_one₂]
    rw [form, map_sum]
    exact Finset.sum_congr rfl fun l _ => map_mul _ _ _

theorem beta_map_add (B : LatticeWithFormBasis G m) : ∀ i a b, B.β i (a + b) = B.β i a + B.β i b :=
  beta_add_of_lin G.io (beta_eq_sum_single B)

theorem beta_map_smul (B : LatticeWithFormBasis G m) (i : Fin (m + 1)) (t : ℤ_[p]) (a : Fin B.h → ℤ_[p]) :
    B.β i (t • a) = G.io (GaussFieldAbelConverse.zc p t) * B.β i a := by
  rw [beta_eq_sum_single B i (t • a), beta_eq_sum_single B i a, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp [mul_assoc]

theorem beta_0 (B : LatticeWithFormBasis G m) (i : Fin (m + 1)) : B.β i 0 = 0 := by
  have := beta_map_smul B i 0 0
  simpa using this

variable {H0 : Subgroup (padicInertiaSubgroup p)}

def characterKernelFixedField (Y : Gal G H0) (H : Subgroup Y.Γ) : Subfield G.CC where
  carrier := Y.RestrictionKernelFixedSet H
  mul_mem' := fun {a b} ha hb τ hτ h1 => by rw [smul_mul', ha τ hτ h1, hb τ hτ h1]
  add_mem' := fun {a b} ha hb τ hτ h1 => by rw [smul_add, ha τ hτ h1, hb τ hτ h1]
  one_mem' := fun τ _ _ => smul_one τ
  zero_mem' := fun τ _ _ => smul_zero τ
  neg_mem' := fun {a} ha τ hτ h1 => by rw [smul_neg, ha τ hτ h1]
  inv_mem' := fun a ha τ hτ h1 => by rw [smul_inv'', ha τ hτ h1]

theorem mem_characterKernelFixedField (Y : Gal G H0) (H : Subgroup Y.Γ) (x : G.CC) : x ∈ characterKernelFixedField Y H ↔ x ∈ Y.RestrictionKernelFixedSet H := Iff.rfl

theorem io_mem_F (Y : Gal G H0) (H : Subgroup Y.Γ) (x : ℂ_[p]) : G.io x ∈ characterKernelFixedField Y H := fun τ _ h1 => by
  rw [Y.galoisEmbeddingEquivariant, h1]; exact congrArg G.io (one_smul _ x)

theorem theta_mem_characterKernelFixedField (Y : Gal G H0) (H : Subgroup Y.Γ) (k : Fin g) : G.θ k ∈ characterKernelFixedField Y H := fun τ _ _ => Y.θ_fix τ k

theorem smul_mem_characterKernelFixedField (Y : Gal G H0) (H : Subgroup Y.Γ) {σ : Y.Γ} (hσ : σ ∈ H) {x : G.CC} (hx : x ∈ characterKernelFixedField Y H) :
    σ • x ∈ characterKernelFixedField Y H := fun τ hτ h1 => by
  have := hx (σ⁻¹ * τ * σ) (H.mul_mem (H.mul_mem (H.inv_mem hσ) hτ) hσ) (by simp [h1])
  rw [mul_smul, mul_smul, inv_smul_eq_iff] at this
  exact this

theorem ch_eq_io_chi_zpow (Y : Gal G H0) (σ : Y.Γ) (w : ℤ) :
    Y.ch σ w = G.io (chi p ((Y.res σ : padicInertiaSubgroup p) : padicAbsGaloisGroup p) ^ w) := by
  rw [Gal.ch, map_zpow₀]

theorem norm_gal_ch_eq_one (Y : Gal G H0) (σ : Y.Γ) (w : ℤ) : ‖Y.ch σ w‖ = 1 := by
  rw [ch_eq_io_chi_zpow, G.io_norm, chi_zpow_norm]

theorem ch_mem_F (Y : Gal G H0) (H : Subgroup Y.Γ) (σ : Y.Γ) (w : ℤ) : Y.ch σ w ∈ characterKernelFixedField Y H := by
  rw [ch_eq_io_chi_zpow]; exact io_mem_F Y H _

theorem beta_F (B : LatticeWithFormBasis G m) (Y : Gal G B.H0) (H : Subgroup Y.Γ) (i : Fin (m + 1)) (a : Fin B.h → ℤ_[p]) :
    B.β i a ∈ characterKernelFixedField Y H := by
  refine Fin.cases ?_ (fun i => io_mem_F Y H _) i
  rw [beta_zero_eq_sum_theta]
  exact Subfield.sum_mem _ fun k _ => Subfield.mul_mem _ (theta_mem_characterKernelFixedField Y H k) (io_mem_F Y H _)

theorem beta_ac (B : LatticeWithFormBasis G m) (Y : Gal G B.H0) (σ : Y.Γ) (i : Fin (m + 1)) (a : Fin B.h → ℤ_[p]) :
    B.β i (B.ac Y σ a) = Y.ch σ (B.wt i) * σ • B.β i a := by
  refine Fin.cases ?_ (fun i => ?_) i
  · rw [beta_zero_eq_sum_theta, beta_zero_eq_sum_theta, Finset.smul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [LatticeWithFormBasis.ac, B.c_wt, smul_mul', Y.θ_fix, Y.galoisEmbeddingEquivariant, map_mul, Gal.ch, show B.wt 0 = 1 from rfl, zpow_one]
    ring
  · rw [beta_succ_eq_form, beta_succ_eq_form, LatticeWithFormBasis.ac, B.b_wt, Y.galoisEmbeddingEquivariant, map_mul, ch_eq_io_chi_zpow]
    rfl

theorem beta_isLinear (B : LatticeWithFormBasis G m) : Lin G.io B.β := by
  refine ⟨G.io_norm, fun i => ⟨?_, beta_eq_sum_single B i⟩⟩
  refine Fin.cases (fun h0 => B.c_ne ?_) (fun i h0 => B.ind.ne_zero (Sum.inr i) ?_) i
  · funext k l
    have h1 := congrFun h0 (Pi.single l 1)
    rw [beta_zero_eq_sum_theta] at h1
    have h2 := AbsoluteGrothendieck.W71.Ch.norm_le_norm_sum_gaussVariable_mul G (fun k => form (B.c k) (Pi.single l 1)) k
    rw [h1, form_pi_single_one₂] at h2
    simpa using h2
  · funext l
    have h1 := congrFun h0 (Pi.single l 1)
    rw [beta_succ_eq_form, form_pi_single_one₂] at h1
    simpa using h1

theorem galois_act_C (Y : Gal G H0) (w : Fin (m + 1) → ℤ) (σ : Y.Γ) (c : G.CC) :
    Y.act w σ (C c) = C (σ • c) := seriesTwist_C _ _ _

theorem galois_act_X (Y : Gal G H0) (w : Fin (m + 1) → ℤ) (σ : Y.Γ) (i : Fin (m + 1)) :
    Y.act w σ (X i) = C (Y.ch σ (w i)) * X i := seriesTwist_X _ _ _

theorem act_br_eq_br_ac (B : LatticeWithFormBasis G m) (Y : Gal G B.H0) (σ : Y.Γ) (a : Fin B.h → ℤ_[p]) :
    Y.act B.wt σ (br B.β a) = br B.β (B.ac Y σ a) := by
  rw [Gal.act, br, twist_expSeries, br]
  congr 1
  funext i
  rw [beta_ac]; rfl

def galoisActRingHom (Y : Gal G H0) (w : Fin (m + 1) → ℤ) (σ : Y.Γ) : PS m G.CC →+* PS m G.CC :=
  seriesTwistRingHom (MulSemiringAction.toRingHom Y.Γ G.CC σ) (fun i => Y.ch σ (w i))

theorem galoisActRingHom_apply (Y : Gal G H0) (w : Fin (m + 1) → ℤ) (σ : Y.Γ) (f : PS m G.CC) :
    galoisActRingHom Y w σ f = Y.act w σ f := rfl

theorem pderiv_act (Y : Gal G H0) (w : Fin (m + 1) → ℤ) (σ : Y.Γ) (i : Fin (m + 1)) (f : PS m G.CC) :
    pderiv (R := G.CC) i (Y.act w σ f) = C (Y.ch σ (w i)) * Y.act w σ (pderiv (R := G.CC) i f) := by
  classical
  ext I
  rw [coeff_C_mul, coeff_pderiv, Gal.act, Gal.act, coeff_seriesTwist, coeff_seriesTwist, coeff_pderiv, map_mul]
  have : ∏ j, Y.ch σ (w j) ^ (I + Finsupp.single i 1 : Fin (m + 1) →₀ ℕ) j =
      Y.ch σ (w i) * ∏ j, Y.ch σ (w j) ^ I j := by
    simp only [Finsupp.add_apply, pow_add, Finset.prod_mul_distrib]
    rw [mul_comm, Finset.prod_eq_single i (fun j _ hj => by simp [Finsupp.single_eq_of_ne hj]) (by simp)]
    simp
  rw [this, map_add, map_natCast, map_one]
  ring

theorem act_mem_Gp (B : LatticeWithFormBasis G m) (Y : Gal G B.H0) (H : Subgroup Y.Γ) {σ : Y.Γ} (hσ : σ ∈ H) {u : PS m G.CC}
    (hu : u ∈ GroupRingImage₂ B.β (Y.RestrictionKernelFixedSet H) Set.univ) : Y.act B.wt σ u ∈ GroupRingImage₂ B.β (Y.RestrictionKernelFixedSet H) Set.univ := by
  have : GroupRingImage₂ B.β (Y.RestrictionKernelFixedSet H) Set.univ ≤ (GroupRingImage₂ B.β (Y.RestrictionKernelFixedSet H) Set.univ).comap (galoisActRingHom Y B.wt σ) := by
    refine Subring.closure_le.2 ?_
    rintro x (⟨c, hc, rfl⟩ | ⟨a, -, rfl⟩)
    · change Y.act B.wt σ (C c) ∈ GroupRingImage₂ B.β (Y.RestrictionKernelFixedSet H) Set.univ
      rw [galois_act_C]
      exact Subring.subset_closure (Or.inl ⟨_, smul_mem_characterKernelFixedField Y H hσ hc, rfl⟩)
    · change Y.act B.wt σ (br B.β a) ∈ GroupRingImage₂ B.β (Y.RestrictionKernelFixedSet H) Set.univ
      rw [act_br_eq_br_ac]
      exact Subring.subset_closure (Or.inr ⟨_, trivial, rfl⟩)
  exact this hu

theorem br_mem_Gp (B : LatticeWithFormBasis G m) (F : Set G.CC) (a : Fin B.h → ℤ_[p]) : br B.β a ∈ GroupRingImage₂ B.β F Set.univ :=
  Subring.subset_closure (Or.inr ⟨_, trivial, rfl⟩)

theorem pderiv_of_mem_Gp (B : LatticeWithFormBasis G m) (Y : Gal G B.H0) (H : Subgroup Y.Γ) (i : Fin (m + 1)) {u : PS m G.CC}
    (hu : u ∈ GroupRingImage₂ B.β (Y.RestrictionKernelFixedSet H) Set.univ) : pderiv (R := G.CC) i u ∈ GroupRingImage₂ B.β (Y.RestrictionKernelFixedSet H) Set.univ := by
  induction hu using Subring.closure_induction with
  | mem x hx =>
    rcases hx with ⟨c, hc, rfl⟩ | ⟨a, -, rfl⟩
    · have : pderiv (R := G.CC) i (C c : PS m G.CC) = 0 := (pderiv (R := G.CC) i).map_algebraMap c
      rw [this]; exact zero_mem _
    · rw [br, pderiv_ex]
      exact mul_mem (Subring.subset_closure (Or.inl ⟨_, beta_F B Y H i a, rfl⟩)) (br_mem_Gp B _ a)
  | zero => rw [map_zero]; exact zero_mem _
  | one => rw [Derivation.map_one_eq_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | neg x _ hx => rw [map_neg]; exact neg_mem hx
  | mul x y hx' hy' hx hy =>
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact add_mem (mul_mem hx' hy) (mul_mem hy' hx)

end
end AbsoluteGrothendieck.LeafAlmostInvariantDescent.AlmostInvariantOrder
