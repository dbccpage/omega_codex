import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MetabelianJets.Holonomy.Statements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.EulerOperator.GaussPointLeaf

namespace AbsoluteGrothendieck.TM.HolonomyTower.HolonomyLevels
open AbsoluteGrothendieck.HolonomyTower
open AbsoluteGrothendieck.T0 AbsoluteGrothendieck.L0 AbsoluteGrothendieck.HolonomyTower AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem form_smul_left₅ {h : ℕ} (t : ℂ_[p]) (c : Fin h → ℂ_[p]) (a : Fin h → ℤ_[p]) :
    form (t • c) a = t * form c a := by
  simp only [form, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem form_add_right₃ {h : ℕ} (c : Fin h → ℂ_[p]) (a b : Fin h → ℤ_[p]) :
    form c (a + b) = form c a + form c b := by
  simp only [form, Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]

theorem form_zero_left₃ {h : ℕ} (a : Fin h → ℤ_[p]) : form (0 : Fin h → ℂ_[p]) a = 0 := by
  simp [form]

theorem weight_one_natCast_smul (M : Dat p) {c : Fin M.h → ℂ_[p]} (hc : WtF p M.act 1 c) (t : ℕ) :
    WtF p M.act 1 ((t : ℂ_[p]) • c) := by
  obtain ⟨H, hH, hle, hs⟩ := hc
  refine ⟨H, hH, hle, fun σ hσ a => ?_⟩
  rw [form_smul_left₅, form_smul_left₅, hs σ hσ a]
  have h1 := smul_mul' (σ : padicAbsGaloisGroup p) (t : ℂ_[p]) (form c a)
  have h2 : (σ : padicAbsGaloisGroup p) • (t : ℂ_[p]) = t := map_natCast (MulSemiringAction.toRingHom _ ℂ_[p] (σ : padicAbsGaloisGroup p)) t
  erw [h1, h2]
  rw [mul_left_comm]
  rfl

variable (M : Dat p) {g : ℕ}

theorem isPt_of_natCast_smul_of_linearIndependent {c : Fin g → Fin M.h → ℂ_[p]} (hw : ∀ l, WtF p M.act 1 (c l)) (hli : LinearIndependent ℂ_[p] c)
    (d : Fin g → Fin M.h → ℂ_[p]) (hd : ∀ l, ∃ t : ℕ, d l = (t : ℂ_[p]) • c l) (hne : d ≠ 0) :
    M.IsPt d Fin.elim0 Fin.elim0 := by
  choose t ht using hd
  refine ⟨hne, fun l => by rw [ht l]; exact weight_one_natCast_smul M (hw l) (t l), fun i => i.elim0, ?_⟩
  have htn : ∀ k : {k // d k ≠ 0}, (t k : ℂ_[p]) ≠ 0 := fun k h0 => k.2 (by rw [ht k, h0, zero_smul])
  have h1 : LinearIndependent ℂ_[p] (fun k : {k // d k ≠ 0} => d k) := by
    have h2 := (hli.comp (Subtype.val : {k // d k ≠ 0} → Fin g) Subtype.val_injective).units_smul
      (fun k => Units.mk0 _ (htn k))
    convert h2 using 1
    funext k
    simp [ht k, Units.smul_def]
  have h3 : (Sum.elim (fun k : {k // d k ≠ 0} => d k) (Fin.elim0 : Fin 0 → Fin M.h → ℂ_[p])) =
      (fun k : {k // d k ≠ 0} => d k) ∘ (Equiv.sumEmpty _ (Fin 0)) := by
    funext x
    cases x with
    | inl k => rfl
    | inr i => exact i.elim0
  rw [h3]
  exact h1.comp _ (Equiv.injective _)

section Near
variable {CC : Type} [NontriviallyNormedField CC] {h : ℕ} {β : (Fin h → ℤ_[p]) → CC}

theorem thickLeaves_near_mono {μ μ' : ℝ} {x x' : CC} (hμ : μ ≤ μ') (hn : T0.Near β μ x x') : T0.Near β μ' x x' := by
  obtain ⟨a, ha⟩ := hn
  exact ⟨a, ha.trans hμ⟩

variable (hb : ∀ a b, β (a + b) = β a + β b)
include hb

theorem additive_form_map_neg (a : Fin h → ℤ_[p]) : β (-a) = -β a := by
  have h0 : β 0 = 0 := by
    have := hb 0 0
    simp only [add_zero] at this
    exact left_eq_add.1 this
  have := hb a (-a)
  rw [add_neg_cancel, h0] at this
  exact (neg_eq_of_add_eq_zero_right this.symm).symm

theorem thickLeaves_near_symm {μ : ℝ} {x x' : CC} (hn : T0.Near β μ x x') : T0.Near β μ x' x := by
  obtain ⟨a, ha⟩ := hn
  refine ⟨-a, ?_⟩
  rw [additive_form_map_neg hb, show x - x' - -β a = -(x' - x - β a) by ring, norm_neg]
  exact ha

theorem thickLeaves_near_trans [IsUltrametricDist CC] {μ : ℝ} {x y z : CC} (h1 : T0.Near β μ x y)
    (h2 : T0.Near β μ y z) : T0.Near β μ x z := by
  obtain ⟨a, ha⟩ := h1
  obtain ⟨b, hb'⟩ := h2
  refine ⟨a + b, ?_⟩
  rw [hb, show z - x - (β a + β b) = (z - y - β b) + (y - x - β a) by ring]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hb' ha)
end Near

theorem lineForm_add (G : GaussField₂ p g) (c : Fin g → Fin M.h → ℂ_[p]) (a b : Fin M.h → ℤ_[p]) :
    M.bt G c (Fin.elim0 : Fin 0 → Fin M.h → ℂ_[p]) 0 (a + b) =
      M.bt G c (Fin.elim0 : Fin 0 → Fin M.h → ℂ_[p]) 0 a + M.bt G c Fin.elim0 0 b := by
  simp only [AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf.pointForm_zero, form_add_right₃, map_add, mul_add, Finset.sum_add_distrib]

theorem exists_good_radius_ge (hS : T0.ThickLeafTheorem p) (hL : M.L1) (G : GaussField₂ p g) {c : Fin g → Fin M.h → ℂ_[p]}
    (hP : M.IsPt c Fin.elim0 Fin.elim0) {μ : ℝ} (hμ : 0 < μ) :
    ∀ r0 : ℝ, ∃ r, r0 ≤ r 0 ∧ (M.ln G c).Good μ r := by
  obtain ⟨Γ, δ, -, hr⟩ := hS M g 0 G c Fin.elim0 Fin.elim0 hL hP μ 1 hμ one_pos
  intro r0
  obtain ⟨r, hr0, hG, hA⟩ := hr (max r0 μ⁻¹)
  refine ⟨Fin.cons r fun i => δ i * r, (le_max_left _ _).trans hr0, hG, ?_, fun i => i.elim0, Γ, hA⟩
  have : μ⁻¹ ≤ r := (le_max_right _ _).trans hr0
  show 1 ≤ μ * r
  calc (1 : ℝ) = μ * μ⁻¹ := (mul_inv_cancel₀ hμ.ne').symm
    _ ≤ μ * r := mul_le_mul_of_nonneg_left this hμ.le

end
end AbsoluteGrothendieck.TM.HolonomyTower.HolonomyLevels
