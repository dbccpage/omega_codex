import Gln.ArtinConjecture.GaloisFields.Families.ArithmeticPoints.UnitBall
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain Filter Polynomial Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.HeckePointsOverArithmetic
open ArtinGalois.Fam ArtinGalois.Fam.HeckePolysInterpolate ArtinGalois.Fam.HeckePointsOverArithmetic
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal IsFrob)

variable {B : Base}

theorem norm_one_of {u : Ql B.p} {r : ℝ} (hr : r < 1) (h : ‖u - 1‖ ≤ r) : ‖u‖ = 1 := by
  have h1 : ‖(1 : Ql B.p)‖ ≠ ‖u - 1‖ := by rw [norm_one]; linarith
  have := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm h1
  rw [add_sub_cancel, norm_one] at this
  rw [this]; exact max_eq_left (by linarith)

def ballSub {G : Type} [CommGroup G] [TopologicalSpace G] (μ : G →* (Ql B.p)ˣ)
    (hμ : Continuous fun g => (μ g : Ql B.p)) (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1) : OpenSubgroup G where
  carrier := {g | ‖(μ g : Ql B.p) - 1‖ ≤ r}
  mul_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq, map_mul, Units.val_mul] at ha hb ⊢
    have e : (μ a : Ql B.p) * μ b - 1 = μ a * (μ b - 1) + (μ a - 1) := by ring
    rw [e]
    refine (ArtinGaloisProofs.AnchorFamilyExistence.um _ _).trans (max_le ?_ ha)
    rw [norm_mul, norm_one_of hr1 ha, one_mul]; exact hb
  one_mem' := by simp only [Set.mem_ofPred_eq, map_one, Units.val_one, sub_self, norm_zero]; exact hr0.le
  inv_mem' := by
    intro a ha
    simp only [Set.mem_ofPred_eq, map_inv] at ha ⊢
    have hn := norm_one_of hr1 ha
    have hne : (μ a : Ql B.p) ≠ 0 := (μ a).ne_zero
    have e : ((μ a)⁻¹ : (Ql B.p)ˣ).val - 1 = ((μ a : Ql B.p))⁻¹ * (1 - μ a) := by
      rw [Units.val_inv_eq_inv_val]; field_simp
    rw [e, norm_mul, norm_inv, hn, inv_one, one_mul, norm_sub_rev]; exact ha
  isOpen' := by
    have : {g | ‖(μ g : Ql B.p) - 1‖ ≤ r} = (fun g => (μ g : Ql B.p)) ⁻¹' Metric.closedBall 1 r := by
      ext g; simp [dist_eq_norm]
    show IsOpen {g | ‖(μ g : Ql B.p) - 1‖ ≤ r}
    rw [this]
    exact (IsUltrametricDist.isOpen_closedBall _ hr0.ne').preimage hμ

theorem cont_of (c : Coef B) (hO : CoefficientRingProperties) {G : Type} [CommGroup G] [TopologicalSpace G] [ArtinSoluble.IsFiniteZpModule B.p G]
    (ev : ArtinSoluble.Iwasawa c.O G →+* Ql B.p) (h1 : ∀ o : c.O, ev (algebraMap c.O _ o) = o)
    (μ : G →* (Ql B.p)ˣ) (hμ : Continuous fun g => (μ g : Ql B.p)) (hg : ∀ g, ev (ArtinSoluble.Iwasawa.of c.O g) = μ g) :
    ∀ k : ℕ, ∃ U : OpenSubgroup G, ∀ x, ArtinSoluble.Iwasawa.proj U x = 0 → ‖ev x‖ ≤ ((B.p : ℝ)⁻¹) ^ k := by
  have := ArtinGaloisProofs.AnchorFamilyExistence.pComplete_coefficientRing c hO
  intro k
  have hp0 : (0 : ℝ) < (B.p : ℝ)⁻¹ := by have := B.h7; positivity
  have hp1 := ArtinGaloisProofs.AnchorFamilyExistence.inv_p_lt_one (B := B)
  set r := ((B.p : ℝ)⁻¹) ^ (k + 1)
  have hr0 : 0 < r := pow_pos hp0 _
  have hr1 : r < 1 := pow_lt_one₀ hp0.le hp1 (Nat.succ_ne_zero k)
  have hrk : r ≤ ((B.p : ℝ)⁻¹) ^ k := pow_le_pow_of_le_one hp0.le hp1.le (Nat.le_succ k)
  refine ⟨ballSub μ hμ r hr0 hr1, fun x hx => le_trans ?_ hrk⟩
  have hmem : x ∈ ArtinSoluble.Iwasawa.augIdeal c.O ((ballSub μ hμ r hr0 hr1 : OpenSubgroup G) : Set G) := by
    rw [← ArtinSoluble.Iwasawa.ker_proj]; exact hx
  clear hx
  induction hmem using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨g, hgU, rfl⟩ := hy
    rw [map_sub, map_one, hg]; exact hgU
  | zero => simp; exact hr0.le
  | add y z _ _ hy hz => rw [map_add]; exact (ArtinGaloisProofs.AnchorFamilyExistence.um _ _).trans (max_le hy hz)
  | smul a y _ hy =>
    rw [smul_eq_mul, map_mul, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (ev_le c hO ev h1 a)).trans hy

end ArtinGaloisProofs.HeckePointsOverArithmetic
