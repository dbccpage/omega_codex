import Gln.ArtinConjecture.GaloisFields.Families.FamilyThroughPoint.UniqueFamily
import Gln.ArtinConjecture.GaloisFields.Families.AuxiliaryFamilies.Recognition
import Gln.ArtinConjecture.GaloisFields.Families.Nebentypus.LevelPart
import Gln.ArtinConjecture.GaloisFields.Families.GaloisAction.PlacesBelow
import Gln.ArtinConjecture.GaloisFields.Families.Statements.IntermediateStatements
set_option autoImplicit false
open NumberField Filter Matrix Topology
open scoped Classical TensorProduct
noncomputable section
namespace ArtinGaloisProofs.f2_21xa
open ArtinGalois.Fam
open DworkFamily.St (Ql AbsGaloisRat Gal)
variable {B : Base} {D : Datum B} {c : Coef B} {H : Type}

theorem norm_unit_fin {u : (Ql B.p)ˣ} (h : IsOfFinOrder u) : ‖(u : Ql B.p)‖ = 1 := by
  obtain ⟨m, hm, hu⟩ := isOfFinOrder_iff_pow_eq_one.1 h
  have h1 : ‖(u : Ql B.p)‖ ^ m = 1 := by
    rw [← norm_pow, ← Units.val_pow_eq_pow_val, hu, Units.val_one, norm_one]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hm.ne').1 h1

theorem fin_apply {G : Type} [Monoid G] (μ : G →* (Ql B.p)ˣ) (h : IsOfFinOrder μ) (g : G) :
    IsOfFinOrder (μ g) := by
  obtain ⟨m, hm, hμ⟩ := isOfFinOrder_iff_pow_eq_one.1 h
  exact isOfFinOrder_iff_pow_eq_one.2 ⟨m, hm, DFunLike.congr_fun hμ g⟩

theorem norm_chi {χ : Arith D} (hμ : IsOfFinOrder χ.μ) (g : WeightGroup D × Dg D) :
    ‖(χ.μ g.1 : Ql B.p) * χ.δ g.2‖ = 1 := by
  rw [norm_mul, norm_unit_fin (fin_apply _ hμ g.1), norm_unit_fin (fin_apply _ χ.fδ g.2), one_mul]

set_option maxHeartbeats 800000 in
theorem lift_level {χ : Arith D} (hμ : IsOfFinOrder χ.μ) {f : WeightDiamondIwasawaAlgebra D c →+* Ql B.p} (hf : EvSr χ f)
    (U : OpenSubgroup (WeightGroup D × Dg D)) (v : ArtinSoluble.Iwasawa.Level c.O U) :
    ∃ w : WeightDiamondIwasawaAlgebra D c, ArtinSoluble.Iwasawa.proj U w = v ∧ ‖f w‖ ≤ 1 := by
  induction v using MonoidAlgebra.induction_linear with
  | zero => exact ⟨0, map_zero _, by rw [map_zero, norm_zero]; exact zero_le_one⟩
  | add v1 v2 h1 h2 =>
    obtain ⟨w1, e1, n1⟩ := h1
    obtain ⟨w2, e2, n2⟩ := h2
    refine ⟨w1 + w2, by rw [map_add, e1, e2], ?_⟩
    rw [map_add]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le n1 n2)
  | single q a =>
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    refine ⟨algebraMap c.O (WeightDiamondIwasawaAlgebra D c) a * ArtinSoluble.Iwasawa.of c.O g, ?_, ?_⟩
    · rw [map_mul, ArtinSoluble.Iwasawa.proj_algebraMap, ArtinSoluble.Iwasawa.proj_of, MonoidAlgebra.single_mul_single, mul_one,
        QuotientGroup.mk_one, one_mul]
    · rw [map_mul, hf.1 a, show f (ArtinSoluble.Iwasawa.of c.O g) = (χ.μ g.1 : Ql B.p) * χ.δ g.2 from hf.2.1 g, norm_mul,
        norm_chi hμ g, mul_one]
      exact (ArtinGaloisProofs.F8R_O.mem_Oof.1 a.2).2

theorem norm_le_one {χ : Arith D} (hμ : IsOfFinOrder χ.μ) {f : WeightDiamondIwasawaAlgebra D c →+* Ql B.p} (hf : EvSr χ f) (w : WeightDiamondIwasawaAlgebra D c) :
    ‖f w‖ ≤ 1 := by
  obtain ⟨U, hU⟩ := hf.2.2 0
  obtain ⟨w', hw', hn⟩ := lift_level hμ hf U (ArtinSoluble.Iwasawa.proj U w)
  have h0 : ArtinSoluble.Iwasawa.proj U (w - w') = 0 := by rw [map_sub]; exact sub_eq_zero.2 hw'.symm
  have h1 := hU _ h0
  rw [pow_zero] at h1
  calc ‖f w‖ = ‖f (w - w') + f w'‖ := by rw [map_sub, sub_add_cancel]
    _ ≤ max ‖f (w - w')‖ ‖f w'‖ := IsUltrametricDist.norm_add_le_max _ _
    _ ≤ 1 := max_le h1 hn

theorem sub_split (f : WeightDiamondIwasawaAlgebra D c →+* Ql B.p) (a b z : WeightDiamondIwasawaAlgebra D c) : f a - f b = f (a - b - z) + f z := by
  rw [← map_sub, ← map_add, sub_add_cancel]

theorem padicClosure_dist_eq_norm (u v : Ql B.p) : dist u v = ‖u - v‖ := dist_eq_norm _ _

theorem norm_split (f : WeightDiamondIwasawaAlgebra D c →+* Ql B.p) (a b w : WeightDiamondIwasawaAlgebra D c) (k : ℕ) :
    ‖f a - f b‖ = ‖f (a - b - w * (B.p : WeightDiamondIwasawaAlgebra D c) ^ k) + f (w * (B.p : WeightDiamondIwasawaAlgebra D c) ^ k)‖ := by
  rw [sub_split f a b (w * (B.p : WeightDiamondIwasawaAlgebra D c) ^ k)]

theorem fin_step (f : WeightDiamondIwasawaAlgebra D c →+* Ql B.p) (a b w : WeightDiamondIwasawaAlgebra D c) (k : ℕ) (ε : ℝ)
    (h1 : ‖f (a - b - w * (B.p : WeightDiamondIwasawaAlgebra D c) ^ k)‖ ≤ ((B.p : ℝ)⁻¹) ^ k) (h2 : ‖f (w * (B.p : WeightDiamondIwasawaAlgebra D c) ^ k)‖ ≤ ((B.p : ℝ)⁻¹) ^ k)
    (hk : ((B.p : ℝ)⁻¹) ^ k < ε) : dist (f a) (f b) < ε := by
  rw [padicClosure_dist_eq_norm, norm_split f a b w k]
  exact lt_of_le_of_lt ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le h1 h2)) hk

set_option maxHeartbeats 800000 in
theorem tend {χ : Arith D} (hμ : IsOfFinOrder χ.μ) {f : WeightDiamondIwasawaAlgebra D c →+* Ql B.p} (hf : EvSr χ f)
    {x : ℕ → WeightDiamondIwasawaAlgebra D c} {y : WeightDiamondIwasawaAlgebra D c} (h : IsIwasawaUltralimit B.p x y) :
    Tendsto (fun n => f (x n)) (hyperfilter ℕ : Filter ℕ) (𝓝 (f y)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hp1 : (B.p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : Nat.Prime B.p).one_lt)
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε hp1
  obtain ⟨U, hU⟩ := hf.2.2 k
  filter_upwards [h U k] with n hn
  obtain ⟨u, hu⟩ := Ideal.mem_span_singleton'.1 hn
  obtain ⟨w, hw, hwn⟩ := lift_level hμ hf U u
  have h0 : ArtinSoluble.Iwasawa.proj U (x n - y - w * (B.p : WeightDiamondIwasawaAlgebra D c) ^ k) = 0 := by
    rw [map_sub]
    exact sub_eq_zero.2 (by rw [map_mul, map_pow, map_natCast, hw]; exact hu.symm)
  have h1 := hU _ h0
  have h2 : ‖f (w * (B.p : WeightDiamondIwasawaAlgebra D c) ^ k)‖ ≤ ((B.p : ℝ)⁻¹) ^ k := by
    rw [map_mul, map_pow, map_natCast, norm_mul, norm_pow, ArtinGaloisProofs.F8R_O.norm_p]
    exact mul_le_of_le_one_left (by positivity) hwn
  exact fin_step f (x n) y w k ε h1 h2 hk

end ArtinGaloisProofs.f2_21xa
