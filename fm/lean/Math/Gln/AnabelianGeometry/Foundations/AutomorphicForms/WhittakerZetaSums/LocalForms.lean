import Mathlib
import Gln.AnabelianGeometry.Foundations.AutomorphicForms.WhittakerZetaSums.ExpansionStatement
import Gln.AnabelianGeometry.Foundations.Curves.Curves.HyperellipticRiemannRoch.Spaces

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

variable {l : ℕ} [Fact l.Prime] {ka K : Type} [Field ka] [Field K] [Algebra ka K]

theorem exists_residue_eq_and_resLift_eq (v : B.HPlace ka K) (r : PlaceResidueField ka K v) :
    ∃ c : v.1, IsLocalRing.residue v.1 c = r ∧ resLift v r = (c : K) :=
  ⟨_, (IsLocalRing.residue_surjective r).choose_spec, rfl⟩

theorem valuation_resLift_unit (v : B.HPlace ka K) (r : (PlaceResidueField ka K v)ˣ) :
    v.1.valuation (resLift v (r : PlaceResidueField ka K v)) = 1 := by
  obtain ⟨c, hc, he⟩ := exists_residue_eq_and_resLift_eq v (r : PlaceResidueField ka K v)
  rw [he]
  have hcu : IsUnit c := by
    rw [← IsLocalRing.notMem_maximalIdeal]
    intro hc0
    have := (IsLocalRing.residue_eq_zero_iff c).2 hc0
    rw [hc] at this
    exact r.ne_zero this
  exact (v.1.valuation_eq_one_iff c).1 hcu

theorem max_of_res (v : B.HPlace ka K) (a : v.1) (h : IsLocalRing.residue v.1 a = 0) :
    v.1.valuation (a : K) < 1 :=
  (v.1.valuation_lt_one_iff a).1 ((IsLocalRing.residue_eq_zero_iff a).1 h)

theorem valuation_resLift_residue_sub_lt_one (v : B.HPlace ka K) (x : v.1) :
    v.1.valuation (resLift v (IsLocalRing.residue v.1 x) - (x : K)) < 1 := by
  obtain ⟨c, hc, he⟩ := exists_residue_eq_and_resLift_eq v (IsLocalRing.residue v.1 x)
  rw [he]
  exact max_of_res v (c - x) (by rw [map_sub, hc, sub_self])

theorem valuation_resLift_add_sub_lt_one (v : B.HPlace ka K) (a b : PlaceResidueField ka K v) :
    v.1.valuation (resLift v (a + b) - resLift v a - resLift v b) < 1 := by
  obtain ⟨c, hc, he⟩ := exists_residue_eq_and_resLift_eq v (a + b)
  obtain ⟨ca, hca, hea⟩ := exists_residue_eq_and_resLift_eq v a
  obtain ⟨cb, hcb, heb⟩ := exists_residue_eq_and_resLift_eq v b
  rw [he, hea, heb]
  exact max_of_res v (c - ca - cb) (by rw [map_sub, map_sub, hc, hca, hcb]; ring)

theorem valuation_resLift_mul_sub_lt_one (v : B.HPlace ka K) (a b : PlaceResidueField ka K v) :
    v.1.valuation (resLift v (a * b) - resLift v a * resLift v b) < 1 := by
  obtain ⟨c, hc, he⟩ := exists_residue_eq_and_resLift_eq v (a * b)
  obtain ⟨ca, hca, hea⟩ := exists_residue_eq_and_resLift_eq v a
  obtain ⟨cb, hcb, heb⟩ := exists_residue_eq_and_resLift_eq v b
  rw [he, hea, heb]
  exact max_of_res v (c - ca * cb) (by rw [map_sub, map_mul, hc, hca, hcb]; ring)

theorem update_zero_add_place (v : B.HPlace ka K) (x y : K) :
    Function.update (0 : B.HPlace ka K → K) v (x + y) =
      Function.update (0 : B.HPlace ka K → K) v x + Function.update (0 : B.HPlace ka K → K) v y := by
  funext w
  by_cases h : w = v
  · subst h; simp
  · simp [Function.update_of_ne h]

theorem om_update_eq_zero_of_mem_maximalIdeal (d : AD l ka K) (hok : d.IsAdmissibleWhittakerData) (v : B.HPlace ka K) (z : K)
    (hz : v.1.valuation z < 1) :
    d.om (Function.update 0 v ((d.pi v : K) ^ (-(d.K0 v) - 1) * z)) = 0 := by
  obtain ⟨-, -, -, -, -, -, hW, -, hpi, -⟩ := hok
  obtain ⟨-, -, -, -, -, hkill, -, -⟩ := hW
  apply (hkill d.K0).2 le_rfl
  intro w t ht
  by_cases hw : w = v
  · subst hw
    simp only [Function.update_self]
    rw [map_mul, map_zpow₀, PadicSections.K.RiemannRochSubspace₂.unif_val_eq w (hpi w) ht]
    have hz' : w.1.valuation z ≤ w.1.valuation t := ht.2 z hz
    have hne := B.Voc_unif_ne_zero w ht
    calc w.1.valuation t ^ (-(d.K0 w) - 1) * w.1.valuation z
        ≤ w.1.valuation t ^ (-(d.K0 w) - 1) * w.1.valuation t := mul_le_mul' le_rfl hz'
      _ = w.1.valuation t ^ (-(d.K0 w)) := by
        rw [← zpow_add_one₀ hne]; congr 1; ring
  · simp [Function.update_of_ne hw]

theorem locF_add₂ (om : (B.HPlace ka K → K) →ₗ[ka] ka) (pi : B.HPlace ka K → Kˣ)
    (K0 : B.HDiv ka K) (v : B.HPlace ka K) (x y : K) :
    weilDifferentialLocalForm om pi K0 v (x + y) = weilDifferentialLocalForm om pi K0 v x + weilDifferentialLocalForm om pi K0 v y := by
  unfold weilDifferentialLocalForm; rw [mul_add, update_zero_add_place, map_add]

end FunctionFieldLFunctionRoots
end G
end PadicSections
