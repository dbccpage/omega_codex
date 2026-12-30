import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.PicardGaloisEquivariance.ClassTwist
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)
section G
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ}
  {M : GaussModel b F} {k : FinitePadicSubfield l} {r : ℕ} {D : PolarGapData r (IntegerSubring₃ k)} {K : Type} [NormedCommRing K] {τ : Au l → ConstantPreservingAut₃ Ω F}
  {C : PolarGapLaurentChart D ℂ_[l] K}

def DiscPointUnitGroup (C : PolarGapLaurentChart D ℂ_[l] K) : Subgroup Kˣ := Subgroup.closure {u | ∃ j y, ‖y‖ < 1 ∧ (u : K) = C.pt j y}

theorem exists_unit_class_push_eq_twist (hN1 : N1) (X : ModelInDiscsAtInfinity M τ C) (σ : Au l) (hσ : IsIsometryFixingField k σ) (x : Pic Ω F) (hx : x ∈ M.SameDiscClasses) :
    ∃ u : Kˣ, u ∈ DiscPointUnitGroup C ∧ U1 (u : K) ∧ X.io ⟨x, hx⟩ = C.toCe.cl u ∧
      ∃ h : Pic.push (τ σ) x ∈ M.SameDiscClasses, X.io ⟨_, h⟩ = C.toCe.cl (CoeffTwist C.toLr σ u) := by
  have hc := X.cls.2
  have hN := hN1 K C.toCe
  have hcl : ∀ u v : K, IsUnit u → IsUnit v → C.toCe.cl (u * v) = C.toCe.cl u + C.toCe.cl v :=
    fun u v hu hv => (hN.2.1 u v hu hv).1
  have hcl1 : C.toCe.cl (1 : K) = 0 := by
    have h := hcl 1 1 isUnit_one isUnit_one
    rw [mul_one] at h
    exact add_left_cancel (h.symm.trans (add_zero _).symm)
  have htw1 := coeffTwist_one C.toLr σ hσ.1
  have htwm := coeffTwist_mul C.toLr σ hσ.1
  have htwu : ∀ u : K, IsUnit u → IsUnit (CoeffTwist C.toLr σ u) := fun u hu => by
    obtain ⟨v, hv⟩ := hu.exists_right_inv
    exact isUnit_iff_exists_inv.2 ⟨CoeffTwist C.toLr σ v, by rw [← htwm, hv, htw1]⟩
  suffices key : ∀ x (h' : x ∈ AddSubgroup.closure {x | ∃ j z, ‖b.j z‖ < 1 ∧ x = df (X.Q j z) (X.Q j 0)}),
      ∀ hx : x ∈ M.SameDiscClasses, ∃ u : Kˣ, u ∈ DiscPointUnitGroup C ∧ U1 (u : K) ∧ X.io ⟨x, hx⟩ = C.toCe.cl u ∧
        ∃ h : Pic.push (τ σ) x ∈ M.SameDiscClasses, X.io ⟨_, h⟩ = C.toCe.cl (CoeffTwist C.toLr σ u) from key x (hc ▸ hx) hx
  intro x h'
  induction h' using AddSubgroup.closure_induction with
  | mem y hy0 =>
    intro hy
    obtain ⟨j, z, hz, rfl⟩ := hy0
    obtain ⟨z', h1, h2⟩ := X.pl.1.1.cst σ hσ z
    have hz1 : ‖b.j z'‖ < 1 := by rw [h2, hσ.1]; exact hz
    have hpush : Pic.push (τ σ) (df (X.Q j z) (X.Q j 0)) = df (X.Q j z') (X.Q j 0) := by
      rw [pic_push_df, push_discPlace_eq X σ hσ j z z' hz h1 h2,
        push_discPlace_eq X σ hσ j 0 0 (by simp) (by simp) (by simp)]
    have hmem : df (X.Q j z') (X.Q j 0) ∈ M.SameDiscClasses := hc ▸ AddSubgroup.subset_closure ⟨j, z', hz1, rfl⟩
    obtain ⟨v, -, huv, -⟩ := hN.1 _ (laurent_point_isOneUnit_of_norm_lt_one C.toLr j _ hz)
    have hU : IsUnit (C.pt j (b.j z)) := isUnit_iff_exists_inv.2 ⟨v, huv⟩
    refine ⟨hU.unit, Subgroup.subset_closure ⟨j, b.j z, hz, hU.unit_spec⟩, by rw [hU.unit_spec]; exact laurent_point_isOneUnit_of_norm_lt_one C.toLr j _ hz,
      by rw [hU.unit_spec]; exact (X.pt j z hz).2.2.2 hy, by rw [hpush]; exact hmem, ?_⟩
    rw [show (⟨_, _⟩ : M.SameDiscClasses) = ⟨_, hmem⟩ from Subtype.ext hpush, (X.pt j z' hz1).2.2.2 hmem, hU.unit_spec]
    erw [coeffTwist_pt C.toLr σ hσ.1, h2]
  | zero =>
    intro h0
    refine ⟨1, Subgroup.one_mem _, by simp [U1], ?_, by rw [map_zero]; exact zero_mem _, ?_⟩
    · rw [show (⟨0, h0⟩ : M.SameDiscClasses) = 0 from rfl, map_zero, Units.val_one, hcl1]
    · rw [show (⟨_, _⟩ : M.SameDiscClasses) = 0 from Subtype.ext (map_zero _), map_zero, Units.val_one, htw1, hcl1]
  | add x y hx hy ihx ihy =>
    intro hxy
    obtain ⟨u1, hg1, hu1, he1, hp1, hq1⟩ := ihx (hc ▸ hx)
    obtain ⟨u2, hg2, hu2, he2, hp2, hq2⟩ := ihy (hc ▸ hy)
    refine ⟨u1 * u2, mul_mem hg1 hg2, by rw [Units.val_mul]; exact principalUnit_mul₂ C.toCe _ _ hu1 hu2, ?_,
      by rw [map_add]; exact add_mem hp1 hp2, ?_⟩
    · rw [show (⟨x + y, hxy⟩ : M.SameDiscClasses) = ⟨x, hc ▸ hx⟩ + ⟨y, hc ▸ hy⟩ from rfl, map_add, he1, he2, Units.val_mul,
        hcl _ _ u1.isUnit u2.isUnit]
    · rw [show (⟨_, _⟩ : M.SameDiscClasses) = ⟨_, hp1⟩ + ⟨_, hp2⟩ from Subtype.ext (map_add _ _ _), map_add, hq1, hq2, Units.val_mul,
        htwm, hcl _ _ (htwu _ u1.isUnit) (htwu _ u2.isUnit)]
  | neg x hx ihx =>
    intro hnx
    obtain ⟨u, hg, hu, he, hp, hq⟩ := ihx (hc ▸ hx)
    obtain ⟨v, hv1, huv, -⟩ := hN.1 _ hu
    have hvu : (↑u⁻¹ : K) = v := by
      calc (↑u⁻¹ : K) = ↑u⁻¹ * (↑u * v) := by rw [huv, mul_one]
        _ = v := by rw [← mul_assoc, Units.inv_mul, one_mul]
    have hinv : (↑u⁻¹ : K) * ↑u = 1 := Units.inv_mul u
    have hclv : C.toCe.cl (↑u⁻¹ : K) = -C.toCe.cl (u : K) := by
      rw [eq_neg_iff_add_eq_zero, ← hcl _ _ u⁻¹.isUnit u.isUnit, hinv, hcl1]
    have htv : CoeffTwist C.toLr σ (↑u⁻¹ : K) * CoeffTwist C.toLr σ (u : K) = 1 := by rw [← htwm, hinv, htw1]
    have hclv' : C.toCe.cl (CoeffTwist C.toLr σ (↑u⁻¹ : K)) = -C.toCe.cl (CoeffTwist C.toLr σ (u : K)) := by
      rw [eq_neg_iff_add_eq_zero, ← hcl _ _ (htwu _ u⁻¹.isUnit) (htwu _ u.isUnit), htv, hcl1]
    refine ⟨u⁻¹, inv_mem hg, by rw [hvu]; exact lt_of_le_of_lt hv1 hu, ?_, by rw [map_neg]; exact neg_mem hp, ?_⟩
    · rw [show (⟨-x, hnx⟩ : M.SameDiscClasses) = -⟨x, hc ▸ hx⟩ from rfl, map_neg, he, hclv]
    · rw [show (⟨_, _⟩ : M.SameDiscClasses) = -⟨_, hp⟩ from Subtype.ext (map_neg _ _), map_neg, hq, hclv']
end G
end PadicSections.G.LocalCurveModels
