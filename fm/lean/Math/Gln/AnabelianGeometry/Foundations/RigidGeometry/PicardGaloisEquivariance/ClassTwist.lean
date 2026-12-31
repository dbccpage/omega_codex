import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.PicardGaloisEquivariance.PlacePushforward
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)
section Pl
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ}
  {M : GaussModel b F} {k : FinitePadicSubfield l} {r : ℕ} {D : PolarGapData r (IntegerSubring₃ k)} {K : Type} [NormedCommRing K] {τ : Au l → ConstantPreservingAut₃ Ω F}
  {C : PolarGapLaurentChart D ℂ_[l] K}

theorem principalUnit_mul₂ (C : Ce K) (u v : K) (hu : U1 u) (hv : U1 v) : U1 (u * v) := by
  have := C.um.1
  have h1 : ‖(1 : K)‖ ≤ 1 := C.um.2.2.1
  have hvn : ‖v‖ ≤ 1 := by
    have := IsUltrametricDist.norm_add_le_max (v - 1) 1
    rw [sub_add_cancel] at this
    exact this.trans (max_le hv.le h1)
  unfold U1 at *
  have e : u * v - 1 = (u - 1) * v + (v - 1) := by ring
  rw [e]
  refine lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt ?_ hv)
  exact lt_of_le_of_lt (norm_mul_le _ _) (mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) hu hvn)

theorem exists_unit_io_push_eq_cl_coeffTwist (hN1 : N1) (X : ModelInDiscsAtInfinity M τ C) (σ : Au l) (hσ : IsIsometryFixingField k σ) (x : Pic Ω F) (hx : x ∈ M.SameDiscClasses) :
    ∃ u : K, U1 u ∧ IsUnit u ∧ X.io ⟨x, hx⟩ = C.toCe.cl u ∧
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
  have hinv : ∀ u : K, U1 u → ∃ v : K, U1 v ∧ u * v = 1 := fun u hu => by
    obtain ⟨v, hv1, huv, -⟩ := hN.1 u hu
    exact ⟨v, lt_of_le_of_lt hv1 hu, huv⟩
  suffices key : ∀ x (h' : x ∈ AddSubgroup.closure {x | ∃ j z, ‖b.j z‖ < 1 ∧ x = df (X.Q j z) (X.Q j 0)}),
      ∀ hx : x ∈ M.SameDiscClasses, ∃ u : K, U1 u ∧ IsUnit u ∧ X.io ⟨x, hx⟩ = C.toCe.cl u ∧
        ∃ h : Pic.push (τ σ) x ∈ M.SameDiscClasses, X.io ⟨_, h⟩ = C.toCe.cl (CoeffTwist C.toLr σ u) from key x (hc ▸ hx) hx
  intro x h'
  induction h' using AddSubgroup.closure_induction with
  | mem y hy0 =>
    intro hy
    obtain ⟨j, z, hz, rfl⟩ := hy0
    obtain ⟨z', h1, h2⟩ := X.pl.1.1.cst σ hσ z
    have hz1 : ‖b.j z'‖ < 1 := by rw [h2, hσ.1]; exact hz
    have hp1 := push_discPlace_eq X σ hσ j z z' hz h1 h2
    have hp0 := push_discPlace_eq X σ hσ j 0 0 (by simp) (by simp) (by simp)
    have hpush : Pic.push (τ σ) (df (X.Q j z) (X.Q j 0)) = df (X.Q j z') (X.Q j 0) := by
      rw [pic_push_df, hp1, hp0]
    have hmem : df (X.Q j z') (X.Q j 0) ∈ M.SameDiscClasses := hc ▸ AddSubgroup.subset_closure ⟨j, z', hz1, rfl⟩
    obtain ⟨v, -, huv⟩ := hinv _ (laurent_point_isOneUnit_of_norm_lt_one C.toLr j _ hz)
    refine ⟨C.pt j (b.j z), laurent_point_isOneUnit_of_norm_lt_one C.toLr j _ hz, isUnit_iff_exists_inv.2 ⟨v, huv⟩, (X.pt j z hz).2.2.2 hy,
      by rw [hpush]; exact hmem, ?_⟩
    rw [show (⟨_, _⟩ : M.SameDiscClasses) = ⟨_, hmem⟩ from Subtype.ext hpush, (X.pt j z' hz1).2.2.2 hmem]
    erw [coeffTwist_pt C.toLr σ hσ.1, h2]
  | zero =>
    intro h0
    refine ⟨1, by simp [U1], isUnit_one, ?_, by rw [map_zero]; exact zero_mem _, ?_⟩
    · rw [show (⟨0, h0⟩ : M.SameDiscClasses) = 0 from rfl, map_zero, hcl1]
    · rw [show (⟨_, _⟩ : M.SameDiscClasses) = 0 from Subtype.ext (map_zero _), map_zero, htw1, hcl1]
  | add x y hx hy ihx ihy =>
    intro hxy
    obtain ⟨u1, hu1, hU1, he1, hp1, hq1⟩ := ihx (hc ▸ hx)
    obtain ⟨u2, hu2, hU2, he2, hp2, hq2⟩ := ihy (hc ▸ hy)
    refine ⟨u1 * u2, principalUnit_mul₂ C.toCe _ _ hu1 hu2, hU1.mul hU2, ?_, by rw [map_add]; exact add_mem hp1 hp2, ?_⟩
    · rw [show (⟨x + y, hxy⟩ : M.SameDiscClasses) = ⟨x, hc ▸ hx⟩ + ⟨y, hc ▸ hy⟩ from rfl, map_add, he1, he2, hcl _ _ hU1 hU2]
    · rw [show (⟨_, _⟩ : M.SameDiscClasses) = ⟨_, hp1⟩ + ⟨_, hp2⟩ from Subtype.ext (map_add _ _ _), map_add, hq1, hq2, htwm,
        hcl _ _ (htwu _ hU1) (htwu _ hU2)]
  | neg x hx ihx =>
    intro hnx
    obtain ⟨u, hu, hU, he, hp, hq⟩ := ihx (hc ▸ hx)
    obtain ⟨v, hv, huv⟩ := hinv u hu
    have hV : IsUnit v := isUnit_iff_exists_inv.2 ⟨u, by rw [mul_comm]; exact huv⟩
    have hclv : C.toCe.cl v = -C.toCe.cl u := by
      rw [eq_neg_iff_add_eq_zero, add_comm, ← hcl _ _ hU hV, huv, hcl1]
    have htv : CoeffTwist C.toLr σ u * CoeffTwist C.toLr σ v = 1 := by rw [← htwm, huv, htw1]
    have hclv' : C.toCe.cl (CoeffTwist C.toLr σ v) = -C.toCe.cl (CoeffTwist C.toLr σ u) := by
      rw [eq_neg_iff_add_eq_zero, add_comm, ← hcl _ _ (htwu _ hU) (htwu _ hV), htv, hcl1]
    refine ⟨v, hv, hV, ?_, by rw [map_neg]; exact neg_mem hp, ?_⟩
    · rw [show (⟨-x, hnx⟩ : M.SameDiscClasses) = -⟨x, hc ▸ hx⟩ from rfl, map_neg, he, hclv]
    · rw [show (⟨_, _⟩ : M.SameDiscClasses) = -⟨_, hp⟩ from Subtype.ext (map_neg _ _), map_neg, hq, hclv']
end Pl
end PadicSections.G.LocalCurveModels
