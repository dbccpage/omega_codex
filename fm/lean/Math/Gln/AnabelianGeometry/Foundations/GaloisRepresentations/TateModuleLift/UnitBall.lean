import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurveModels.Part08
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)

theorem norm_single_single_neg_one_le {r : ℕ} {S : Type} [NormedCommRing S] (j : Fin (r + 1)) (z : S) (j' : Fin (r + 1)) (i : ℤ) :
    ‖(Pi.single j (Pi.single (-1 : ℤ) z) : LaurentCoefficientFamily r S) j' i‖ ≤ ‖z‖ := by
  rw [Pi.single_apply]
  split_ifs with h
  · subst h
    rw [Pi.single_apply]
    split_ifs <;> simp
  · simp

theorem laurent_point_isOneUnit_of_norm_lt_one {r : ℕ} {S K : Type} [NormedCommRing S] [NormedCommRing K] (L : Lr r S K) (j : Fin (r + 1)) (z : S)
    (hz : ‖z‖ < 1) : U1 (L.pt j z) := by
  have hex : ∃ x, L.co x = (Pi.single j (Pi.single (-1 : ℤ) z) : LaurentCoefficientFamily r S) := by
    rw [L.rg]
    refine ⟨⟨‖z‖, fun j' i => norm_single_single_neg_one_le j z j' i⟩, fun j' => ?_⟩
    refine tendsto_const_nhds.congr' ?_
    refine Filter.eventually_atBot.2 ⟨-2, fun i hi => ?_⟩
    rw [Pi.single_apply]
    split_ifs with h
    · subst h
      rw [Pi.single_apply, if_neg (by omega)]
    · rfl
  have hof : L.co (L.of (Pi.single j (Pi.single (-1 : ℤ) z))) = (Pi.single j (Pi.single (-1 : ℤ) z) : LaurentCoefficientFamily r S) :=
    epsilon_spec hex
  have hle : ‖L.of (Pi.single j (Pi.single (-1 : ℤ) z))‖ ≤ ‖z‖ := by
    rw [L.nr _ _ (norm_nonneg _)]
    intro j' i
    rw [hof]
    exact norm_single_single_neg_one_le j z j' i
  unfold U1 Lr.pt
  rw [sub_sub_cancel_left, norm_neg]
  exact lt_of_le_of_lt hle hz

theorem class_point_mem_filtration_one_of_norm_lt_one {r : ℕ} {O : Type} [NormedCommRing O] {D : PolarGapData r O} {S K : Type} [NormedCommRing S] [NormedCommRing K]
    (C : PolarGapLaurentChart D S K) (j : Fin (r + 1)) (z : S) (hz : ‖z‖ < 1) : C.toCe.cl (C.pt j z) ∈ C.toCe.G 1 :=
  AddSubgroup.subset_closure ⟨C.pt j z, ⟨laurent_point_isOneUnit_of_norm_lt_one C.toLr j z hz, (laurent_point_isOneUnit_of_norm_lt_one C.toLr j z hz).le⟩, rfl⟩

theorem cover_inclusion_mem_filtration_one {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ}
    {M : GaussModel b F} {k : FinitePadicSubfield l} {r : ℕ} {D : PolarGapData r (IntegerSubring₃ k)} {K : Type} [NormedCommRing K] {τ : Au l → ConstantPreservingAut₃ Ω F}
    {C : PolarGapLaurentChart D ℂ_[l] K} (X : ModelInDiscsAtInfinity M τ C) (x : M.SameDiscClasses) : X.io x ∈ C.toCe.G 1 := by
  have hc := X.cls.2
  have key : M.SameDiscClasses ≤ ((C.toCe.G 1).comap X.io).map M.SameDiscClasses.subtype := by
    conv_lhs => rw [hc]
    refine AddSubgroup.closure_le _ |>.2 ?_
    rintro y ⟨j, z, hz, rfl⟩
    have h : df (X.Q j z) (X.Q j 0) ∈ M.SameDiscClasses := hc ▸ AddSubgroup.subset_closure ⟨j, z, hz, rfl⟩
    refine ⟨⟨_, h⟩, ?_, rfl⟩
    show X.io ⟨_, h⟩ ∈ C.toCe.G 1
    rw [(X.pt j z hz).2.2.2 h]
    exact class_point_mem_filtration_one_of_norm_lt_one C j (b.j z) hz
  obtain ⟨y, hy, hyx⟩ := key x.2
  have : y = x := Subtype.ext hyx
  subst this
  exact hy

end PadicSections.G.LocalCurveModels
