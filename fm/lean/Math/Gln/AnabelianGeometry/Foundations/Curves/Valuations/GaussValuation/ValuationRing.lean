import Mathlib
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.AlmostAllPlaces.MultiplicationTable
import Gln.AnabelianGeometry.Foundations.Curves.Valuations.GaussValuation.MonomialSpan
import Gln.AnabelianGeometry.Foundations.Curves.Valuations.GaussValuation.ReductionMap
import Gln.AnabelianGeometry.Foundations.Curves.Valuations.GaussValuation.PrimitiveElements
import Gln.AnabelianGeometry.Foundations.Curves.Valuations.GaussValuation.FractionRepresentation

noncomputable section

namespace PadicSections
namespace V

open MvPolynomial

structure TableGaussData (E F : Type*) [Field E] [Field F] [Algebra E F] (O : ValuationSubring E) where
  m : ℕ
  c : Fin (m + 1) → Fin (m + 1) → Fin (m + 1) → Polynomial O
  x : F
  om : Fin (m + 1) → F
  rel : SatisfiesMulTable ((algebraMap E F).comp (algebraMap O E)) c x om
  ind : LinearIndependent E (fun a : ℕ × Fin (m + 1) => x ^ a.1 * om a.2)
  gen : IntermediateField.adjoin E (insert x (Set.range om)) = ⊤
  dom : IsDomain (MulTableRing (IsLocalRing.ResidueField O) m
    fun i j k => (c i j k).map (IsLocalRing.residue O))
  linearIndependentResidueField : LinearIndependent (IsLocalRing.ResidueField O)
    (MulTableMonomial (IsLocalRing.ResidueField O) m fun i j k => (c i j k).map (IsLocalRing.residue O))

namespace TableGaussData

variable {E F : Type*} [Field E] [Field F] [Algebra E F] {O : ValuationSubring E}
  (D : TableGaussData E F O)

abbrev ReducedTableRing : Type _ :=
  MulTableRing (IsLocalRing.ResidueField O) D.m fun i j k => (D.c i j k).map (IsLocalRing.residue O)

local notation "ψ" => TableRingEvalHom (RingHom.comp (algebraMap E F) (algebraMap O E)) D.c D.x D.om D.rel
local notation "ρ" => TableRingReduction (IsLocalRing.residue O) D.m D.c

def S : Submonoid (MulTableRing O D.m D.c) where
  carrier := {s | ρ s ≠ 0}
  one_mem' := by
    letI := D.dom
    simp
  mul_mem' := by
    letI := D.dom
    intro a b ha hb
    simp only [Set.mem_setOf_eq, map_mul] at ha hb ⊢
    exact mul_ne_zero ha hb

theorem psi_ne (s : MulTableRing O D.m D.c) (hs : ρ s ≠ 0) : ψ s ≠ 0 := fun h0 =>
  hs (by rw [tableRingEvalHom_inj D.rel D.ind (h0.trans (map_zero _).symm), map_zero])

def j : Localization D.S →+* F :=
  IsLocalization.lift (S := Localization D.S) (g := ψ)
    fun y : D.S => isUnit_iff_ne_zero.2 (D.psi_ne y y.2)

theorem j_mk' (r : MulTableRing O D.m D.c) (s : D.S) :
    D.j (IsLocalization.mk' (Localization D.S) r s) = ψ r / ψ s :=
  (IsLocalization.lift_mk'_spec _ _ _ _).2 (mul_div_cancel₀ _ (D.psi_ne s s.2)).symm

theorem j_alg (r : MulTableRing O D.m D.c) : D.j (algebraMap _ (Localization D.S) r) = ψ r :=
  IsLocalization.lift_eq _ _

theorem j_inj : Function.Injective D.j := by
  rw [injective_iff_map_eq_zero]
  intro l hl
  obtain ⟨⟨r, s⟩, rfl⟩ := IsLocalization.mk'_surjective D.S l
  change D.j (IsLocalization.mk' _ r s) = 0 at hl
  change IsLocalization.mk' _ r s = 0
  rw [j_mk', div_eq_zero_iff] at hl
  rcases hl with hl | hl
  · rw [tableRingEvalHom_inj D.rel D.ind (hl.trans (map_zero _).symm), IsLocalization.mk'_zero]
  · exact absurd hl (D.psi_ne s s.2)

def A : ValuationSubring F where
  toSubring := D.j.range
  mem_or_inv_mem' z := by
    rcases eq_zero_or_eq_mul_tableRingEvalHom_div D.rel D.gen D.linearIndependentResidueField z with rfl | ⟨e, r, s, hr, hs, rfl⟩
    · exact Or.inl D.j.range.zero_mem
    rcases O.mem_or_inv_mem e with he | he
    · left
      refine ⟨IsLocalization.mk' _ ((⟨e, he⟩ : O) • r) (⟨s, hs⟩ : D.S), ?_⟩
      rw [j_mk', tableRingEvalHom_smul, RingHom.comp_apply]
      rfl
    · right
      refine ⟨IsLocalization.mk' _ ((⟨e⁻¹, he⟩ : O) • s) (⟨r, hr⟩ : D.S), ?_⟩
      rw [j_mk', tableRingEvalHom_smul, RingHom.comp_apply]
      change algebraMap E F e⁻¹ * ψ s / ψ r = _
      rw [map_inv₀]
      simp only [div_eq_mul_inv, mul_inv, inv_inv]
      ring

theorem mem_of (r s : MulTableRing O D.m D.c) (hs : ρ s ≠ 0) : ψ r / ψ s ∈ D.A :=
  ⟨IsLocalization.mk' _ r (⟨s, hs⟩ : D.S), D.j_mk' r ⟨s, hs⟩⟩

theorem psi_mem (r : MulTableRing O D.m D.c) : ψ r ∈ D.A := ⟨algebraMap _ _ r, D.j_alg r⟩

theorem isUnit_of (r s : MulTableRing O D.m D.c) (hr : ρ r ≠ 0) (hs : ρ s ≠ 0) :
    IsUnit (⟨ψ r / ψ s, D.mem_of r s hs⟩ : D.A) := by
  refine isUnit_iff_exists_inv.2 ⟨⟨ψ s / ψ r, D.mem_of s r hr⟩, Subtype.ext ?_⟩
  have h1 := D.psi_ne r hr
  have h2 := D.psi_ne s hs
  change ψ r / ψ s * (ψ s / ψ r) = 1
  field_simp

theorem val_of (r s : MulTableRing O D.m D.c) (hr : ρ r ≠ 0) (hs : ρ s ≠ 0) :
    D.A.valuation (ψ r / ψ s) = 1 :=
  (D.A.valuation_eq_one_iff _).1 (D.isUnit_of r s hr hs)

theorem val_psi (r : MulTableRing O D.m D.c) (hr : ρ r ≠ 0) : D.A.valuation (ψ r) = 1 := by
  have := D.val_of r 1 hr (by letI := D.dom; simp)
  rwa [map_one, div_one] at this

end TableGaussData

end V
end PadicSections
