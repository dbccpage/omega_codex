import Gln.ArtinConjecture.GaloisFields.Statements.CochainOperators.CompletedGroupRings
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRing
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.Witt
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.Coefficients.ValuationRings
noncomputable section
namespace ArtinSoluble.L.Fam
open IsLocalRing
variable {p : ℕ} [Fact p.Prime]

variable (p) in
@[ext] structure Coef where
  E : IntermediateField ℚ_[p] (PadicAlgCl p)
  [fin : FiniteDimensional ℚ_[p] E]

attribute [instance] Coef.fin

namespace Coef
instance : SemilatticeSup (Coef p) where
  __ := PartialOrder.lift Coef.E fun _ _ => Coef.ext
  sup a b := ⟨a.E ⊔ b.E⟩
  le_sup_left a b := le_sup_left (a := a.E) (b := b.E)
  le_sup_right a b := le_sup_right (a := a.E) (b := b.E)
  sup_le a b c := sup_le (a := a.E) (b := b.E) (c := c.E)

instance : OrderBot (Coef p) where
  bot := ⟨⊥⟩
  bot_le a := bot_le (a := a.E)

variable (C : Coef p) {C' : Coef p}

def O : Subring (PadicAlgCl p) :=
  C.E.toSubalgebra.toSubring ⊓ ((Valued.v : Valuation (PadicAlgCl p) NNReal).valuationSubring).toSubring

def IntegersInComplexPadic : Subring ℂ_[p] := C.O.map (algebraMap _ _)

irreducible_def Br (C : Coef p) : Subring ℂ_[p] := ArtinGalois.Fam.Obr C.O

irreducible_def WW (C : Coef p) : Subring (Ultra ℂ_[p]) := ArtinGalois.Fam.WW C.O

theorem mem_ultralimitRing {z : Ultra ℂ_[p]} : z ∈ C.WW ↔ ∃ a : ℕ → ℂ_[p], (∀ m, a m ∈ C.Br) ∧ Ultra.HasLim a z := by
  rw [WW_def, Br_def]; rfl

theorem mem_integersInComplexPadic (x) : x ∈ C.IntegersInComplexPadic ↔ ∃ a : C.E, ‖a‖ ≤ 1 ∧ IsClosedDiscreteValuationRing.em C.E a = x :=
  ⟨fun ⟨a, h, e⟩ => ⟨⟨a, h.1⟩, h.2, e⟩, fun ⟨a, h, e⟩ => ⟨a, ⟨a.2, h⟩, e⟩⟩
theorem Br_eq_br_Oc : C.Br = IsClosedDiscreteValuationRing.br C.IntegersInComplexPadic := by rw [Br_def]; rfl
theorem exists_dv_Br : ∃ π, IsClosedDiscreteValuationRing C.Br π := C.Br_eq_br_Oc ▸ IsClosedDiscreteValuationRing.exists_isClosedDiscreteValuationRing_br C.mem_integersInComplexPadic
theorem exists_dv_WW : ∃ π, IsClosedDiscreteValuationRing C.WW π := C.exists_dv_Br.elim fun _ h => ⟨_, h.ultra fun _ => C.mem_ultralimitRing⟩
theorem exists_gens : ∃ (ι : Type) (_ : Fintype ι) (s : ι → C.IntegersInComplexPadic), ∀ x ∈ C.Br, ∃ w : ι → Z.WittSubring p, ∑ i, (w i).1 * s i = x :=
  C.Br_eq_br_Oc ▸ IsClosedDiscreteValuationRing.gens C.mem_integersInComplexPadic

theorem unramifiedCompositumRing_eq_sup : C.Br = C.IntegersInComplexPadic ⊔ Z.WittSubring p := by
  refine le_antisymm (fun x h => ?_) (C.Br_eq_br_Oc ▸ sup_le IsClosedDiscreteValuationRing.le_auxiliary_ring IsClosedDiscreteValuationRing.Wr_le_br)
  obtain ⟨ι, _, s, k⟩ := C.exists_gens
  obtain ⟨w, rfl⟩ := k x h
  exact sum_mem fun i _ => mul_mem (le_sup_right (a := C.IntegersInComplexPadic) (w i).2) (le_sup_left (b := Z.WittSubring p) (s i).2)
instance : IsDiscreteValuationRing C.Br := C.exists_dv_Br.choose_spec.isDiscreteValuationRing₂
instance : IsDiscreteValuationRing C.WW := C.exists_dv_WW.choose_spec.isDiscreteValuationRing₂
instance : IsAdicComplete (maximalIdeal C.Br) C.Br := C.exists_dv_Br.choose_spec.complete
instance : IsAdicComplete (maximalIdeal C.WW) C.WW := C.exists_dv_WW.choose_spec.complete
instance : PComplete p C.Br := .of_mem (J := maximalIdeal _) (C.exists_dv_Br.choose_spec.nonunit (a := p) (by simpa using Z.WittSubring.norm_p))
instance : PComplete p C.WW := .of_mem (J := maximalIdeal _) (C.exists_dv_WW.choose_spec.nonunit (a := p) (by simpa using (Ultra.norm_const _).trans_lt (Z.WittSubring.norm_p (p := p))))
theorem unramifiedCompositumRing_dvd_iff {a b : C.Br} : a ∣ b ↔ ‖b.1‖ ≤ ‖a.1‖ := C.exists_dv_Br.choose_spec.dvd_iff
theorem ultralimitRing_dvd_iff {a b : C.WW} : a ∣ b ↔ ‖b.1‖ ≤ ‖a.1‖ := C.exists_dv_WW.choose_spec.dvd_iff
theorem isPoint_unramifiedCompositumRing : IsPoint C.Br.subtype := C.exists_dv_Br.choose_spec.point
theorem isPoint_ultralimitRing : IsPoint C.WW.subtype := C.exists_dv_WW.choose_spec.point

variable {C}

theorem O_mono (h : C ≤ C') : C.O ≤ C'.O := fun _ k => ⟨h k.1, k.2⟩
theorem Oc_le_Oc_of_le (h : C ≤ C') : C.IntegersInComplexPadic ≤ C'.IntegersInComplexPadic := Set.image_mono (O_mono h)

theorem Br_le_Br_of_le (h : C ≤ C') : C.Br ≤ C'.Br := by rw [unramifiedCompositumRing_eq_sup, unramifiedCompositumRing_eq_sup]; exact sup_le_sup_right (Oc_le_Oc_of_le h) _
theorem Oc_le_Br : C.IntegersInComplexPadic ≤ C.Br := by rw [unramifiedCompositumRing_eq_sup]; exact le_sup_left
theorem Wr_le_unramifiedCompositumRing : Z.WittSubring p ≤ C.Br := by rw [unramifiedCompositumRing_eq_sup]; exact le_sup_right

theorem ultralimitRing_mono (h : C ≤ C') : C.WW ≤ C'.WW := fun _ e =>
  let ⟨a, k, l⟩ := C.mem_ultralimitRing.1 e
  C'.mem_ultralimitRing.2 ⟨a, fun m => Br_le_Br_of_le h (k m), l⟩

theorem isLocalHom_aux {F : Type} [NormedField F] {R R' : Subring F} (h : R ≤ R') (k : ∀ a b : R, a ∣ b ↔ ‖b.1‖ ≤ ‖a.1‖)
    (k' : ∀ a b : R', a ∣ b ↔ ‖b.1‖ ≤ ‖a.1‖) : IsLocalHom (Subring.inclusion h) :=
  ⟨fun _ u => isUnit_of_dvd_one ((k _ _).2 ((k' _ _).1 (u.dvd (a := 1))))⟩

def inclusionBreveRing (h : C ≤ C') : C.Br →+* C'.Br := Subring.inclusion (Br_le_Br_of_le h)
def inclusionUltralimitRing (h : C ≤ C') : C.WW →+* C'.WW := Subring.inclusion (ultralimitRing_mono h)

@[simp] theorem coe_inclusionBreveRing (h : C ≤ C') (a : C.Br) : (inclusionBreveRing h a).1 = a.1 := Subring.coe_inclusion _ _
@[simp] theorem coe_inclusionUltralimitRing (h : C ≤ C') (a : C.WW) : (inclusionUltralimitRing h a).1 = a.1 := Subring.coe_inclusion _ _

instance (h : C ≤ C') : IsLocalHom (inclusionBreveRing h) := isLocalHom_aux _ (fun _ _ => C.unramifiedCompositumRing_dvd_iff) fun _ _ => C'.unramifiedCompositumRing_dvd_iff
instance (h : C ≤ C') : IsLocalHom (inclusionUltralimitRing h) := isLocalHom_aux _ (fun _ _ => C.ultralimitRing_dvd_iff) fun _ _ => C'.ultralimitRing_dvd_iff

end Coef
end ArtinSoluble.L.Fam
