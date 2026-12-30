import Gln.AbelianVarieties.PadicPeriodBound.ConeSystems.PartitionsAtPlaces
import Gln.AbelianVarieties.PadicPeriodBound.ConeSystems.IntegerMatricesOnFamilies
import Gln.AbelianVarieties.PadicPeriodBound.HeightLimitLattices.ComplexReduction.Main

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace PeriodBoundConeSystems.Ga
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr HeightLimitLattices.WF FiniteLengthSystem
open PeriodBoundJetGap (Fld)
open MumfordTateTateForms.N (n2 Rel Up Lo mx)

theorem _root_.PeriodBoundConeSystems.cones_at_places : LookA := by
  intro A dg b F W W₀ _ l S
  obtain ⟨T, ⟨C, H, FL⟩, hs⟩ := HeightLimitLattices.head.2.2.2 A dg
  have LL := fun s => (hs s).2
  obtain ⟨V, E⟩ := exists_lattices_at_places FL LL T H (fun s => (hs s).1) W W₀ S
  exact ⟨V, { red_lip := fun ι => ⟨LengthPreservingMonotoneMap.lip _, fun x => (Fil.inner_le_mapVal _ (V.rd ι).hv (V.rd ι).ht x x).2⟩, red_iso := E.iso
              act_iso := fun t h => act_eq (V := V) h ▸ LengthPreservingMonotoneMap.iso (E.inf t h), act_mul := fun _ _ => act_mul LL E
              act_off := fun _ _ => act_off E, act_red := act_red FL LL E, red_par := fun _ _ => red_par FL
              in_par := fun _ _ => in_par l, mem_rename₃ := fun _ g y i => ((exists_map_family_rename l g).choose_spec.2 y i).1
              rename_iso := fun ι g => LengthPreservingMonotoneMap.iso (E.rinf ι g), rename_reduction_comm := fun _ => rename_reduction_comm, rename_family := fun _ => rename_family l
              act_fam := fun _ _ => act_fam FL LL E l, band := fun _ _ => moves_steps_by_little_o_of_tame FL LL E }⟩

end PeriodBoundConeSystems.Ga
