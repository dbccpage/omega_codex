import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalSphericalIntegrals.CompactOpenSets.Compactness

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ENNReal Matrix.Norms.Operator Topology symmDiff

noncomputable section
namespace GeneralLinearForms.Proofs₂.SphericalCompactOpenSets
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.SpinorDefinitions GeneralLinearForms.SpinorGroup GeneralLinearForms.LocalSphericalIntegrals

theorem main : NumberFieldPlaces.St_q1 → AdelicAnalysis.St_bas → AdelicAnalysis.St_cmp → SpinorGroup.St_rel → SpinorGroup.AllLeviEmbeddingProperties → SpinorGroup.AllWeylElementProperties → SpinorGroup.St_nn → SpinorGroup.AllParabolicSubgroupProperties → SpinorGroup.St_rot → LocalHaarMeasureProperties → LocalSphericalDataStatement := by
  intro h1 _ hc hrel hmt hwi hnn hpp hrot hmu k _ _ v n d θ
  have hq : 1 < q v := by linarith [(h1 k).1 v]
  have hod : ∀ c : (kv v)ˣ, ‖c.val‖ = q v ^ (-od c.val) := fun c => ((hmu k v).2.2.2.1 c).2.1
  have hM := hmt (kv v) n
  have hW := hwi (kv v) n
  have hR := hrel (kv v) n
  have hN := hnn (kv v) n d
  have : ProperSpace (kv v) := (hmu k v).1
  obtain ⟨t, ht⟩ := ex_t hq hod (fun c => ((hmu k v).2.2.2.1 c).2.2.2.1) θ
  exact
    { one := compactOpenSet_one hq
      mul := fun r r' g g' h => ⟨fun h' => compactOpenSet_mul hq h h', compactOpenSet_inv h, fun h' => compactOpenSet_degree_unique hq h h'⟩
      dia := Kv_two_mul_od_dia hq hod hM
      lv := fun h hh => Kv_zero_lv_of_mem_KO hq (hc k n) hM h hh
      w := fun t I ht => Kv_mul_card_lv_dg_mul_wI hq hod hM hW t I ht
      nn := fun x => ⟨compactOpenSet_unipotent hq hR hN x, compactOpenSet_oppositeUnipotent hq hR hN x⟩
      m1 := fun t α ht hα => Kv_lv_dg_mul_mm_one hq hod hM hW hR (hrot (kv v) n d) t α ht hα
      par := fun a r h => components_of_Kv_pp hq hod (hc k n) hM hW hN (hpp (kv v) n d) t ht a r h
      ko := fun g => ⟨Kv_zero_zero_iff_mem_KO (hc k (2 ^ n)) g, fun r h => even_of_Kv_zero hq hod h⟩
      top := fun r => ⟨isOpen_compactOpenSet hq θ r, isCompact_setOf_Kv hq θ r⟩ }

end GeneralLinearForms.Proofs₂.SphericalCompactOpenSets
