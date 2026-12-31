import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.Basic
open NumberField Filter
open scoped Classical
noncomputable section
namespace BaseChangeAndInduction.CuspFormLocalComponents₂
open AutomorphicRepresentationsGL WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct
open AutomorphicComparison (Rp GLv)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
open LocalHarmonicAnalysis.ClassTwistDual (mirrorClass)
variable {k : Fld} [NumberField k] {n : ℕ}
theorem continuous_localChar (η : Hecke k) (v : AutomorphicTensorProduct.Pl k) : Continuous (lch η v) := (LocalCoefficients.habs k).2 η |>.2 v |>.1
theorem rank_localComponent_pos (π : CF k) (v : AutomorphicTensorProduct.Pl k) : 0 < dm (localComponentClass π.f v) := by rw [rank_localComponent]; exact π.2
theorem isobaricSupport_zero (v : AutomorphicTensorProduct.Pl k) : isobaricSupport (0 : Isob k) v = 0 := rfl
theorem isobaricSupport_add (A B : Isob k) (v : AutomorphicTensorProduct.Pl k) : isobaricSupport (A + B) v = isobaricSupport A v + isobaricSupport B v := Multiset.add_bind _ _ _
theorem isobaricSupport_singleton₅ (π : CF k) (v : AutomorphicTensorProduct.Pl k) : isobaricSupport {π} v = supp (localComponentClass π.f v) := Multiset.singleton_bind _ _
theorem isobaricSupport_finset_sum {ι : Type} (s : Finset ι) (A : ι → Isob k) (v : AutomorphicTensorProduct.Pl k) :
    isobaricSupport (∑ i ∈ s, A i) v = ∑ i ∈ s, isobaricSupport (A i) v := by
  induction s using Finset.induction_on with
  | empty => simp [isobaricSupport_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, isobaricSupport_add, ih]
theorem allCuspidal_isobaricSupport (A : Isob k) (v : AutomorphicTensorProduct.Pl k) : AllCuspidal (isobaricSupport A v) := fun a ha => by
  obtain ⟨π, -, h⟩ := Multiset.mem_bind.1 ha
  exact allCuspidal_support (rank_localComponent_pos π v) a h
theorem rank_isobaricSupport (A : Isob k) (v : AutomorphicTensorProduct.Pl k) : rk (isobaricSupport A v) = rank A := by
  rw [rk, isobaricSupport, Multiset.map_bind, Multiset.sum_bind, rank]
  congr 1
  exact Multiset.map_congr rfl fun π _ => by rw [← rk, rk_supp (rank_localComponent_pos π v), rank_localComponent]
theorem isobaricSupport_isobaricTwist (η : Hecke k) (A : Isob k) (v : AutomorphicTensorProduct.Pl k) : isobaricSupport (twI η A) v = (isobaricSupport A v).map (tw (lch η v)) := by
  rw [isobaricSupport, twI, isobaricSupport, Multiset.bind_map, Multiset.map_bind]
  exact Multiset.bind_congr fun π _ => by
    show supp (localComponentClass (π.f.tw η) v) = _
    rw [localComponent_twist, supp_tw (continuous_localChar η v) (rank_localComponent_pos π v)]
theorem isobaricSupport_isobaricDual (A : Isob k) (v : AutomorphicTensorProduct.Pl k) : isobaricSupport (dualI A) v = (isobaricSupport A v).map mirrorClass := by
  rw [isobaricSupport, dualI, isobaricSupport, Multiset.bind_map, Multiset.map_bind]
  exact Multiset.bind_congr fun π _ => by
    show supp (localComponentClass π.f.dual v) = _
    rw [localComponent_dual, support_classDual (rank_localComponent_pos π v)]
theorem isobaricSupport_twistOrbit (η : Hecke k) (d : ℕ) (A : Isob k) (v : AutomorphicTensorProduct.Pl k) :
    isobaricSupport (twistOrbitSum η d A) v = ∑ j ∈ Finset.range d, (isobaricSupport A v).map (tw (lch (η.pow j) v)) := by
  rw [twistOrbitSum, isobaricSupport_finset_sum]; exact Finset.sum_congr rfl fun j _ => isobaricSupport_isobaricTwist _ _ _
theorem unit_add {A B : Isob k} (hA : AutomorphicTensorProduct.Unit A) (hB : AutomorphicTensorProduct.Unit B) : AutomorphicTensorProduct.Unit (A + B) := fun π h =>
  (Multiset.mem_add.1 h).elim (hA π) (hB π)
theorem unitary_isobaricTwist {η : Hecke k} (hη : UH η) {A : Isob k} (hA : AutomorphicTensorProduct.Unit A) : AutomorphicTensorProduct.Unit (twI η A) := fun π h => by
  obtain ⟨π', h', rfl⟩ := Multiset.mem_map.1 h
  exact tw_unitary _ η hη (hA π' h')
theorem unitary_isobaricDual {A : Isob k} (hA : AutomorphicTensorProduct.Unit A) : AutomorphicTensorProduct.Unit (dualI A) := fun π h => by
  obtain ⟨π', h', rfl⟩ := Multiset.mem_map.1 h
  exact (hA π' h').dual
theorem isobaricDual_isobaricDual (A : Isob k) : dualI (dualI A) = A := by
  rw [dualI, dualI, Multiset.map_map]
  conv_rhs => rw [← Multiset.map_id A]
  exact Multiset.map_congr rfl fun π _ => by
    show cf π.f.dual.dual π.2 = π
    rw [Cusp.dual_dual]; rfl
theorem rank_isobaricTwist (η : Hecke k) (A : Isob k) : rank (twI η A) = rank A := by
  rw [rank, twI, Multiset.map_map]; rfl
theorem rank_isobaricDual (A : Isob k) : rank (dualI A) = rank A := by
  rw [rank, dualI, Multiset.map_map]; rfl
end BaseChangeAndInduction.CuspFormLocalComponents₂
