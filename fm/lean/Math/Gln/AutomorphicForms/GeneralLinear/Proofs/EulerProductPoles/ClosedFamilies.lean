import Gln.AutomorphicForms.GeneralLinear.Proofs.EulerProductPoles.ClosedFamilyStages

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Set Metric
open scoped ComplexConjugate Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.ClosedFamilyExistence
open GeneralLinearForms.SatakeSystemBackground

theorem main : GeneralLinearForms.EulerProductPoles.CuspSystemInClosedFamily := by
  intro Θ F _ _ S x api hP hx
  have hgood : ∀ a ∈ ⋃ n, st Θ S hP x n, Θ.Cusp S a ∧ nz S a = a := by
    intro a ha
    obtain ⟨n, hn⟩ := Set.mem_iUnion.1 ha
    exact good hP x api hx n a hn
  have hone : nz S one ∈ ⋃ n, st Θ S hP x n := Set.mem_iUnion.2 ⟨0, Or.inl rfl⟩
  have hxm : nz S x ∈ ⋃ n, st Θ S hP x n := Set.mem_iUnion.2 ⟨0, Or.inr rfl⟩
  have hcj : ∀ c : ↥(⋃ n, st Θ S hP x n), nz S (cj c.1) ∈ ⋃ n, st Θ S hP x n := fun c => by
    obtain ⟨n, hn⟩ := Set.mem_iUnion.1 c.2
    exact Set.mem_iUnion.2 ⟨n + 1, conj_mem_stage_succ hP x hn⟩
  have hdet : ∀ c : ↥(⋃ n, st Θ S hP x n), nz S (det c.1) ∈ ⋃ n, st Θ S hP x n := fun c => by
    obtain ⟨n, hn⟩ := Set.mem_iUnion.1 c.2
    exact Set.mem_iUnion.2 ⟨n + 1, mem_det hP x hn⟩
  refine ⟨{ B := ↥(⋃ n, st Θ S hP x n),
             cnt := (Set.countable_iUnion fun n => st_countable hP x n).to_subtype,
             sys := Subtype.val,
             cusp := fun c => (hgood c.1 c.2).1,
             inj := fun c d h => Subtype.ext
               ((hgood c.1 c.2).2.symm.trans ((nz_eq_of_eqOff h).trans (hgood d.1 d.2).2)),
             o := ⟨nz S one, hone⟩,
             o_eq := nz_eqOff S one,
             dual := fun c => ⟨nz S (cj c.1), hcj c⟩,
             dual_eq := fun c => nz_eqOff S _,
             dets := fun c => ⟨⟨nz S (det c.1), hdet c⟩, nz_eqOff S _⟩
             ,
             prods := ?_ }, ⟨nz S x, hxm⟩, nz_eqOff S x⟩
  intro c d
  obtain ⟨n1, h1⟩ := Set.mem_iUnion.1 c.2
  obtain ⟨n2, h2⟩ := Set.mem_iUnion.1 d.2
  have hc : c.1 ∈ st Θ S hP x (max n1 n2) := st_mono hP x (le_max_left _ _) h1
  have hd : d.1 ∈ st Θ S hP x (max n1 n2) := st_mono hP x (le_max_right _ _) h2
  refine ⟨(pr Θ S hP c.1 d.1).attach.map fun y =>
    (y.1.1, (⟨nz S y.1.2, Set.mem_iUnion.2 ⟨max n1 n2 + 1, productTerm_mem_stage_succ hP x hc hd y.2⟩⟩ :
      ↥(⋃ n, st Θ S hP x n))), ?_⟩
  intro v hv
  have hm : ((pr Θ S hP c.1 d.1).attach.map fun y =>
      (y.1.1, (⟨nz S y.1.2, Set.mem_iUnion.2 ⟨max n1 n2 + 1, productTerm_mem_stage_succ hP x hc hd y.2⟩⟩ :
        ↥(⋃ n, st Θ S hP x n)))).map (fun z => (z.1, z.2.1)) =
      (pr Θ S hP c.1 d.1).map fun y => (y.1, nz S y.2) := by
    rw [Multiset.map_map]
    exact Multiset.attach_map_val' _ (fun y : ℝ × Sys F => (y.1, nz S y.2))
  rw [hm, Multiset.bind_map, (productTerms_cusp_and_terms hP (hgood c.1 c.2).1 (hgood d.1 d.2).1).2 v hv]
  apply Multiset.bind_congr
  intro y _
  simp [nz, hv]

end GeneralLinearForms.Proofs₂.ClosedFamilyExistence
