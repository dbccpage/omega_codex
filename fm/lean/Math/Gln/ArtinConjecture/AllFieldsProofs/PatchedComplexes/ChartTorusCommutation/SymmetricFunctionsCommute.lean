import Gln.ArtinConjecture.AllFieldsProofs.PatchedComplexes.ChartLocalOperators.TorusOperatorFormula
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Local.Components
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical
namespace ArtinAllFieldsProofs.ChartTorusOperatorsCommute
open CategoryTheory _root_.ArtinAllFields.EF.Sh _root_.ArtinAllFields.Cx
variable {p N : ℕ} [Fact p.Prime] {K R ι : Type} [Fintype ι] [Field K] [NumberField K] [CommRing R]
  {g : ι → Gen K} {η : ι → Polynomial R} {I : Ideal R}

omit [Fact p.Prime] [Fintype ι] in
theorem part_torus (h : IsChart p g η I) (j : ι) (s : Finset (Fin N)) :
    part {(g j).w} (diag fun k => if k ∈ s then (g j).ϖ else 1 : GA K N) = diag fun k => if k ∈ s then (g j).ϖ else 1 := by
  rw [Lc.part_diag]
  congr 1
  funext k
  split_ifs
  · exact (h.valid j).ϖ_at
  · exact map_one _

theorem localComponent_diag_mem_monomials (v : Pl K) (t : Fin N → (Af K)ˣ) :
    atPlace₂ v (diag t) ∈ ArtinAllFields.Loc.monomials (Fin N) (v.adicCompletion K) := by
  refine ⟨fun k => Units.map (ev v : Af K →* v.adicCompletion K) (t k), 1, ?_⟩
  rw [map_one, mul_one]
  refine Units.ext (Matrix.ext fun a b => ?_)
  by_cases e : a = b <;> simp [Lc.val_diag, ArtinAllFields.Loc.diag, atPlace₂, e]

theorem hecke_diag_comm (h : IsChart p g η I) (j j' : ι) (s s' : Finset (Fin N)) :
    hk N R (iwQ p N g) (diag fun k => if k ∈ s then (g j).ϖ else 1) ≫ hk N R (iwQ p N g) (diag fun k => if k ∈ s' then (g j').ϖ else 1)
      = hk N R (iwQ p N g) (diag fun k => if k ∈ s' then (g j').ϖ else 1) ≫ hk N R (iwQ p N g) (diag fun k => if k ∈ s then (g j).ϖ else 1) := by
  rcases eq_or_ne j j' with rfl | ne
  · rw [← ArtinAllFieldsProofs.ChartLocalHeckeOperators.hecke_mul_of_monomial_at_prime h j (part_torus h j s) (part_torus h j s') (localComponent_diag_mem_monomials _ _) (localComponent_diag_mem_monomials _ _),
      ← ArtinAllFieldsProofs.ChartLocalHeckeOperators.hecke_mul_of_monomial_at_prime h j (part_torus h j s') (part_torus h j s) (localComponent_diag_mem_monomials _ _) (localComponent_diag_mem_monomials _ _),
      ← map_mul, ← map_mul, mul_comm]
  · exact (ArtinAllFieldsProofs.ChartLocalHeckeOperators.hecke_mul_and_comm_of_ne h ne (part_torus h j s) (part_torus h j' s')).2

theorem chartT_comm (h : IsChart p g η I) (j j' : ι) (i i' : Fin N) :
    chartT p N g η j i ≫ chartT p N g η j' i' = chartT p N g η j' i' ≫ chartT p N g η j i := by
  refine Rep.hom_ext (Representation.IntertwiningMap.ext (LinearMap.ext fun y => ?_))
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  change (chartT p N g η j' i').hom ((chartT p N g η j i).hom (Submodule.Quotient.mk x))
    = (chartT p N g η j i).hom ((chartT p N g η j' i').hom (Submodule.Quotient.mk x))
  rw [ArtinAllFieldsProofs.ChartLocalHeckeOperators.chartT_hom h, ArtinAllFieldsProofs.ChartLocalHeckeOperators.chartT_hom h, ArtinAllFieldsProofs.ChartLocalHeckeOperators.chartT_hom h, ArtinAllFieldsProofs.ChartLocalHeckeOperators.chartT_hom h]
  congr 1
  simp only [map_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun s' _ => ?_
  exact congrArg (fun φ => φ.hom x) (hecke_diag_comm h j j' s s')

end ArtinAllFieldsProofs.ChartTorusOperatorsCommute
