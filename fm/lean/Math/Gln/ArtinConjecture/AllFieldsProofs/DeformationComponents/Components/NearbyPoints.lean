import Gln.ArtinConjecture.AllFieldsProofs.DeformationComponents.Statements.ComponentExistence
import Gln.ArtinConjecture.AllFieldsProofs.CrystallineLifting.NearbyPoints.ApproximateConjugate
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.CrystallinePath
variable {p : ℕ} [Fact p.Prime]

theorem l5b_near : ST.nearbyPointsZariskiDense (p := p) := fun {E} X x₀ _L _ _ ε ε0 a ha => by
  by_contra a0
  obtain ⟨M, hM⟩ := ArtinAllFieldsProofs.NearConjugatePoint.exists_conj X x₀ ε0
  obtain ⟨r, g, hg⟩ := Submodule.fg_iff_exists_fin_generating_family.1 (IsNoetherian.noetherian (RingHom.ker x₀.f))
  have hgk (i) : x₀.f (g i) = 0 := (RingHom.mem_ker).1 (hg ▸ Submodule.subset_span ⟨i, rfl⟩)
  obtain ⟨y, ya, yg⟩ := ArtinAllFieldsProofs.NearConjugatePoint.exists_point X x₀ g hgk M a0
  obtain ⟨σ, hσ⟩ := hM y fun h hh => by
    have : h ∈ Submodule.span X (Set.range g) := hg ▸ (RingHom.mem_ker).2 hh
    clear hh
    induction this using Submodule.span_induction with
    | mem x hx => obtain ⟨i, rfl⟩ := hx; exact yg i
    | zero => rw [map_zero, norm_zero]; positivity
    | add x z _ _ hx hz => rw [map_add]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hx hz)
    | smul c x _ hx => rw [smul_eq_mul, map_mul, norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) (y.le c)).trans hx
  obtain ⟨y', hy'⟩ := X.exists_pt ((σ : PadicAlgCl p →+* PadicAlgCl p).comp y.f) fun c => by
    rw [RingHom.comp_apply, y.lin]; exact σ.commutes ⟨c.1, c.2.1⟩
  have e (b) : y'.f b = σ (y.f b) := RingHom.congr_fun hy' b
  refine ya ?_
  have := ha y' fun b => by rw [e]; exact hσ b
  rwa [e, map_eq_zero] at this

end ArtinAllFieldsProofs.CrystallinePath
