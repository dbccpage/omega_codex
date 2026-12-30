import Gln.AnabelianGeometry.Foundations.FundamentalGroups.CuspWeights.Continuity

namespace PadicSections
namespace G
namespace AffineCurveCorrespondences

open B HR OrderBoundAtPoint RamifiedWittVectors FunctionFieldLFunctionRoots EulerProductAndPowerSums

section
variable {K : Type} [Field K] (l : ℕ) [Fact l.Prime]

theorem continuousOn_of_closed_relation {G0 D : Subgroup (HE.GK K)} (hD : IsClosed (D : Set (HE.GK K))) {f : HE.GK K → ℤ_[l]}
    (hf : ContinuousOn f D) {R : Set (HE.GK K × HE.GK K)} (hR : IsClosed R)
    (e : HE.GK K → ℤ_[l]) (he : ∀ g ∈ G0, ∀ z, (g, z) ∈ R → z ∈ D ∧ e g = f z)
    (hex : ∀ g ∈ G0, ∃ z, (g, z) ∈ R) : ContinuousOn e G0 := by
  have : CompactSpace (HE.GK K) := absoluteGaloisCompact_holds K
  have : T2Space (HE.GK K) := krullTopology_t2
  rw [continuousOn_iff_continuous_domRestrict, continuous_iff_isClosed]
  intro Z hZ
  have hB : IsClosed (Prod.fst '' {q : HE.GK K × HE.GK K | q ∈ R ∧ q.2 ∈ D ∧ f q.2 ∈ Z}) := by
    have h1 : IsClosed {q : HE.GK K × HE.GK K | q.2 ∈ D ∧ f q.2 ∈ Z} :=
      (hf.preimage_isClosed_of_isClosed hD hZ).preimage continuous_snd
    exact ((hR.inter h1).isCompact.image continuous_fst).isClosed
  have key : Set.domRestrict (G0 : Set (HE.GK K)) e ⁻¹' Z = Subtype.val ⁻¹'
      (Prod.fst '' {q : HE.GK K × HE.GK K | q ∈ R ∧ q.2 ∈ D ∧ f q.2 ∈ Z}) := by
    ext ⟨x, hx⟩
    simp only [Set.mem_preimage, Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · intro hz
      change e x ∈ Z at hz
      obtain ⟨g', hg'⟩ := hex x hx
      obtain ⟨h1, h2⟩ := he x hx g' hg'
      exact ⟨(x, g'), ⟨hg', h1, h2 ▸ hz⟩, rfl⟩
    · rintro ⟨⟨a, b⟩, ⟨hab, hb, hfb⟩, hax⟩
      simp only at hax
      subst hax
      show e a ∈ Z
      rw [(he a hx b hab).2]
      exact hfb
  rw [key]
  exact hB.preimage continuous_subtype_val

theorem isClosed_rel_mul_inv_of_graphs {C C₀ : Subgroup (HE.GK K × HE.GK K)} (hC : IsClosed (C : Set (HE.GK K × HE.GK K)))
    (hC₀ : IsClosed (C₀ : Set (HE.GK K × HE.GK K))) :
    IsClosed {q : HE.GK K × HE.GK K | ∃ u v, (q.1, u) ∈ C ∧ (q.1, v) ∈ C₀ ∧ q.2 = u * v⁻¹} := by
  have : CompactSpace (HE.GK K) := absoluteGaloisCompact_holds K
  have : T2Space (HE.GK K) := krullTopology_t2
  have hS : IsClosed {q : (HE.GK K × HE.GK K) × HE.GK K | q.1 ∈ C ∧ (q.1.1, q.2) ∈ C₀} :=
    (hC.preimage continuous_fst).inter (hC₀.preimage (continuous_fst.fst.prodMk continuous_snd))
  have hc : Continuous fun q : (HE.GK K × HE.GK K) × HE.GK K => (q.1.1, q.1.2 * q.2⁻¹) :=
    continuous_fst.fst.prodMk (continuous_fst.snd.mul continuous_snd.inv)
  have himg := (hS.isCompact.image hc).isClosed
  convert himg using 1
  ext ⟨x, z⟩
  simp only [Set.mem_ofPred_eq, Set.mem_image, Prod.exists, Prod.mk.injEq]
  constructor
  · rintro ⟨u, v, hu, hv, rfl⟩
    exact ⟨x, u, v, ⟨hu, hv⟩, rfl, rfl⟩
  · rintro ⟨a, u, v, ⟨hu, hv⟩, rfl, rfl⟩
    exact ⟨u, v, hu, hv, rfl⟩

end
end AffineCurveCorrespondences
end G
end PadicSections
