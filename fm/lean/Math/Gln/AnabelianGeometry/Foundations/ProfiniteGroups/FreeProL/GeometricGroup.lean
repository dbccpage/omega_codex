import Gln.AnabelianGeometry.Foundations.FundamentalGroups.InvariantCharacters.Vanishing
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.FreeProL.NormalSubgroupQuotient
noncomputable section
open Classical
namespace PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory
open HE GeometricIndexFinite InvariantCharactersPart03
theorem freeProL_geometricGroup_of_frobeniusOnTower (h0 : T0) : GeometricProEllGroup := by
  intro l p _ ka K _ _ _ hB H Z hH hZ ⟨V, v1, v2⟩
  obtain ⟨J, _, x, -, -, hf, -⟩ := Vanishing₂.core h0 hB hH hZ v1 v2 (n := 0) Fin.elim0 fun i => i.elim0
  have : CompactSpace (GK K) := absoluteGaloisCompact_holds K
  have : CompactSpace (GeometricGaloisSubgroup₇ p H) := isCompact_iff_compactSpace.1 (isClosed_geometric_subgroup hB hH).isCompact
  have : CompactSpace H := isCompact_iff_compactSpace.1 (H.isClosed_of_isOpen hH).isCompact
  let j : GeometricGaloisSubgroup₇ p H →* H := Subgroup.inclusion ge_le
  have jr : j.range = (GeometricGaloisSubgroup₇ p H).subgroupOf H := Subgroup.inclusion_range _
  have jm : ∀ g, g ∈ j.range ↔ g.1 ∈ GeometricGaloisSubgroup₇ p H := fun g => by rw [jr]; rfl
  have hn : j.range.Normal := ⟨fun a ha g => (jm _).2 (conj_mem_geometricSubgroup ((jm _).1 ha) (g * a * g⁻¹).2)⟩
  let N : Subgroup H := j.range ⊓ ⨅ (U : OpenNormalSubgroup H) (_ : ∀ g : H, g.1 ∈ InertiaOff₂ Z → g ∈ U) (_ : ∀ g ∈ j.range, ∃ k, g ^ l ^ k ∈ U), U.toSubgroup
  have hN : ∀ g, g ∈ N ↔ g ∈ j.range ∧ ∀ U : OpenNormalSubgroup H, (∀ g : H, g.1 ∈ InertiaOff₂ Z → g ∈ U) → (∀ g ∈ j.range, ∃ k, g ^ l ^ k ∈ U) → g ∈ U := fun g => by
    simp only [N, Subgroup.mem_inf, Subgroup.mem_iInf]; rfl
  have Nn : N.Normal := ⟨fun a ha g => (hN _).2 ⟨hn.conj_mem _ ha.1 g, fun U u1 u2 => U.isNormal'.conj_mem _ (((hN _).1 ha).2 U u1 u2) g⟩⟩
  have hI : ∀ g : H, g.1 ∈ InertiaOff₂ Z → g ∈ j.range := fun g ⟨s, hs, h⟩ => (jm _).2 (ge_in hB hs.1 h g.2)
  obtain ⟨m1, m2⟩ := NormalSubgroupQuotient₂.main j (Topology.IsEmbedding.inclusion ge_le) (fun g => g.1 ∈ InertiaOff₂ Z) hI (fun g hg h => ConstantFieldCardinality.inertiaOff_conj_mem Z _ hg _) hf
    (fun χ c1 c2 c3 => Vanishing₂.eig h0 hB hH hZ χ c1 c2 fun F hF g g' h => c3 ⟨F, hF⟩ g g' (Subtype.ext h)) N hN
  refine ⟨N, j.range, Nn, m1, fun g => (jm g).trans mem_ge, inf_le_left, ?_, fun U u1 u2 g hg => ((hN g).1 hg).2 U u1 ((NormalSubgroupQuotient₂.pp _ _).1 u2), jr ▸ dn hB hH, m2⟩
  rintro g (h | ⟨⟨s, s1, -, s2⟩, h⟩)
  · exact (hN g).2 ⟨hI g h, fun U u _ => u g h⟩
  have hg := (jm _).2 (ge_in hB s1 s2 g.2)
  refine (hN g).2 ⟨hg, fun U _ u => ?_⟩
  obtain ⟨M, hM⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (hH.isOpenMap_subtype_val _ U.isOpen) ⟨1, one_mem _, rfl⟩
  obtain ⟨n, hn⟩ := h M
  obtain ⟨a, ha, e⟩ := hM hn
  obtain rfl : a = g ^ p ^ n := Subtype.ext e
  obtain ⟨k, hk⟩ := u g hg
  exact (QuotientGroup.eq_one_iff (N := U.toSubgroup) g).1 ((pow_eq_one_iff_of_coprime (Nat.coprime_pow_primes k n Fact.out hB.1 hB.2.1)).1
    ⟨(QuotientGroup.eq_one_iff (g ^ l ^ k)).2 hk, (QuotientGroup.eq_one_iff (g ^ p ^ n)).2 ha⟩)
end PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory
