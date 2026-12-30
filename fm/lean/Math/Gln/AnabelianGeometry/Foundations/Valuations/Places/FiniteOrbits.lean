import Gln.AnabelianGeometry.Foundations.Valuations.Places.ConstantCompositum

noncomputable section

namespace PadicSections
namespace G
namespace AffineCurveCorrespondences

open B HR OrderBoundAtPoint RamifiedWittVectors FunctionFieldLFunctionRoots CharacterSumRootsModLevel EulerProductAndPowerSums KummerReductionSourceData

variable {K : Type} [Field K] {p : ℕ} [hp : Fact p.Prime] [CharP K p]

theorem valuation_lt_one_of_comap_eq (X : Cv K) (w w' : ValuationSubring (HE.Cl K)) {t : HE.Cl K} (htF : t ∈ X.F)
    (ht0 : t ≠ 0) (htv : w.valuation t < 1)
    (h : w'.comap (algebraMap X.F (HE.Cl K)) = w.comap (algebraMap X.F (HE.Cl K))) :
    w'.valuation t < 1 := by
  rw [valuation_lt_one_iff_inv_not_mem _ ht0] at htv ⊢
  have hi : t⁻¹ ∈ X.F := X.F.inv_mem htF
  intro hm
  apply htv
  have : (⟨t⁻¹, hi⟩ : X.F) ∈ w'.comap (algebraMap X.F (HE.Cl K)) := hm
  rw [h] at this
  exact this

theorem comap_ringEquiv_injective {A B' : Type} [Field A] [Field B'] (φ : A ≃+* B') :
    Function.Injective fun u : ValuationSubring B' => u.comap (φ : A →+* B') := by
  intro u u' h
  ext x
  have := SetLike.ext_iff.mp h (φ.symm x)
  simpa [ValuationSubring.mem_comap] using this

theorem finite_geometric_orbits_over_place (X : Cv K) (ka1 : Type) [Field ka1] [Finite ka1] [CharP ka1 p] [Algebra ka1 X.F]
    (hF : B.IsFunField ka1 X.F) (w : ValuationSubring (HE.Cl K)) {t : HE.Cl K} (htF : t ∈ X.F)
    (ht0 : t ≠ 0) (htv : w.valuation t < 1)
    (hconj : ∀ w₁ : ValuationSubring (HE.Cl K), w₁ ≠ ⊤ → ∀ (M : IntermediateField K (HE.Cl K)) w₂,
      (∀ z ∈ M, z ∈ w₁ ↔ z ∈ w₂) → ∃ τ ∈ M.fixingSubgroup, HE.act τ w₂ = w₁) :
    ∃ T : Finset (ValuationSubring (HE.Cl K)), ∀ w', w'.comap (algebraMap X.F (HE.Cl K)) =
      w.comap (algebraMap X.F (HE.Cl K)) → ∃ v ∈ T, ∃ g ∈ HE.barPart (K := K) p X.G, HE.act g v = w' := by
  classical
  have : CharP (HE.Cl K) p := charP_of_injective_algebraMap (algebraMap K (HE.Cl K)).injective p
  obtain ⟨φ, hφ, Φ, -, -, hΦ⟩ := galois_group_transport K X.F X.F (RingEquiv.refl _)
  set y : HE.Cl X.F := φ.symm t with hy
  have hyt : φ y = t := by rw [hy, φ.apply_symm_apply]
  have hyA : y = algebraMap X.F (HE.Cl X.F) ⟨t, htF⟩ := by
    rw [hy, φ.symm_apply_eq, hφ]; rfl
  have hfix : ∀ g : HE.GK X.F, GenusZeroPrimeToP.FixesConstants₂ p g → g y = y := fun g _ => by rw [hyA]; exact g.commutes _
  have hyk : y ∉ HE.kSet (K := X.F) p := by
    rintro ⟨n, hn, h⟩
    have ht : t ∈ HE.kSet (K := K) p := ⟨n, hn, by rw [← hyt, ← map_pow, h]⟩
    rw [valuation_constant₂ w ht ht0] at htv
    exact lt_irrefl _ htv
  obtain ⟨D, hD⟩ := PuncturedLineFrobeniusOrbits.boundedFibersFixedElement_of_constantExtension PuncturedLineFrobeniusOrbits.boundedFibersConstantExtension_holds p hp.out ka1 X.F hF y hfix hyk
  let f : ValuationSubring (HE.Cl K) → ValuationSubring (HE.Cl X.F) := fun u => u.comap (φ : HE.Cl X.F →+* HE.Cl K)
  have hfi : Function.Injective f := comap_ringEquiv_injective φ
  let P : Set (ValuationSubring (HE.Cl K)) := {w' | w'.comap (algebraMap X.F (HE.Cl K)) = w.comap (algebraMap X.F (HE.Cl K))}
  have hPv : ∀ w' ∈ P, (f w').valuation y < 1 := fun w' hw' => by
    rw [comap_valuation_lt_one_iff₄, hyt]; exact valuation_lt_one_of_comap_eq X w w' htF ht0 htv hw'
  have hPt : ∀ w' ∈ P, f w' ≠ ⊤ := fun w' hw' htop => by
    have h1 := hPv w' hw'
    have hy0 : y ≠ 0 := by intro h0; rw [h0, map_zero] at hyt; exact ht0 hyt.symm
    rw [valuation_lt_one_iff_inv_not_mem _ hy0, htop] at h1
    exact h1 (ValuationSubring.mem_top _)
  let R : ValuationSubring (HE.Cl K) → ValuationSubring (HE.Cl K) → Prop := fun a b => PuncturedLineFrobeniusOrbits.geometricallyDistinctPlaces p (f a) (f b)
  have hsym : ∀ a b, R a b → R b a := by
    rintro a b ⟨z, hz, hn⟩; exact ⟨z, hz, fun h => hn h.symm⟩
  have hirr : ∀ a, ¬ R a a := by rintro a ⟨z, -, hn⟩; exact hn Iff.rfl
  have hD' : ∀ T : Finset (ValuationSubring (HE.Cl K)), (T : Set (ValuationSubring (HE.Cl K))) ⊆ P → (T : Set (ValuationSubring (HE.Cl K))).Pairwise R → T.card ≤ D := by
    intro T hTP hTR
    rw [← Finset.card_image_of_injective T hfi]
    refine hD 0 (T.image f) ?_ ?_
    · intro a ha b hb hab
      obtain ⟨a', ha', rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨b', hb', rfl⟩ := Finset.mem_image.mp hb
      exact hTR ha' hb' fun h => hab (h ▸ rfl)
    · intro u hu
      obtain ⟨u', hu', rfl⟩ := Finset.mem_image.mp hu
      refine ⟨hPt u' (hTP hu'), ?_⟩
      simpa using hPv u' (hTP hu')
  obtain ⟨T, hTP, hT⟩ := exists_maximal_pairwise_finset P R hsym hirr D hD'
  refine ⟨T, fun w' hw' => ?_⟩
  obtain ⟨b, hbT, hnR⟩ := hT w' hw'
  have hag : ∀ z ∈ ConstantFieldExtension (p := p) X, z ∈ w' ↔ z ∈ b := by
    intro z hz
    by_contra hne
    apply hnR
    refine ⟨φ.symm z, fun g hg => ?_, ?_⟩
    · apply φ.injective
      rw [hΦ, φ.apply_symm_apply]
      exact fixes_constantFieldCompositum_of_fixes_constants X φ Φ hΦ g hg z hz
    · intro h
      apply hne
      have h2 : φ.symm z ∈ f b ↔ φ.symm z ∈ f w' := h
      simp only [f, ValuationSubring.mem_comap, RingEquiv.coe_toRingHom, RingEquiv.apply_symm_apply] at h2
      exact h2.symm
  have hw'top : w' ≠ ⊤ := by
    intro htop
    have := valuation_lt_one_of_comap_eq X w w' htF ht0 htv hw'
    rw [valuation_lt_one_iff_inv_not_mem _ ht0, htop] at this
    exact this (ValuationSubring.mem_top _)
  obtain ⟨τ, hτM, hτ⟩ := hconj w' hw'top (ConstantFieldExtension (p := p) X) b hag
  exact ⟨b, hbT, τ, mem_geometricPart_of_fixes_constantFieldExtension X hτM, hτ⟩

end AffineCurveCorrespondences
end G
end PadicSections
