import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.KummerDatum.Main

noncomputable section

namespace PadicSections
namespace G

def KummerValueEquivariant : Prop :=
  ∀ (p l : ℕ) (K : Type) [Field K] (D : HE.Datum K) (io : D.Om → HE.Cl K),
    HE.IsEquivariantConstantEmbedding p D io →
    ∀ d : KummerDatumOverConstants p l D io, ∀ φ : Multiplicative d.DD →* Multiplicative d.DD,
      (∀ s x, φ (d.sDD s x) = d.sDD s (φ x)) →
      ∀ (s : HE.GK K) (u : D.Om) (y : HE.Cl K) (si : d.k ≃+* d.k),
        (d.toFree (φ.comp d.ka)).HasTwistedCharacterValue u y si →
        ∃ si' : d.k ≃+* d.k, (d.toFree (φ.comp d.ka)).HasTwistedCharacterValue (s • u) (s y) si'

theorem smul_mem_k0 {K : Type} [Field K] {p l : ℕ} {D : HE.Datum K} {io : D.Om → HE.Cl K}
    (d : KummerDatumOverConstants p l D io) (s : HE.GK K) (x : D.Om) (hx : x ∈ d.k0) : s • x ∈ d.k0 := by
  rw [d.k0_eq] at hx ⊢
  obtain ⟨n, hn, h⟩ := hx
  exact ⟨n, hn, by rw [← smul_pow', h]⟩

theorem placeOfValuesAndRing_of_kummerValueEquivariant (hE : KummerValueEquivariant) : PlaceOfValuesAndRing := by
  intro p l hp hl hpl ka K _ _ _ _ _ hK D hR io ch hKo d φ hφi hφs si₀ g hg₁ hg₂ RR pi hloc
    hdiff hgg
  have hio : HE.IsEquivariantConstantEmbedding p D io := hKo.1
  have hGGs : ∀ (s : HE.GK K) (u : D.Om), u ∈ (d.toFree (φ.comp d.ka)).GG →
      s • u ∈ (d.toFree (φ.comp d.ka)).GG ∧ g (s • u) = s (g u) := by
    intro s u hu
    obtain ⟨si', hsi'⟩ := hE p l K D io hio d φ hφs s u (g u) si₀ (hg₁ u hu)
    have hmem : s • u ∈ (d.toFree (φ.comp d.ka)).GG := by
      refine ⟨fun h0 => hu.1 ?_, _, _, hsi'⟩
      have := smul_mem_k0 d s⁻¹ _ h0
      rwa [inv_smul_smul] at this
    exact ⟨hmem, ((hg₂ _ hmem _ _ hsi').1).symm⟩
  have hpi : ∀ (v : D.Om) (hv : v ∈ RR), v ∈ (d.toFree (φ.comp d.ka)).GG → pi ⟨v, hv⟩ = g v := by
    intro v hv hG
    obtain ⟨_, h⟩ := hgg v hG
    exact h
  have hdiff' : ∀ x : RR, ∃ y : D.Om, y ∈ (d.toFree (φ.comp d.ka)).GG ∧
      ∃ y' : D.Om, y' ∈ (d.toFree (φ.comp d.ka)).GG ∧ (x : D.Om) = y - y' := by
    intro x
    obtain ⟨y, hy, y', hy', he⟩ := hdiff x
    exact ⟨y, hy, y', hy', he⟩
  have hRRs : ∀ (s : HE.GK K) (x : D.Om), x ∈ RR → s • x ∈ RR := by
    intro s x hx
    obtain ⟨y, hy, y', hy', he⟩ := hdiff' ⟨x, hx⟩
    have he' : x = y - y' := he
    rw [he', smul_sub]
    exact RR.sub_mem (hgg _ (hGGs s y hy).1).1 (hgg _ (hGGs s y' hy').1).1
  refine ⟨RR, fun s x => ⟨fun h => ?_, hRRs s x⟩, pi, ⟨fun x hx => hloc x hx.ne_zero⟩, ?_⟩
  · have := hRRs s⁻¹ _ h
    rwa [inv_smul_smul] at this
  · intro s x hsx
    obtain ⟨y, hy, y', hy', he⟩ := hdiff' x
    have hyR := (hgg _ hy).1
    have hy'R := (hgg _ hy').1
    have hx : x = ⟨y, hyR⟩ - ⟨y', hy'R⟩ := Subtype.ext he
    have hsR := (hgg _ (hGGs s y hy).1).1
    have hs'R := (hgg _ (hGGs s y' hy').1).1
    have hsx' : (⟨s • (x : D.Om), hsx⟩ : RR) = ⟨s • y, hsR⟩ - ⟨s • y', hs'R⟩ :=
      Subtype.ext (by
        show s • (x : D.Om) = s • y - s • y'
        rw [he, smul_sub])
    rw [hsx', map_sub, hx, map_sub, hpi _ _ (hGGs s y hy).1, hpi _ _ (hGGs s y' hy').1,
      hpi _ _ hy, hpi _ _ hy', (hGGs s y hy).2, (hGGs s y' hy').2, map_sub]

end G
end PadicSections
