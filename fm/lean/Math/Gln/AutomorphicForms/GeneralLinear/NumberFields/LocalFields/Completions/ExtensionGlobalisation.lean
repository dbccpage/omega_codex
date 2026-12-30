import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.LocalLanglandsCorollaries.Steps
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Parts.Footing

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open QuaternionForms (WeilGroup spinChar)
open scoped Classical

noncomputable section
namespace GeneralLinearForms.LocalBijection
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.GodementJacquetLocalFactors
open GeneralLinearForms.RankinSelbergDefinitions (AdeleTopologyProperties)
open GeneralLinearForms.GodementJacquet (Mx TsF muM)
open GeneralLinearForms.SpinorDefinitions (kv)
open GeneralLinearForms.Cuspidal (Eff Irred)
open GeneralLinearForms.Deligne (Weil IsArtinMap Constants IsDeligneLanglands)

namespace ExtensionLc
open SolubleGlobalisation IntermediateField
open scoped Pointwise
variable {p : Nat.Primes} (F : IntermediateField ℚ_[p] (PadicAlgCl p)) (N : IntermediateField ℚ (PadicAlgCl p)) [NumberField N] [IsGalois ℚ N]
abbrev emb : fixedField (image F N) →+* PadicAlgCl p := (algebraMap N (PadicAlgCl p)).comp (algebraMap (fixedField (image F N)) N)
variable {F N}
theorem completion [FiniteDimensional ℚ_[p] F] (h : F ≤ hull N) {v} (hv : PlaceOf (emb F N) v) :
    ∃ ι : kv v →+* PadicAlgCl p, Topology.IsEmbedding ι ∧ Set.range ι = F ∧ ι.comp (algebraMap _ _) = emb F N := by
  have m (y) : emb F N y ∈ F := mem_of_fixed fun g hg => have ⟨b, e⟩ := down (N := N) hg; (e y).symm.trans (congrArg Subtype.val (y.2 b))
  obtain ⟨ι, i, e, r⟩ := extend hv F m
  exact ⟨ι, i, r.trans (subset_antisymm (closure_minimal (Set.range_subset_iff.2 m) F.toSubmodule.closed_of_finiteDimensional) fun x => average F h), RingHom.ext e⟩
theorem alone {Q : Pl N} (hQ : PlaceOf (algebraMap N (PadicAlgCl p)) Q) (P : Ideal (𝓞 N)) [P.IsPrime]
    (h : P.under (𝓞 (fixedField (image F N))) = Q.asIdeal.under (𝓞 (fixedField (image F N)))) : P = Q.asIdeal := by
  obtain ⟨τ, hτ⟩ := Algebra.IsInvariant.exists_smul_of_under_eq (𝓞 (fixedField (image F N))) (𝓞 N) Gal(N/fixedField (image F N)) P Q.asIdeal h
  obtain ⟨g, -, e⟩ := lift (D := F) (N := N) ⟨τ.restrictScalars ℚ, (fixingSubgroup_fixedField (image F N)).le fun x => τ.commutes x⟩
  ext x
  rw [← Ideal.smul_mem_pointwise_smul_iff (a := τ), ← hτ, hQ, hQ]
  exact iff_of_eq (congrArg (· < 1) ((congrArg norm (e x)).trans (QuaternionForms.PadicAbsoluteGaloisGroup.norm_apply g _)))
theorem alone_below {K E N : Type} [Field K] [NumberField K] [Field E] [NumberField E] [Field N] [NumberField N] [Algebra K E] [Algebra E N] [Algebra K N]
    (s : algebraMap K N = (algebraMap E N).comp (algebraMap K E)) {Q : Pl N} (h : ∀ (P : Ideal (𝓞 N)) [P.IsPrime], P.under (𝓞 K) = Q.asIdeal.under (𝓞 K) → P = Q.asIdeal) (w : Pl E) :
    w.under (𝓞 K) = Q.under (𝓞 K) ↔ w = Q.under (𝓞 E) := by
  have : IsScalarTower K E N := .of_algebraMap_eq' s
  refine ⟨fun k => ?_, fun k => k ▸ IsDedekindDomain.HeightOneSpectrum.ext (Ideal.under_under _)⟩
  obtain ⟨P, _, o⟩ := Ideal.exists_ideal_over_prime_of_isIntegral_of_isDomain (S := 𝓞 N) w.asIdeal (by simp)
  rw [h P ((Ideal.under_under (B := 𝓞 E) P).symm.trans ((congrArg _ o).trans (congrArg (·.asIdeal) k)))] at o
  exact IsDedekindDomain.HeightOneSpectrum.ext o.symm
theorem exists_local [Footing] {K : Type} [Field K] [NumberField K] {t : K →+* PadicAlgCl p} {v} (good : GoodFieldModel.GoodField K) (h : PlaceOf t v) {ε : Constants} (hε : IsDeligneLanglands ε) :
    ∃ a, ∃ par : Map v t, IsLocal a ε par :=
  have ⟨a, ha, _⟩ := ((Deligne.endClassOf.2 K).1 p t v h).1
  have ⟨par, c, _⟩ := s_correspondence K p t v a ε good ha hε
  ⟨a, par, ha, hε, c⟩
end ExtensionLc

open ExtensionLc SolubleGlobalisation IntermediateField in
theorem c_extension [Footing] : EveryExtension := fun p F F' _ le => by
  have : FiniteDimensional ℚ_[p] F := .of_injective (inclusion le).toLinearMap (inclusion_injective le)
  obtain ⟨N, _, _, s, h⟩ := cover F'
  have : NumberField N := ⟨⟩
  have sub : fixedField (image F N) ≤ fixedField (image F' N) := fixedField_le (Subgroup.map_mono (fixingSubgroup_le le))
  let A := (inclusion sub).toRingHom.toAlgebra
  obtain ⟨Q, hQ⟩ := PlaceOfEmbedding₆.place (algebraMap N (PadicAlgCl p))
  have hv : PlaceOf (emb F N) (Q.under _) := ArtinMapIndependence.place_below hQ _
  have hw : PlaceOf (emb F' N) (Q.under _) := ArtinMapIndependence.place_below hQ _
  obtain ⟨ι, i, r, e⟩ := completion (le.trans h) hv
  obtain ⟨ι', i', r', e'⟩ := completion h hw
  obtain ⟨ε, hε, -⟩ := Deligne.endConstantsOf
  have g (D : IntermediateField ℚ_[p] (PadicAlgCl p)) := (local_langlands_premises (fixedField (image D N))).2.2.2.2 N inferInstance s
  obtain ⟨a, par, l⟩ := exists_local (g F) (place (t := ι.comp (algebraMap _ _)) i.continuous fun _ => rfl) hε
  obtain ⟨a', par', l'⟩ := exists_local (g F') (place (t := ι'.comp (algebraMap _ _)) i'.continuous fun _ => rfl) hε
  exact ⟨_, _, _, _, _, _, A, _, _, ι, ι', i, r, i', r', g F, g F', alone_below rfl (alone hQ), by rw [e, e']; rfl, a, a', ε, par, par', l, l'⟩

end GeneralLinearForms.LocalBijection
