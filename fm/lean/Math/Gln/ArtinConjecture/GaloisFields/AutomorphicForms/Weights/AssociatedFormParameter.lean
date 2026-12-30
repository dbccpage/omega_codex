import Gln.ArtinConjecture.GaloisFields.Statements.AutomorphicForms.Defs
import Gln.Functoriality.SmallRank.PadicGroups.JacquetExponents.PolynomialRoots
import Gln.Functoriality.SmallRank.RealGroups.Capelli.KFiniteVectors
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspFormVectors.CompactAveraging
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspFormVectors.LocalHeckeOperators
import Gln.Functoriality.SmallRank.RealGroups.LanglandsClassification.Main
import Gln.Functoriality.SmallRank.AutomorphicForms.ArthurClozel.InfinitesimalCharacters
set_option autoImplicit false
open NumberField Filter
noncomputable section
namespace ArtinGaloisProofs.WeightConventionPairing

theorem pair {N : ℕ} {φ : Multiset (ℤ × ℂ)} (A : Fin N → ℤ) (hb : ∀ x ∈ φ, |x.2.re| < 1 / 2)
    (hp : AutomorphicRepresentationsGL.pz φ = Finset.univ.val.map fun i => (A i : ℂ))
    (hq : AutomorphicRepresentationsGL.antiholomorphicExponents φ = Finset.univ.val.map fun i => -(A i : ℂ)) :
    φ = Finset.univ.val.map fun i => (2 * A i, (0 : ℂ)) := by
  have key : ∀ x ∈ φ, x = (⌊2 * (x.2 + (x.1 : ℂ) / 2).re⌋, (0 : ℂ)) := by
    intro x hx
    have m1 : x.2 + (x.1 : ℂ) / 2 ∈ AutomorphicRepresentationsGL.pz φ := Multiset.mem_map.2 ⟨x, hx, rfl⟩
    have m2 : x.2 - (x.1 : ℂ) / 2 ∈ AutomorphicRepresentationsGL.antiholomorphicExponents φ := Multiset.mem_map.2 ⟨x, hx, rfl⟩
    rw [hp, Multiset.mem_map] at m1
    rw [hq, Multiset.mem_map] at m2
    obtain ⟨i, -, hi⟩ := m1
    obtain ⟨j, -, hj⟩ := m2
    have h2 : 2 * x.2 = ((A i - A j : ℤ) : ℂ) := by push_cast; linear_combination (-1 : ℂ) * hi + (-1 : ℂ) * hj
    have hre : 2 * x.2.re = ((A i - A j : ℤ) : ℝ) := by
      have := congrArg Complex.re h2
      rw [Complex.intCast_re] at this
      simpa using this
    have hz : A i - A j = 0 := by
      have hlt : |((A i - A j : ℤ) : ℝ)| < 1 := by
        rw [← hre, abs_mul, abs_two]; linarith [hb x hx]
      have : |A i - A j| < 1 := by exact_mod_cast hlt
      exact Int.abs_lt_one_iff.1 this
    have h0 : x.2 = 0 := by
      rw [hz, Int.cast_zero] at h2
      simpa using h2
    refine Prod.ext ?_ h0
    show x.1 = _
    rw [h0, zero_add]
    have : 2 * ((x.1 : ℂ) / 2).re = (x.1 : ℝ) := by simp; ring
    rw [this, Int.floor_intCast]
  calc φ = φ.map (fun x => (⌊2 * (x.2 + (x.1 : ℂ) / 2).re⌋, (0 : ℂ))) := by
        conv_lhs => rw [← Multiset.map_id' φ]
        exact Multiset.map_congr rfl key
    _ = (AutomorphicRepresentationsGL.pz φ).map (fun z => (⌊2 * z.re⌋, (0 : ℂ))) := by rw [AutomorphicRepresentationsGL.pz, Multiset.map_map]; rfl
    _ = _ := by
      rw [hp, Multiset.map_map]
      refine Multiset.map_congr rfl fun i _ => Prod.ext ?_ rfl
      show ⌊2 * ((A i : ℤ) : ℂ).re⌋ = 2 * A i
      rw [Complex.intCast_re, show (2 : ℝ) * (A i : ℝ) = ((2 * A i : ℤ) : ℝ) by push_cast; ring, Int.floor_intCast]

variable {K : Type} [Field K] [NumberField K] {n : ℕ}

open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.Loc in
theorem std_fin (π : AutomorphicRepresentationsGL.Cusp K (Fin n)) (w : AutomorphicRepresentationsGL.CP K) :
    ∃ (a : Fin n → ℤ × ℂ) (T : _), (Antitone fun i => (a i).2.re) ∧ π.parC w = Finset.univ.val.map a ∧
      AutomorphicRepresentationsGL.IsGKModuleMap (AutomorphicRepresentationsGL.jC w) (Submodule.span ℂ (AutomorphicRepresentationsGL.principalSeriesKFinite fun i => AutomorphicRepresentationsGL.chC (a i).1 (a i).2)) π.1 T ∧
      (∀ f ∈ Submodule.span ℂ (AutomorphicRepresentationsGL.principalSeriesKFinite fun i => AutomorphicRepresentationsGL.chC (a i).1 (a i).2), T f ∈ π.fin) ∧
      ∃ f ∈ Submodule.span ℂ (AutomorphicRepresentationsGL.principalSeriesKFinite fun i => AutomorphicRepresentationsGL.chC (a i).1 (a i).2), T f ≠ 0 := by
  obtain ⟨M', m0', m1', m2'⟩ := LocalHarmonicAnalysis.NumberFieldFlath.ArchimedeanFlathFactors.flC π w
  obtain ⟨φ0, ⟨a, ha, -, hm⟩, -⟩ := LocalHarmonicAnalysis.Lr.G.twC LocalHarmonicAnalysis.langlandsUnitaryComplex₂ m0'
  obtain ⟨φ, ⟨T, hT, hTf, y, hy, rfl⟩, h0⟩ := RamanujanSelberg.CapelliAlongHomomorphism.ex_ne π m2'
  obtain ⟨S, hS, f₁, hf₁, hne⟩ := hm
  obtain ⟨T', hT', f, hf, e⟩ := RamanujanSelberg.CapelliAlongHomomorphism.core π.1 m1' (isGK_span_prin) ⟨S, hS, f₁, hf₁, hne⟩ hT ⟨y, hy, rfl⟩
  have hpar : π.parC w = Finset.univ.val.map a :=
    ((LocalHarmonicAnalysis.parC_jC_iff_eq π w _).1 ⟨a, ha, rfl, T', hT', f, hf, e.symm ▸ h0⟩).symm
  have hd : ∀ f ∈ Submodule.span ℂ (AutomorphicRepresentationsGL.principalSeriesKFinite fun i => AutomorphicRepresentationsGL.chC (a i).1 (a i).2), ∀ X,
      AutomorphicRepresentationsGL.lieDerivativeAlong (MonoidHom.id _) X (S f) = S (AutomorphicRepresentationsGL.lieDerivativeAlong (MonoidHom.id _) X f) :=
    fun f hf X => funext fun g => ((hS f hf).2.2 X g).deriv
  refine ⟨a, T ∘ₗ S, ha, hpar, fun f hf => ⟨(hT _ (hS f hf).1).1, fun k hk => ?_, fun X g => ?_⟩,
    fun f hf => hTf _ (hS f hf).1, ?_⟩
  · rw [LinearMap.comp_apply, (hS f hf).2.1 k hk]
    exact (hT _ (hS f hf).1).2.1 k hk
  · have h2 := (hT _ (hS f hf).1).2.2 X g
    rw [hd f hf X] at h2
    exact h2
  · have hQ : AutomorphicRepresentationsGL.IsGK ((Submodule.span ℂ (AutomorphicRepresentationsGL.principalSeriesKFinite fun i => AutomorphicRepresentationsGL.chC (a i).1 (a i).2)).map S) := by
      rintro _ ⟨f, hf, rfl⟩
      have h := m1'.1 (S f) (hS f hf).1
      exact ⟨h.1, h.2.1, fun k hk => ⟨SymplecticTransfer.rt k f, (isGK_span_prin f hf).2.2.1 k hk, (hS f hf).2.1 k hk⟩,
        fun X => ⟨_, (isGK_span_prin f hf).2.2.2 X, (hd f hf X).symm⟩⟩
    rcases m1'.2.2.1 _ (Submodule.map_le_iff_le_comap.2 fun f hf => (hS f hf).1) hQ with h | h
    · exact absurd ((Submodule.mem_bot ℂ).1 (h ▸ Submodule.mem_map_of_mem hf₁)) hne
    · obtain ⟨f₂, hf₂, rfl⟩ := h.symm ▸ hy
      exact ⟨f₂, hf₂, h0⟩

open RamanujanSelberg in
theorem fin_form (π : AutomorphicRepresentationsGL.Cusp K (Fin n)) (hn : 0 < n) (hu : π.Unitary) (e : RamanujanSelberg.G K n ≃ₜ* RamanujanSelberg.GK K n) (he : RamanujanSelberg.IsAdelicModelComparison e)
    {ψ : RamanujanSelberg.GK K n → ℂ} (hψ : ψ ∈ π.fin) (h0 : ψ ≠ 0) :
    RamanujanSelberg.IsCuspForm (fun g => ψ (e g)) ∧ ∀ᶠ v : RamanujanSelberg.Pl K in cofinite, RamanujanSelberg.Sat v (fun g => ψ (e g)) (RamanujanSelberg.satR π v) := by
  refine ⟨RamanujanSelberg.isoD RamanujanSelberg.isoB RamanujanSelberg.sanDom K n e ψ he (RamanujanSelberg.bdd K n π hn hu ψ hψ h0), ?_⟩
  obtain ⟨-, hjF, -⟩ := RamanujanSelberg.isoB K n e he
  filter_upwards [RamanujanSelberg.FiniteVectorLocalAveraging.ev_fix π hψ, (LocalHarmonicAnalysis.flathAll K n π).unr] with v hk hs
  obtain ⟨hK, -, -, -⟩ := RamanujanSelberg.hkL K n v
  obtain ⟨-, hloc, hsph, hsat⟩ := RamanujanSelberg.satakeLocalComponentProperties_holds K n π v
  obtain ⟨α, hα⟩ := hsph.1 (hs _ hloc)
  refine ⟨?_, ?_, ?_⟩
  · rw [hsat α hα]; simp
  · intro k hk' g
    show ψ (e (g * finitePlaceEmbedding v k)) = ψ (e g)
    rw [map_mul, hjF]
    exact congrFun (hk k (hK ▸ hk')) (e g)
  · intro ϖ hϖ i hi g
    have h := RamanujanSelberg.upH RamanujanSelberg.hkL RamanujanSelberg.satakeLocalComponentProperties_holds K n π v α hα ψ hψ hk ϖ hϖ i hi (e g)
    rw [hsat α hα]
    simp only [hecke, map_mul, hjF]
    exact h

theorem complexParameter_of_linked {φ : RamanujanSelberg.G K n → ℂ} (hs : ArtinGalois.Aut.Sph φ) (π : AutomorphicRepresentationsGL.Cusp K (Fin n)) (hn : 0 < n) (hu : π.Unitary)
    (hl : RamanujanSelberg.Link φ π) (w : InfinitePlace K) (hw : w.IsComplex) : ArtinGalois.Aut.HasComplexLocalParameter w hw φ (π.parC ⟨w, hw⟩) := by
  obtain ⟨e, he⟩ := RamanujanSelberg.exists_adelicModelComparison K n
  obtain ⟨a, T, ha, hpar, hT, hTf, f₀, hf₀, hne⟩ := std_fin π ⟨w, hw⟩
  let L : (RamanujanSelberg.GK K n → ℂ) →ₗ[ℂ] (RamanujanSelberg.G K n → ℂ) := LinearMap.funLeft ℂ ℂ e
  have hj : ∀ g h, e (g * RamanujanSelberg.infinitePlaceEmbedding w (InfinitePlace.Completion.ringEquivComplexOfIsComplex hw) h) =
      e g * AutomorphicRepresentationsGL.jC ⟨w, hw⟩ h := fun g h => by
    rw [map_mul, (RamanujanSelberg.isoB K n e he).2.2.2.1 ⟨w, hw⟩ h]
  refine ⟨a, ha, hpar, L ∘ₗ T, fun f hf => ⟨?_, fun k hk => ?_, fun X g => ?_⟩, f₀, hf₀, ?_⟩
  · by_cases h0 : T f = 0
    · rw [LinearMap.comp_apply, h0, map_zero]; exact Submodule.zero_mem _
    · obtain ⟨h1, h2⟩ := fin_form π hn hu e he (hTf f hf) h0
      refine Submodule.subset_span ⟨hs, h1, ?_⟩
      filter_upwards [h2] with v hv b hb
      rw [← ((RamanujanSelberg.linkedFormLocalComparison_holds RamanujanSelberg.hkL RamanujanSelberg.satakeLocalComponentProperties_holds K n φ π v hl).1 b hb).2]
      exact hv
  · funext g
    show T (SymplecticTransfer.rt k f) (e g) = T f (e (g * _))
    rw [hj, (hT f hf).2.1 k hk]
    rfl
  · show HasDerivAt (fun t : ℝ => T f (e (g * _))) _ 0
    simp only [hj]
    exact (hT f hf).2.2 X (e g)
  · intro h
    apply hne
    funext x
    obtain ⟨g, rfl⟩ := e.surjective x
    exact congrFun h g

end ArtinGaloisProofs.WeightConventionPairing
