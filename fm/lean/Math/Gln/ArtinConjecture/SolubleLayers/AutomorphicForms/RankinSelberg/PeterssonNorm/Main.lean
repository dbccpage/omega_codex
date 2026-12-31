import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.RankinSelberg.PeterssonNorm.FactorizableVectors
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.RankinSelberg.PeterssonNorm.FactorizableProduct
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.RankinSelberg.PeterssonNorm.EulerProductResidue
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.RankinSelberg.PeterssonNorm.KirillovProducts
import Gln.ArtinConjecture.GaloisFields.Adeles.AdditiveCharacter.Main
open NumberField MeasureTheory Filter
open scoped ComplexConjugate Classical
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace ArtinSoluble.X.A12.Norm
open ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.PW ArtinGalois.AutomorphicHeckeAnalysis.ConverseTheoremMasses ArtinGalois.AutomorphicHeckeAnalysis.MassIdentityPieces ArtinGalois.AutomorphicHeckeAnalysis.SpectralProjectionPieces ArtinGalois.AutomorphicHeckeAnalysis.MassGlobalUnfolding
open RamanujanSelberg.AdelicModelIsomorphism (e)

theorem petersson_slab_eq_prod {K : Type} [Field K] [NumberField K] {n : ℕ} (Z : ArtinGalois.AdelicMeasuresSpectralDensities.Fix K (n + 1)) (S : Finset (RankinSelbergTheory.Pl K)) :
    ∃ c : (RankinSelbergTheory.ArchimedeanGL₃ K (n + 1) → ℂ) → (RankinSelbergTheory.ArchimedeanGL₃ K (n + 1) → ℂ) → ℂ, ∀ C : Kind K (n + 1), C.S = S → ∀ U : Unram n S C.χ, U.IsCasselmanShalikaOutside C.W → ∀ x y : BoundedCuspFunction C,
      ∫ g in Z.D ∩ {g | 1 ≤ RankinSelbergTheory.ad (e g) ∧ RankinSelbergTheory.ad (e g) ≤ 2}, x.φ (e g) * conj (y.φ (e g)) ∂Z.μ =
        c x.w y.w * U.r * ∏ v ∈ S, AutomorphicRepresentationsGL.intN fun h => x.W v (LocalHarmonicAnalysis.MirabolicRankinSelberg.emb n.le_succ h) * conj (y.W v (LocalHarmonicAnalysis.MirabolicRankinSelberg.emb n.le_succ h)) := by
  obtain ⟨μ, hμ⟩ : ∃ μ : Measure (AutomorphicRepresentationsGL.G1 K (Fin (n + 1))), μ.IsHaarMeasure := ⟨Measure.haar, inferInstance⟩
  obtain ⟨D, -, fd⟩ := RankinSelbergTheory.L2.exists_fd (AutomorphicRepresentationsGL.Γ1 K (Fin (n + 1)))
  obtain ⟨c, hc⟩ := petersson S hμ (fd μ)
  obtain ⟨d, -, hd⟩ := exists_slab' Z μ (fd μ)
  refine ⟨fun w w' => d * c w w', fun C eq U cs x y => ?_⟩
  rw [hd (fun g => x.φ g * conj (y.φ g)) (fun γ g => by rw [x.pure.cu.inv, y.pure.cu.inv]) fun τ g => ?_, hc C eq U cs]
  · simp only [mul_assoc]
  · rw [x.cen, y.cen, map_mul, mul_mul_mul_comm, Complex.mul_conj, Circle.normSq_coe, Complex.ofReal_one, one_mul]

variable {k k' L K : Fld} [NumberField k] [IsCMField k] [NumberField K] [NumberField L] {hS : Setting k k' L K}

theorem exists_above (S : Finset (RamanujanSelberg.Pl k)) : ∃ E : Finset (places k).V, ∀ Sg, E ⊆ Sg → S ⊆ above Sg := by
  have (w : RamanujanSelberg.Pl k) : ∃ v : (places k).V, w = v.1 ∨ w = conjOf v.1 := by
    by_cases c : Chosen w
    · exact ⟨⟨w, c⟩, .inl rfl⟩
    · exact ⟨⟨conjOf w, by rw [Chosen, Norm.conjOf_conjOf]; exact asymm (not_not.1 c)⟩, .inr (Norm.conjOf_conjOf w).symm⟩
  choose v hv using this
  exact ⟨S.image v, fun Sg sub w m => Finset.mem_biUnion.2 ⟨v w, sub (Finset.mem_image_of_mem v m), by simpa using hv w⟩⟩

set_option maxHeartbeats 1000000 in
theorem norm_of_unr (H : Hyps) (hk : BaseField k) (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants) (g : GlobalChoices k) {n : ℕ} (hn : 1 ≤ n)
    {Sg : Finset (places k).V} (ur : (g.Z (2 * n + 1)).Unr (above Sg)) : ∃ c : (InfinitePlace k → Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℂ → ℂ) →
      (InfinitePlace k → Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℂ → ℂ) → ℂ,
    ∀ (Tw : Tower2 k), Tw.N = 2 * n + 1 → (W0 T Tw n gc).S ⊆ Sg → ∀ i (τ : ArtinGalois.PW.Mem Tw i) (π : Form k) φ φ' Wi Wi' Wf Wf',
      Match T gc Tw n i τ π → Iso τ φ → Iso τ φ' → WhittakerFactorsOverPlaces g φ Wi Wf → WhittakerFactorsOverPlaces g φ' Wi' Wf' → SphOff Sg Wf → SphOff Sg Wf' →
      peterssonProduct g φ φ' = c Wi Wi' * (PartialRankinSelbergResidue (base T) Sg π : ℂ) * ∏ v ∈ Sg, localKirillovProduct g v Wf Wf' := by
  obtain ⟨c, hc⟩ := petersson_slab_eq_prod (g.Z (2 * n + 1)) (above Sg)
  obtain ⟨d, hd⟩ := prod_localKirillovProduct g n Sg
  refine ⟨fun Wi Wi' => c (infProd Wi) (infProd Wi') * d, fun Tw hN sub i τ π f f' Wi Wi' Wf Wf' M iso iso' fac fac' sph sph' => ?_⟩
  obtain ⟨α, Λ, sat, eu, ne, lim⟩ := exists_res H hk hn hN sub M
  let U : Unram (2 * n) (above Sg) (chi (g.Z (2 * n + 1))) :=
    ⟨fun v => (g.Z (2 * n + 1)).ψl v, character_superdiagonalSum_local _, α, fun v m i => by simp [(sat v m).1 i, SymplecticTransfer.one_lt_residueCard₇], Λ, eu, _, Complex.ofReal_ne_zero.2 ne, lim⟩
  have key {f : RamanujanSelberg.G k (2 * n + 1) → ℂ} {Wi Wf} (iso : Iso τ f) (fac : WhittakerFactorsOverPlaces g f Wi Wf) (sph : SphOff Sg Wf) :
      ∃ φ : RankinSelbergTheory.G k (2 * n + 1) → ℂ, f = (fun x => φ (e x)) ∧ RamanujanSelberg.Cb φ ∧ Pure (chi (g.Z (2 * n + 1))) φ (infProd Wi) Wf ∧ U.IsCasselmanShalikaOutside Wf := by
    obtain ⟨φ, rfl⟩ : ∃ φ : RankinSelbergTheory.G k (2 * n + 1) → ℂ, f = fun x => φ (e x) := ⟨fun y => f (e.symm y), funext fun x => congrArg f (e.symm_apply_apply x).symm⟩
    obtain ⟨cusp, f₀, ⟨c₀, mem⟩, eig⟩ := iso
    have cb := cb_of_isCuspForm_comp cusp
    have p := pure_of_factorizable_whittaker cb fac sph
    refine ⟨φ, rfl, cb, p, fun v m => ?_⟩
    obtain ⟨temp, out, eq⟩ := sat v m
    have s := mem.2.2.1 ⟨v, out⟩
    rw [eq] at s
    exact p.isCasselmanShalika_of_hecke_eigenfunction (unram_of_unr ur m) (α := α v) (fun j => norm_ne_zero_iff.1 (by simp [temp])) (sph v (notMem_above.1 m)) c₀.ne s (eig v out)
  obtain ⟨φ, rfl, cb, p, cs⟩ := key iso fac sph
  obtain ⟨φ', rfl, cb', p', cs'⟩ := key iso' fac' sph'
  have same (v) (m : v ∉ above Sg) : Wf v = Wf' v := isCasselmanShalika_unique (cs v m) (cs' v m)
  obtain ⟨ω, z, z'⟩ := exists_common_central cb cb' p p' ((above Sg).eventually_cofinite_notMem.mono same)
  obtain ⟨B, b⟩ := cb.bdd
  obtain ⟨B', b'⟩ := cb'.bdd
  have := hc ⟨_, above Sg, Wf, ω, max B B'⟩ rfl U cs ⟨φ, _, Wf, p, fun x => le_max_of_le_left (b x), z, fun _ _ => rfl⟩
    ⟨φ', _, Wf', p', fun x => le_max_of_le_right (b' x), z', fun v m => (same v m).symm⟩
  simp only [peterssonProduct, determinantSlab₂, ab_eq]
  refine (this.trans (congrArg _ (hd Wf Wf'))).trans ?_
  show c (infProd Wi) (infProd Wi') * (PartialRankinSelbergResidue (base T) Sg π : ℂ) * _ = _
  ring

theorem peterssonProductFormula_holds : PeterssonProductFormula := by
  intro H k _ _ k' L K _ _ hS T gc hk g n _ hn
  obtain ⟨S, ur⟩ := (ArtinGalois.AdelicMeasuresSpectralDensities.zPsi_holds k _ (g.Z (2 * n + 1))).2
  obtain ⟨E, hE⟩ := exists_above S
  exact ⟨E, fun Sg sub => norm_of_unr H hk T gc g hn (ur _ (hE Sg sub))⟩

end ArtinSoluble.X.A12.Norm
