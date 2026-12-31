import Gln.ArtinConjecture.GaloisFields.TraceFormula.SpectralMeasure.UnramifiedRoots
import Gln.ArtinConjecture.GaloisFields.TraceFormula.SpectralMeasure.TwistedSumData
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField Complex Filter
noncomputable section
open scoped Classical
namespace ArtinGaloisProofs.SliceSpectralMeasureAssembly
open ArtinGaloisProofs.SliceSpectralMeasureAssembly ArtinGalois.PW DworkFamily.St ArtinGalois.Pair ArtinGalois.Aut

theorem card_satakeRoots {k : Fld} [NumberField k] {n : ℕ} (ρ : AutomorphicRepresentationsGL.Cusp k (Fin n)) (v : RamanujanSelberg.Pl k) (hs : (ρ.loc v).Sph) :
    (RamanujanSelberg.satR ρ v).card = n := by
  obtain ⟨-, -, h1, h2⟩ := RamanujanSelberg.satakeLocalComponentProperties_holds k n ρ v
  obtain ⟨α, hα⟩ := h1.1 hs
  simp [h2 α hα]

theorem tw_all {k : Fld} [NumberField k] {n n' : ℕ} (hpos : 0 < n) (h : n' = n) (ρ : AutomorphicRepresentationsGL.Cusp k (Fin n))
    (ρ' : AutomorphicRepresentationsGL.Cusp k (Fin n')) (z : ℂ)
    (key : ∀ᶠ v in cofinite, (ρ.loc v).Sph ∧ (ρ'.loc v).Sph ∧
      RamanujanSelberg.satR ρ v = (RamanujanSelberg.satR ρ' v).map (· * ((RamanujanSelberg.q v : ℝ) : ℂ) ^ (-z))) :
    ∀ v, (ρ.loc v).Sph → (ρ'.loc v).Sph ∧ RamanujanSelberg.satR ρ v = (RamanujanSelberg.satR ρ' v).map (· * ((RamanujanSelberg.q v : ℝ) : ℂ) ^ (-z)) := by
  subst h
  have hc : ∀ u : RamanujanSelberg.Pl k, ((RamanujanSelberg.q u : ℝ) : ℂ) ^ (-z) ≠ 0 := fun u => by
    rw [Ne, Complex.cpow_eq_zero_iff]; exact fun h => q_ne_zero' u h.1
  have e' : ∀ᶠ u in cofinite, RamanujanSelberg.satR ρ' u = RamanujanSelberg.satR (ρ.twAbs (-z)) u := by
    filter_upwards [key] with u ⟨s1, s2, e⟩
    have h2 := ArtinGaloisProofs.sm2_count.satake_eq_map_satake_twistAbs ρ (-z) u s1
    rw [e] at h2
    exact Multiset.map_injective (mul_left_injective₀ (hc u)) h2
  intro v hv
  obtain ⟨-, hsph, hsat⟩ := RamanujanSelberg.strongMultiplicityOneSatake_holds k n' ρ' (ρ.twAbs (-z)) hpos e' v
  have hvt := ArtinGaloisProofs.sm2_count.sph_tw ρ (-z) v hv
  refine ⟨hsph.2 hvt, ?_⟩
  have := ArtinGaloisProofs.sm2_count.satake_eq_map_satake_twistAbs ρ (-z) v hv
  rw [← hsat] at this
  exact this

theorem cov_one (hTN : ArtinGalois.PW.TwNorm) (hT : ArtinGalois.AutomorphicAnalyticInputs.Tree) (hNP : ArtinGalois.BaseChangeIntermediate.NearPar) {k : Fld} [NumberField k]
    [IsCMField k] (f : RamanujanSelberg.Form k) (hf : Sph f.φ) : ∃ (π₁ : Form k) (s : ℝ), π₁.out.1.n = f.n ∧
      ∀ v b, ArtinGaloisProofs.SatakeRangeMeasurable.A f v b → b.card = f.n ∧ ArtinGalois.Aut.Unr v π₁.out.1.φ ∧
        ∀ j, 0 < j → ps b j = ((RamanujanSelberg.q v : ℝ) : ℂ) ^ (-(s * I * j)) * ps (roots π₁.out.1 v) j := by
  obtain ⟨g, s, hg, hae⟩ := hTN k f hf
  let π₁ : Form k := Quotient.mk _ (⟨g, hg⟩ : NormalizedSphericalForm k)
  have hno : ArtinGalois.Pair.Near π₁.out.1 g := Quotient.mk_out (s := near) (⟨g, hg⟩ : NormalizedSphericalForm k)
  have hos : Sph π₁.out.1.φ := π₁.out.2.1
  have hae2 : ∀ᶠ v in cofinite, ∀ m, 0 < m →
      cuspFormDatum f v m = cuspFormDatum π₁.out.1 v m * ((RamanujanSelberg.q v : ℝ) : ℂ) ^ (-(s * Complex.I) * m) := by
    filter_upwards [hae, hno] with v h1 h2
    intro m hm
    rw [h1 m hm, h2 m hm]
  obtain ⟨ρ, hU, hl⟩ := ArtinGaloisProofs.a12_l1d.down_form f
  obtain ⟨ρ', hU', hl'⟩ := ArtinGaloisProofs.a12_l1d.down_form π₁.out.1
  have hL : ∀ v a, RamanujanSelberg.Sat v f.φ a → (ρ.loc v).Sph ∧ RamanujanSelberg.satR ρ v = a := fun v a h =>
    (RamanujanSelberg.linkedFormLocalComparison_holds RamanujanSelberg.hkL RamanujanSelberg.satakeLocalComponentProperties_holds k f.n f.φ ρ v hl).1 a h
  have hL' : ∀ v a, RamanujanSelberg.Sat v π₁.out.1.φ a → (ρ'.loc v).Sph ∧ RamanujanSelberg.satR ρ' v = a := fun v a h =>
    (RamanujanSelberg.linkedFormLocalComparison_holds RamanujanSelberg.hkL RamanujanSelberg.satakeLocalComponentProperties_holds k π₁.out.1.n π₁.out.1.φ ρ' v hl').1 a h
  set z : ℂ := s * Complex.I with hz
  have key : ∀ᶠ v in cofinite, (ρ.loc v).Sph ∧ (ρ'.loc v).Sph ∧
      RamanujanSelberg.satR ρ v = (RamanujanSelberg.satR ρ' v).map (· * ((RamanujanSelberg.q v : ℝ) : ℂ) ^ (-z)) := by
    filter_upwards [hae2, ArtinGaloisProofs.a12_l1d.sat_down f hf ρ hl, ArtinGaloisProofs.a12_l1d.sat_down π₁.out.1 hos ρ' hl'] with v hv ⟨s1, e1⟩ ⟨s2, e2⟩
    refine ⟨s1, s2, ?_⟩
    refine ArtinGaloisProofs.WeakTransferDataEquality.eq_of_ps (ArtinGaloisProofs.a12_l1d.zero_not_mem_satake ρ v s1) (fun h0 => ?_) fun m hm => ?_
    · obtain ⟨x, hx, hx0⟩ := Multiset.mem_map.1 h0
      rcases mul_eq_zero.1 hx0 with h1 | h1
      · exact ArtinGaloisProofs.a12_l1d.zero_not_mem_satake ρ' v s2 (h1 ▸ hx)
      · exact q_ne_zero' v ((Complex.cpow_eq_zero_iff _ _).1 h1).1
    · have e := hv m hm
      simp only [ArtinGalois.Pair.cuspFormDatum, e1, e2] at e
      rw [ArtinGaloisProofs.a12_l1d.ps_map_mul, e, ← Complex.cpow_nat_mul]
      simp only [hz]
      ring_nf
  have hn : π₁.out.1.n = f.n := by
    obtain ⟨v, s1, s2, e⟩ := key.exists
    have := card_satakeRoots ρ v s1
    rw [e, Multiset.card_map, card_satakeRoots ρ' v s2] at this
    exact this
  have hall := tw_all f.pos hn ρ ρ' z key
  refine ⟨π₁, s, hn, fun v b hb => ?_⟩
  obtain ⟨hsph, hsat⟩ := (ArtinGaloisProofs.SatakeRangeMeasurable.a_iff hf hU hL v b).1 hb
  obtain ⟨h1, h2⟩ := hall v hsph
  have hA' : ArtinGaloisProofs.SatakeRangeMeasurable.A π₁.out.1 v (RamanujanSelberg.satR ρ' v) := (ArtinGaloisProofs.SatakeRangeMeasurable.a_iff hos hU' hL' v _).2 ⟨h1, rfl⟩
  refine ⟨by rw [← hsat]; exact card_satakeRoots ρ v hsph, ?_, fun j hj => ?_⟩
  · obtain ⟨ψ, hψ, hψ0, hψs⟩ := hA'
    exact ⟨hos, ψ, hψ, hψ0, _, hψs⟩
  · rw [← hsat, h2, ArtinGaloisProofs.a12_l1d.ps_map_mul, ← A_roots hT hNP π₁.out.1 hos v _ hA' j, ← Complex.cpow_nat_mul, mul_comm]
    congr 2
    simp only [hz]
    ring

theorem datum_eq_configuration : SumDatumIsConfigurationDatum := by
  intro hTN hT hNP hFO k _ _ Sg r S x hX
  obtain ⟨⟨hUn, hsph⟩, hr, h0, hsat⟩ := hX
  choose π₁ s hn hA using fun i => cov_one hTN hT hNP (S.f i) (hsph i)
  refine ⟨S.r, π₁, s, ?_, ?_, ?_⟩
  · rw [← hr]
    exact Finset.sum_congr rfl fun i _ => hn i
  · intro v hv i
    obtain ⟨a, ⟨b, hb, -⟩, -⟩ := hsat v hv
    exact (hA i v (b i) (hb i)).2.1
  · funext v j
    by_cases hv : v ∈ Sg
    · simp only [configurationDatum, hv, ↓reduceIte]; rw [h0 v hv]; rfl
    · obtain ⟨a, ⟨b, hb, rfl⟩, hx⟩ := hsat v hv
      rw [hx j]
      have hxi : ∀ i, (b i).map (fun z : ℂ => z * ((RamanujanSelberg.q v ^ (-S.x i) : ℝ) : ℂ)) = b i := fun i => by
        rw [hUn i]; simp
      simp only [hxi]
      rw [ArtinGaloisProofs.SatakeRangeMeasurable.ps_sum]
      by_cases hj : j = 0
      · subst hj
        simp only [configurationDatum, hv, ↓reduceIte]
        push_cast
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hn i, ← (hA i v (b i) (hb i)).1]
        simp [ps]
      · simp only [configurationDatum, hv, hj, ↓reduceIte]
        exact Finset.sum_congr rfl fun i _ => (hA i v (b i) (hb i)).2.2 j (Nat.pos_of_ne_zero hj)
end ArtinGaloisProofs.SliceSpectralMeasureAssembly
