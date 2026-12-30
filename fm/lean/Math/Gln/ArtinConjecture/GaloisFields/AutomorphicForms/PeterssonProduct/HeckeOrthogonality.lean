import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.PeterssonProduct.FiniteVolume
import Gln.ArtinConjecture.GaloisFields.Statements.Volumes.PeterssonSeparation
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.SpectralIdentity.PeterssonSesquilinear
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CuspFormSpan.SphericalCuspidal
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.SatakeData.NewtonUniqueness
import Gln.ArtinConjecture.GaloisFields.LFunctions.EpsilonGammaBounds.EpsilonIndependence
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.GaloisBaseChange.RankOfTwist
set_option autoImplicit false
set_option linter.unusedSectionVars false
open NumberField MeasureTheory
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.PeterssonFiniteVolume₂
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.AutomorphicHeckeAnalysis.ConverseTheoremMasses ArtinGalois.AutomorphicHeckeAnalysis.SpectralMassPieces
  ArtinGalois.AutomorphicHeckeAnalysis.MassIdentityPieces ArtinGalois.AutomorphicHeckeAnalysis.SpectralProjectionPieces ArtinGalois.AutomorphicHeckeAnalysis.MassGlobalUnfolding ArtinGalois.AutomorphicHeckeAnalysis.Mt ArtinGalois.AutomorphicHeckeAnalysis.Mz ArtinGaloisProofs.MeanTestSpectralIdentity

section lin
variable {k : Fld} [NumberField k] [IsCMField k]

theorem petersson_conj_symm (g : GlobalChoices k) {N : ℕ} (φ ψ : RamanujanSelberg.G k N → ℂ) : peterssonProduct g φ ψ = conj (peterssonProduct g ψ φ) := by
  unfold peterssonProduct
  rw [← integral_conj]
  congr 1; funext x; simp [mul_comm]

def Gen {N : ℕ} (f ψ0 : RamanujanSelberg.G k N → ℂ) : Prop :=
  ArtinGalois.Aut.Sph f ∧ RamanujanSelberg.IsCuspForm ψ0 ∧ ∀ᶠ u : RamanujanSelberg.Pl k in Filter.cofinite, ∀ a, RamanujanSelberg.Sat u f a → RamanujanSelberg.Sat u ψ0 a

theorem petersson_eq_zero_of_mem_Sp {N : ℕ} (g : GlobalChoices k) (hv : (g.Z N).μ ((g.Z N).D ∩ determinantSlab₂) < ⊤) {f φ : RamanujanSelberg.G k N → ℂ} (hφ : IsBoundedContinuous₆ φ)
    (h0 : ∀ ψ0, Gen f ψ0 → peterssonProduct g ψ0 φ = 0) {ψ : RamanujanSelberg.G k N → ℂ} (hψ : ψ ∈ ArtinGalois.Aut.SatakeSpan f) : peterssonProduct g ψ φ = 0 := by
  unfold ArtinGalois.Aut.SatakeSpan at hψ
  induction hψ using Submodule.span_induction with
  | mem x hx => exact h0 x hx
  | zero => simp [peterssonProduct]
  | add x y hx' hy' hx hy =>
    have e : x + y = x - (-1 : ℂ) • y := by simp [sub_eq_add_neg]
    rw [e, petersson_sub_smul_left g x y φ (-1) hv (boundedContinuous_of_mem_Sp (f := f) hx') (boundedContinuous_of_mem_Sp (f := f) hy') hφ, hx, hy]; simp
  | smul a x hx' hx =>
    have e : a • x = 0 - (-a) • x := by simp
    rw [e, petersson_sub_smul_left g 0 x φ (-a) hv ⟨continuous_const, 0, fun _ => by simp⟩ (boundedContinuous_of_mem_Sp (f := f) hx') hφ, hx]
    simp [peterssonProduct]

def CentralActsByScalar {N : ℕ} (φ : RamanujanSelberg.G k N → ℂ) (z : (RamanujanSelberg.Ad k)ˣ) (c : ℂ) : Prop := ∀ x, φ (RamanujanSelberg.blockScalarDiagonal N z * x) = c * φ x

theorem centralActsByScalar_unique {N : ℕ} {φ : RamanujanSelberg.G k N → ℂ} (hφ : φ ≠ 0) {z : (RamanujanSelberg.Ad k)ˣ} {c1 c2 : ℂ} (h1 : CentralActsByScalar φ z c1)
    (h2 : CentralActsByScalar φ z c2) : c1 = c2 := by
  obtain ⟨x, hx⟩ : ∃ x, φ x ≠ 0 := by
    by_contra h; exact hφ (funext fun x => not_not.1 fun hx => h ⟨x, hx⟩)
  exact mul_right_cancel₀ hx ((h1 x).symm.trans (h2 x))

theorem sat_of {Tw : Tower2 k} {t : Tw.Dat} {N : ℕ} {φ : RamanujanSelberg.G k N → ℂ} (h : ∀ w : {w // w ∉ Tw.S}, RamanujanSelberg.Sat w.1 φ (t w)) :
    ∀ w ∉ Tw.S, RamanujanSelberg.Sat w φ (ArtinGalois.PW.satAt Tw t w) := fun w hw => by
  rw [ArtinGalois.PW.satAt, dif_pos hw]; exact h ⟨w, hw⟩

theorem form_data {Tw : Tower2 k} {n e : ℕ} {t : Tw.Dat} (hN : Tw.N = 2 * n + 1) (f : RamanujanSelberg.Form k) (hf : f.n = Tw.N)
    (hm : Tw.Member e t f) (ω : (RamanujanSelberg.Ad k)ˣ → ℂ) (hω : ArtinGalois.PW.HasCentralCharacter₂ f ω) : ∃ φ : RamanujanSelberg.G k (2 * n + 1) → ℂ, RamanujanSelberg.IsCuspForm φ ∧
      (∀ w : {w // w ∉ Tw.S}, RamanujanSelberg.Sat w.1 φ (t w)) ∧ ∀ z, CentralActsByScalar φ z (ω z) := by
  obtain ⟨m, pos, φ, cusp⟩ := f
  simp only at hf
  rw [hN] at hf
  subst hf
  exact ⟨φ, cusp, hm.2.2.1, fun z x => hω z x⟩

theorem ev_both {S : Finset (RamanujanSelberg.Pl k)} {N : ℕ} {φ ψ : RamanujanSelberg.G k N → ℂ} {a : RamanujanSelberg.Pl k → Multiset ℂ}
    (h1 : ∀ w ∉ S, RamanujanSelberg.Sat w φ (a w)) (h2 : ∀ᶠ w in Filter.cofinite, RamanujanSelberg.Sat w ψ (a w)) :
    ∀ᶠ w in Filter.cofinite, ∃ b, RamanujanSelberg.Sat w φ b ∧ RamanujanSelberg.Sat w ψ b :=
  (S.finite_toSet.eventually_cofinite_notMem.and h2).mono fun w hw => ⟨a w, h1 w hw.1, hw.2⟩
end lin


section sep
variable {k : Fld} [NumberField k] [IsCMField k]

theorem exists_centralActsByScalar_of_mem_formSpace {N : ℕ} {f : RamanujanSelberg.G k N → ℂ} (cf : RamanujanSelberg.IsCuspForm f) (sf : ArtinGalois.Aut.Sph f) {ψ : RamanujanSelberg.G k N → ℂ}
    (hψ : ψ ∈ ArtinGalois.Aut.SatakeSpan f) : ∃ c : (RamanujanSelberg.Ad k)ˣ → ℂ, (∀ z, CentralActsByScalar f z (c z)) ∧ ∀ z, CentralActsByScalar ψ z (c z) := by
  obtain ⟨g0, h0⟩ := Function.ne_iff.1 cf.ne
  have hf : f ∈ ArtinGalois.Aut.SatakeSpan f := Submodule.subset_span ⟨sf, cf, Filter.Eventually.of_forall fun _ _ h => h⟩
  exact ⟨ArtinGaloisProofs.F8B_cen.cc f g0, fun z => (ArtinGaloisProofs.F8B_cen.good_of_mem cf sf h0 hf).cen z,
    fun z => (ArtinGaloisProofs.F8B_cen.good_of_mem cf sf h0 hψ).cen z⟩

theorem sph_of {S : Finset (RamanujanSelberg.Pl k)} {N : ℕ} {φ : RamanujanSelberg.G k N → ℂ} {a : RamanujanSelberg.Pl k → Multiset ℂ}
    (h : ∀ w ∉ S, RamanujanSelberg.Sat w φ (a w)) : ArtinGalois.Aut.Sph φ :=
  S.finite_toSet.eventually_cofinite_notMem.mono fun w hw => ⟨a w, h w hw⟩

theorem mem_formSpace_of_satake_eq {S : Finset (RamanujanSelberg.Pl k)} {N : ℕ} {φA φB : RamanujanSelberg.G k N → ℂ} {a : RamanujanSelberg.Pl k → Multiset ℂ}
    (hA0 : φA ≠ 0) (cB : RamanujanSelberg.IsCuspForm φB) (hA : ∀ w ∉ S, RamanujanSelberg.Sat w φA (a w)) (hB : ∀ w ∉ S, RamanujanSelberg.Sat w φB (a w)) :
    φB ∈ ArtinGalois.Aut.SatakeSpan φA :=
  Submodule.subset_span ⟨sph_of hA, cB, S.finite_toSet.eventually_cofinite_notMem.mono fun w hw b hb => by
    rw [ArtinGaloisProofs.WeakTransferDataEquality.sat_unique hA0 hb (hA w hw)]; exact hB w hw⟩

theorem near_eq' (tr : ArtinGalois.AutomorphicAnalyticInputs.Tree) (np : ArtinGalois.BaseChangeIntermediate.NearPar) {Tw : Tower2 k} {e : ℕ} {t t' : Tw.Dat}
    {f f' : RamanujanSelberg.Form k} (hm : Tw.Member e t f) (hm' : Tw.Member e t' f') (hn : ArtinGalois.Pair.Near f f') : t = t' := by
  obtain ⟨a, ε, r, hL⟩ := tr.llc.2.2.1
  have sph : ∀ {t : Tw.Dat} {f : RamanujanSelberg.Form k}, Tw.Member e t f → ArtinGalois.Aut.Sph f.φ := fun hm => sph_of (sat_of hm.2.2.1)
  obtain ⟨φ, hφ⟩ := ArtinGaloisProofs.EpsilonGammaBounds.ofForm_ex tr.comp hL (sph hm)
  have h1 := np a ε r hL k f φ hφ
  have hφ' := h1.1 f' (sph hm') hn
  have h2 := np a ε r hL k f' φ hφ'
  funext w
  obtain ⟨Φ, hΦ⟩ := ArtinGaloisProofs.BaseChangeGaloisConductor.exists_deg tr.llc (LocalCorrespondence.lf w.1) 1
  have a1 := (h1.2.1 w.1 (t w) (hm.2.2.1 w)).2 Φ (by simpa using hΦ)
  have a2 := (h2.2.1 w.1 (t' w) (hm'.2.2.1 w)).2 Φ (by simpa using hΦ)
  exact a1.symm.trans a2
end sep

set_option maxHeartbeats 800000 in
theorem heckeOrth2 (hU : ArtinGalois.AdelicMeasuresSpectralDensities.Unimod) (h3 : ArtinGalois.AutomorphicHeckeAnalysis.PeterssonSatakeSeparation.PeterssonOrthogonalOfUnitarySatakeNe) : HeckeOrth2 := by
  intro hy k _ _ k' L K _ _ hS T gc hB g n O hn Tw hN i τ τ' ψ φ hne hψ hφ
  have hMS : ArtinGalois.PW.MemShape := hy.2.2.2.2.2.2.2.2.1
  have hNP : ArtinGalois.BaseChangeIntermediate.NearPar := hy.2.2.2.2.2.2.2.2.2.2.1
  have hT : ArtinGalois.AutomorphicAnalyticInputs.Tree := hy.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hv := finVol hy k g (2 * n + 1)
  obtain ⟨f', ⟨cf', hm'⟩, hψ'⟩ := hψ
  obtain ⟨f, ⟨cf, hm⟩, hφ'⟩ := hφ
  set sa := ArtinGalois.PW.satAt Tw τ.1
  set sb := ArtinGalois.PW.satAt Tw τ'.1
  have satf : ∀ w ∉ Tw.S, RamanujanSelberg.Sat w f (sa w) := sat_of hm.2.2.1
  have satf' : ∀ w ∉ Tw.S, RamanujanSelberg.Sat w f' (sb w) := sat_of hm'.2.2.1
  have fin := Tw.S.finite_toSet.eventually_cofinite_notMem
  obtain ⟨t0, -, hF⟩ := i.2.2
  have key : ∀ t ∈ (i.2 : Set Tw.Dat), t ∈ Tw.Floor i.1 ∧ SameFam Tw i.1 t0 t := by
    intro t ht; rw [hF] at ht; exact ht
  have hτ := key _ τ.2.1
  have hτ' := key _ τ'.2.1
  obtain ⟨hfl, F3, F4, hf3, hf4, hm3, hm4, ⟨ω', hω3, hω4⟩, -⟩ := hτ
  obtain ⟨hfl', F1, F2, hf1, hf2, hm1, hm2, ⟨ω, hω1, hω2⟩, -⟩ := hτ'
  obtain ⟨φ1, c1, s1, z1⟩ := form_data hN F1 hf1 hm1 ω hω1
  obtain ⟨φ2, c2, s2, z2⟩ := form_data hN F2 hf2 hm2 ω hω2
  obtain ⟨φ3, c3, s3, z3⟩ := form_data hN F3 hf3 hm3 ω' hω3
  obtain ⟨φ4, c4, s4, z4⟩ := form_data hN F4 hf4 hm4 ω' hω4
  obtain ⟨cA, fA, _⟩ := exists_centralActsByScalar_of_mem_formSpace cf' (sph_of satf') (Submodule.zero_mem _)
  obtain ⟨cE, fE, _⟩ := exists_centralActsByScalar_of_mem_formSpace cf (sph_of satf) (Submodule.zero_mem _)
  have ceq : ∀ z, cA z = cE z := by
    intro z
    obtain ⟨c1', h1a, h1b⟩ := exists_centralActsByScalar_of_mem_formSpace c1 (sph_of (sat_of s1)) (mem_formSpace_of_satake_eq c1.ne c3 (sat_of s1) (sat_of s3))
    obtain ⟨c4', h4a, h4b⟩ := exists_centralActsByScalar_of_mem_formSpace c4 (sph_of (sat_of s4)) (mem_formSpace_of_satake_eq c4.ne cf (sat_of s4) satf)
    obtain ⟨c2', h2a, h2b⟩ := exists_centralActsByScalar_of_mem_formSpace cf' (sph_of satf') (mem_formSpace_of_satake_eq cf'.ne c2 satf' (sat_of s2))
    have e1 : cA z = c2' z := centralActsByScalar_unique cf'.ne (fA z) (h2a z)
    have e2 : c2' z = ω z := centralActsByScalar_unique c2.ne (h2b z) (z2 z)
    have e3 : ω z = c1' z := centralActsByScalar_unique c1.ne (z1 z) (h1a z)
    have e4 : c1' z = ω' z := centralActsByScalar_unique c3.ne (h1b z) (z3 z)
    have e5 : ω' z = c4' z := centralActsByScalar_unique c4.ne (z4 z) (h4a z)
    have e6 : c4' z = cE z := centralActsByScalar_unique cf.ne (h4b z) (fE z)
    rw [e1, e2, e3, e4, e5, e6]
  have core : ∀ ψ0 φ0, Gen f' ψ0 → Gen f φ0 → peterssonProduct g ψ0 φ0 = 0 := by
    rintro ψ0 φ0 hg0 hg1
    obtain ⟨-, cψ, eψ⟩ := hg0
    obtain ⟨-, cφ, eφ⟩ := hg1
    have neq : ¬ ∀ᶠ w in Filter.cofinite, sa w = sb w := by
      intro hev
      have hn : ArtinGalois.Pair.Near (⟨2 * n + 1, Nat.succ_pos _, f, cf⟩ : RamanujanSelberg.Form k) ⟨2 * n + 1, Nat.succ_pos _, f', cf'⟩ :=
        (fin.and hev).mono fun v hv m _ => by
          unfold ArtinGalois.Pair.cuspFormDatum
          rw [ArtinGaloisProofs.WeakTransferDataEquality.sat_eq ⟨2 * n + 1, Nat.succ_pos _, f, cf⟩ (satf v hv.1),
            ArtinGaloisProofs.WeakTransferDataEquality.sat_eq ⟨2 * n + 1, Nat.succ_pos _, f', cf'⟩ (satf' v hv.1), hv.2]
      exact hne (Subtype.ext (near_eq' hT hNP hm hm' hn).symm)
    rw [Filter.not_eventually] at neq
    have hev : ∀ᶠ w in Filter.cofinite, w ∉ Tw.S ∧ (∀ a, RamanujanSelberg.Sat w f' a → RamanujanSelberg.Sat w ψ0 a) ∧
        (∀ a, RamanujanSelberg.Sat w f a → RamanujanSelberg.Sat w φ0 a) :=
      (fin.and eψ).and eφ |>.mono fun w hw => ⟨hw.1.1, hw.1.2, hw.2⟩
    obtain ⟨u, hu1, hu2, hu3, hu4⟩ := (neq.and_eventually hev).exists
    have m0 : ψ0 ∈ ArtinGalois.Aut.SatakeSpan f' := Submodule.subset_span ⟨sph_of satf', cψ, eψ⟩
    have m1 : φ0 ∈ ArtinGalois.Aut.SatakeSpan f := Submodule.subset_span ⟨sph_of satf, cφ, eφ⟩
    have cc : ∀ z : (RamanujanSelberg.Ad k)ˣ, ∃ c : ℂ, (∀ x, ψ0 (RamanujanSelberg.blockScalarDiagonal (2 * n + 1) z * x) = c * ψ0 x) ∧
        ∀ x, φ0 (RamanujanSelberg.blockScalarDiagonal (2 * n + 1) z * x) = c * φ0 x := by
      intro z
      obtain ⟨cP, hP1, hP2⟩ := exists_centralActsByScalar_of_mem_formSpace cf' (sph_of satf') m0
      obtain ⟨cQ, hQ1, hQ2⟩ := exists_centralActsByScalar_of_mem_formSpace cf (sph_of satf) m1
      have a1 : cP z = cA z := centralActsByScalar_unique cf'.ne (hP1 z) (fA z)
      have a2 : cQ z = cE z := centralActsByScalar_unique cf.ne (hQ1 z) (fE z)
      refine ⟨cP z, hP2 z, fun x => ?_⟩
      rw [hQ2 z x, a2, a1, ceq]
    have ua := (hMS k Tw n i.1 hB hN τ.1 hfl u hu2).1
    have ub := (hMS k Tw n i.1 hB hN τ'.1 hfl' u hu2).1
    exact h3 hU k g (2 * n + 1) ψ0 φ0 u (sa u) (sb u) cψ cφ cc (hu3 _ (satf' u hu2)) (hu4 _ (satf u hu2)) ua ub hu1
  have step : ∀ φ0, Gen f φ0 → ∀ ψ1 ∈ ArtinGalois.Aut.SatakeSpan f', peterssonProduct g ψ1 φ0 = 0 := fun φ0 hφ0 ψ1 hψ1 =>
    petersson_eq_zero_of_mem_Sp g hv ⟨hφ0.2.1.cont, hφ0.2.1.bdd⟩ (fun ψ0 hψ0 => core ψ0 φ0 hψ0 hφ0) hψ1
  rw [petersson_conj_symm]
  have : peterssonProduct g φ ψ = 0 := petersson_eq_zero_of_mem_Sp g hv (boundedContinuous_of_mem_Sp hψ') (fun φ0 hφ0 => by rw [petersson_conj_symm, step φ0 hφ0 ψ hψ', map_zero]) hφ'
  rw [this, map_zero]

theorem xVol_of (h3 : ArtinGalois.AutomorphicHeckeAnalysis.PeterssonSatakeSeparation.PeterssonOrthogonalOfUnitarySatakeNe) : ArtinGalois.AutomorphicHeckeAnalysis.Mz.MassChainVolumeHeckeOrthogonality :=
  fun hU _ => ⟨finVol, heckeOrth2 hU h3⟩

end ArtinGaloisProofs.PeterssonFiniteVolume₂
