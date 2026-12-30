import Gln.ArtinConjecture.GaloisFields.LFunctions.PairSeries.NormalisedTwists
section
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.a12_l1d.PairCounting
open ArtinGalois ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.AutomorphicAnalyticInputs
open DworkFamily.St (Fld)
variable {k : Type} [Field k] [NumberField k]

theorem down_form (f : RamanujanSelberg.Form k) : ∃ π : AutomorphicRepresentationsGL.Cusp k (Fin f.n), π.Unitary ∧ RamanujanSelberg.Link f.φ π := RamanujanSelberg.down k f

theorem infinitesimalCharacter_eq_of_link (hT : Tree) (f : RamanujanSelberg.Form k) (hf : Sph f.φ) (π : AutomorphicRepresentationsGL.Cusp k (Fin f.n)) (hu : π.Unitary)
    (hl : RamanujanSelberg.Link f.φ π) (τ : k →+* ℂ) : formInfinitesimalCharacter f τ = π.inf τ := by
  obtain ⟨l, hl₁, hl₂⟩ := (hT.conductorInfCharCompat₂ k f hf).2.1 τ
  have h : ∃ l, HasFormInfinitesimalCharacter f τ l := ⟨l, hl₁⟩
  rw [formInfinitesimalCharacter, dif_pos h, hl₂ _ h.choose_spec]
  refine (hl₂ _ ?_).symm
  obtain ⟨⟨m, hm, φ₁, hc₁⟩, hn, hs, hi⟩ := RamanujanSelberg.up k ⟨⟨f.n, π⟩, f.pos, hu⟩
  dsimp only at hn hs hi
  subst hn
  refine ⟨φ₁, Submodule.subset_span ⟨hf, hc₁, ?_⟩, hc₁.ne, hi τ⟩
  refine Eventually.of_forall fun u a ha => ?_
  obtain ⟨h1, h2⟩ := (RamanujanSelberg.linkedFormLocalComparison_holds RamanujanSelberg.hkL RamanujanSelberg.satakeLocalComponentProperties_holds k f.n f.φ π u hl).1 a ha
  exact h2 ▸ hs u h1

theorem zero_notMem_satake_of_spherical {n : ℕ} (π : AutomorphicRepresentationsGL.Cusp k (Fin n)) (v : RamanujanSelberg.Pl k) (h : (π.loc v).Sph) : (0 : ℂ) ∉ RamanujanSelberg.satR π v := by
  obtain ⟨-, -, hs, hm⟩ := RamanujanSelberg.satakeLocalComponentProperties_holds k n π v
  obtain ⟨α, hα⟩ := hs.1 h
  rw [hm α hα]
  intro h0
  obtain ⟨i, -, hi⟩ := Multiset.mem_map.1 h0
  obtain ⟨-, z, -, hz⟩ := hα
  rw [hz i, Complex.cpow_eq_zero_iff] at hi
  have hq : (0 : ℝ) < SymplecticTransfer.qv v := by
    have := NumberField.HeightOneSpectrum.one_lt_absNorm v
    unfold SymplecticTransfer.qv
    positivity
  exact hq.ne' (by exact_mod_cast hi.1)

theorem sat_down (f : RamanujanSelberg.Form k) (hf : Sph f.φ) (π : AutomorphicRepresentationsGL.Cusp k (Fin f.n)) (hl : RamanujanSelberg.Link f.φ π) :
    ∀ᶠ v in cofinite, (π.loc v).Sph ∧ sat f.φ v = RamanujanSelberg.satR π v := by
  filter_upwards [hf] with v hv
  obtain ⟨a, ha⟩ := hv
  obtain ⟨h1, h2⟩ := (RamanujanSelberg.linkedFormLocalComparison_holds RamanujanSelberg.hkL RamanujanSelberg.satakeLocalComponentProperties_holds k f.n f.φ π v hl).1 a ha
  exact ⟨h1, by rw [ArtinGaloisProofs.e_tw.sat_eq f.cusp.ne ha, h2]⟩

theorem ps_map_mul (a : Multiset ℂ) (c : ℂ) (m : ℕ) : ps (a.map (· * c)) m = ps a m * c ^ m := by
  induction a using Multiset.induction_on with
  | empty => simp [ps]
  | cons x a ih => simp only [ps, Multiset.map_cons, Multiset.sum_cons] at ih ⊢; rw [ih]; ring

theorem exists_localLanglandsData (hT : AutomorphicAnalyticInputs.Tree) : ∃ a ε r, LocalCorrespondence.IsLocalLanglandsData a ε r := by
  have := hT.llc; unfold LocalCorrespondence.LLC at this; casesm* _ ∧ _; assumption

theorem infTw {N : ℕ} (X : AutomorphicRepresentationsGL.Cusp k (Fin N)) (y : ℂ) (φ : k →+* ℂ) : (X.twAbs y).inf φ = (X.inf φ).map (· + y) := by
  have W : AutomorphicRepresentationsGL.T.WtOps := AutomorphicRepresentationsGL.GaloisRepresentationBasics.wtOps (TotallyRealFunctoriality.CentralCharacterParameters.bas LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal)
  rw [((W k N (X.twAbs _)).1 φ).1, ((W k N X).1 φ).2.2.2.2.1, ((W k N X).1 φ).1, AutomorphicRepresentationsGL.pz, AutomorphicRepresentationsGL.pz, Multiset.map_map, Multiset.map_map]
  exact Multiset.map_congr rfl fun a _ => by simp only [Function.comp_apply]; ring

theorem tw_shift [IsCMField k] (hT : Tree) (f g : RamanujanSelberg.Form k) (hf : IsNormalizedForm f) (hg : IsNormalizedForm g) (t : ℝ) (h : AutomorphicAnalyticInputs.Tw f g t) : t = 0 := by
  obtain ⟨π, hu, hl⟩ := down_form f
  obtain ⟨π', hu', hl'⟩ := down_form g
  let z : ℂ := t * Complex.I
  have key : ∀ᶠ v in cofinite, (π'.loc v).Sph ∧ (π.loc v).Sph ∧
      RamanujanSelberg.satR π' v = (RamanujanSelberg.satR π v).map (· * ((RamanujanSelberg.q v : ℝ) : ℂ) ^ (-z)) := by
    filter_upwards [h, sat_down f hf.1 π hl, sat_down g hg.1 π' hl'] with v hv ⟨s1, e1⟩ ⟨s2, e2⟩
    refine ⟨s2, s1, ?_⟩
    refine ArtinGaloisProofs.WeakTransferDataEquality.eq_of_ps (zero_notMem_satake_of_spherical π' v s2) (fun h0 => ?_) fun m hm => ?_
    · obtain ⟨x, hx, hx0⟩ := Multiset.mem_map.1 h0
      rcases mul_eq_zero.1 hx0 with h1 | h1
      · exact zero_notMem_satake_of_spherical π v s1 (h1 ▸ hx)
      · have hq : (0 : ℝ) < RamanujanSelberg.q v := by
          have := NumberField.HeightOneSpectrum.one_lt_absNorm v
          unfold RamanujanSelberg.q
          positivity
        exact hq.ne' (by exact_mod_cast ((Complex.cpow_eq_zero_iff _ _).1 h1).1)
    · have e := hv m hm
      simp only [cuspFormDatum, e1, e2] at e
      rw [ps_map_mul, e, ← Complex.cpow_nat_mul]
      simp only [z]
      ring_nf
  have card : ∀ {n : ℕ} (ρ : AutomorphicRepresentationsGL.Cusp k (Fin n)) v, (ρ.loc v).Sph → (RamanujanSelberg.satR ρ v).card = n := fun {n} ρ v hs => by
    obtain ⟨-, -, h1, h2⟩ := RamanujanSelberg.satakeLocalComponentProperties_holds k n ρ v
    obtain ⟨α, hα⟩ := h1.1 hs
    simp [h2 α hα]
  have hn : g.n = f.n := by
    obtain ⟨v, s2, s1, e⟩ := key.exists
    rw [← card π' v s2, e, Multiset.card_map, card π v s1]
  obtain ⟨n, hpos, φ, hcusp⟩ := g
  dsimp only at hn π' hl' hu'
  subst hn
  have hE : ∀ᶠ v in cofinite, ∃ (t t' : ∀ _ : Fin 1, Fin f.n → ℂ), (∀ i, AutomorphicRepresentationsGL.HeckeM ((π.twAbs z).loc v) (t i)) ∧
      (∀ i, AutomorphicRepresentationsGL.HeckeM (π'.loc v) (t' i)) ∧ ∑ i, AutomorphicRepresentationsGL.ms (t i) = ∑ i, AutomorphicRepresentationsGL.ms (t' i) := by
    filter_upwards [key, (LocalHarmonicAnalysis.flathAll k f.n (π.twAbs z)).unr] with v hv hu₁
    obtain ⟨-, l, s, -⟩ := RamanujanSelberg.satakeLocalComponentProperties_holds k f.n (π.twAbs z) v
    obtain ⟨α, hα⟩ := s.1 (hu₁ _ l)
    obtain ⟨β, hβ⟩ := (RamanujanSelberg.satakeLocalComponentProperties_holds k f.n π v).2.2.1.1 hv.2.1
    obtain ⟨γ, hγ⟩ := (RamanujanSelberg.satakeLocalComponentProperties_holds k f.n π' v).2.2.1.1 hv.1
    refine ⟨fun _ => α, fun _ => γ, fun _ => hα, fun _ => hγ, ?_⟩
    simp only [Finset.sum_const]
    congr 1
    rw [← (RamanujanSelberg.satakeLocalComponentProperties_holds k f.n π' v).2.2.2 γ hγ, hv.2.2, (RamanujanSelberg.satakeLocalComponentProperties_holds k f.n π v).2.2.2 β hβ, RankinSelbergTheory.GammaVerticalStrips.satake_multiset_twAbs hβ hα, Multiset.map_map]
    refine Multiset.map_congr rfl fun i _ => ?_
    have hq : ((SymplecticTransfer.qv v : ℝ) : ℂ) ≠ 0 := by
      have := NumberField.HeightOneSpectrum.one_lt_absNorm v
      unfold SymplecticTransfer.qv
      norm_cast
      positivity
    show _ = α i * ((SymplecticTransfer.qv v : ℝ) : ℂ) ^ z * ((SymplecticTransfer.qv v : ℝ) : ℂ) ^ (-z)
    rw [mul_assoc, ← Complex.cpow_add _ _ hq, add_neg_cancel, Complex.cpow_zero, mul_one]
  obtain ⟨e, he⟩ := RankinSelbergTheory.Main.isobaric_strong_multiplicity_one k 1 1 (fun _ => f.n) (fun _ => f.n) (fun _ => π.twAbs z) (fun _ => π')
    (fun _ => f.pos) (fun _ => f.pos) rfl hE
  obtain ⟨_, u⟩ := he 0
  have heq : π.twAbs z = π' := LocalHarmonicAnalysis.multiplicityOne₄ k f.n _ _ u
  have s0 : ∑ τ : k →+* ℂ, (f.n : ℂ) * z = 0 := by
    have a := hf.2
    have b := hg.2
    simp only [infinitesimalCharacter_eq_of_link hT f hf.1 π hu hl] at a
    rw [Finset.sum_congr rfl fun τ _ => by rw [infinitesimalCharacter_eq_of_link hT _ hg.1 π' hu' hl' τ, ← heq, infTw π z τ,
      Multiset.sum_map_add, Multiset.map_id', Multiset.map_const', Multiset.sum_replicate, nsmul_eq_mul]] at b
    rw [Finset.sum_add_distrib, a, zero_add] at b
    have c : ∀ τ : k →+* ℂ, (π.inf τ).card = f.n := fun τ => by
      obtain ⟨a, ε, r, hL⟩ := exists_localLanglandsData hT
      obtain ⟨_, θ, hθ, -⟩ := (hT.comp a ε r hL k (Par.single f) fun _ => hf.1).1
      have d := (hT.conductorInfCharCompat₂ k f hf.1).2.2 a ε r hL _ (hθ (0 : Fin 1)) (.mk τ) (IsTotallyComplex.isComplex _)
      rw [← infinitesimalCharacter_eq_of_link hT f hf.1 π hu hl]
      rcases InfinitePlace.mk_eq_iff.1 (InfinitePlace.mk_embedding (.mk τ)) with e | e
      · rw [← e, d.1, Multiset.card_map, Par.Fam.dimC]; exact (hθ (0 : Fin 1)).1.symm
      · rw [← e, d.2, Multiset.card_map, Par.Fam.dimC]; exact (hθ (0 : Fin 1)).1.symm
    simpa only [c] using b
  simpa [z, f.pos.ne'] using s0

end ArtinGaloisProofs.a12_l1d.PairCounting
end

end
