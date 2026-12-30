import Gln.ArtinConjecture.GaloisFields.LFunctions.RankinSelbergLogarithm.TwistVanishing
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Complex
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.i1
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.LocalGlobalCompatibilityInputs

theorem tw_zero' {F : Type} [Field F] [NumberField F] (f g : RamanujanSelberg.Form F) : Tw f g 0 ↔ ArtinGalois.Pair.Near f g := by
  unfold Tw ArtinGalois.Pair.Near ArtinGalois.Pair.EqAtAlmostAllPlaces
  simp only [Complex.ofReal_zero, zero_mul, neg_zero, Complex.cpow_zero, mul_one]
  exact ⟨fun h => h.mono fun v hv m hm => (hv m hm).symm, fun h => h.mono fun v hv m hm => (hv m hm).symm⟩

theorem main (hT : Tree) {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec} (hr : LocalCorrespondence.IsLocalLanglandsData a ε r) {k : Type} [Field k]
    [NumberField k] [IsTotallyComplex k] (f g : RamanujanSelberg.Form k) (hf : IsNormalizedForm f) (hg : IsNormalizedForm g) :
    ∃ η E, IsRankinSelbergFamily r f g η ∧ IsFin η (fun s => (s - 1) ^ δ f g) E := by
  have hOps := ArtinGalois.EN.nOpsEx_holds hT.llc
  have fam : ∀ h : RamanujanSelberg.Form k, Sph h.φ → ∃ φ, OfForm r h φ := fun h hh =>
    ⟨_, ((hOps a ε r hr k k).2.2.2.2.2 h _).1 (hT.comp a ε r hr k (single h) fun _ => hh).1.choose_spec⟩
  obtain ⟨φ, hφ⟩ := fam f hf.1
  obtain ⟨ψ, hψ⟩ := fam g hg.1
  obtain ⟨ψ', hψ'⟩ := ArtinGaloisProofs.LocalParameterResInd.ex_dual ψ
  obtain ⟨η, hη⟩ := ArtinGaloisProofs.LocalParameterResInd.exists_tensor_family₃ φ ψ'
  have hR : IsRankinSelbergFamily r f g η := ⟨φ, ψ, ψ', hφ, hψ, hψ', hη⟩
  have hF := hT.rankinSelbergFinitePart₂ a ε r hr k f g η hf.1 hg.1 hR
  by_cases h : ∃ t, Tw f g t
  · obtain ⟨t, ht⟩ := h
    obtain rfl : t = 0 := twist_zero hT hr hf hg ht
    have hN : ArtinGalois.Pair.Near f g := (tw_zero' f g).1 ht
    obtain ⟨E, h1, -, -⟩ := hF.2 0 ht
    refine ⟨η, E, hR, ?_⟩
    have e : (fun s : ℂ => (s - 1) ^ δ f g) = fun s => s - 1 - ((0 : ℝ) : ℂ) * I := by
      funext s; simp [δ, if_pos hN]
    rw [e]; exact h1
  · push Not at h
    obtain ⟨E, h1, -, -⟩ := hF.1 h
    have hd : δ f g = 0 := if_neg fun hN => h 0 ((tw_zero' f g).2 hN)
    refine ⟨η, E, hR, ?_⟩
    have e : (fun s : ℂ => (s - 1) ^ δ f g) = 1 := by
      funext s; simp [hd]
    rw [e]; exact h1

end ArtinGaloisProofs.i1

theorem ArtinGalois.EulerProductComparison.rankinSelberg_normalized_twists : ArtinGalois.EulerProductComparison.I1N := by
  unfold ArtinGalois.EulerProductComparison.I1N ArtinGalois.EulerProductComparison.I1
  intro hT k _ _ a ε r hr f g hf hg
  exact ArtinGaloisProofs.i1.main hT hr f g hf hg
