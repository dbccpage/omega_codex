import Gln.ArtinConjecture.GaloisFields.Statements.RankinSelberg.DualConductor
import Gln.ForMathlib.Compatibility.MemLp
set_option autoImplicit false
noncomputable section
open Filter
namespace ArtinGaloisProofs.fixCondF

theorem conductor_cast (ε : LocalCorrespondence.EpsilonFactorFunction) {x : LocalCorrespondence.LF} {n m : ℕ} (h : n = m) (V : LocalCorrespondence.WD x n) :
    ArtinGalois.AutomorphicAnalyticInputs.weilDeligneArtinConductor ε (h ▸ V : LocalCorrespondence.WD x m) = ArtinGalois.AutomorphicAnalyticInputs.weilDeligneArtinConductor ε V := by
  subst h; rfl

theorem conductor_le_conductorExponent (hE : ArtinGalois.AutomorphicAnalyticInputs.CondEps) {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec} (hL : LocalCorrespondence.IsLocalLanglandsData a ε r)
    {F : Type} [Field F] [NumberField F] (g : RamanujanSelberg.Form F) (ψ : ArtinGalois.Par.Fam F) (hψ : ArtinGalois.Par.OfForm r g ψ)
    (v : RamanujanSelberg.Pl F) : ArtinGalois.AutomorphicAnalyticInputs.weilDeligneArtinConductor ε (ψ.fin v) ≤ ArtinGalois.AutomorphicAnalyticInputs.aExp g v := by
  classical
  unfold ArtinGalois.AutomorphicAnalyticInputs.weilDeligneArtinConductor
  by_cases h : ∃ (D : LocalCorrespondence.Ms (LocalCorrespondence.lf v)) (Φ : (LocalCorrespondence.lf v).W), LocalCorrespondence.LF.deg Φ = -1 ∧
      (∀ m : ℤ, (∀ y : (LocalCorrespondence.lf v).K, ‖y‖ ≤ ((LocalCorrespondence.lf v).q : ℝ) ^ m → D.ψ y = 1) ↔ m ≤ 0)
  · obtain ⟨D, Φ, hΦ, hD⟩ := h
    obtain ⟨b, hb⟩ := hE a ε r hL F g ψ v D Φ 0 hψ hΦ hD
    apply Nat.sInf_le
    refine ⟨D, Φ, b, hΦ, hD, fun s => ?_⟩
    rw [hb s]
    simp [RamanujanSelberg.q, LocalCorrespondence.LF.q]
  · rw [Nat.sInf_eq_zero.mpr (Or.inr (Set.eq_empty_iff_forall_notMem.2
      fun c hc => by obtain ⟨D, Φ, b, hΦ, hD, _⟩ := hc; exact h ⟨D, Φ, hΦ, hD⟩))]
    exact Nat.zero_le _

theorem aExp_fin (hD : ArtinGalois.AutomorphicAnalyticInputs.ConductorInfCharCompat) {F : Type} [Field F] [NumberField F] (g : RamanujanSelberg.Form F)
    (hs : ArtinGalois.Aut.Sph g.φ) : {v : RamanujanSelberg.Pl F | ArtinGalois.AutomorphicAnalyticInputs.aExp g v ≠ 0}.Finite := by
  have hU := (hD F g hs).1
  have h1 : ∀ᶠ v in cofinite, ArtinGalois.AutomorphicAnalyticInputs.aExp g v = 0 := hs.mono fun v ⟨b, hb⟩ =>
    (hU v).2 ⟨hs, g.φ, Submodule.subset_span ⟨hs, g.cusp, Eventually.of_forall fun _ _ h => h⟩, g.cusp.ne, b, hb⟩
  exact Filter.eventually_cofinite.1 h1

theorem one_le_q {F : Type} [Field F] [NumberField F] (u : RamanujanSelberg.Pl F) : (1 : ℝ) ≤ ((LocalCorrespondence.lf u).q : ℝ) := by
  have : (LocalCorrespondence.lf u).q ≠ 0 := fun h0 => u.ne_bot (Ideal.absNorm_eq_zero_iff.1 h0)
  exact_mod_cast Nat.one_le_iff_ne_zero.2 this

theorem main (hD : ArtinGalois.AutomorphicAnalyticInputs.ConductorInfCharCompat) (hE : ArtinGalois.AutomorphicAnalyticInputs.CondEps) (hDu : ArtinGalois.FamilyConductorBounds.DualCond) :
    ArtinGalois.FamilyConductorBounds.FixCondF := by
  classical
  intro a ε r hL F _ _ g hs
  have hfin := aExp_fin hD g hs
  refine ⟨∏ v ∈ hfin.toFinset, ((LocalCorrespondence.lf v).q : ℝ) ^ ArtinGalois.AutomorphicAnalyticInputs.aExp g v, ?_⟩
  intro ψ ψ' hψ hd S
  obtain ⟨h, hdv, -, -⟩ := hd
  have key : ∀ u, ArtinGalois.AutomorphicAnalyticInputs.weilDeligneArtinConductor ε (ψ'.fin u) ≤ ArtinGalois.AutomorphicAnalyticInputs.aExp g u := fun u => by
    rw [hDu a ε r hL _ _ _ _ (hdv u), conductor_cast]
    exact conductor_le_conductorExponent hE hL g ψ hψ u
  calc ∏ u ∈ S, ((LocalCorrespondence.lf u).q : ℝ) ^ ArtinGalois.AutomorphicAnalyticInputs.weilDeligneArtinConductor ε (ψ'.fin u)
      ≤ ∏ u ∈ S, ((LocalCorrespondence.lf u).q : ℝ) ^ ArtinGalois.AutomorphicAnalyticInputs.aExp g u :=
        Finset.prod_le_prod₀ (fun _ _ => by positivity) fun u _ => pow_le_pow_right₀ (one_le_q u) (key u)
    _ = ∏ u ∈ S with ArtinGalois.AutomorphicAnalyticInputs.aExp g u ≠ 0, ((LocalCorrespondence.lf u).q : ℝ) ^ ArtinGalois.AutomorphicAnalyticInputs.aExp g u := by
        refine (Finset.prod_filter_of_ne fun u _ hne => ?_).symm
        intro h0
        exact hne (by rw [h0, pow_zero])
    _ ≤ ∏ v ∈ hfin.toFinset, ((LocalCorrespondence.lf v).q : ℝ) ^ ArtinGalois.AutomorphicAnalyticInputs.aExp g v := by
        refine Finset.prod_le_prod_of_subset_of_one_le₀ ?_ (fun _ _ => by positivity)
          fun u _ _ => one_le_pow₀ (one_le_q u)
        intro u hu
        simp only [Finset.mem_filter] at hu
        simpa using hu.2

end ArtinGaloisProofs.fixCondF

theorem ArtinGalois.FamilyConductorBounds.fixedFormConductorOfDual_holds : ArtinGalois.FamilyConductorBounds.FixedFormConductorOfDual := by
  unfold ArtinGalois.FamilyConductorBounds.FixedFormConductorOfDual
  intro _ hD hE hDu
  exact ArtinGaloisProofs.fixCondF.main hD hE hDu
