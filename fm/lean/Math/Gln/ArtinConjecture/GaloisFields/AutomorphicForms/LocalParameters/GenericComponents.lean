import Gln.ArtinConjecture.GaloisFields.Statements.LocalParameters.GenericityAndGamma
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.IsobaricSums.TransportUniqueness
set_option autoImplicit false
open NumberField MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.ParameterGenericity
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicHeckeAnalysis.L8

theorem exX {k : Fld} [NumberField k] [IsCMField k] {r : ℕ} {S : RamanujanSelberg.RealIsobaricSum k} (hS : IsSum S) (hr : S.rank = r)
    (hcof : ∀ᶠ v in Filter.cofinite, ∃ b, IsobaricHasSatakeParameter S v b) (w : RamanujanSelberg.Pl k) :
    ∃ (Sg : Finset (RamanujanSelberg.Pl k)) (x : Dat k), w ∈ Sg ∧ IsDatumOfIsobaricSum Sg r S x := by
  rw [Filter.eventually_cofinite] at hcof
  refine ⟨insert w hcof.toFinset, fun v => if v ∈ insert w hcof.toFinset then 0 else
    fun m => ps (if h : ∃ b, IsobaricHasSatakeParameter S v b then h.choose else 0) m, Finset.mem_insert_self _ _, hS, hr, ?_, ?_⟩
  · intro v hv; dsimp only; rw [if_pos hv]
  · intro v hv
    have hb : ∃ b, IsobaricHasSatakeParameter S v b := by
      by_contra hn; exact hv (Finset.mem_insert_of_mem (by simpa using hn))
    refine ⟨hb.choose, hb.choose_spec, fun m => ?_⟩
    dsimp only; rw [if_neg hv, dif_pos hb]

theorem gen_pos (hM : TrMeas) {k : Fld} [NumberField k] [IsCMField k] {r : ℕ} (hr0 : 0 < r) (Z : Fix k r)
    {S : RamanujanSelberg.RealIsobaricSum k} (hS : IsSum S) (hr : S.rank = r)
    (hcof : ∀ᶠ v in Filter.cofinite, ∃ b, IsobaricHasSatakeParameter S v b) (a : LocalCorrespondence.ArtinMapFamily) (ε : LocalCorrespondence.EpsilonFactorFunction) (rr : LocalCorrespondence.Rec) (hL : LocalCorrespondence.IsLocalLanglandsData a ε rr)
    (w : RamanujanSelberg.Pl k) (σ : LocalCorrespondence.Irr (LocalCorrespondence.lf w) r) (hσ : IsobaricHasFiniteParameter rr w S (rr (LocalCorrespondence.lf w) r σ)) : σ.Generic := by
  obtain ⟨Sg, x, hw, hx⟩ := exX hS hr hcof w
  obtain ⟨σ₀, -, hg, -, hu⟩ := (hM a ε rr hL k r Z hr0 Sg w hw).1 S x hx
  exact ArtinGaloisProofs.ParameterIsoInvariance.gen_iso (hu S σ hx hσ) hg

theorem gen_zero {x : LocalCorrespondence.LF} (σ : LocalCorrespondence.Irr x 0) : σ.Generic := by
  intro ψ _ _
  have hnt : Nontrivial σ.V := by
    by_contra hn
    rw [not_nontrivial_iff_subsingleton] at hn
    have := σ.irr
    obtain ⟨p, q, hpq⟩ := exists_pair_ne (Subrepresentation σ.π)
    apply hpq
    ext v
    rw [Subsingleton.elim v 0]
    exact ⟨fun _ => q.toSubmodule.zero_mem, fun _ => p.toSubmodule.zero_mem⟩
  let _ := σ.addCommGroup₂
  let _ := σ.mod
  obtain ⟨a, ha⟩ := exists_ne (0 : σ.V)
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : Module.Dual ℂ σ.V, Λ a ≠ 0 := by
    by_contra h; push Not at h; exact ha ((Module.forall_dual_apply_eq_zero_iff ℂ a).1 h)
  have h1 : ∀ u : x.G 0, u = 1 := fun u => Subsingleton.elim _ _
  refine ⟨fun g => Λ (σ.π g a), ⟨Λ, a, fun u _ _ b => ?_, rfl⟩, fun h0 => hΛ ?_⟩
  · rw [h1 u]; simp
  · have := congrFun h0 1; simpa using this

theorem gen_pt (hM : TrMeas) (hF : ArtinGalois.AutomorphicHeckeAnalysis.ParameterGenericNonempty.FixDataNonempty) {k : Fld} [NumberField k] [IsCMField k] {r : ℕ}
    {S : RamanujanSelberg.RealIsobaricSum k} (hS : IsSum S) (hr : S.rank = r)
    (hcof : ∀ᶠ v in Filter.cofinite, ∃ b, IsobaricHasSatakeParameter S v b) (a : LocalCorrespondence.ArtinMapFamily) (ε : LocalCorrespondence.EpsilonFactorFunction) (rr : LocalCorrespondence.Rec) (hL : LocalCorrespondence.IsLocalLanglandsData a ε rr)
    (w : RamanujanSelberg.Pl k) (σ : LocalCorrespondence.Irr (LocalCorrespondence.lf w) r) (hσ : IsobaricHasFiniteParameter rr w S (rr (LocalCorrespondence.lf w) r σ)) : σ.Generic := by
  rcases Nat.eq_zero_or_pos r with h0 | h0
  · subst h0; exact gen_zero σ
  · exact gen_pos hM h0 (hF k r h0).some hS hr hcof a ε rr hL w σ hσ

end ArtinGaloisProofs.ParameterGenericity
