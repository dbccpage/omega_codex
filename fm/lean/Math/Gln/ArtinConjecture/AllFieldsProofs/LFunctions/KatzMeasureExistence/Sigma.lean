import Gln.ArtinConjecture.AllFieldsProofs.Statements.KatzMeasureRankOne.Properties
import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.KatzMeasureExistence.SigmaAtP
import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.KatzMeasureExistence.InductionStep
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.PlacesAboveP

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 800000

noncomputable section

open ArtinSoluble ArtinSoluble.Z Polynomial Filter Pointwise
open ArtinAllFieldsLemmas.KatzMeasureExistenceAtP

namespace ArtinAllFieldsLemmas.KatzMeasureSigmaExistence

variable {p : ℕ} [Fact p.Prime]

theorem char_P {B : Base p} {u : QPlace} (h : u ∈ B.P false) : u.char = p := by
  rw [Base.P, B.placesOf_eq] at h
  obtain ⟨g, -, rfl⟩ := h
  exact B.char_inducedPlace g

theorem triv_katz (B : Base p) (hB : ArtinAllFieldsProofs.Z.G.KatzMeasureTheorem B) (π : Form) (tr : ArtinAllFieldsProofs.Z.G.IsTriv π) (hE : π.G ≤ B.E) :
    ∀ (n : ℕ) (S T : Set QPlace), B.IsModulus false π.G S T → (π.pl '' T).ncard ≤ n → ∃ θ, B.IsKatz false π S T θ := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro S T M hn
    rcases eq_or_ne T (B.P false) with rfl | ne
    · exact ⟨_, hB.isKatz π S tr hE M⟩
    obtain ⟨v, hv, hvP⟩ := Set.not_subset.1 fun h => ne (h.antisymm M.P_sub)
    have hp : v.char ≠ p := fun e => (mem_P_or B e).elim hvP fun m => (M.ConjugatePlaces_subset m).2 hv
    have P_sub : B.P false ⊆ T \ primeOf π.G v := fun u hu => ⟨M.P_sub hu, fun ⟨g, _, e⟩ => hp (by
      rw [← char_P hu, ← e, QPlace.char_smul])⟩
    have fT := Loc.isFinPl_sdiff M.finT v
    have M₁ : B.IsModulus false π.G S (T \ primeOf π.G v) :=
      ⟨M.finS, fT, P_sub, Set.sdiff_subset.trans M.sub, fun u hu => ⟨(M.ConjugatePlaces_subset hu).1, fun m => (M.ConjugatePlaces_subset hu).2 m.1⟩⟩
    have M₂ : B.IsModulus false π.G (S \ primeOf π.G v) (T \ primeOf π.G v) :=
      ⟨Loc.isFinPl_sdiff M.finS v, fT, P_sub, Set.sdiff_subset_sdiff_left M.sub, fun u hu =>
        ⟨⟨(M.ConjugatePlaces_subset hu).1, fun m => (M.ConjugatePlaces_subset hu).2 (Loc.subset_of_stable M.finT hv m)⟩,
          fun m => (M.ConjugatePlaces_subset hu).2 m.1⟩⟩
    have fin : (π.pl '' T).Finite := C.Zeta.finite_place_image (F := π.K) M.finT.finite
    have lt : (π.pl '' (T \ primeOf π.G v)).ncard < n := by
      refine lt_of_lt_of_le (Set.ncard_lt_ncard ⟨Set.image_mono Set.sdiff_subset, fun h => ?_⟩ fin) hn
      obtain ⟨u, hu, e⟩ := h ⟨v, hv, rfl⟩
      exact hu.2 (PartialLFunctionIdentity.place_eq_iff_exists_smul₃.1 e.symm)
    obtain ⟨θA, hA⟩ := ih _ lt S _ M₁ le_rfl
    obtain ⟨θB, hB'⟩ := ih _ lt _ _ M₂ le_rfl
    exact Step.step B π tr M hv hp hA hB'

theorem main (B : Base p) (hB : ArtinAllFieldsProofs.Z.G.KatzMeasureTheorem B) (hL : LocalCorrespondence.LLC) (h₀ : ArtinAllFieldsProofs.C.KatzMeasureRankOne.TrivExists) (hA : ArtinAllFieldsProofs.C.KatzMeasureRankOne.PadicAvatarExists)
    (hD : ArtinAllFieldsProofs.C.KatzMeasureRankOne.PadicAvatarDiv) (π : Form) (S T : Set QPlace) (hN : π.N = 1) (hE : π.G ≤ B.E)
    (M : B.IsModulus false π.G S T) : ∃ θ, B.IsKatz false π S T θ := by
  obtain ⟨π₀, hG₀, triv⟩ := h₀ hL π hN
  obtain ⟨χ, a⟩ := hA B.ι π hN
  have le : S ⊆ lev π S := Set.subset_union_left
  have M' : B.IsModulus false π₀.G (lev π S) T := by
    rw [hG₀]
    exact ⟨finitePrime_lev M a, M.finT, M.P_sub, M.sub.trans le, M.ConjugatePlaces_subset.trans (Set.sdiff_subset_sdiff_left le)⟩
  obtain ⟨θ₀, K₀⟩ := triv_katz B hB π₀ triv (hG₀.trans_le hE) _ (lev π S) T M' le_rfl
  have hu : ∀ v ∉ lev π S, ∀ i ∈ π.G, i ∈ v.I → χ i = 1 := fun v hv =>
    (a.loc (char_ne M fun m => hv (le m))).1.1 (not_not.1 fun u => hv (.inr ⟨fun m => hv (le m), u⟩))
  refine ⟨θ₀.comp (LinearMap.mulLeft ℂ_[p] χ), ?_, ?_⟩
  · intro f hf r hr
    refine K₀.bound (χ * f) (by rw [hG₀]; exact isFn_mul a.char hf le hu) r fun g hg => ?_
    rw [hG₀] at hg
    rw [Pi.mul_apply, norm_mul, norm_char a.char hg, one_mul]
    exact hr g hg
  · intro χ' π' hc t crit
    obtain ⟨β, hβ, b⟩ := t.alg
    obtain ⟨γ₁, hγ₁, c₁⟩ := hD hL B.ι π₀ β 1 χ' (hG₀.trans hβ.symm) (isPadicAvatar_triv triv) b
    obtain ⟨γ, hγ, c⟩ := hD hL B.ι π γ₁ χ (1 / χ') (hγ₁.trans hG₀).symm a c₁
    rw [show χ / (1 / χ') = χ * χ' by funext g; simp] at c
    have frobs : ∀ᶠ v in almostAll, ∀ φ, IsFrob π.G v φ → π'.H B.ι v = 1 - C ((χ * χ') φ) * X := by
      filter_upwards [a.frob, t.frob] with v ha ht φ hφ
      rw [ht φ hφ, ha φ hφ]
      simp [mul_assoc]
    have t₀ : π₀.IsTwist B.ι (χ * χ') π' :=
      { field := t.field.trans hG₀.symm
        alg := ⟨γ, hγ.trans hG₀.symm, c⟩
        frob := by
          filter_upwards [frobs] with v hv φ hφ
          rw [hv φ (hG₀ ▸ hφ)]
          simp [Form.H, triv.2 v] }
    have cm : IsChar π₀.G (lev π S) (χ * χ') := by
      rw [hG₀]
      refine ⟨a.char.cont.mul hc.cont, by simp [a.char.one, hc.one], fun x hx y hy => ?_, fun v hv i hi hI => ?_⟩
      · simp only [Pi.mul_apply, a.char.mul x hx y hy, hc.mul x hx y hy]; ring
      · simp [hu v hv i hi hI, hc.unr v (fun m => hv (le m)) i hi hI]
    have av : π'.IsPadicAvatar B.ι (χ * χ') := ArtinAllFieldsLemmas.PartialEulerProduct.isPadicAvatar_twist_of_trivial triv cm t₀
    obtain ⟨br, val⟩ := K₀.val (χ * χ') π' cm t₀ crit
    have ram : ∀ v ∈ lev π S, v ∉ S → π'.euler (π'.pl v) = 1 := fun v hv hn => by
      rcases hv with hv | ⟨-, u⟩
      · exact absurd hv hn
      refine (av.loc (char_ne M hn)).2.2 fun u' => u ((a.loc (char_ne M hn)).1.2 fun i hi hI => ?_)
      have := (av.loc (char_ne M hn)).1.1 u' i (t.field.symm ▸ hi) hI
      simpa [hc.unr v hn i hi hI] using this
    have e := bracket_eq π' (T := T) le ram
    refine ⟨by rw [e]; exact (bracket_iff π' le ram _).2 br, ?_⟩
    show θ₀ (χ * χ') = _
    rw [val, Form.Val, Form.Val, e]

end ArtinAllFieldsLemmas.KatzMeasureSigmaExistence

theorem ArtinAllFieldsProofs.C.KatzMeasureRankOne.katzInterpolationSigma_holds : ArtinAllFieldsProofs.C.KatzMeasureRankOne.KatzInterpolationSigma := by
  unfold ArtinAllFieldsProofs.C.KatzMeasureRankOne.KatzInterpolationSigma
  intro p _ B _ hB hL h₀ hA hD π S T hN hE M
  exact Classical.epsilon_spec (ArtinAllFieldsLemmas.KatzMeasureSigmaExistence.main B hB hL h₀ hA hD π S T hN hE M)
