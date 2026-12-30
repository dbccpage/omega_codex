import Gln.ArtinConjecture.GaloisFields.LFunctions.ConductorTower.OneStepBound
set_option autoImplicit false
set_option linter.unusedSectionVars false
open NumberField IsDedekindDomain Filter
noncomputable section
namespace ArtinGaloisProofs.condJ
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par

def UniformConductorBound (K : Type) [Field K] [NumberField K] (F : Type) [Field F] [NumberField F] [Algebra K F]
    (D : ℕ → Dat K → Prop) (e₁ N : ℕ) (β : ℕ → RamanujanSelberg.Pl K → ℕ) (Q : Set (RamanujanSelberg.Pl K)) (ε : LocalCorrespondence.EpsilonFactorFunction) (r : LocalCorrespondence.Rec) : Prop :=
  ∃ C : ℕ, ∀ e ≥ e₁, ∀ d, D e d → ∀ A : RamanujanSelberg.RealIsobaricSum F, IsSum A → A.rank = N → EqAtAlmostAllPlaces (isobaricSumDatum A) (res F d) →
    ∀ X : Fam F, OfSum r A X → ∀ u : RamanujanSelberg.Pl F, HeightOneSpectrum.under (𝓞 K) u ∈ Q →
      ArtinGalois.AutomorphicAnalyticInputs.weilDeligneArtinConductor ε (X.fin u) ≤ u.asIdeal.ramificationIdx (𝓞 K) * β e (HeightOneSpectrum.under (𝓞 K) u) + C

section stepB
variable {K F F' : Type} [Field K] [NumberField K] [Field F] [NumberField F] [Field F'] [NumberField F']
  [Algebra K F] [Algebra F F'] [Algebra K F'] [IsScalarTower K F F']

theorem uniformConductorBound_descend (hC : ArtinGalois.BoundedStepLemmas.StepCond) (hE : ArtinGalois.BoundedStepLemmas.StepEx) (hM : ArtinGalois.LocalGlobalCompatibilityInputs.Main) {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction}
    {r : LocalCorrespondence.Rec} (hL : LocalCorrespondence.IsLocalLanglandsData a ε r) (hTC : IsTotallyComplex F) (hG : IsGalois F F')
    (hp : (Module.finrank F F').Prime) {D : ℕ → Dat K → Prop} {e₁ N : ℕ} {β : ℕ → RamanujanSelberg.Pl K → ℕ}
    {Q : Set (RamanujanSelberg.Pl K)} (hQ : Q.Finite) (h : UniformConductorBound K F' D e₁ N β Q ε r) : UniformConductorBound K F D e₁ N β Q ε r := by
  obtain ⟨C', hC'⟩ := h
  obtain ⟨C, hCs⟩ := step (K := K) (F := F) (F' := F') hC hL hTC hG hp N
    {u : RamanujanSelberg.Pl F | HeightOneSpectrum.under (𝓞 K) u ∈ Q} (over_fin Q hQ)
  refine ⟨C' + C, fun e he d hd A hA hrk hAE X hX u hu => ?_⟩
  obtain ⟨A', hA', hAE'⟩ := hE F F' hTC hG hp A hA
  obtain ⟨X', hX'⟩ := (hM.comp a ε r hL F' A' hA'.2).1
  have hrk' : A'.rank = N := (ArtinGalois.CharacterRestrictionTraces.rankEq_holds F F' A A' hA hA' hAE').trans hrk
  refine hCs (β e) C' A A' X X' hA hA' hAE' hX hX' ((sum_rank hX).trans hrk) (fun w hw => ?_) u hu
  have hw' : HeightOneSpectrum.under (𝓞 K) w ∈ Q := by
    rw [← under_under (F := F) w]; exact hw
  exact hC' e he d hd A' hA' hrk' (ae_step d hAE' hAE) X' hX' w hw'
end stepB

section step0
variable {F F' : Type} [Field F] [NumberField F] [Field F'] [NumberField F'] [Algebra F F']

theorem step0 (hC : ArtinGalois.BoundedStepLemmas.StepCond) {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec} (hL : LocalCorrespondence.IsLocalLanglandsData a ε r)
    (hTC : IsTotallyComplex F) (hG : IsGalois F F') (hp : (Module.finrank F F').Prime) (n : ℕ)
    (P : Set (RamanujanSelberg.Pl F)) (hP : P.Finite) :
    ∃ C : ℕ, ∀ (β : RamanujanSelberg.Pl F → ℕ) (C' : ℕ) (A : RamanujanSelberg.RealIsobaricSum F) (A' : RamanujanSelberg.RealIsobaricSum F') (φ : Fam F) (X : Fam F'),
      IsSum A → IsSum A' → EqAtAlmostAllPlaces (isobaricSumDatum A') (res F' (isobaricSumDatum A)) → OfSum r A φ → OfSum r A' X → φ.n = n →
      (∀ w : RamanujanSelberg.Pl F', HeightOneSpectrum.under (𝓞 F) w ∈ P →
        ArtinGalois.AutomorphicAnalyticInputs.weilDeligneArtinConductor ε (X.fin w) ≤ w.asIdeal.ramificationIdx (𝓞 F) * β (HeightOneSpectrum.under (𝓞 F) w) + C') →
      ∀ u ∈ P, ArtinGalois.AutomorphicAnalyticInputs.weilDeligneArtinConductor ε (φ.fin u) ≤ β u + (C' + C) := by
  classical
  choose W hW using fun u : RamanujanSelberg.Pl F => exists_over (F' := F') u
  choose Cu hCu using fun u : RamanujanSelberg.Pl F => hC a ε r hL F F' hTC hG hp n (W u)
  refine ⟨∑ u ∈ hP.toFinset, Cu u, ?_⟩
  intro β C' A A' φ X hA hA' hAE hφ hX hn hb u hu
  have h1 := hCu u A A' φ X hA hA' hAE hφ hX hn
  have h2 := hb (W u) (by rw [hW u]; exact hu)
  have h3 : Cu u ≤ ∑ u ∈ hP.toFinset, Cu u :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (hP.mem_toFinset.2 hu)
  have he := ram_pos (F := F) (W u)
  rw [hW u] at h1 h2
  generalize ArtinGalois.AutomorphicAnalyticInputs.weilDeligneArtinConductor ε (φ.fin u) = x at h1 h2 ⊢
  generalize ArtinGalois.AutomorphicAnalyticInputs.weilDeligneArtinConductor ε (X.fin (W u)) = y at h1 h2 ⊢
  generalize (W u).asIdeal.ramificationIdx (𝓞 F) = eF at h1 h2 he ⊢
  generalize β u = b at h1 h2 ⊢
  have h4 : eF * x ≤ y + Cu u := by
    have h1' : ((y : ℤ) - ((eF * x : ℕ) : ℤ)).natAbs ≤ Cu u := by push_cast; exact h1
    generalize eF * x = z at h1' ⊢
    omega
  have h6 : eF * x ≤ eF * (b + (C' + Cu u)) := by
    have h7 : C' + Cu u ≤ eF * (C' + Cu u) := Nat.le_mul_of_pos_left _ he
    calc eF * x ≤ y + Cu u := h4
      _ ≤ eF * b + C' + Cu u := Nat.add_le_add_right h2 _
      _ = eF * b + (C' + Cu u) := by ring
      _ ≤ eF * b + eF * (C' + Cu u) := Nat.add_le_add_left h7 _
      _ = eF * (b + (C' + Cu u)) := by ring
  have h8 := Nat.le_of_mul_le_mul_left h6 he
  omega
end step0
end ArtinGaloisProofs.condJ
