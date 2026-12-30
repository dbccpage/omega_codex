import Gln.ArtinConjecture.GaloisFields.LFunctions.ConductorTower.PlacesAbove
import Gln.ArtinConjecture.GaloisFields.LocalFields.WeilParameters.RankEquality
set_option autoImplicit false
set_option linter.unusedSectionVars false
open NumberField IsDedekindDomain Filter
noncomputable section
namespace ArtinGaloisProofs.condJ
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par

section res
variable {K F F' : Type} [Field K] [NumberField K] [Field F] [NumberField F] [Field F'] [NumberField F']
  [Algebra K F] [Algebra F F'] [Algebra K F'] [IsScalarTower K F F']

theorem res_res (d : Dat K) (w : RamanujanSelberg.Pl F') (m : ℕ) : res F' (res F d) w m = res F' d w m := by
  unfold res
  rw [under_under (K := K) (F := F) w, inert_tower (K := K) (F := F) w, mul_assoc]

theorem ae_res {a b : Dat F} (h : EqAtAlmostAllPlaces a b) : EqAtAlmostAllPlaces (res F' a) (res F' b) := by
  filter_upwards [(tendsto_under (F' := F')).eventually h] with w hw m hm
  exact hw _ (Nat.mul_pos (inert_pos w) hm)

theorem ae_trans {a b c : Dat F'} (h1 : EqAtAlmostAllPlaces a b) (h2 : EqAtAlmostAllPlaces b c) : EqAtAlmostAllPlaces a c := by
  filter_upwards [h1, h2] with v h1 h2 m hm
  rw [h1 m hm, h2 m hm]

theorem ae_step (d : Dat K) {A : RamanujanSelberg.RealIsobaricSum F} {A' : RamanujanSelberg.RealIsobaricSum F'} (h1 : EqAtAlmostAllPlaces (isobaricSumDatum A') (res F' (isobaricSumDatum A)))
    (h2 : EqAtAlmostAllPlaces (isobaricSumDatum A) (res F d)) : EqAtAlmostAllPlaces (isobaricSumDatum A') (res F' d) := by
  refine ae_trans h1 ?_
  filter_upwards [ae_res (F' := F') h2] with w hw m hm
  rw [hw m hm, res_res]
end res

theorem nonempty_finitePlaces {F : Type} [Field F] [NumberField F] : Nonempty (RamanujanSelberg.Pl F) := by
  obtain ⟨m, hm⟩ := Ideal.exists_maximal (𝓞 F)
  exact ⟨⟨m, hm.isPrime, Ring.ne_bot_of_isMaximal_of_not_isField hm (RingOfIntegers.not_isField F)⟩⟩

theorem sum_rank {F : Type} [Field F] [NumberField F] {r : LocalCorrespondence.Rec} {S : RamanujanSelberg.RealIsobaricSum F} {φ : Fam F}
    (h : OfSum r S φ) : φ.n = S.rank := by
  obtain ⟨θ, hθ, hs, -, -⟩ := h
  obtain ⟨v⟩ := nonempty_finitePlaces (F := F)
  rw [(hs v).1]
  exact Finset.sum_congr rfl fun i _ => (hθ i).1.symm

section step
variable {K F F' : Type} [Field K] [NumberField K] [Field F] [NumberField F] [Field F'] [NumberField F']
  [Algebra K F] [Algebra F F'] [Algebra K F'] [IsScalarTower K F F']

theorem step (hC : ArtinGalois.BoundedStepLemmas.StepCond) {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec} (hL : LocalCorrespondence.IsLocalLanglandsData a ε r)
    (hTC : IsTotallyComplex F) (hG : IsGalois F F') (hp : (Module.finrank F F').Prime) (n : ℕ)
    (P : Set (RamanujanSelberg.Pl F)) (hP : P.Finite) :
    ∃ C : ℕ, ∀ (β : RamanujanSelberg.Pl K → ℕ) (C' : ℕ) (A : RamanujanSelberg.RealIsobaricSum F) (A' : RamanujanSelberg.RealIsobaricSum F') (φ : Fam F) (X : Fam F'),
      IsSum A → IsSum A' → EqAtAlmostAllPlaces (isobaricSumDatum A') (res F' (isobaricSumDatum A)) → OfSum r A φ → OfSum r A' X → φ.n = n →
      (∀ w : RamanujanSelberg.Pl F', HeightOneSpectrum.under (𝓞 F) w ∈ P →
        ArtinGalois.AutomorphicAnalyticInputs.weilDeligneArtinConductor ε (X.fin w) ≤ w.asIdeal.ramificationIdx (𝓞 K) * β (HeightOneSpectrum.under (𝓞 K) w) + C') →
      ∀ u ∈ P, ArtinGalois.AutomorphicAnalyticInputs.weilDeligneArtinConductor ε (φ.fin u) ≤
        u.asIdeal.ramificationIdx (𝓞 K) * β (HeightOneSpectrum.under (𝓞 K) u) + (C' + C) := by
  classical
  choose W hW using fun u : RamanujanSelberg.Pl F => exists_over (F' := F') u
  choose Cu hCu using fun u : RamanujanSelberg.Pl F => hC a ε r hL F F' hTC hG hp n (W u)
  refine ⟨∑ u ∈ hP.toFinset, Cu u, ?_⟩
  intro β C' A A' φ X hA hA' hAE hφ hX hn hb u hu
  have h1 := hCu u A A' φ X hA hA' hAE hφ hX hn
  have h2 := hb (W u) (by rw [hW u]; exact hu)
  have h3 : Cu u ≤ ∑ u ∈ hP.toFinset, Cu u :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (hP.mem_toFinset.2 hu)
  have hr := ram_tower (K := K) (F := F) (W u)
  have hu' := under_under (K := K) (F := F) (W u)
  have he := ram_pos (F := F) (W u)
  rw [hW u] at hr hu' h1
  rw [← hu', hr] at h2
  generalize ArtinGalois.AutomorphicAnalyticInputs.weilDeligneArtinConductor ε (φ.fin u) = x at h1 h2 ⊢
  generalize ArtinGalois.AutomorphicAnalyticInputs.weilDeligneArtinConductor ε (X.fin (W u)) = y at h1 h2 ⊢
  generalize (W u).asIdeal.ramificationIdx (𝓞 F) = eF at h1 h2 he ⊢
  generalize u.asIdeal.ramificationIdx (𝓞 K) = eK at h1 h2 ⊢
  generalize β (HeightOneSpectrum.under (𝓞 K) u) = b at h1 h2 ⊢
  have h4 : eF * x ≤ y + Cu u := by
    have h1' : ((y : ℤ) - ((eF * x : ℕ) : ℤ)).natAbs ≤ Cu u := by push_cast; exact h1
    generalize eF * x = z at h1' ⊢
    omega
  have h6 : eF * x ≤ eF * (eK * b + (C' + Cu u)) := by
    have h7 : C' + Cu u ≤ eF * (C' + Cu u) := Nat.le_mul_of_pos_left _ he
    calc eF * x ≤ y + Cu u := h4
      _ ≤ eK * eF * b + C' + Cu u := Nat.add_le_add_right h2 _
      _ = eF * (eK * b) + (C' + Cu u) := by ring
      _ ≤ eF * (eK * b) + eF * (C' + Cu u) := Nat.add_le_add_left h7 _
      _ = eF * (eK * b + (C' + Cu u)) := by ring
  have h8 := Nat.le_of_mul_le_mul_left h6 he
  omega
end step
end ArtinGaloisProofs.condJ
