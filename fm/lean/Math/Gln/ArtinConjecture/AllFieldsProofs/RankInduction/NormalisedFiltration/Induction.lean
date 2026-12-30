import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.RibbonInduction.Main
set_option autoImplicit false
set_option maxSynthPendingDepth 3
namespace ArtinAllFieldsProofs.GaugedNormalField
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.RankInduction₂ ArtinSoluble ArtinSoluble.CA Filter IsLocalRing

variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {A : D.Cls} {𝔜 : Chain O A}
  {I : ℕ → ∀ n, ℕ → D.K.Lev → ℕ → Ideal (𝕋 O D.K n)} {𝔩 : Ideal (𝔹 O D)}

theorem exists_ladder_le (H : LadderSegmentFamilies 𝔜 I) (J' : Ideal (𝔹 O D)) (start : ∃ V, IsLocal V 𝔩 ∧ ∀ k, J' ≤ V k)
    (step : ∀ V m, IsLocal V 𝔩 → (∀ k, J' ≤ V k) → 0 < m → (Always A fun a n b S => Into (I a n b S) V (𝔜.pt a n) b S m) →
      ∃ V', IsLocal V' 𝔩 ∧ (∀ k, J' ≤ V' k) ∧ (∀ k ≤ m, V' k = V k) ∧
        Always A fun a n b S => Into (I a n b S) V' (𝔜.pt a n) b S (m + 1)) :
    ∃ V, IsLocal V 𝔩 ∧ (∀ k, J' ≤ V k) ∧ Always A fun a n b S => ∀ m, Into (I a n b S) V (𝔜.pt a n) b S m := by
  obtain ⟨V₀, hV₀, g₀⟩ := start
  let P : ℕ → Type := fun m =>
    {V : ℕ → Ideal (𝔹 O D) // IsLocal V 𝔩 ∧ (∀ k, J' ≤ V k) ∧ Always A fun a n b S => Into (I a n b S) V (𝔜.pt a n) b S (m + 1)}
  have st : ∀ m (V : P m), ∃ V' : P (m + 1), ∀ k ≤ m + 1, V'.1 k = V.1 k := fun m V => by
    obtain ⟨V', h₁, h₀, h₂, h₃⟩ := step V.1 (m + 1) V.2.1 V.2.2.1 m.succ_pos V.2.2.2
    exact ⟨⟨V', h₁, h₀, h₃⟩, h₂⟩
  choose nx hnx using st
  let W : ∀ m, P m := fun m => Nat.rec (⟨V₀, hV₀, g₀, ArtinAllFieldsProofs.RibbonLadderExistence.into_one H hV₀⟩ : P 0) nx m
  have coh : ∀ i d, ∀ k ≤ i + 1, (W (i + d)).1 k = (W i).1 k := by
    intro i d
    induction d with
    | zero => exact fun k _ => rfl
    | succ d ih => exact fun k hk => (hnx (i + d) (W (i + d)) k (by omega)).trans (ih k hk)
  have key : ∀ i k, k ≤ i + 1 → (W k).1 k = (W i).1 k := by
    intro i k hk
    rcases le_total k i with l | l
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le l
      exact (coh k d k (by omega)).symm
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le l
      exact coh i d _ hk
  have hV : IsLocal (fun k => (W k).1 k) 𝔩 :=
    ArtinAllFieldsProofs.RibbonLadderExistence.isLocal_limit fun m => ⟨(W m).1, (W m).2.1, fun k hk => key m k (by omega)⟩
  refine ⟨fun k => (W k).1 k, hV, fun k => (W k).2.2.1 k, ArtinAllFieldsProofs.RibbonLadderExistence.always_forall H hV fun m => ?_⟩
  cases m with
  | zero => exact ArtinAllFieldsProofs.RibbonLadderExistence.into_zero hV
  | succ m =>
    intro a n b hs
    filter_upwards [(W m).2.2.2 hs] with S hS
    have e := ArtinAllFieldsProofs.RibbonLadderExistence.galois_congr (V := fun k => (W k).1 k) (W := (W m).1) (m := m + 1) (key m (m + 1) le_rfl) (𝔜.pt a n) b S
    exact le_of_le_of_eq hS (congrArg hecke e.symm)

end ArtinAllFieldsProofs.GaugedNormalField
