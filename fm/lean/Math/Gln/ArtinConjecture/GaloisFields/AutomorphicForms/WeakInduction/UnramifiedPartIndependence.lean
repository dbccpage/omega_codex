import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.WeakInduction.AbelianFieldData
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.WeakInductionTransitivity
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.LocalGlobalCompatibilityInputs ArtinGalois.E ArtinGalois.BaseChangeIntermediate
open LocalCorrespondence (lf WD)
open ArtinGaloisProofs.UnramifiedTensorGaloisPlaces (trAt)

variable {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec} (H : ArtinGaloisProofs.UnramifiedTensorGaloisPlaces.CorrespondenceInputs a ε r)
variable {Φ₀ : Dat ℚ} {φ₀ : Fam ℚ} {Z0 : Set (RamanujanSelberg.Pl ℚ)}
include H

theorem unramified_trace_eq_of_near (Y : Set (RamanujanSelberg.Pl ℚ)) (q : RamanujanSelberg.Pl ℚ) (w : (lf q).W) :
    ∀ a b : RamanujanSelberg.Form ℚ, Sph a.φ → Sph b.φ → ArtinGalois.Pair.Near a b →
      (if UnramifiedOutside₂ r Y a then trAt r a q w else 0) = (if UnramifiedOutside₂ r Y b then trAt r b q w else 0) := by
  intro a b ha hb hab
  by_cases h : UnramifiedOutside₂ r Y a
  · rw [if_pos h, if_pos ((unramifiedOutside_iff_of_near H Y ha hb hab).1 h), ArtinGaloisProofs.UnramifiedTensorGaloisPlaces.trAt_near H ha hb hab]
  · rw [if_neg h, if_neg fun h' => h ((unramifiedOutside_iff_of_near H Y ha hb hab).2 h')]

theorem core1 (hR : ArtinGalois.FamilyRanksAndTraces.Ranks) (G G' : AuxiliaryAbelianFieldData r Φ₀ φ₀ Z0) (hsp : ∀ l, l ∈ Z0 ∨ l ∈ G.bad → G'.sp l)
    (q : RamanujanSelberg.Pl ℚ) (w : (lf q).W) :
    ∑ i, trAt r (G.A.f i) q w = ∑ m, (if UnramifiedOutside₂ r Z0 (G'.A.f m) then
      ∑ l, trAt r (G'.A.f m) q w * trAt r (G.α l) q w else 0) := by
  obtain ⟨t, ht⟩ := twists H G G'
  obtain ⟨s, hs⟩ := twists H G' G
  let Y : Set (RamanujanSelberg.Pl ℚ) := {l | l ∈ Z0 ∨ l ∈ G.bad}
  have key := sum_sum_eq_of_near_invariant H G G' t ht s hs _ (unramified_trace_eq_of_near H Y q w)
  have hmemY : ∀ i, UnramifiedOutside₂ r Y (G.A.f i) := fun i l hl => G.mem i l (fun h => hl (Or.inl h)) (fun h => hl (Or.inr h))
  have hL : ∀ i k, (if UnramifiedOutside₂ r Y (t i k) then trAt r (t i k) q w else 0) =
      if k = G'.j₀ then trAt r (G.A.f i) q w else 0 := by
    intro i k
    by_cases hk : k = G'.j₀
    · subst hk
      rw [if_pos rfl, unramified_trace_eq_of_near H Y q w _ _ (ht i _).1 (G.hA.2 i) (near_triv H (ht i _).2 G'.triv), if_pos (hmemY i)]
    · rw [if_neg hk]
      obtain ⟨l, hlT, hl⟩ := G'.ram k hk Y fun l hl => hsp l hl
      have hu := G.mem i l (fun h => hlT (Or.inl h)) (fun h => hlT (Or.inr h))
      have hn : ¬ InertiaActsTriviallyAt r (t i k) l := fun h =>
        hl ((inertiaActsTriviallyAt_twist_iff H (G.hA.2 i) (G'.sph k) (G'.n1 k) (ht i k).1 (ht i k).2 hu).1 h)
      rw [if_neg fun h => hn (h l hlT)]
  have hYZ : ∀ m, UnramifiedOutside₂ r Y (G'.A.f m) ↔ UnramifiedOutside₂ r Z0 (G'.A.f m) := fun m => by
    refine ⟨fun h l hl => ?_, fun h l hl => h l fun h' => hl (Or.inl h')⟩
    by_cases hb : l ∈ G.bad
    · exact G'.mem m l hl (fun h' => G'.bad_not_split l h' (hsp l (Or.inr hb)))
    · exact h l fun h' => h'.elim hl hb
  have hR' : ∀ m l, (if UnramifiedOutside₂ r Y (s m l) then trAt r (s m l) q w else 0) =
      if UnramifiedOutside₂ r Z0 (G'.A.f m) then trAt r (G'.A.f m) q w * trAt r (G.α l) q w else 0 := by
    intro m l
    have e1 : UnramifiedOutside₂ r Y (s m l) ↔ UnramifiedOutside₂ r Y (G'.A.f m) := forall₂_congr fun l' hl' =>
      twist_uw' H (G'.hA.2 m) (G.sph l) (G.n1 l) (hs m l).1 (hs m l).2 (G.hbad l l' fun h => hl' (Or.inr h))
    rw [if_congr (e1.trans (hYZ m)) (trAt_twist H hR (G'.hA.2 m) (G.sph l) (G.n1 l) (hs m l).1 (hs m l).2 q w) rfl]
  simp only [hL, hR', Finset.sum_ite_eq', Finset.mem_univ, if_true] at key
  rw [key]
  refine Finset.sum_congr rfl fun m _ => ?_
  split_ifs <;> simp

theorem core2 (G G' : AuxiliaryAbelianFieldData r Φ₀ φ₀ Z0) (hsp : ∀ l, l ∈ Z0 ∨ l ∈ G.bad → G'.sp l)
    (q : RamanujanSelberg.Pl ℚ) (w : (lf q).W) :
    ∑ i, (if UnramifiedOutside₂ r Z0 (G.A.f i) then trAt r (G.A.f i) q w else 0) =
      ∑ m, (if UnramifiedOutside₂ r Z0 (G'.A.f m) then trAt r (G'.A.f m) q w else 0) := by
  obtain ⟨t, ht⟩ := twists H G G'
  obtain ⟨s, hs⟩ := twists H G' G
  have key := sum_sum_eq_of_near_invariant H G G' t ht s hs _ (unramified_trace_eq_of_near H Z0 q w)
  have hL : ∀ i k, (if UnramifiedOutside₂ r Z0 (t i k) then trAt r (t i k) q w else 0) =
      if k = G'.j₀ then (if UnramifiedOutside₂ r Z0 (G.A.f i) then trAt r (G.A.f i) q w else 0) else 0 := by
    intro i k
    by_cases hk : k = G'.j₀
    · subst hk
      rw [if_pos rfl, unramified_trace_eq_of_near H Z0 q w _ _ (ht i _).1 (G.hA.2 i) (near_triv H (ht i _).2 G'.triv)]
    · rw [if_neg hk]
      obtain ⟨l, hlT, hl⟩ := G'.ram k hk {l | l ∈ Z0 ∨ l ∈ G.bad} fun l hl => hsp l hl
      have hu := G.mem i l (fun h => hlT (Or.inl h)) (fun h => hlT (Or.inr h))
      have hn : ¬ InertiaActsTriviallyAt r (t i k) l := fun h =>
        hl ((inertiaActsTriviallyAt_twist_iff H (G.hA.2 i) (G'.sph k) (G'.n1 k) (ht i k).1 (ht i k).2 hu).1 h)
      rw [if_neg fun h => hn (h l fun h' => hlT (Or.inl h'))]
  have hR' : ∀ m l, (if UnramifiedOutside₂ r Z0 (s m l) then trAt r (s m l) q w else 0) =
      if l = G.j₀ then (if UnramifiedOutside₂ r Z0 (G'.A.f m) then trAt r (G'.A.f m) q w else 0) else 0 := by
    intro m l
    by_cases hl : l = G.j₀
    · subst hl
      rw [if_pos rfl, unramified_trace_eq_of_near H Z0 q w _ _ (hs m _).1 (G'.hA.2 m) (near_triv H (hs m _).2 G.triv)]
    · rw [if_neg hl]
      obtain ⟨l₁, hl₁Z, hl₁⟩ := G.ram l hl Z0 G.spZ
      have hb : l₁ ∈ G.bad := by
        by_contra hb; exact hl₁ (G.hbad l l₁ hb)
      have hu := G'.mem m l₁ hl₁Z (fun h => G'.bad_not_split l₁ h (hsp l₁ (Or.inr hb)))
      have hn : ¬ InertiaActsTriviallyAt r (s m l) l₁ := fun h =>
        hl₁ ((inertiaActsTriviallyAt_twist_iff H (G'.hA.2 m) (G.sph l) (G.n1 l) (hs m l).1 (hs m l).2 hu).1 h)
      rw [if_neg fun h => hn (h l₁ hl₁Z)]
  simp only [hL, hR', Finset.sum_ite_eq', Finset.mem_univ, if_true] at key
  exact key

end ArtinGaloisProofs.WeakInductionTransitivity
