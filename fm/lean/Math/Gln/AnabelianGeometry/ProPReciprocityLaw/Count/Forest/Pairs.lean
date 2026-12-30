import Gln.AnabelianGeometry.ProPReciprocityLaw.Count.Germs

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.ProP.Count.Forest
open Function

variable {p : ℕ} [Fact p.Prime] (ι : ℂ ≃+* ℂ_[p])

def LinksAreShorterThan (r d K : ℕ) : Prop :=
  ∀ ⦃l : ℕ⦄ [Fact l.Prime] {κ : ℂ ≃+* ℂ_[l]} {g n d' : ℕ} {Ω : Mat g ℂ} {M : Monodromy l Ω n}
    {f : ℕ → Mat (g + g) ℂ} {τ : ℂ ≃+* ℂ} {V : Type} [Finite V] {R : V → Summand Ω r}
    {i : V → Fin (n + 1)} (S : Finset ℂ), M.IsDenseOn κ R i → AreFrames S Ω τ n f →
    Compares ι Ω τ n f → M.Bounds f d' → S.card ≤ d → d' ≤ d →
    ∃ c : ℂ ≃+* ℂ, ∀ (W W' : Summand Ω r) (j j' : ℕ) (v w : Fin K → V) (δ : Fin K → ℕ), Injective δ →
      (∀ x, R (v x) = W ∧ (i (v x)).val = j + δ x) → (∀ x, R (w x) = W' ∧ (i (w x)).val = j' + δ x) →
      (∀ x y, v x ≠ w y) → (∀ x, ∃ X, ¬(W'.conj c).Keeps (f (i (w x))) X) →
      IsFull (decomposition ι) (shift τ j' ((W'.conj c).rep ι)) →
      ¬IsLinked (decomposition ι) (shift τ j ((W.conj c).rep ι)) (shift τ j' ((W'.conj c).rep ι))

theorem exists_linksAreShorterThan (hE : EdgesAreIndependent) (hL : LinksGiveRelations) {r : ℕ}
    (hr : 2 ≤ r) (d : ℕ) : ∃ K, LinksAreShorterThan ι r d K := by
  obtain ⟨C, hC⟩ := hL r hr
  refine ⟨2 * d + C + 1, ?_⟩
  intro l _ κ g n d' Ω M f τ V _ R i S hdense hf hcomp hbound hS hd
  obtain ⟨centre, hR, hc⟩ : ∃ centre : V → V, (∀ v, R (centre v) = R v) ∧
      ∀ v w, R v = R w → centre v = centre w :=
    ⟨fun v => Set.rangeSplitting R ⟨R v, v, rfl⟩, fun v => Set.apply_rangeSplitting R _,
      fun v w h => congrArg _ (Subtype.ext h)⟩
  have hcc (v) := hc _ _ (hR v)
  obtain ⟨c, hlow⟩ := hE l κ g r n d' Ω M f V R i centre hr hcc hR hbound hdense
  refine ⟨c, fun W W' j j' v w δ hδ hv hw hvw hproper hfull hlink => ?_⟩
  obtain ⟨u, hu⟩ := hcomp r _ _ j j' hr hfull hlink
  obtain ⟨t, ht, hup⟩ := hC g n _ S Ω τ f V (fun v => (R v).conj c) i centre u v w hcc
    (fun v => by simp only [hR]) hf
    (fun x y h => hδ (Nat.add_left_cancel (n := j') (by rw [← (hw x).2, h, (hw y).2])))
    (fun x y => ⟨hvw x y, hc _ _ (by simp only [hv]), hc _ _ (by simp only [hw])⟩)
    (fun x => by
      simpa only [hv, hw] using
        hu (δ x) ((hv x).2.ge.trans (Fin.is_le _)) ((hw x).2.ge.trans (Fin.is_le _)))
    fun x => by simpa only [(hw x).1] using hproper x
  have := hlow t ht
  omega

end MainClauses.AnabelianReciprocity.ProP.Count.Forest
