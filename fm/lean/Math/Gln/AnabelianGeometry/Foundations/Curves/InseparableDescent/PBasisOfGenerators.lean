import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.InseparableDescent.SingleDerivation

noncomputable section

open Classical Polynomial IntermediateField Module

namespace PadicSections.G.PBasisOfGenerators

open PadicSections.G.Mv PadicSections.G.DerivationOnSubset PadicSections.G.CommonDerivationKernel PadicSections.G.DerivationExtensionMinpoly PadicSections.G.DegreeAscent PadicSections.G.AdjoinSingleDerivation

variable {E : Type} [Field E]

theorem exists_pBasis_derivations_of_generators (p : ℕ) (hp : p.Prime) [CharP E p] (Ep : Subfield E) (hEp : ∀ c : E, c ^ p ∈ Ep)
    (s : Finset E) (hgen : Subfield.closure ((Ep : Set E) ∪ s) = ⊤) :
    ∃ (r : ℕ) (x : Fin r → E) (D : Fin r → E → E), (∀ i, x i ∈ s) ∧ (∀ i, DerOn ⊤ (D i)) ∧
      (∀ i j, D i (x j) = if i = j then 1 else 0) ∧ (∀ i, ∀ c ∈ Ep, D i c = 0) ∧
      (∀ F : E → E, DerOn ⊤ F → (∀ j, F (x j) = 0) → (∀ c ∈ Ep, F c = 0) → ∀ c, F c = 0) ∧
      (∀ c, (∀ i, D i c = 0) → c ∈ Ep) := by
  obtain ⟨t, ht, hmin⟩ := Finset.exists_min_image
    (s.powerset.filter fun t : Finset E => Subfield.closure ((Ep : Set E) ∪ (t : Set E)) = ⊤)
    Finset.card
    ⟨s, Finset.mem_filter.2 ⟨Finset.mem_powerset_self s, hgen⟩⟩
  obtain ⟨hts, htop⟩ := Finset.mem_filter.1 ht
  rw [Finset.mem_powerset] at hts
  have hmn : ∀ y ∈ t, y ∉ Subfield.closure ((Ep : Set E) ∪ ((t.erase y : Finset E) : Set E)) := by
    intro y hy hmem
    have h2 : Subfield.closure ((Ep : Set E) ∪ ((t.erase y : Finset E) : Set E)) = ⊤ := by
      rw [eq_top_iff, ← htop, Subfield.closure_le]
      refine Set.union_subset (fun z hz => Subfield.subset_closure (Or.inl hz)) fun z hz => ?_
      by_cases hzy : z = y
      · rw [hzy]; exact hmem
      · exact Subfield.subset_closure (Or.inr (Finset.mem_erase.2 ⟨hzy, hz⟩))
    have := hmin (t.erase y) (Finset.mem_filter.2
      ⟨Finset.mem_powerset.2 ((Finset.erase_subset y t).trans hts), h2⟩)
    have := Finset.card_erase_lt_of_mem hy
    omega
  set e := t.equivFin
  set x : Fin t.card → E := fun i => (e.symm i : E) with hxdef
  have hxt : ∀ i, x i ∈ t := fun i => (e.symm i).2
  have hxinj : Function.Injective x := fun i j h => e.symm.injective (Subtype.ext h)
  have hxsurj : ∀ y ∈ t, ∃ i, x i = y := fun y hy => ⟨e ⟨y, hy⟩, by simp [hxdef]⟩
  set N : Fin t.card → Subfield E :=
    fun i => Subfield.closure ((Ep : Set E) ∪ ((t.erase (x i) : Finset E) : Set E)) with hN
  have hEpN : ∀ i, ∀ c ∈ Ep, c ∈ N i := fun i c hc => Subfield.subset_closure (Or.inl hc)
  have hone : ∀ i, ∃ D : E → E, DerOn ⊤ D ∧ (∀ c ∈ N i, D c = 0) ∧ D (x i) = 1 := by
    intro i
    refine one_der p hp (N i) (x i) (hEpN i _ (hEp _)) (hmn _ (hxt i)) ?_
    rw [eq_top_iff, ← htop, Subfield.closure_le]
    refine Set.union_subset (fun z hz => Subfield.subset_closure (Or.inl (hEpN i z hz))) fun z hz => ?_
    by_cases hzy : z = x i
    · exact Subfield.subset_closure (Or.inr hzy)
    · exact Subfield.subset_closure (Or.inl (Subfield.subset_closure
        (Or.inr (Finset.mem_erase.2 ⟨hzy, hz⟩))))
  choose D hDd hDN hD1 using hone
  have hDx : ∀ i j, D i (x j) = if i = j then 1 else 0 := by
    intro i j
    by_cases hij : i = j
    · rw [if_pos hij, ← hij, hD1]
    · rw [if_neg hij]
      refine hDN i _ (Subfield.subset_closure (Or.inr (Finset.mem_erase.2 ⟨?_, hxt j⟩)))
      exact fun h => hij (hxinj h).symm
  have hker1 : ∀ (F : E → E), DerOn ⊤ F → ∀ T : Set E, (∀ c ∈ T, F c = 0) →
      ∀ c ∈ Subfield.closure T, F c = 0 := by
    intro F hF T hT c hc
    have hle : Subfield.closure T ≤ commonDerivationKernel₂ ⊤ (fun _ : Unit => F) (fun _ => hF) :=
      Subfield.closure_le.2 fun z hz => ⟨trivial, fun _ => hT z hz⟩
    exact (hle hc).2 ()
  refine ⟨t.card, x, D, fun i => hts (hxt i), hDd, hDx, fun i c hc => hDN i c (hEpN i c hc), ?_, ?_⟩
  · intro F hF hFx hFE c
    refine hker1 F hF _ ?_ c (by rw [htop]; trivial)
    rintro z (hz | hz)
    · exact hFE z hz
    · obtain ⟨i, rfl⟩ := hxsurj z hz; exact hFx i
  · intro c hc
    have hEpK : ∀ a : Ep, algebraMap Ep E a ∈ commonDerivationKernel₂ ⊤ D hDd :=
      fun a => ⟨trivial, fun i => hDN i _ (hEpN i _ a.2)⟩
    set KI : IntermediateField Ep E := (commonDerivationKernel₂ ⊤ D hDd).toIntermediateField hEpK with hKI
    have hcK : c ∈ KI := ⟨trivial, hc⟩
    have hrE : finrank Ep E = p ^ t.card := by
      have h1 := degUp (F := Ep) p hp t (fun y _ => ⟨⟨y ^ p, hEp y⟩, rfl⟩)
        (fun y hy hm => hmn y hy ((mem_adj Ep _ y).1 hm))
      have h2 : adjoin Ep (t : Set E) = ⊤ := by
        rw [eq_top_iff]; intro z _; rw [mem_adj, htop]; trivial
      rw [h2, finrank_top'] at h1; exact h1
    have hrK : finrank KI E = p ^ t.card := by
      have hmemK : ∀ y : E, y ^ p ∈ KI := fun y => ⟨trivial, fun i => hDN i _ (hEpN i _ (hEp y))⟩
      have hrange : ∀ z ∈ Set.range (algebraMap KI E), ∀ i, D i z = 0 := by
        rintro _ ⟨w, rfl⟩ i; exact w.2.2 i
      have h1 := degUp (F := KI) p hp t (fun y _ => ⟨⟨y ^ p, hmemK y⟩, rfl⟩) (fun y hy hm => by
        obtain ⟨i, rfl⟩ := hxsurj y hy
        have h0 : D i (x i) = 0 := hker1 (D i) (hDd i) _ (by
          rintro z (hz | hz)
          · exact hrange z hz i
          · have hz' := Finset.mem_erase.1 hz
            obtain ⟨j, rfl⟩ := hxsurj z hz'.2
            rw [hDx i j, if_neg]
            exact fun h => hz'.1 (congrArg x h.symm)) (x i)
          (show x i ∈ Subfield.closure (Set.range (algebraMap KI E) ∪ _) from hm)
        rw [hD1] at h0; exact one_ne_zero h0)
      have h2 : adjoin KI (t : Set E) = ⊤ := by
        rw [eq_top_iff]; intro z _
        show z ∈ Subfield.closure (Set.range (algebraMap KI E) ∪ t)
        have hle : Subfield.closure ((Ep : Set E) ∪ t) ≤
            Subfield.closure (Set.range (algebraMap KI E) ∪ t) :=
          Subfield.closure_mono (Set.union_subset_union_left _ fun w hw => ⟨⟨w, hEpK ⟨w, hw⟩⟩, rfl⟩)
        exact hle (by rw [htop]; trivial)
      rw [h2, finrank_top'] at h1; exact h1
    have htow := Module.finrank_mul_finrank Ep KI E
    rw [hrE, hrK] at htow
    have hpos : 0 < p ^ t.card := pow_pos hp.pos _
    have h1 : finrank Ep KI = 1 := Nat.eq_of_mul_eq_mul_right hpos (by rw [htow, one_mul])
    have hbot := (IntermediateField.finrank_eq_one_iff).1 h1
    have hcb : c ∈ (⊥ : IntermediateField Ep E) := hbot ▸ hcK
    obtain ⟨w, hw⟩ := IntermediateField.mem_bot.1 hcb
    rw [← hw]; exact w.2

end PadicSections.G.PBasisOfGenerators
