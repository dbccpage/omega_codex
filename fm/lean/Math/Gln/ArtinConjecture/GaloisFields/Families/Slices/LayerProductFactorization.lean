import Gln.ArtinConjecture.GaloisFields.Statements.HidaSlices.HidaFactors
set_option autoImplicit false
open Filter
noncomputable section
namespace ArtinGaloisProofs.SliceFieldSequenceReindex

theorem fieldSeq_ev {p : ℕ} [Fact p.Prime] {L : Subgroup (ArtinSoluble.𝔾 p)} {G G' : ℕ → Subgroup ArtinSoluble.GQ}
    (hG : ArtinSoluble.Z.IsFieldSeq L G) (hG' : ArtinSoluble.Z.IsFieldSeq L G') : ∀ᶠ m in (ArtinSoluble.NatHyperfilter : Filter ℕ), G m = G' m := by
  classical
  by_contra hne
  rw [← Ultrafilter.eventually_not] at hne
  have key : ∀ {A B : ℕ → Subgroup ArtinSoluble.GQ}, ArtinSoluble.Z.IsFieldSeq L A → ArtinSoluble.Z.IsFieldSeq L B →
      ¬ ∀ᶠ m in (ArtinSoluble.NatHyperfilter : Filter ℕ), ∃ g, g ∈ A m ∧ g ∉ B m := by
    intro A B hA hB h
    let s : ℕ → ArtinSoluble.GQ := fun m => if hm : ∃ g, g ∈ A m ∧ g ∉ B m then hm.choose else 1
    have hs : ∀ᶠ m in (ArtinSoluble.NatHyperfilter : Filter ℕ), s m ∈ A m ∧ s m ∉ B m := h.mono fun m hm => by
      simp only [s, dif_pos hm]; exact hm.choose_spec
    have h1 : ArtinSoluble.ofSeq p s ∈ L := (hA s).2 (hs.mono fun _ h => h.1)
    have h2 := (hB s).1 h1
    have h3 := (h2.and hs).mono fun _ h => h.2.2 h.1
    obtain ⟨m, hm⟩ := h3.exists
    exact hm
  have hor : ∀ᶠ m in (ArtinSoluble.NatHyperfilter : Filter ℕ), (∃ g, g ∈ G m ∧ g ∉ G' m) ∨ (∃ g, g ∈ G' m ∧ g ∉ G m) :=
    hne.mono fun m hm => by
      by_contra hc
      push Not at hc
      exact hm (le_antisymm (fun g hg => hc.1 g hg) (fun g hg => hc.2 g hg))
  rcases Ultrafilter.eventually_or.mp hor with h | h
  · exact key hG hG' h
  · exact key hG' hG h

theorem pi_factor {n : ℕ} {Λ : Fin (n + 1) → Type} [∀ i, CommRing (Λ i)] {K : Type} [CommRing K] [IsDomain K]
    (f : (∀ i, Λ i) →+* K) : ∃ i, ∃ g : Λ i →+* K, f = g.comp (Pi.evalRingHom Λ i) := by
  classical
  have hsum : ∑ i, f (Pi.single i 1) = 1 := by
    rw [← map_sum, Finset.univ_sum_single]; exact map_one f
  obtain ⟨i, -, hi⟩ : ∃ i ∈ Finset.univ, f (Pi.single i 1) ≠ 0 := by
    by_contra hc; push Not at hc
    rw [Finset.sum_eq_zero (fun i _ => hc i (Finset.mem_univ i))] at hsum
    exact zero_ne_one hsum
  have hid : f (Pi.single i 1) = 1 := by
    have h2 : f (Pi.single i 1) * f (Pi.single i 1) = f (Pi.single i 1) := by
      rw [← map_mul, ← Pi.single_mul, one_mul]
    have : f (Pi.single i 1) * (f (Pi.single i 1) - 1) = 0 := by rw [mul_sub, h2, mul_one, sub_self]
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h hi
    · exact sub_eq_zero.mp h
  let g : Λ i →+* K :=
    { toFun := fun b => f (Pi.single i b)
      map_one' := hid
      map_mul' := fun a b => (by rw [Pi.single_mul, map_mul])
      map_zero' := (by simp)
      map_add' := fun a b => (by rw [Pi.single_add, map_add]) }
  refine ⟨i, g, ?_⟩
  refine RingHom.ext fun a => ?_
  show f a = f (Pi.single i (a i))
  have : a * Pi.single i 1 = Pi.single i (a i) := by
    funext j; by_cases h : j = i
    · subst h; simp
    · simp [Pi.single_apply, h]
  rw [← this, map_mul, hid, mul_one]

end ArtinGaloisProofs.SliceFieldSequenceReindex
