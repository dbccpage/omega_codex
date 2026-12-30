import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Ramification.Frobenius
import Gln.ArtinConjecture.GaloisFields.Families.DatumExtension.Statements
set_option autoImplicit false
noncomputable section
namespace ArtinGaloisProofs.SplitUltrafilterReindexing

theorem frobEx : ArtinGaloisProofs.rks_one.FrobEx := by
  unfold ArtinGaloisProofs.rks_one.FrobEx
  intro k _ P hP
  have := hP
  exact ArtinSoluble.FrobeniusInertiaGalois₂.exists_frob k P

theorem reidx_of (G A B : Set ℕ) (hA : A ∈ ArtinGalois.Fam.NatHyperfilter₂) (hAG : A ⊆ G) (hBG : B ⊆ G) (hAB : Disjoint A B)
    (h : ℕ → ℕ) (hi : Function.Injective h) (hle : ∀ n, n ≤ h n) (hB : ∀ n, h n ∈ B) :
    ∃ φ : ℕ → ℕ, Function.Injective φ ∧ (∀ n, n ≤ φ n) ∧ (∀ n, φ n ∈ G) ∧ {n | φ n = n} ∈ ArtinGalois.Fam.NatHyperfilter₂ := by
  classical
  refine ⟨fun n => if n ∈ A then n else h n, ?_, ?_, ?_, ?_⟩
  · intro a b e
    by_cases ha : a ∈ A <;> by_cases hb : b ∈ A <;> simp only [ha, hb, if_true, if_false] at e
    · exact e
    · exact absurd (e ▸ hB b : a ∈ B) (Set.disjoint_left.1 hAB ha)
    · exact absurd (e ▸ hB a : b ∈ B) (Set.disjoint_left.1 hAB hb)
    · exact hi e
  · intro n
    by_cases ha : n ∈ A
    · simp [ha]
    · simp only [ha, if_false]; exact hle n
  · intro n
    by_cases ha : n ∈ A
    · simp only [ha, if_true]; exact hAG ha
    · simp only [ha, if_false]; exact hBG (hB n)
  · exact Filter.mem_of_superset hA fun n hn => by simp [hn]

theorem reidx : ArtinGaloisProofs.rks_one.InjectiveReindexing := by
  unfold ArtinGaloisProofs.rks_one.InjectiveReindexing
  intro G hG
  have hinf : G.Infinite := fun hf => Filter.notMem_hyperfilter_of_finite hf hG
  set e := Nat.nth G with he
  have hmono : StrictMono e := Nat.nth_strictMono hinf
  have hmem : ∀ k, e k ∈ G := fun k => Nat.nth_mem_of_infinite hinf k
  have hinj : Function.Injective e := hmono.injective
  let f0 : ℕ → ℕ := fun n => e (2 * n)
  let f1 : ℕ → ℕ := fun n => e (2 * n + 1)
  have i0 : Function.Injective f0 := fun a b h => by have := hinj h; omega
  have i1 : Function.Injective f1 := fun a b h => by have := hinj h; omega
  have l0 : ∀ n, n ≤ f0 n := fun n => by
    have := hmono.id_le (2 * n); simp only [id] at this; show n ≤ e (2 * n); omega
  have l1 : ∀ n, n ≤ f1 n := fun n => by
    have := hmono.id_le (2 * n + 1); simp only [id] at this; show n ≤ e (2 * n + 1); omega
  have d : Disjoint (Set.range f0) (Set.range f1) := by
    rw [Set.disjoint_left]
    rintro _ ⟨a, rfl⟩ ⟨b, hb⟩
    have := hinj hb
    omega
  have s0 : Set.range f0 ⊆ G := by rintro _ ⟨a, rfl⟩; exact hmem _
  have s1 : Set.range f1 ⊆ G := by rintro _ ⟨a, rfl⟩; exact hmem _
  have cover : ∀ x ∈ G, x ∈ Set.range f0 ∨ x ∈ Set.range f1 := by
    intro x hx
    have hr : x ∈ Set.range e := by rw [he, Nat.range_nth_of_infinite hinf]; exact hx
    obtain ⟨k, rfl⟩ := hr
    obtain ⟨m, hm | hm⟩ := Nat.even_or_odd' k
    · exact Or.inl ⟨m, by simp [f0, hm]⟩
    · exact Or.inr ⟨m, by simp [f1, hm]⟩
  rcases Ultrafilter.mem_or_compl_mem (Filter.hyperfilter ℕ) (Set.range f0) with h0 | h0
  · exact reidx_of G _ _ h0 s0 s1 d f1 i1 l1 fun n => ⟨n, rfl⟩
  · have h1 : Set.range f1 ∈ ArtinGalois.Fam.NatHyperfilter₂ := Filter.mem_of_superset (Filter.inter_mem hG h0) fun x ⟨hx, hx0⟩ =>
      (cover x hx).resolve_left hx0
    exact reidx_of G _ _ h1 s1 s0 d.symm f0 i0 l0 fun n => ⟨n, rfl⟩

end ArtinGaloisProofs.SplitUltrafilterReindexing
