import Gln.ArtinConjecture.GaloisFields.Statements.HidaComplexes.MatrixComplexes
set_option autoImplicit false
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.FittingPartsCommutingFamily
open ArtinGalois.Fam

variable {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]

lemma pow_comm (u T : Module.End R M) (h : Commute T u) (k : ℕ) (x : M) :
    T ((u ^ k) x) = (u ^ k) (T x) := by
  have := LinearMap.congr_fun (h.pow_right k).eq x
  simpa [Module.End.mul_apply] using this

lemma pow_mem (u : Module.End R M) (B : Submodule R M) (hB : ∀ x ∈ B, u x ∈ B) (k : ℕ) :
    ∀ x ∈ B, (u ^ k) x ∈ B := by
  induction k with
  | zero => intro x hx; simpa using hx
  | succ k ih => intro x hx; rw [pow_succ', Module.End.mul_apply]; exact hB _ (ih x hx)

lemma ker_mono (u : Module.End R M) : Monotone fun k : ℕ => LinearMap.ker (u ^ k) := by
  intro a b hab x hx
  rw [LinearMap.mem_ker] at *
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  rw [pow_add, ← pow_mul_comm, Module.End.mul_apply, hx, map_zero]

lemma mem_fittingNilpotentPart (u : Module.End R M) (x : M) : x ∈ fittingNilpotentPart u ↔ ∃ k, (u ^ k) x = 0 := by
  unfold fittingNilpotentPart
  rw [Submodule.mem_iSup_of_directed _ (ker_mono u).directed_le]
  simp [LinearMap.mem_ker]

lemma mem_fittingInvertiblePart (u : Module.End R M) (x : M) : x ∈ fittingInvertiblePart u ↔ ∀ k, ∃ y, (u ^ k) y = x := by
  unfold fittingInvertiblePart
  simp [Submodule.mem_iInf, LinearMap.mem_range]

lemma fittingInvertiblePart_inv (u T : Module.End R M) (h : Commute T u) : ∀ x ∈ fittingInvertiblePart u, T x ∈ fittingInvertiblePart u := by
  intro x hx
  rw [mem_fittingInvertiblePart] at *
  intro k
  obtain ⟨y, rfl⟩ := hx k
  exact ⟨T y, (pow_comm u T h k y).symm⟩

lemma fittingNilpotentPart_inv (u T : Module.End R M) (h : Commute T u) : ∀ x ∈ fittingNilpotentPart u, T x ∈ fittingNilpotentPart u := by
  intro x hx
  rw [mem_fittingNilpotentPart] at *
  obtain ⟨k, hk⟩ := hx
  exact ⟨k, by rw [← pow_comm u T h k x, hk, map_zero]⟩

lemma decomp {B B' : Submodule R M} (hc : IsCompl B B') (x : M) : ∃ b ∈ B, ∃ b' ∈ B', b + b' = x := by
  have : x ∈ B ⊔ B' := by rw [hc.sup_eq_top]; trivial
  exact Submodule.mem_sup.mp this

lemma uniq {B B' : Submodule R M} (hc : IsCompl B B') {b c b' c' : M} (hb : b ∈ B) (hc1 : c ∈ B)
    (hb' : b' ∈ B') (hc' : c' ∈ B') (he : b + b' = c + c') : b = c := by
  have h1 : b - c ∈ B := B.sub_mem hb hc1
  have h2 : b - c ∈ B' := by
    have : b - c = c' - b' := by rw [sub_eq_sub_iff_add_eq_add, he, add_comm]
    rw [this]; exact B'.sub_mem hc' hb'
  have := (Submodule.disjoint_def.mp hc.disjoint) _ h1 h2
  exact sub_eq_zero.mp this

lemma split_fittingInvertiblePart (h : Module.End R M) {B B' : Submodule R M} (hc : IsCompl B B')
    (hB : ∀ x ∈ B, h x ∈ B) (hB' : ∀ x ∈ B', h x ∈ B') {b b' : M} (hb : b ∈ B) (hb' : b' ∈ B')
    (hs : b + b' ∈ fittingInvertiblePart h) : b ∈ fittingInvertiblePart h := by
  rw [mem_fittingInvertiblePart] at *
  intro k
  obtain ⟨z, hz⟩ := hs k
  obtain ⟨c, hcB, c', hcB', rfl⟩ := decomp hc z
  refine ⟨c, ?_⟩
  rw [map_add] at hz
  exact (uniq hc hb (pow_mem h B hB k c hcB) hb' (pow_mem h B' hB' k c' hcB') hz.symm).symm

lemma split_fittingNilpotentPart (h : Module.End R M) {B B' : Submodule R M} (hc : IsCompl B B')
    (hB : ∀ x ∈ B, h x ∈ B) (hB' : ∀ x ∈ B', h x ∈ B') {b b' : M} (hb : b ∈ B) (hb' : b' ∈ B')
    (hs : b + b' ∈ fittingNilpotentPart h) : b ∈ fittingNilpotentPart h := by
  rw [mem_fittingNilpotentPart] at *
  obtain ⟨k, hk⟩ := hs
  refine ⟨k, ?_⟩
  rw [map_add] at hk
  have := uniq hc (pow_mem h B hB k b hb) B.zero_mem (pow_mem h B' hB' k b' hb') B'.zero_mem
    (by rw [hk, add_zero])
  exact this

lemma comb {A A' B B' : Submodule R M} (hA : IsCompl A A') (hBc : IsCompl B B')
    (sA : ∀ b ∈ B, ∀ b' ∈ B', b + b' ∈ A → b ∈ A) (sA' : ∀ b ∈ B, ∀ b' ∈ B', b + b' ∈ A' → b ∈ A') :
    IsCompl (A ⊓ B) (A' ⊔ B') := by
  constructor
  · rw [Submodule.disjoint_def]
    intro y hy hy'
    obtain ⟨a', ha', b', hb', rfl⟩ := Submodule.mem_sup.mp hy'
    obtain ⟨c, hcB, c', hcB', rfl⟩ := decomp hBc a'
    have hcA' : c ∈ A' := sA' c hcB c' hcB' ha'
    have h0B : c' + b' ∈ B := by
      have := B.sub_mem hy.2 hcB
      rwa [add_assoc, add_sub_cancel_left] at this
    have h0 : c' + b' = 0 := (Submodule.disjoint_def.mp hBc.disjoint) _ h0B (B'.add_mem hcB' hb')
    have hyc : c + c' + b' = c := by rw [add_assoc, h0, add_zero]
    have hyA := hy.1
    rw [hyc] at hyA ⊢
    exact (Submodule.disjoint_def.mp hA.disjoint) _ hyA hcA'
  · rw [codisjoint_iff, eq_top_iff]
    intro x _
    obtain ⟨a, ha, a', ha', rfl⟩ := decomp hA x
    obtain ⟨c, hcB, c', hcB', rfl⟩ := decomp hBc a
    have hcA : c ∈ A := sA c hcB c' hcB' ha
    rw [add_assoc]
    exact Submodule.add_mem_sup (show c ∈ A ⊓ B from ⟨hcA, hcB⟩)
      (Submodule.add_mem (A' ⊔ B') (Submodule.mem_sup_right hcB') (Submodule.mem_sup_left ha'))

end ArtinGaloisProofs.FittingPartsCommutingFamily
