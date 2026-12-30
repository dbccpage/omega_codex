import Mathlib

noncomputable section

open Classical

namespace PadicSections.G.EndomorphismSubalgebra

open Matrix

variable {l : ℕ} [Fact l.Prime] {G : Type} [AddCommGroup G] {n : Type} [Fintype n]

theorem sub_alg (Hs Hom : Set (G →+ G)) (mat : (G →+ G) → Matrix n n ℚ_[l]) (hHsHom : Hs ⊆ Hom)
    (h0 : (0 : G →+ G) ∈ Hs) (hadd : ∀ u ∈ Hs, ∀ w ∈ Hs, u + w ∈ Hs) (hneg : ∀ u ∈ Hs, -u ∈ Hs)
    (hcomp : ∀ u ∈ Hs, ∀ w ∈ Hs, w.comp u ∈ Hs) (hid : AddMonoidHom.id G ∈ Hs)
    (hmadd : ∀ u w, mat (u + w) = mat u + mat w) (hmcomp : ∀ u w, mat (w.comp u) = mat w * mat u)
    (hmid : mat (AddMonoidHom.id G) = 1)
    (hind : ∀ (s : ℕ) (u : Fin s → (G →+ G)), (∀ i, u i ∈ Hom) → LinearIndependent ℤ u →
      LinearIndependent ℚ_[l] (fun i => mat (u i))) :
    ∃ E : Subalgebra ℚ (Matrix n n ℚ_[l]),
      (E : Set (Matrix n n ℚ_[l])) = Submodule.span ℚ (mat '' Hs) ∧ FiniteDimensional ℚ E ∧
      ∀ x ∈ E, ∃ N : ℕ, 0 < N ∧ ∃ u ∈ Hs, (N : ℚ) • x = mat u := by
  let f : (G →+ G) →+ Matrix n n ℚ_[l] := AddMonoidHom.mk' mat hmadd
  have hzs : ∀ (m : ℤ) u, m • u ∈ Hs → True := fun _ _ _ => trivial
  have hzsmul : ∀ (m : ℤ) u, u ∈ Hs → m • u ∈ Hs := by
    intro m u hu
    have hnat : ∀ k : ℕ, k • u ∈ Hs := by
      intro k; induction k with
      | zero => rw [zero_smul]; exact h0
      | succ k ih => rw [succ_nsmul]; exact hadd _ ih _ hu
    rcases Int.eq_nat_or_neg m with ⟨k, rfl | rfl⟩
    · rw [natCast_zsmul]; exact hnat k
    · rw [neg_smul, natCast_zsmul]; exact hneg _ (hnat k)
  have hmz : ∀ (m : ℤ) u, mat (m • u) = (m : ℚ_[l]) • mat u := by
    intro m u
    have := map_zsmul f m u
    rw [Int.cast_smul_eq_zsmul]; exact this
  set S := Submodule.span ℚ (mat '' Hs) with hS
  have h1 : (1 : Matrix n n ℚ_[l]) ∈ S := Submodule.subset_span ⟨_, hid, hmid⟩
  have hmul : ∀ x y, x ∈ S → y ∈ S → x * y ∈ S := by
    intro x y hx hy
    have : x * y ∈ S * S := Submodule.mul_mem_mul hx hy
    rw [hS, Submodule.span_mul_span] at this
    refine Submodule.span_mono ?_ this
    rintro _ ⟨_, ⟨w, hw, rfl⟩, _, ⟨u, hu, rfl⟩, rfl⟩
    exact ⟨w.comp u, hcomp u hu w hw, hmcomp u w⟩
  let E := S.toSubalgebra h1 hmul
  have hE : (E : Set (Matrix n n ℚ_[l])) = S := rfl
  have hrep : ∀ x ∈ S, ∃ N : ℕ, 0 < N ∧ ∃ u ∈ Hs, (N : ℚ) • x = mat u := by
    intro x hx
    refine Submodule.span_induction (p := fun x _ => ∃ N : ℕ, 0 < N ∧ ∃ u ∈ Hs, (N : ℚ) • x = mat u)
      ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨u, hu, rfl⟩
      exact ⟨1, one_pos, u, hu, by simp⟩
    · exact ⟨1, one_pos, 0, h0, by rw [smul_zero]; exact (map_zero f).symm⟩
    · rintro x y _ _ ⟨N1, hN1, u1, hu1, e1⟩ ⟨N2, hN2, u2, hu2, e2⟩
      refine ⟨N1 * N2, Nat.mul_pos hN1 hN2, (N2 : ℤ) • u1 + (N1 : ℤ) • u2,
        hadd _ (hzsmul _ _ hu1) _ (hzsmul _ _ hu2), ?_⟩
      rw [hmadd, hmz, hmz, ← e1, ← e2]
      simp only [Int.cast_natCast, Nat.cast_smul_eq_nsmul]
      rw [smul_add, mul_smul, mul_smul, smul_comm N1 N2 x]
    · rintro c x _ ⟨N, hN, u, hu, e⟩
      refine ⟨c.den * N, Nat.mul_pos c.den_pos hN, c.num • u, hzsmul _ _ hu, ?_⟩
      rw [hmz, ← e, smul_smul]
      have : ((c.den * N : ℕ) : ℚ) * c = (c.num : ℚ) * N := by
        push_cast
        rw [mul_right_comm, mul_comm (c.den : ℚ) c, Rat.mul_den_eq_num]
      rw [this, ← smul_smul]
      congr 1
  have hbound : ∀ (s : ℕ) (a : Fin s → Matrix n n ℚ_[l]), (∀ i, a i ∈ mat '' Hs) →
      LinearIndependent ℚ a → s ≤ Fintype.card n * Fintype.card n := by
    intro s a ha hla
    choose u hu hua using ha
    have hzind : LinearIndependent ℤ u := by
      rw [Fintype.linearIndependent_iff]
      intro g hg i
      have h1 : ∑ j, (g j : ℚ) • a j = 0 := by
        have h2 : ∑ j, (g j : ℚ_[l]) • mat (u j) = 0 := by
          have := congrArg f hg
          rw [map_sum, map_zero] at this
          rw [← this]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [map_zsmul, Int.cast_smul_eq_zsmul]; rfl
        rw [← h2]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hua j]
        exact (Int.cast_smul_eq_zsmul ℚ (g j) _).trans (Int.cast_smul_eq_zsmul ℚ_[l] (g j) _).symm
      have := Fintype.linearIndependent_iff.1 hla _ h1 i
      exact_mod_cast this
    have hl := hind s u (fun i => hHsHom (hu i)) hzind
    have := hl.fintype_card_le_finrank
    rw [Module.finrank_matrix, Module.finrank_self, Fintype.card_fin, mul_one] at this
    exact this
  obtain ⟨b, hbt, hbspan, hbind⟩ := exists_linearIndependent ℚ (mat '' Hs)
  have hbfin : b.Finite := by
    by_contra hinf
    obtain ⟨t0, ht0, hcard⟩ := Set.Infinite.exists_subset_card_eq hinf (Fintype.card n * Fintype.card n + 1)
    have hli : LinearIndependent ℚ (fun i : (t0 : Set (Matrix n n ℚ_[l])) => (i : Matrix n n ℚ_[l])) :=
      hbind.comp (Set.inclusion ht0) (Set.inclusion_injective ht0)
    let e0 := (t0 : Set (Matrix n n ℚ_[l])).toFinite.fintype
    have hli2 : LinearIndependent ℚ (fun i : Fin t0.card =>
        ((t0.equivFin.symm i : t0) : Matrix n n ℚ_[l])) :=
      hli.comp _ (fun x y hxy => by simpa using hxy)
    have := hbound t0.card _ (fun i => hbt (ht0 (t0.equivFin.symm i).2)) hli2
    omega
  have hfd : FiniteDimensional ℚ S := by
    rw [hS, ← hbspan]; exact FiniteDimensional.span_of_finite ℚ hbfin
  refine ⟨E, hE, ?_, fun x hx => hrep x hx⟩
  exact hfd

end PadicSections.G.EndomorphismSubalgebra
