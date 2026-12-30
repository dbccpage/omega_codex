import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.VertexKernelTriviality.IntermediateStatements

namespace AbsoluteGrothendieck.VertexKernelTriviality.CoprimeFixedLifts
open AbsoluteGrothendieck.VertexKernelTriviality
variable {F : Type} [Group F] {p : ℕ} [Fact p.Prime]

theorem exists_fixedPoint_of_coprime_ncard {T : Type} (O : Set T) (τ : T → T) (a : ℕ) (hO : ∀ t ∈ O, τ t ∈ O)
    (hq : ∀ t ∈ O, τ^[p ^ a] t = t) (hc : Nat.Coprime p O.ncard) : ∃ t ∈ O, τ t = t := by
  classical
  have hp : p.Prime := Fact.out
  have h0 : O.ncard ≠ 0 := fun h => by
    rw [h, Nat.coprime_zero_right] at hc
    exact hp.one_lt.ne' hc
  have hf : O.Finite := Set.finite_of_ncard_ne_zero h0
  letI : Fintype O := hf.fintype
  let f : Function.End O := fun t : O => ⟨τ t, hO t t.2⟩
  have hit : ∀ (i : ℕ) (t : O), ((f ^ i) t : T) = τ^[i] t := by
    intro i
    induction i with
    | zero => intro t; rfl
    | succ i ih =>
      intro t
      rw [pow_succ, Function.iterate_succ_apply]
      exact ih (f t)
  have h1 : f ^ p ^ a = 1 := by
    funext t
    exact Subtype.ext ((hit _ t).trans (hq t t.2))
  have hm := Equiv.Perm.card_fixedPoints_modEq h1
  by_contra hn
  have he : IsEmpty f.fixedPoints := ⟨fun t => hn ⟨t.1.1, t.1.2, congrArg Subtype.val t.2⟩⟩
  rw [Fintype.card_eq_zero (α := f.fixedPoints)] at hm
  have hd : p ∣ O.ncard := by
    rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
    exact (Nat.modEq_zero_iff_dvd).1 hm
  exact (hp.coprime_iff_not_dvd.1 hc) hd

theorem exists_fixedPoint_in_orbit_of_iterate {T : Type} (N B : Subgroup F) (act : F → T → T) (τ : T → T) (a : ℕ) (t : T)
    (h1 : ∀ s : T, act 1 s = s) (hm : ∀ g ∈ B, ∀ h ∈ B, ∀ s : T, act (g * h) s = act g (act h s))
    (hN : ∀ u ∈ N, u ∈ B → act u t = t) (hc : Nat.Coprime p (N.relIndex B))
    (hO : ∀ m ∈ B, ∃ m' ∈ B, τ (act m t) = act m' t) (hq : ∀ m ∈ B, τ^[p ^ a] (act m t) = act m t) :
    ∃ m ∈ B, τ (act m t) = act m t := by
  letI : MulAction B T :=
    { smul := fun (g : B) (s : T) => act g s
      one_smul := h1
      mul_smul := fun (g h : B) (s : T) => hm g g.2 h h.2 s }
  have hle : N.subgroupOf B ≤ MulAction.stabilizer B t := fun (u : B) hu => hN u hu u.2
  have hd : (MulAction.orbit B t).ncard ∣ N.relIndex B := by
    rw [← MulAction.index_stabilizer]
    exact Subgroup.index_dvd_of_le hle
  obtain ⟨s, ⟨m, rfl⟩, hs⟩ := exists_fixedPoint_of_coprime_ncard (p := p) (MulAction.orbit B t) τ a
    (by
      rintro _ ⟨m, rfl⟩
      obtain ⟨m', hm', h⟩ := hO m m.2
      exact ⟨⟨m', hm'⟩, h.symm⟩)
    (by
      rintro _ ⟨m, rfl⟩
      exact hq m m.2) (Nat.Coprime.coprime_dvd_right hd hc)
  exact ⟨m, m.2, hs⟩

theorem iterate_action_eq_action_pow {T : Type} (G : Subgroup F) (act : F → T → T) (y : F) (hy : y ∈ G) (h1 : ∀ s : T, act 1 s = s)
    (hm : ∀ g ∈ G, ∀ h ∈ G, ∀ s : T, act (g * h) s = act g (act h s)) (i : ℕ) (s : T) :
    (act y)^[i] s = act (y ^ i) s := by
  induction i generalizing s with
  | zero => exact (by rw [pow_zero]; exact (h1 s).symm)
  | succ i ih => rw [Function.iterate_succ_apply, ih, pow_succ, hm _ (G.pow_mem hy i) _ hy]

theorem exists_fixed_in_orbit_of_coprime_relIndex {T : Type} (N B G : Subgroup F) (act : F → T → T) (y : F) (a : ℕ) (t : T)
    (hm : ∀ g ∈ G, ∀ h ∈ G, ∀ s : T, act (g * h) s = act g (act h s)) (hN : ∀ u ∈ N, ∀ s : T, act u s = s)
    (hB : B ≤ G) (hy : y ∈ G) (hyB : ∀ m ∈ B, y * m * y⁻¹ ∈ B) (hc : Nat.Coprime p (N.relIndex B))
    (hq : y ^ p ^ a ∈ N) (h0 : ∃ m ∈ B, act y t = act m t) : ∃ m ∈ B, act y (act m t) = act m t := by
  obtain ⟨m0, hm0, h0⟩ := h0
  refine exists_fixedPoint_in_orbit_of_iterate (p := p) N B act (act y) a t (hN 1 N.one_mem) (fun g hg h hh => hm g (hB hg) h (hB hh))
    (fun u hu _ => hN u hu t) hc (fun m hmB => ⟨y * m * y⁻¹ * m0, B.mul_mem (hyB m hmB) hm0, ?_⟩) (fun m _ => ?_)
  · rw [hm _ (hB (hyB m hmB)) _ (hB hm0), ← h0, ← hm _ (hB (hyB m hmB)) _ hy, inv_mul_cancel_right,
      hm _ hy _ (hB hmB)]
  · rw [iterate_action_eq_action_pow G act y hy (hN 1 N.one_mem) hm, hN _ hq]

theorem coprime_relIndex_of_le (N B K : Subgroup F) (h1 : N ≤ B) (h2 : B ≤ K) (hc : Nat.Coprime p (N.relIndex K)) :
    Nat.Coprime p (N.relIndex B) :=
  Nat.Coprime.coprime_dvd_right ⟨_, (Subgroup.relIndex_mul_relIndex N B K h1 h2).symm⟩ hc

end AbsoluteGrothendieck.VertexKernelTriviality.CoprimeFixedLifts
