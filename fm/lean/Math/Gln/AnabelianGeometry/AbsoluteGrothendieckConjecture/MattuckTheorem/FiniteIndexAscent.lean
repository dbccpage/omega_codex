import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MattuckTheorem.Statement

namespace AbsoluteGrothendieck.CurvePlaceCharts
noncomputable section

theorem as_fin {M T : Type} [Finite T] (P : M → Prop) (R : M → M → Prop) (φ : {x : M // P x} → T)
    (h : ∀ x x' : {x : M // P x}, φ x = φ x' → R x x') :
    ∃ S : Finset M, (∀ s ∈ S, P s) ∧ ∀ x : M, P x → ∃ s ∈ S, R x s := by
  classical
  have hf : (Set.range φ).Finite := Set.toFinite _
  choose ψ hψ using fun t : Set.range φ => t.2
  haveI := Fintype.ofFinite (Set.range φ)
  refine ⟨Finset.univ.image fun t : Set.range φ => (ψ t : M), fun s hs => ?_, fun x hx => ?_⟩
  · obtain ⟨t, -, rfl⟩ := Finset.mem_image.1 hs
    exact (ψ t).2
  · exact ⟨_, Finset.mem_image.2 ⟨⟨φ ⟨x, hx⟩, _, rfl⟩, Finset.mem_univ _, rfl⟩, h ⟨x, hx⟩ _ (hψ ⟨φ ⟨x, hx⟩, _, rfl⟩).symm⟩

theorem as_pow {M : Type} [AddCommGroup M] {U : AddSubgroup M} {l : ℕ} (h : ∀ x ∈ U, ∃ y ∈ U, l • y = x) (e : ℕ) :
    ∀ x ∈ U, ∃ y ∈ U, l ^ e • y = x := by
  induction e with
  | zero => exact fun x hx => ⟨x, hx, by simp⟩
  | succ e ih =>
    intro x hx
    obtain ⟨y, hy, rfl⟩ := ih x hx
    obtain ⟨z, hz, rfl⟩ := h y hy
    exact ⟨z, hz, by rw [pow_succ, mul_smul]⟩

theorem ascentFromFiniteIndexSubgroup_holds : FourthAuxiliaryStatement := by
  intro Δ M _ _ a Δ' l hl hfi hm hfin ⟨U', u1, u2, S, u3⟩
  classical
  haveI : Finite (Δ ⧸ Δ') := Subgroup.finite_quotient_of_finiteIndex
  haveI := Fintype.ofFinite (Δ ⧸ Δ')
  have key : ∀ y ∈ U', ∀ δ : Δ, a ((δ : Δ ⧸ Δ').out) y = a δ y := fun y hy δ => by
    obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul Δ' δ
    rw [hh, hm]
    exact congrArg _ (u1 y hy h)
  let Nm : M →+ M := ∑ c : Δ ⧸ Δ', a c.out
  have hNm : ∀ y : M, Nm y = ∑ c : Δ ⧸ Δ', a c.out y := fun y => AddMonoidHom.finset_sum_apply _ _ _
  have hN : ∀ y ∈ U', ∀ δ : Δ, a δ (Nm y) = Nm y := fun y hy δ => by
    rw [hNm, map_sum, ← Equiv.sum_comp (MulAction.toPerm δ) fun c : Δ ⧸ Δ' => a c.out y]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [← hm, ← key y hy (δ * c.out)]
    congr 3
    show _ = δ • c
    rw [← smul_eq_mul, ← MulAction.Quotient.smul_mk, QuotientGroup.out_eq']
  obtain ⟨e, N, hN1, hN2⟩ := Nat.exists_eq_pow_mul_and_not_dvd (Fintype.card_ne_zero (α := Δ ⧸ Δ')) l hl.ne_one
  have hN3 : N.Coprime l := ((Nat.Prime.coprime_iff_not_dvd hl).2 hN1).symm
  let U : AddSubgroup M :=
    { carrier := {x | (∀ δ : Δ, a δ x = x) ∧ ∃ m : ℕ, m.Coprime l ∧ ∃ u ∈ U', m • x = Nm u}
      zero_mem' := ⟨fun δ => map_zero _, 1, Nat.coprime_one_left l, 0, zero_mem _, by simp⟩
      add_mem' := fun {x y} ⟨h1, m, h2, u, h3, h4⟩ ⟨k1, n, k2, v, k3, k4⟩ =>
        ⟨fun δ => by rw [map_add, h1, k1], m * n, Nat.Coprime.mul_left h2 k2, n • u + m • v,
          add_mem (nsmul_mem h3 n) (nsmul_mem k3 m), by
            rw [map_add, map_nsmul, map_nsmul, ← h4, ← k4, smul_add, smul_smul, smul_smul, mul_comm n m]⟩
      neg_mem' := fun {x} ⟨h1, m, h2, u, h3, h4⟩ =>
        ⟨fun δ => by rw [map_neg, h1], m, h2, -u, neg_mem h3, by rw [map_neg, ← h4, smul_neg]⟩ }
  have hU : ∀ y ∈ U', (∀ δ : Δ, a δ y = y) → l ^ e • y ∈ U := fun y hy h =>
    ⟨fun δ => by rw [map_nsmul, h], N, hN3, y, hy, by
      rw [hNm, Finset.sum_congr rfl fun c _ => h c.out, Finset.sum_const, Finset.card_univ, hN2, smul_smul,
        mul_comm]⟩
  have hU2 : ∀ u ∈ U', Nm u ∈ U := fun u hu => ⟨hN u hu, 1, Nat.coprime_one_left l, u, hu, one_smul _ _⟩
  refine ⟨U, fun x hx => hx.1, fun x hx => ?_, ?_⟩
  · obtain ⟨-, m, h2, u, h3, h4⟩ := id hx
    obtain ⟨v, hv, rfl⟩ := u2 u h3
    obtain ⟨α, β, hab⟩ := Nat.isCoprime_iff_coprime.2 h2
    refine ⟨α • Nm v + β • x, add_mem (zsmul_mem (hU2 v hv) α) (zsmul_mem hx β), ?_⟩
    rw [map_nsmul] at h4
    rw [smul_add, smul_comm l α, ← h4, smul_comm l β, ← natCast_zsmul, ← natCast_zsmul, smul_smul, smul_smul,
      ← add_smul, hab, one_smul]
  · choose! y hy hy' using as_pow u2 e
    haveI : Finite {z : M | l ^ e • z = 0} := (hfin e).to_subtype
    obtain ⟨S1, -, h1⟩ := as_fin (T := Δ ⧸ Δ' → {z : M | l ^ e • z = 0})
      (fun x : M => (∀ δ : Δ, a δ x = x) ∧ x ∈ U') (fun x s : M => x - s ∈ U)
      (fun x c => ⟨a c.out (y x) - y x, by
        show l ^ e • (a c.out (y x) - y x) = 0
        rw [smul_sub, ← map_nsmul, hy' _ x.2.2, x.2.1, sub_self]⟩) (fun x x' h => by
        have h1 := hy _ x.2.2
        have h2 := hy _ x'.2.2
        have h3 := hU _ (sub_mem h1 h2) fun δ => by
          have h4 := congrArg Subtype.val (congrFun h (δ : Δ ⧸ Δ'))
          simp only [key _ h1, key _ h2] at h4
          rw [map_sub, sub_eq_sub_iff_sub_eq_sub]; exact h4
        rwa [smul_sub, hy' _ x.2.2, hy' _ x'.2.2] at h3)
    choose! s hs hs' using u3
    obtain ⟨S2, h2, h3⟩ := as_fin (T := S) (fun x : M => ∀ δ : Δ, a δ x = x) (fun x s : M => x - s ∈ U')
      (fun x => ⟨s x, hs _ fun δ => x.2 δ⟩) (fun x x' h => by
        have h4 : s x = s x' := congrArg Subtype.val h
        have h5 := sub_mem (hs' _ fun δ => x.2 δ) (hs' _ fun δ => x'.2 δ)
        rwa [h4, sub_sub_sub_cancel_right] at h5)
    refine ⟨Finset.image₂ (· + ·) S2 S1, fun x hx => ?_⟩
    obtain ⟨s2, k2, k3⟩ := h3 x hx
    obtain ⟨s1, k4, k5⟩ := h1 (x - s2) ⟨fun δ => by rw [map_sub, hx, h2 s2 k2], k3⟩
    exact ⟨s2 + s1, Finset.mem_image₂_of_mem k2 k4, by rwa [← sub_sub]⟩

end
end AbsoluteGrothendieck.CurvePlaceCharts
