import Gln.AutomorphicForms.GeneralLinear.Proofs.ConverseTheoremPreliminaries.HeckeOperators.DoubleCosets

open scoped Classical

namespace GeneralLinearForms.GodementJacquet.SatakeParabolic
open GeneralLinearForms.Proofs₂.HeckeDoubleCosetCommutation

section pure
variable {G M1 M2 : Type} [Group G] [Group M1] [Group M2] (K N : Subgroup G) (K1 : Subgroup M1) (K2 : Subgroup M2) (bl : M1 → M2 → G)

structure Par : Prop where
  mul : ∀ a a' d d', bl (a * a') (d * d') = bl a d * bl a' d'
  one : bl 1 1 = 1
  k : ∀ a ∈ K1, ∀ d ∈ K2, bl a d ∈ K
  nor : ∀ a d, ∀ n ∈ N, bl a d * n * (bl a d)⁻¹ ∈ N
  wd : ∀ n ∈ N, ∀ a d, n * bl a d ∈ K → a ∈ K1 ∧ d ∈ K2

def Rel (h : G ⧸ K) (α : M1 ⧸ K1) (β : M2 ⧸ K2) : Prop :=
  ∃ n ∈ N, ∃ (a : M1) (d : M2), (a : M1 ⧸ K1) = α ∧ (d : M2 ⧸ K2) = β ∧ h = ((n * bl a d : G) : G ⧸ K)

variable {K N K1 K2 bl}

theorem Par.inv (P : Par K N K1 K2 bl) (a : M1) (d : M2) : bl a⁻¹ d⁻¹ = (bl a d)⁻¹ := by
  apply eq_inv_of_mul_eq_one_right
  rw [← P.mul, mul_inv_cancel, mul_inv_cancel, P.one]

theorem rel_uniq (P : Par K N K1 K2 bl) {h : G ⧸ K} {α α' : M1 ⧸ K1} {β β' : M2 ⧸ K2} (h1 : Rel K N K1 K2 bl h α β)
    (h2 : Rel K N K1 K2 bl h α' β') : α = α' ∧ β = β' := by
  obtain ⟨n, hn, a, d, rfl, rfl, rfl⟩ := h1
  obtain ⟨n', hn', a', d', rfl, rfl, e⟩ := h2
  rw [QuotientGroup.eq] at e
  have hm := P.nor a⁻¹ d⁻¹ (n⁻¹ * n') (N.mul_mem (N.inv_mem hn) hn')
  have e2 : (n * bl a d)⁻¹ * (n' * bl a' d') = bl a⁻¹ d⁻¹ * (n⁻¹ * n') * (bl a⁻¹ d⁻¹)⁻¹ * bl (a⁻¹ * a') (d⁻¹ * d') := by
    rw [P.mul, P.inv]; group
  rw [e2] at e
  obtain ⟨ha, hd⟩ := P.wd _ hm _ _ e
  exact ⟨QuotientGroup.eq.2 ha, QuotientGroup.eq.2 hd⟩

theorem rel_val (P : Par K N K1 K2 bl) {θ : G → ℂ} (hN : ∀ n ∈ N, ∀ g, θ (n * g) = θ g) (hK : ∀ g, ∀ κ ∈ K, θ (g * κ) = θ g)
    {h : G ⧸ K} {α : M1 ⧸ K1} {β : M2 ⧸ K2} (h1 : Rel K N K1 K2 bl h α β) : θ h.out = θ (bl α.out β.out) := by
  obtain ⟨n, hn, a, d, rfl, rfl, rfl⟩ := h1
  obtain ⟨κ, hκ⟩ := QuotientGroup.mk_out_eq_mul K (n * bl a d)
  obtain ⟨κ1, hκ1⟩ := QuotientGroup.mk_out_eq_mul K1 a
  obtain ⟨κ2, hκ2⟩ := QuotientGroup.mk_out_eq_mul K2 d
  rw [hκ, hκ1, hκ2, hK _ _ κ.2, hN n hn, P.mul, hK _ _ (P.k _ κ1.2 _ κ2.2)]

theorem rel_smul (P : Par K N K1 K2 bl) {h : G ⧸ K} {α : M1 ⧸ K1} {β : M2 ⧸ K2} (h1 : Rel K N K1 K2 bl h α β) (k1 : M1) (k2 : M2) :
    Rel K N K1 K2 bl (bl k1 k2 • h) (k1 • α) (k2 • β) := by
  obtain ⟨n, hn, a, d, rfl, rfl, rfl⟩ := h1
  refine ⟨_, P.nor k1 k2 n hn, k1 * a, k2 * d, rfl, rfl, ?_⟩
  show ((bl k1 k2 * (n * bl a d) : G) : G ⧸ K) = _
  rw [P.mul]; congr 1; group

theorem smul_O {t : G} {x : G} (hx : x ∈ K) {h : G ⧸ K} (hh : h ∈ O K t) : x • h ∈ O K t := by
  obtain ⟨k, rfl⟩ := hh
  exact ⟨⟨x, hx⟩ * k, mul_smul _ _ _⟩

theorem count_le (P : Par K N K1 K2 bl) {t : G} (hf : (O K t).Finite) (α : M1 ⧸ K1) (β : M2 ⧸ K2) {k1 : M1} {k2 : M2} (h1 : k1 ∈ K1)
    (h2 : k2 ∈ K2) : (hf.toFinset.filter fun h => Rel K N K1 K2 bl h α β).card ≤
      (hf.toFinset.filter fun h => Rel K N K1 K2 bl h (k1 • α) (k2 • β)).card := by
  refine Finset.card_le_card_of_injOn (fun h => bl k1 k2 • h) ?_ (MulAction.injective _).injOn
  intro h hh
  simp only [Finset.coe_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hh ⊢
  exact ⟨smul_O (P.k _ h1 _ h2) hh.1, rel_smul P hh.2 k1 k2⟩

theorem count_eq (P : Par K N K1 K2 bl) {t : G} (hf : (O K t).Finite) (α : M1 ⧸ K1) (β : M2 ⧸ K2) {k1 : M1} {k2 : M2} (h1 : k1 ∈ K1)
    (h2 : k2 ∈ K2) : (hf.toFinset.filter fun h => Rel K N K1 K2 bl h (k1 • α) (k2 • β)).card =
      (hf.toFinset.filter fun h => Rel K N K1 K2 bl h α β).card := by
  refine le_antisymm ?_ (count_le P hf α β h1 h2)
  have := count_le P hf (k1 • α) (k2 • β) (K1.inv_mem h1) (K2.inv_mem h2)
  rwa [inv_smul_smul, inv_smul_smul] at this

theorem orb_tr {M : Type} [Group M] {L : Subgroup M} {s : M} {α α' : M ⧸ L} (h : α ∈ O L s) (h' : α' ∈ O L s) :
    ∃ k ∈ L, α' = k • α := by
  obtain ⟨k, rfl⟩ := h
  obtain ⟨k', rfl⟩ := h'
  refine ⟨k' * k⁻¹, L.mul_mem k'.2 (L.inv_mem k.2), ?_⟩
  show k' • (s : M ⧸ L) = ((k' * k⁻¹ : L)) • k • (s : M ⧸ L)
  rw [smul_smul, inv_mul_cancel_right]

end pure
end GeneralLinearForms.GodementJacquet.SatakeParabolic
