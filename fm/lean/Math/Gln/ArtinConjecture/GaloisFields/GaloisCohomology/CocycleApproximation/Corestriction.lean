import Mathlib

set_option autoImplicit false
open scoped Matrix

noncomputable section
namespace ArtinGaloisProofs.CorestrictionAverage

variable {G : Type} [Group G] {l d : ℕ}

theorem avg [Fact l.Prime] (ρ : G → Matrix (Fin d) (Fin d) (ZMod l)) (D : Subgroup G) (K : Subgroup D)
    [Finite (D ⧸ K)] (hc : ((Nat.card (D ⧸ K) : ℕ) : ZMod l) ≠ 0)
    (δ : G → Fin d → ZMod l) (hδ : ∀ a ∈ D, ∀ b ∈ D, δ (a * b) = δ a + ρ a *ᵥ δ b)
    (h0 : ∀ k : D, k ∈ K → δ k = 0) : ∃ m, ∀ a ∈ D, δ a = ρ a *ᵥ m - m := by
  classical
  have := Fintype.ofFinite (D ⧸ K)
  set S : Fin d → ZMod l := ∑ q : D ⧸ K, δ ((q.out : D) : G) with hS
  have key : ∀ a : D, ∀ q : D ⧸ K, δ ((a : G) * ((q.out : D) : G)) = δ (((a • q).out : D) : G) := by
    intro a q
    have hm : (QuotientGroup.mk ((a • q).out) : D ⧸ K) = QuotientGroup.mk (a * q.out) := by
      rw [QuotientGroup.out_eq']
      conv_lhs => rw [← QuotientGroup.out_eq' q]
      rw [MulAction.Quotient.smul_mk]; rfl
    have hk := QuotientGroup.eq.1 hm
    have e : a * q.out = (a • q).out * ((a • q).out⁻¹ * (a * q.out)) := by group
    have : ((a : G) * ((q.out : D) : G)) = (((a • q).out : D) : G) * ((((a • q).out⁻¹ * (a * q.out)) : D) : G) := by
      rw [← Subgroup.coe_mul, ← Subgroup.coe_mul, ← e]
    rw [this, hδ _ ((a • q).out).2 _ (((a • q).out⁻¹ * (a * q.out))).2, h0 _ hk, Matrix.mulVec_zero, add_zero]
  have sum_eq : ∀ a : D, ∑ q : D ⧸ K, δ ((a : G) * ((q.out : D) : G)) = S := by
    intro a
    simp_rw [key a]
    exact Equiv.sum_comp (MulAction.toPerm a) (fun q : D ⧸ K => δ ((q.out : D) : G))
  have hn : ∀ a ∈ D, ((Nat.card (D ⧸ K) : ℕ) : ZMod l) • δ a = S - ρ a *ᵥ S := by
    intro a ha
    have h1 := sum_eq ⟨a, ha⟩
    simp only at h1
    rw [Finset.sum_congr rfl (fun (q : D ⧸ K) _ => hδ a ha _ ((q.out : D)).2), Finset.sum_add_distrib,
      Finset.sum_const, Finset.card_univ, ← Matrix.mulVec_sum, ← hS] at h1
    rw [Nat.card_eq_fintype_card, Nat.cast_smul_eq_nsmul, eq_sub_iff_add_eq]
    exact h1
  refine ⟨-((Nat.card (D ⧸ K) : ℕ) : ZMod l)⁻¹ • S, fun a ha => ?_⟩
  have h := hn a ha
  have : δ a = ((Nat.card (D ⧸ K) : ℕ) : ZMod l)⁻¹ • (S - ρ a *ᵥ S) := by
    rw [← h, smul_smul, inv_mul_cancel₀ hc, one_smul]
  rw [this, Matrix.mulVec_smul, smul_sub, neg_smul, neg_smul]
  abel

open Classical in
def cor (ρ : G → Matrix (Fin d) (Fin d) (ZMod l)) (H N : Subgroup G) [Fintype (H ⧸ N.subgroupOf H)]
    (y : G → Fin d → ZMod l) (g : G) : Fin d → ZMod l :=
  if hg : g ∈ H then ∑ q : H ⧸ N.subgroupOf H,
    ρ ((((⟨g, hg⟩ : H) • q).out : H) : G) *ᵥ y (((((⟨g, hg⟩ : H) • q).out : H) : G)⁻¹ * g * ((q.out : H) : G))
  else 0

section cors
variable (ρ : G → Matrix (Fin d) (Fin d) (ZMod l)) (H N : Subgroup G) [Fintype (H ⧸ N.subgroupOf H)]

lemma out_mem (a : H) (q : H ⧸ N.subgroupOf H) :
    ((((a • q).out : H) : G))⁻¹ * (a : G) * ((q.out : H) : G) ∈ N := by
  have hm : (QuotientGroup.mk ((a • q).out) : H ⧸ N.subgroupOf H) = QuotientGroup.mk (a * q.out) := by
    rw [QuotientGroup.out_eq']
    conv_lhs => rw [← QuotientGroup.out_eq' q]
    rw [MulAction.Quotient.smul_mk]; rfl
  have hk := QuotientGroup.eq.1 hm
  rw [Subgroup.mem_subgroupOf] at hk
  simpa [mul_assoc] using hk

lemma smul_N (hNn : ∀ h ∈ H, ∀ x ∈ N, h * x * h⁻¹ ∈ N) {g : G} (hg : g ∈ N) (hgH : g ∈ H)
    (q : H ⧸ N.subgroupOf H) : (⟨g, hgH⟩ : H) • q = q := by
  conv_lhs => rw [← QuotientGroup.out_eq' q]
  rw [MulAction.Quotient.smul_mk]
  conv_rhs => rw [← QuotientGroup.out_eq' q]
  change (QuotientGroup.mk ((⟨g, hgH⟩ : H) * q.out) : H ⧸ N.subgroupOf H) = QuotientGroup.mk q.out
  refine QuotientGroup.eq.2 ?_
  rw [Subgroup.mem_subgroupOf]
  have := hNn _ (H.inv_mem (q.out).2) g⁻¹ (N.inv_mem hg)
  simpa [mul_assoc] using this

theorem corestriction_cocycle (hρ : ∀ a ∈ H, ∀ b ∈ H, ρ (a * b) = ρ a * ρ b) (hN1 : ∀ x ∈ N, ρ x = 1) (hNH : N ≤ H)
    (y : G → Fin d → ZMod l) (hy : ∀ a ∈ N, ∀ b ∈ N, y (a * b) = y a + y b) :
    ∀ a ∈ H, ∀ b ∈ H, cor ρ H N y (a * b) = cor ρ H N y a + ρ a *ᵥ cor ρ H N y b := by
  intro a ha b hb
  have hab := H.mul_mem ha hb
  simp only [cor, dif_pos ha, dif_pos hb, dif_pos hab]
  have eAB : (⟨a * b, hab⟩ : H) = (⟨a, ha⟩ : H) * ⟨b, hb⟩ := rfl
  rw [eAB]
  have term : ∀ q : H ⧸ N.subgroupOf H,
      ρ (((((⟨a, ha⟩ : H) * ⟨b, hb⟩) • q).out : H) : G) *ᵥ
        y ((((((⟨a, ha⟩ : H) * ⟨b, hb⟩) • q).out : H) : G)⁻¹ * (a * b) * ((q.out : H) : G))
      = ρ ((((⟨a, ha⟩ : H) • ((⟨b, hb⟩ : H) • q)).out : H) : G) *ᵥ
          y (((((⟨a, ha⟩ : H) • ((⟨b, hb⟩ : H) • q)).out : H) : G)⁻¹ * a * ((((⟨b, hb⟩ : H) • q).out : H) : G))
        + ρ a *ᵥ (ρ ((((⟨b, hb⟩ : H) • q).out : H) : G) *ᵥ
          y (((((⟨b, hb⟩ : H) • q).out : H) : G)⁻¹ * b * ((q.out : H) : G))) := by
    intro q
    rw [mul_smul]
    have h1 := out_mem H N ⟨a, ha⟩ ((⟨b, hb⟩ : H) • q)
    have h2 := out_mem H N ⟨b, hb⟩ q
    set x : G := ((((⟨a, ha⟩ : H) • ((⟨b, hb⟩ : H) • q)).out : H) : G) with hx
    set w : G := (((((⟨b, hb⟩ : H) • q)).out : H) : G) with hw
    set z : G := ((q.out : H) : G) with hz
    simp only at h1 h2
    have e : x⁻¹ * (a * b) * z = (x⁻¹ * a * w) * (w⁻¹ * b * z) := by group
    rw [e, hy _ h1 _ h2, Matrix.mulVec_add, Matrix.mulVec_mulVec]
    congr 2
    have hn : w⁻¹ * a⁻¹ * x ∈ N := by
      have := N.inv_mem h1
      simpa [mul_assoc] using this
    have ex : x = a * w * (w⁻¹ * a⁻¹ * x) := by group
    have hwH : w ∈ H := ((((⟨b, hb⟩ : H) • q)).out).2
    rw [ex, hρ _ (H.mul_mem ha hwH) _ (hNH hn), hN1 _ hn, mul_one, hρ _ ha _ hwH]
  rw [Finset.sum_congr rfl (fun q _ => term q), Finset.sum_add_distrib, ← Matrix.mulVec_sum]
  congr 1
  exact Equiv.sum_comp (MulAction.toPerm (⟨b, hb⟩ : H)) (fun u : H ⧸ N.subgroupOf H =>
    ρ ((((⟨a, ha⟩ : H) • u).out : H) : G) *ᵥ y (((((⟨a, ha⟩ : H) • u).out : H) : G)⁻¹ * a * ((u.out : H) : G)))

lemma cor_N (hNn : ∀ h ∈ H, ∀ x ∈ N, h * x * h⁻¹ ∈ N) (hNH : N ≤ H) (y : G → Fin d → ZMod l) {g : G}
    (hg : g ∈ N) : cor ρ H N y g = ∑ q : H ⧸ N.subgroupOf H,
      ρ ((q.out : H) : G) *ᵥ y (((q.out : H) : G)⁻¹ * g * ((q.out : H) : G)) := by
  simp only [cor, dif_pos (hNH hg), smul_N H N hNn hg (hNH hg)]

theorem cor_loc [Fact l.Prime] (hNn : ∀ h ∈ H, ∀ x ∈ N, h * x * h⁻¹ ∈ N) (hNH : N ≤ H) (D : Subgroup G)
    (hn : ((Fintype.card (H ⧸ N.subgroupOf H) : ℕ) : ZMod l) ≠ 0) (y cv : G → Fin d → ZMod l)
    (hy : ∀ q : H ⧸ N.subgroupOf H, ∀ x ∈ N, ((q.out : H) : G) * x * ((q.out : H) : G)⁻¹ ∈ D →
      ρ ((q.out : H) : G) *ᵥ y x =
        ((Fintype.card (H ⧸ N.subgroupOf H) : ℕ) : ZMod l)⁻¹ • cv (((q.out : H) : G) * x * ((q.out : H) : G)⁻¹)) :
    ∀ g ∈ D, g ∈ N → cor ρ H N y g = cv g := by
  intro g hgD hgN
  rw [cor_N ρ H N hNn hNH y hgN]
  have : ∀ q : H ⧸ N.subgroupOf H, ρ ((q.out : H) : G) *ᵥ y (((q.out : H) : G)⁻¹ * g * ((q.out : H) : G)) =
      ((Fintype.card (H ⧸ N.subgroupOf H) : ℕ) : ZMod l)⁻¹ • cv g := by
    intro q
    have hx : ((q.out : H) : G)⁻¹ * g * ((q.out : H) : G) ∈ N := by
      simpa using hNn _ (H.inv_mem (q.out).2) g hgN
    have e : ((q.out : H) : G) * (((q.out : H) : G)⁻¹ * g * ((q.out : H) : G)) * ((q.out : H) : G)⁻¹ = g := by
      group
    rw [hy q _ hx (by rw [e]; exact hgD), e]
  rw [Finset.sum_congr rfl (fun q _ => this q), Finset.sum_const, Finset.card_univ,
    ← Nat.cast_smul_eq_nsmul (ZMod l), smul_smul, mul_inv_cancel₀ hn, one_smul]

end cors

end ArtinGaloisProofs.CorestrictionAverage
