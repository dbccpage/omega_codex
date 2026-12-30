import Mathlib
import Gln.Functoriality.SmallRank.HeckeAlgebras.UnitarySimilitude.HeckeOperators
section
open scoped Classical
open MulAction
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitarySimilitudeShimura.AdelicSimilitudeGroup.WeightedOrbitSum₂
variable {D A B : Type} [Group D] [MulAction D A] [MulAction D B]

variable (D A) in
def gs (h : A → ℂ) : ℂ :=
  ∑ᶠ ω : orbitRel.Quotient D A, h (Quotient.out ω) / (Nat.card (stabilizer D (Quotient.out ω)) : ℂ)

theorem mk_eq_iff (x : A) (ω : orbitRel.Quotient D A) :
    (Quotient.mk'' x : orbitRel.Quotient D A) = ω ↔ x ∈ orbit D (Quotient.out ω) := by
  conv_lhs => rw [← Quotient.out_eq' ω]
  rw [Quotient.eq'', orbitRel_apply]

theorem out_mem (x : A) : x ∈ orbit D (Quotient.out (Quotient.mk'' x : orbitRel.Quotient D A)) :=
  (mk_eq_iff x _).1 rfl

theorem card_stab {a b : A} (h : a ∈ orbit D b) :
    Nat.card (stabilizer D a) = Nat.card (stabilizer D b) :=
  Nat.card_congr (stabilizerEquivStabilizerOfOrbitRel (orbitRel_apply.2 h)).toEquiv

theorem orbit_stab (p : A → B) (hp : ∀ (d : D) a, p (d • a) = d • p a) (a : A) :
    Nat.card {a' // a' ∈ orbit D a ∧ p a' = p a} * Nat.card (stabilizer D a) =
      Nat.card (stabilizer D (p a)) := by
  let H := stabilizer D (p a)
  have e1 : orbit H a = {a' | a' ∈ orbit D a ∧ p a' = p a} := by
    ext a'
    constructor
    · rintro ⟨⟨d, hd⟩, rfl⟩
      refine ⟨⟨d, rfl⟩, ?_⟩
      show p (d • a) = p a
      rw [hp]; exact hd
    · rintro ⟨⟨d, rfl⟩, h⟩
      have h' : p (d • a) = p a := h
      rw [hp] at h'
      exact ⟨⟨d, h'⟩, rfl⟩
  have e2 : Nat.card (stabilizer H a) = Nat.card (stabilizer D a) := by
    refine Nat.card_congr
      { toFun := fun g => ⟨g.1.1, g.2⟩
        invFun := fun g => ⟨⟨g.1, ?_⟩, g.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have : g.1 • a = a := g.2
    show g.1 • p a = p a
    rw [← hp, this]
  have e3 := Subgroup.card_mul_index (stabilizer H a)
  rw [index_stabilizer, e1, e2, ← Nat.card_coe_set_eq] at e3
  rw [mul_comm]
  exact e3

theorem fubini_weightedOrbitSum_comp_of_card_fiber [Finite (orbitRel.Quotient D A)] [Finite (orbitRel.Quotient D B)]
    (hB : ∀ b : B, Finite (stabilizer D b)) (p : A → B) (hp : ∀ (d : D) a, p (d • a) = d • p a)
    (c : ℕ) (hc0 : c ≠ 0) (hc : ∀ b, Nat.card {a // p a = b} = c) (h : B → ℂ)
    (hh : ∀ (d : D) b, h (d • b) = h b) : gs D A (h ∘ p) = c * gs D B h := by
  have := Fintype.ofFinite (orbitRel.Quotient D A)
  have := Fintype.ofFinite (orbitRel.Quotient D B)
  unfold gs
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
  let n : orbitRel.Quotient D A → B → ℕ := fun ω b =>
    Nat.card {a' // a' ∈ orbit D (Quotient.out ω) ∧ p a' = b}
  have hfin : ∀ b, Finite {a // p a = b} := fun b =>
    Nat.finite_of_card_ne_zero (by rw [hc]; exact hc0)
  have s1 : ∀ b, ∑ ω, n ω b = c := fun b => by
    have := hfin b
    have e : ∀ ω, n ω b = Nat.card {x : {a // p a = b} // (Quotient.mk'' x.1 : orbitRel.Quotient D A) = ω} :=
      fun ω => Nat.card_congr
        { toFun := fun x => ⟨⟨x.1, x.2.2⟩, (mk_eq_iff _ _).2 x.2.1⟩
          invFun := fun x => ⟨x.1.1, (mk_eq_iff _ _).1 x.2, x.1.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    simp only [e]
    rw [← Nat.card_sigma, ← hc b]
    exact Nat.card_congr (Equiv.sigmaFiberEquiv _)
  have s2 : ∀ (ω : orbitRel.Quotient D A) (β : orbitRel.Quotient D B),
      β ≠ Quotient.mk'' (p (Quotient.out ω)) → n ω (Quotient.out β) = 0 := fun ω β hβ => by
    have : IsEmpty {a' // a' ∈ orbit D (Quotient.out ω) ∧ p a' = Quotient.out β} := ⟨fun x => hβ (by
      obtain ⟨x, ⟨d, rfl⟩, h2⟩ := x
      rw [← Quotient.out_eq' β, ← h2]
      refine Quotient.eq''.2 (orbitRel_apply.2 ?_)
      exact ⟨d, (hp d _).symm⟩)⟩
    exact Nat.card_of_isEmpty
  have s3 : ∀ ω : orbitRel.Quotient D A,
      ((n ω (Quotient.out (Quotient.mk'' (p (Quotient.out ω)) : orbitRel.Quotient D B)) : ℂ) /
        (Nat.card (stabilizer D (Quotient.out
          (Quotient.mk'' (p (Quotient.out ω)) : orbitRel.Quotient D B))) : ℂ)) =
      1 / (Nat.card (stabilizer D (Quotient.out ω)) : ℂ) := fun ω => by
    set a := Quotient.out ω with ha
    set b := Quotient.out (Quotient.mk'' (p a) : orbitRel.Quotient D B) with hb
    obtain ⟨d, hd⟩ : p a ∈ orbit D b := out_mem (p a)
    have hd' : b = d⁻¹ • p a := by rw [← hd]; simp
    have hx : p (d⁻¹ • a) = b := by rw [hp, hd']
    have e := orbit_stab p hp (d⁻¹ • a)
    have e2 : Nat.card (stabilizer D (d⁻¹ • a)) = Nat.card (stabilizer D a) :=
      card_stab ⟨d⁻¹, rfl⟩
    have e3 : Nat.card {a' // a' ∈ orbit D (d⁻¹ • a) ∧ p a' = b} = n ω b := by
      refine Nat.card_congr (Equiv.subtypeEquivRight fun x => ?_)
      rw [orbit_smul]
    rw [e2, hx, e3] at e
    have := hB b
    have hb0 : Nat.card (stabilizer D b) ≠ 0 := Nat.card_pos.ne'
    have ha0 : Nat.card (stabilizer D a) ≠ 0 := by
      intro h0; rw [h0, mul_zero] at e; exact hb0 e.symm
    have hb0' : (Nat.card (stabilizer D b) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hb0
    have ha0' : (Nat.card (stabilizer D a) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 ha0
    rw [div_eq_div_iff hb0' ha0', one_mul, ← e]
    push_cast
    ring
  calc ∑ ω : orbitRel.Quotient D A, (h ∘ p) (Quotient.out ω) /
          (Nat.card (stabilizer D (Quotient.out ω)) : ℂ)
      = ∑ ω : orbitRel.Quotient D A, ∑ β : orbitRel.Quotient D B,
          (n ω (Quotient.out β) : ℂ) * (h (Quotient.out β) /
            (Nat.card (stabilizer D (Quotient.out β)) : ℂ)) := by
        refine Finset.sum_congr rfl fun ω _ => ?_
        rw [Finset.sum_eq_single (Quotient.mk'' (p (Quotient.out ω)))]
        · have e := s3 ω
          obtain ⟨d, hd⟩ : p (Quotient.out ω) ∈ orbit D (Quotient.out
            (Quotient.mk'' (p (Quotient.out ω)) : orbitRel.Quotient D B)) := out_mem _
          have e' : h (Quotient.out (Quotient.mk'' (p (Quotient.out ω)) : orbitRel.Quotient D B)) =
              h (p (Quotient.out ω)) := by
            have e3 := hh d (Quotient.out (Quotient.mk'' (p (Quotient.out ω)) : orbitRel.Quotient D B))
            have e4 : d • (Quotient.out (Quotient.mk'' (p (Quotient.out ω)) : orbitRel.Quotient D B)) =
              p (Quotient.out ω) := hd
            rw [e4] at e3
            exact e3.symm
          rw [e', mul_div_left_comm, e]
          simp [div_eq_mul_inv]
        · intro β _ hβ
          rw [s2 ω β hβ]; simp
        · intro h'; exact absurd (Finset.mem_univ _) h'
    _ = ∑ β : orbitRel.Quotient D B, ∑ ω : orbitRel.Quotient D A,
          (n ω (Quotient.out β) : ℂ) * (h (Quotient.out β) /
            (Nat.card (stabilizer D (Quotient.out β)) : ℂ)) := Finset.sum_comm
    _ = _ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun β _ => ?_
        rw [← Finset.sum_mul, ← s1 (Quotient.out β)]
        push_cast
        rfl

theorem weightedOrbitSum_add [Finite (orbitRel.Quotient D A)] (h₁ h₂ : A → ℂ) :
    gs D A (fun a => h₁ a + h₂ a) = gs D A h₁ + gs D A h₂ := by
  have := Fintype.ofFinite (orbitRel.Quotient D A)
  unfold gs
  simp only [finsum_eq_sum_of_fintype, add_div, Finset.sum_add_distrib]

theorem weightedOrbitSum_const_mul [Finite (orbitRel.Quotient D A)] (c : ℂ) (h : A → ℂ) :
    gs D A (fun a => c * h a) = c * gs D A h := by
  have := Fintype.ofFinite (orbitRel.Quotient D A)
  unfold gs
  simp only [finsum_eq_sum_of_fintype, Finset.mul_sum, mul_div_assoc]

theorem conj_weightedOrbitSum [Finite (orbitRel.Quotient D A)] (h : A → ℂ) :
    (starRingEnd ℂ) (gs D A h) = gs D A (fun a => (starRingEnd ℂ) (h a)) := by
  have := Fintype.ofFinite (orbitRel.Quotient D A)
  unfold gs
  simp only [finsum_eq_sum_of_fintype, map_sum, map_div₀, map_natCast]

theorem weightedOrbitSum_nonneg_real [Finite (orbitRel.Quotient D A)] (hst : ∀ a : A, Finite (stabilizer D a)) (r : A → ℝ)
    (hr : ∀ a, 0 ≤ r a) (hi : ∀ (d : D) a, r (d • a) = r a) :
    ∃ R : ℝ, 0 ≤ R ∧ gs D A (fun a => (r a : ℂ)) = R ∧ (R = 0 → ∀ a, r a = 0) := by
  have := Fintype.ofFinite (orbitRel.Quotient D A)
  have hn : ∀ ω : orbitRel.Quotient D A,
      0 ≤ r (Quotient.out ω) / (Nat.card (stabilizer D (Quotient.out ω)) : ℝ) := fun ω =>
    div_nonneg (hr _) (Nat.cast_nonneg _)
  refine ⟨∑ ω : orbitRel.Quotient D A, r (Quotient.out ω) /
    (Nat.card (stabilizer D (Quotient.out ω)) : ℝ), Finset.sum_nonneg fun ω _ => hn ω, ?_, fun h0 a => ?_⟩
  · unfold gs
    rw [finsum_eq_sum_of_fintype]
    push_cast
    rfl
  · have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun ω _ => hn ω).1 h0
      (Quotient.mk'' a : orbitRel.Quotient D A) (Finset.mem_univ _)
    obtain ⟨d, hd⟩ := out_mem (D := D) a
    have := hst (Quotient.out (Quotient.mk'' a : orbitRel.Quotient D A))
    have hc : (Nat.card (stabilizer D
        (Quotient.out (Quotient.mk'' a : orbitRel.Quotient D A))) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.2 Nat.card_pos.ne'
    rw [div_eq_zero_iff, or_iff_left hc] at h1
    have e : r a = r (Quotient.out (Quotient.mk'' a : orbitRel.Quotient D A)) := by
      have e3 := hi d (Quotient.out (Quotient.mk'' a : orbitRel.Quotient D A))
      have e4 : d • (Quotient.out (Quotient.mk'' a : orbitRel.Quotient D A)) = a := hd
      rw [e4] at e3
      exact e3
    rw [e, h1]

end UnitarySimilitudeShimura.AdelicSimilitudeGroup.WeightedOrbitSum₂
end
end
section
open scoped Classical InnerProductSpace
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitarySimilitudeShimura.AdelicSimilitudeGroup
open Hk HS
variable {Γ V : Type} [Group Γ] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  {ρ : Γ →* Module.End ℂ V} {𝓛 : Set (Subgroup Γ)}

structure Uni (ρ : Γ →* Module.End ℂ V) (𝓛 : Set (Subgroup Γ)) : Prop where
  un : ∀ g x y, ⟪ρ g x, ρ g y⟫_ℂ = ⟪x, y⟫_ℂ
  sm : ∀ v, ∃ L ∈ 𝓛, v ∈ subgroupFixedVectors L ρ
  fd : ∀ L ∈ 𝓛, Module.Finite ℂ (subgroupFixedVectors L ρ)
  idx : ∀ L ∈ 𝓛, ∀ M ∈ 𝓛, Finite (L ⧸ M.subgroupOf L)

theorem rho_inv (g : Γ) (y : V) : ρ g (ρ g⁻¹ y) = y := by
  rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]

theorem adj (U : Uni ρ 𝓛) (g : Γ) (x y : V) : ⟪ρ g x, y⟫_ℂ = ⟪x, ρ g⁻¹ y⟫_ℂ := by
  rw [← U.un g x, rho_inv]

theorem perp_st (U : Uni ρ 𝓛) {Q : Submodule ℂ V} (hQ : IsStableSubmodule₁₂ ρ Q) : IsStableSubmodule₁₂ ρ Qᗮ := fun g y hy => by
  refine (Submodule.mem_orthogonal _ _).2 fun u hu => ?_
  have := adj U g⁻¹ u y
  rw [inv_inv] at this
  rw [← this]
  exact (Submodule.mem_orthogonal _ _).1 hy _ (hQ _ _ hu)

theorem avg_mem {L M : Subgroup Γ} [Fintype (L ⧸ M.subgroupOf L)] {z : V} (hz : z ∈ subgroupFixedVectors M ρ) :
    ∑ κ : L ⧸ M.subgroupOf L, ρ (κ.out : L) z ∈ subgroupFixedVectors L ρ := by
  refine mem_subgroupFixedVectors₂.2 fun a ha => ?_
  rw [map_sum]
  refine Eq.trans ?_ (Equiv.sum_comp (MulAction.toPerm (⟨a, ha⟩ : L)) fun κ : L ⧸ M.subgroupOf L => ρ (κ.out : L) z)
  refine Finset.sum_congr rfl fun κ _ => ?_
  show ρ a (ρ (κ.out : L) z) = ρ (((⟨a, ha⟩ : L) • κ).out : L) z
  have e : (⟨a, ha⟩ : L) • κ = (((⟨a, ha⟩ : L) * κ.out : L) : L ⧸ M.subgroupOf L) := by
    conv_lhs => rw [← QuotientGroup.out_eq' κ]
    rfl
  obtain ⟨m, hm⟩ := QuotientGroup.mk_out_eq_mul (M.subgroupOf L) ((⟨a, ha⟩ : L) * κ.out)
  rw [e, hm]
  have hm' : ((m : L) : Γ) ∈ M := m.2
  simp only [Subgroup.coe_mul, map_mul, Module.End.mul_apply]
  rw [mem_subgroupFixedVectors₂.1 hz _ hm']

theorem perp_of (U : Uni ρ 𝓛) {Q : Submodule ℂ V} (hQ : IsStableSubmodule₁₂ ρ Q) {L : Subgroup Γ} (hL : L ∈ 𝓛) {v : V}
    (hv : v ∈ subgroupFixedVectors L ρ) (h : ∀ z ∈ Q ⊓ subgroupFixedVectors L ρ, ⟪z, v⟫_ℂ = 0) : v ∈ Qᗮ := by
  refine (Submodule.mem_orthogonal _ _).2 fun z hz => ?_
  obtain ⟨M, hM, hzM⟩ := U.sm z
  have := U.idx _ hL _ hM
  have := Fintype.ofFinite (L ⧸ M.subgroupOf L)
  have h1 := h (∑ κ : L ⧸ M.subgroupOf L, ρ (κ.out : L) z)
    ⟨Submodule.sum_mem _ fun κ _ => hQ _ _ hz, avg_mem hzM⟩
  rw [sum_inner] at h1
  have h2 : ∀ κ : L ⧸ M.subgroupOf L, ⟪ρ (κ.out : L) z, v⟫_ℂ = ⟪z, v⟫_ℂ := fun κ => by
    rw [adj U, ← Subgroup.coe_inv, mem_subgroupFixedVectors₂.1 hv _ (κ.out⁻¹).2]
  simp only [h2, Finset.sum_const, Finset.card_univ] at h1
  have h3 : Fintype.card (L ⧸ M.subgroupOf L) ≠ 0 := Fintype.card_ne_zero
  rw [nsmul_eq_mul] at h1
  exact (mul_eq_zero.1 h1).resolve_left (Nat.cast_ne_zero.2 h3)

theorem split (U : Uni ρ 𝓛) {Q : Submodule ℂ V} (hQ : IsStableSubmodule₁₂ ρ Q) (v : V) :
    ∃ q ∈ Q, ∃ q' ∈ Qᗮ, v = q + q' := by
  obtain ⟨L, hL, hv⟩ := U.sm v
  have := U.fd L hL
  have hf : FiniteDimensional ℂ (Q ⊓ subgroupFixedVectors L ρ : Submodule ℂ V) := Submodule.finiteDimensional_inf_right _ _
  have : CompleteSpace (Q ⊓ subgroupFixedVectors L ρ : Submodule ℂ V) := FiniteDimensional.complete ℂ _
  have h1 : (Q ⊓ subgroupFixedVectors L ρ).starProjection v ∈ Q ⊓ subgroupFixedVectors L ρ := Submodule.starProjection_apply_mem _ _
  have h2 := (Q ⊓ subgroupFixedVectors L ρ).sub_starProjection_mem_orthogonal v
  refine ⟨_, h1.1, _, perp_of U hQ hL (sub_mem hv h1.2) fun z hz => ?_, (add_sub_cancel _ _).symm⟩
  exact (Submodule.mem_orthogonal _ _).1 h2 z hz

theorem perp_zero {Q : Submodule ℂ V} {x : V} (h : x ∈ Q) (h' : x ∈ Qᗮ) : x = 0 := by
  have := Q.inf_orthogonal_eq_bot
  exact (Submodule.mem_bot ℂ).1 (this ▸ Submodule.mem_inf.2 ⟨h, h'⟩)

theorem fix_split (U : Uni ρ 𝓛) {Q : Submodule ℂ V} (hQ : IsStableSubmodule₁₂ ρ Q) {L : Subgroup Γ} {q q' : V} (hq : q ∈ Q)
    (hq' : q' ∈ Qᗮ) (h : q + q' ∈ subgroupFixedVectors L ρ) : q ∈ subgroupFixedVectors L ρ ∧ q' ∈ subgroupFixedVectors L ρ := by
  have key : ∀ a ∈ L, ρ a q = q ∧ ρ a q' = q' := fun a ha => by
    have e := mem_subgroupFixedVectors₂.1 h a ha
    rw [map_add] at e
    have h1 : ρ a q - q ∈ Q := sub_mem (hQ _ _ hq) hq
    have h2 : ρ a q - q ∈ Qᗮ := by
      have : ρ a q - q = q' - ρ a q' := by
        rw [sub_eq_sub_iff_add_eq_add, e, add_comm]
      rw [this]
      exact sub_mem hq' (perp_st U hQ _ _ hq')
    have h3 := perp_zero h1 h2
    have h4 := sub_eq_zero.1 h3
    refine ⟨h4, ?_⟩
    rw [h4] at e
    exact add_left_cancel e
  exact ⟨mem_subgroupFixedVectors₂.2 fun a ha => (key a ha).1, mem_subgroupFixedVectors₂.2 fun a ha => (key a ha).2⟩

end UnitarySimilitudeShimura.AdelicSimilitudeGroup
end
end
section
open scoped Classical InnerProductSpace
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitarySimilitudeShimura.AdelicSimilitudeGroup
open Hk HS
variable {Γ V : Type} [Group Γ]

def Irr [AddCommGroup V] [Module ℂ V] (ρ : Γ →* Module.End ℂ V) (P : Submodule ℂ V) : Prop :=
  P ≠ ⊥ ∧ IsStableSubmodule₁₂ ρ P ∧ ∀ P' ≤ P, IsStableSubmodule₁₂ ρ P' → P' = ⊥ ∨ P' = P

section
variable [NormedAddCommGroup V] [InnerProductSpace ℂ V] {ρ : Γ →* Module.End ℂ V}
  {𝓛 : Set (Subgroup Γ)} {K' : Subgroup Γ}

theorem exist_irr (U : Uni ρ 𝓛) (hK : K' ∈ 𝓛) {Q : Submodule ℂ V} (hQ : IsStableSubmodule₁₂ ρ Q)
    (h0 : Q ⊓ subgroupFixedVectors K' ρ ≠ ⊥) : ∃ P, Irr ρ P ∧ P ≤ Q ∧ P ⊓ subgroupFixedVectors K' ρ ≠ ⊥ := by
  have := U.fd K' hK
  have hex : ∃ d, ∃ P, IsStableSubmodule₁₂ ρ P ∧ P ≤ Q ∧ P ⊓ subgroupFixedVectors K' ρ ≠ ⊥ ∧
      Module.finrank ℂ (P ⊓ subgroupFixedVectors K' ρ : Submodule ℂ V) = d := ⟨_, Q, hQ, le_rfl, h0, rfl⟩
  obtain ⟨P, hP, hPQ, hP0, hd⟩ := Nat.find_spec hex
  have hmin : ∀ P', IsStableSubmodule₁₂ ρ P' → P' ≤ Q → P' ⊓ subgroupFixedVectors K' ρ ≠ ⊥ →
      Module.finrank ℂ (P ⊓ subgroupFixedVectors K' ρ : Submodule ℂ V) ≤
        Module.finrank ℂ (P' ⊓ subgroupFixedVectors K' ρ : Submodule ℂ V) := fun P' h1 h2 h3 => by
    rw [hd]
    exact Nat.find_min' hex ⟨P', h1, h2, h3, rfl⟩
  have hle : orb ρ (P ⊓ subgroupFixedVectors K' ρ) ≤ P := orb_le hP inf_le_left
  have hsub : P ⊓ subgroupFixedVectors K' ρ ≤ orb ρ (P ⊓ subgroupFixedVectors K' ρ) := le_orb _
  refine ⟨orb ρ (P ⊓ subgroupFixedVectors K' ρ), ⟨fun h => hP0 ?_, orb_st _, fun P' hP' hs => ?_⟩, hle.trans hPQ, fun h => hP0 ?_⟩
  · rw [h] at hsub
    exact le_bot_iff.1 hsub
  · by_cases h : P' ⊓ subgroupFixedVectors K' ρ = ⊥
    · left
      have h1 : P ⊓ subgroupFixedVectors K' ρ ≤ P'ᗮ := fun x hx => by
        obtain ⟨q, hq, q', hq', rfl⟩ := split U hs x
        have h2 := (fix_split U hs hq hq' hx.2).1
        have h3 : q = 0 := (Submodule.mem_bot ℂ).1 (h ▸ Submodule.mem_inf.2 ⟨hq, h2⟩)
        rwa [h3, zero_add]
      have h2 := orb_le (perp_st U hs) h1
      refine le_bot_iff.1 fun y hy => ?_
      exact (Submodule.mem_bot ℂ).2 (perp_zero hy (h2 (hP' hy)))
    · right
      have h1 : P' ⊓ subgroupFixedVectors K' ρ ≤ P ⊓ subgroupFixedVectors K' ρ := inf_le_inf_right _ (hP'.trans hle)
      have hf : FiniteDimensional ℂ (P ⊓ subgroupFixedVectors K' ρ : Submodule ℂ V) :=
        Submodule.finiteDimensional_inf_right _ _
      have h2 := Submodule.eq_of_le_of_finrank_le h1 (hmin P' hs ((hP'.trans hle).trans hPQ) h)
      exact le_antisymm hP' (orb_le hs (h2 ▸ inf_le_left))
  · exact le_bot_iff.1 ((le_inf hsub inf_le_right).trans h.le)

theorem ind (U : Uni ρ 𝓛) (hK : K' ∈ 𝓛) (d : ℕ) : ∀ Q : Submodule ℂ V, IsStableSubmodule₁₂ ρ Q →
    Module.finrank ℂ (Q ⊓ subgroupFixedVectors K' ρ : Submodule ℂ V) = d →
    ∃ T : Finset (Submodule ℂ V), (∀ P ∈ T, Irr ρ P ∧ P ≤ Q) ∧ (T : Set (Submodule ℂ V)).Pairwise (fun A B => A ⟂ B) ∧
      ∀ L, K' ≤ L → Q ⊓ subgroupFixedVectors L ρ ≤ ⨆ P ∈ T, P ⊓ subgroupFixedVectors L ρ := by
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro Q hQ hd
    have := U.fd K' hK
    by_cases h0 : Q ⊓ subgroupFixedVectors K' ρ = ⊥
    · refine ⟨∅, by simp, by simp, fun L hL x hx => ?_⟩
      have h1 : x ∈ Q ⊓ subgroupFixedVectors K' ρ := ⟨hx.1, mem_subgroupFixedVectors₂.2 fun a ha => mem_subgroupFixedVectors₂.1 hx.2 a (hL ha)⟩
      rw [h0] at h1
      rw [(Submodule.mem_bot ℂ).1 h1]
      exact zero_mem _
    · obtain ⟨P, hP, hPQ, hP0⟩ := exist_irr U hK hQ h0
      have hs : IsStableSubmodule₁₂ ρ (Q ⊓ Pᗮ) := fun g x hx => ⟨hQ _ _ hx.1, perp_st U hP.2.1 _ _ hx.2⟩
      obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hP0
      have hlt : (Q ⊓ Pᗮ) ⊓ subgroupFixedVectors K' ρ < Q ⊓ subgroupFixedVectors K' ρ := by
        refine lt_of_le_of_ne (inf_le_inf_right _ inf_le_left) fun h => hx0 ?_
        have h1 : x ∈ Q ⊓ subgroupFixedVectors K' ρ := ⟨hPQ hx.1, hx.2⟩
        rw [← h] at h1
        exact perp_zero hx.1 h1.1.2
      have hf : FiniteDimensional ℂ (Q ⊓ subgroupFixedVectors K' ρ : Submodule ℂ V) :=
        Submodule.finiteDimensional_inf_right _ _
      obtain ⟨T, h1, h2, h3⟩ := ih _ (hd ▸ Submodule.finrank_lt_finrank_of_lt hlt) _ hs rfl
      refine ⟨insert P T, fun P' hP' => ?_, ?_, fun L hL y hy => ?_⟩
      · rcases Finset.mem_insert.1 hP' with rfl | h
        · exact ⟨hP, hPQ⟩
        · exact ⟨(h1 _ h).1, (h1 _ h).2.trans inf_le_left⟩
      · rw [Finset.coe_insert]
        refine h2.insert fun P' hP' _ => ?_
        have h4 : P' ⟂ P := Submodule.isOrtho_iff_le.2 ((h1 _ hP').2.trans inf_le_right)
        exact ⟨h4.symm, h4⟩
      · obtain ⟨q, hq, q', hq', rfl⟩ := split U hP.2.1 y
        obtain ⟨f1, f2⟩ := fix_split U hP.2.1 hq hq' hy.2
        rw [Finset.iSup_insert]
        refine Submodule.add_mem_sup ⟨hq, f1⟩ (h3 L hL ⟨⟨?_, hq'⟩, f2⟩)
        have : q' = q + q' - q := by abel
        rw [this]
        exact sub_mem hy.1 (hPQ hq)

theorem dec_inner (U : Uni ρ 𝓛) (hK : K' ∈ 𝓛) :
    ∃ (n : ℕ) (P : Fin n → Submodule ℂ V), (∀ i, Irr ρ (P i)) ∧ iSupIndep P ∧
      ∀ L, K' ≤ L → subgroupFixedVectors L ρ = ⨆ i, P i ⊓ subgroupFixedVectors L ρ := by
  obtain ⟨T, h1, h2, h3⟩ := ind U hK _ ⊤ (fun _ _ _ => trivial) rfl
  let e := T.equivFin
  refine ⟨T.card, fun i => (e.symm i : Submodule ℂ V), fun i => (h1 _ (e.symm i).2).1, ?_, fun L hL => ?_⟩
  · refine OrthogonalFamily.independent (orthogonalFamily_iff_pairwise.2 fun i j hij => ?_)
    exact h2 (e.symm i).2 (e.symm j).2 fun h => hij (e.symm.injective (Subtype.ext h))
  · refine le_antisymm ?_ (iSup_le fun i => inf_le_right)
    have h4 := h3 L hL
    rw [top_inf_eq] at h4
    refine h4.trans (iSup₂_le fun P hP => ?_)
    exact le_iSup (fun i => (e.symm i : Submodule ℂ V) ⊓ subgroupFixedVectors L ρ) (e ⟨P, hP⟩) |>.trans' (by simp)
end

theorem dec_core [AddCommGroup V] [Module ℂ V] (c : InnerProductSpace.Core ℂ V)
    (ρ : Γ →* Module.End ℂ V) (𝓛 : Set (Subgroup Γ)) {K' : Subgroup Γ}
    (un : ∀ g x y, c.inner (ρ g x) (ρ g y) = c.inner x y)
    (sm : ∀ v, ∃ L ∈ 𝓛, v ∈ subgroupFixedVectors L ρ) (fd : ∀ L ∈ 𝓛, Module.Finite ℂ (subgroupFixedVectors L ρ))
    (idx : ∀ L ∈ 𝓛, ∀ M ∈ 𝓛, Finite (L ⧸ M.subgroupOf L)) (hK : K' ∈ 𝓛) :
    ∃ (n : ℕ) (P : Fin n → Submodule ℂ V), (∀ i, Irr ρ (P i)) ∧ iSupIndep P ∧
      ∀ L, K' ≤ L → subgroupFixedVectors L ρ = ⨆ i, P i ⊓ subgroupFixedVectors L ρ := by
  let _ : NormedAddCommGroup V := c.toNormedAddCommGroup
  let _ : InnerProductSpace ℂ V := InnerProductSpace.ofCore c.toCore
  exact dec_inner ⟨un, sm, fd, idx⟩ hK

end UnitarySimilitudeShimura.AdelicSimilitudeGroup
end
end
section
open scoped Classical
open MulAction
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitarySimilitudeShimura.AdelicSimilitudeGroup
open WeightedOrbitSum₂ Hk
variable {Γ : Type} [Group Γ] (Δ : Subgroup Γ)

def cg (g : Γ) (L : Subgroup Γ) : Subgroup Γ := L.comap (MulAut.conj g⁻¹).toMonoidHom

theorem mem_cg {g l : Γ} {L : Subgroup Γ} : l ∈ cg g L ↔ g⁻¹ * l * g ∈ L := by
  simp [cg]

structure Sys (𝓛 : Set (Subgroup Γ)) : Prop where
  inf : ∀ L ∈ 𝓛, ∀ M ∈ 𝓛, L ⊓ M ∈ 𝓛
  cj : ∀ g, ∀ L ∈ 𝓛, cg g L ∈ 𝓛
  idx : ∀ L ∈ 𝓛, ∀ M ∈ 𝓛, Finite (L ⧸ M.subgroupOf L)
  orb : ∀ L ∈ 𝓛, Finite (orbitRel.Quotient Δ (Γ ⧸ L))
  finiteStabilizer : ∀ L ∈ 𝓛, ∀ t : Γ ⧸ L, Finite (stabilizer Δ t)
  ne : 𝓛.Nonempty

theorem rightTranslation_apply_apply (g x : Γ) (f : Γ → ℂ) : rt Γ g f x = f (x * g) := rfl

theorem mem_doubleCosetFunctions {L : Subgroup Γ} {f : Γ → ℂ} :
    f ∈ DoubleCosetFunctions L Δ ↔ (∀ a ∈ L, ∀ x, f (x * a) = f x) ∧ ∀ γ ∈ Δ, ∀ x, f (γ * x) = f x := by
  unfold DoubleCosetFunctions
  rw [Submodule.mem_inf, mem_subgroupFixedVectors₂]
  refine and_congr_left fun _ => forall₂_congr fun a _ => ?_
  rw [funext_iff]
  rfl

def bar (L : Subgroup Γ) (f : Γ → ℂ) (t : Γ ⧸ L) : ℂ := f t.out

variable {Δ}

theorem bar_mk {L : Subgroup Γ} {f : Γ → ℂ} (hf : f ∈ DoubleCosetFunctions L Δ) (x : Γ) : bar L f (x : Γ ⧸ L) = f x := by
  obtain ⟨a, ha⟩ := QuotientGroup.mk_out_eq_mul L x
  unfold bar
  rw [ha]
  exact (mem_doubleCosetFunctions Δ).1 hf |>.1 _ a.2 _

theorem bar_inv {L : Subgroup Γ} {f : Γ → ℂ} (hf : f ∈ DoubleCosetFunctions L Δ) (d : Δ) (t : Γ ⧸ L) :
    bar L f (d • t) = bar L f t := by
  induction t using QuotientGroup.induction_on with
  | H x =>
    have e : d • (x : Γ ⧸ L) = ((d * x : Γ) : Γ ⧸ L) := rfl
    rw [e, bar_mk hf, bar_mk hf]
    exact (mem_doubleCosetFunctions Δ).1 hf |>.2 _ d.2 _

variable (Δ) in
def G (L : Subgroup Γ) (f : Γ → ℂ) : ℂ := gs Δ (Γ ⧸ L) (bar L f)

def pr (L₁ L₂ : Subgroup Γ) (g : Γ) (t : Γ ⧸ L₁) : Γ ⧸ L₂ := ((t.out * g : Γ) : Γ ⧸ L₂)

section pr
variable {L₁ L₂ : Subgroup Γ} {g : Γ}

theorem cosetProjection_mk (hg : ∀ l ∈ L₁, g⁻¹ * l * g ∈ L₂) (x : Γ) : pr L₁ L₂ g (x : Γ ⧸ L₁) = ((x * g : Γ) : Γ ⧸ L₂) := by
  obtain ⟨a, ha⟩ := QuotientGroup.mk_out_eq_mul L₁ x
  unfold pr
  rw [ha, QuotientGroup.eq]
  have := hg _ (L₁.inv_mem a.2)
  convert this using 1
  group

theorem cosetProjection_smul (hg : ∀ l ∈ L₁, g⁻¹ * l * g ∈ L₂) (y : Γ) (t : Γ ⧸ L₁) :
    pr L₁ L₂ g (y • t) = y • pr L₁ L₂ g t := by
  induction t using QuotientGroup.induction_on with
  | H x =>
    have e : y • (x : Γ ⧸ L₁) = ((y * x : Γ) : Γ ⧸ L₁) := rfl
    rw [e, cosetProjection_mk hg, cosetProjection_mk hg, mul_assoc]
    rfl

theorem fib {𝓛 : Set (Subgroup Γ)} (S : Sys Δ 𝓛) (h₁ : L₁ ∈ 𝓛) (h₂ : L₂ ∈ 𝓛)
    (hg : ∀ l ∈ L₁, g⁻¹ * l * g ∈ L₂) :
    ∃ c : ℕ, c ≠ 0 ∧ ∀ b, Nat.card {t // pr L₁ L₂ g t = b} = c := by
  have hM := S.cj g L₂ h₂
  have := S.idx _ hM _ h₁
  let ψ : (cg g L₂) ⧸ L₁.subgroupOf (cg g L₂) → Γ ⧸ L₁ := fun κ => ((κ.out : Γ) : Γ ⧸ L₁)
  let b₀ : Γ ⧸ L₂ := ((g : Γ) : Γ ⧸ L₂)
  have hsub : {t | pr L₁ L₂ g t = b₀} ⊆ Set.range ψ := by
    intro t ht
    induction t using QuotientGroup.induction_on with
    | H x =>
      have h3 : ((x * g : Γ) : Γ ⧸ L₂) = b₀ := by rw [← cosetProjection_mk hg]; exact ht
      have h4 := QuotientGroup.eq.1 h3
      have hx : x ∈ cg g L₂ := by
        rw [mem_cg]
        have := L₂.inv_mem h4
        convert this using 1
        group
      obtain ⟨a, ha⟩ := QuotientGroup.mk_out_eq_mul (L₁.subgroupOf (cg g L₂)) (⟨x, hx⟩ : cg g L₂)
      refine ⟨((⟨x, hx⟩ : cg g L₂) : (cg g L₂) ⧸ L₁.subgroupOf (cg g L₂)), ?_⟩
      show (((((⟨x, hx⟩ : cg g L₂) : (cg g L₂) ⧸ L₁.subgroupOf (cg g L₂)).out : cg g L₂) : Γ) : Γ ⧸ L₁) = _
      rw [ha]
      refine QuotientGroup.eq.2 ?_
      have h5 : ((a : cg g L₂) : Γ) ∈ L₁ := a.2
      have := L₁.inv_mem h5
      simpa using this
  have hfin : Finite {t // pr L₁ L₂ g t = b₀} := ((Set.finite_range ψ).subset hsub).to_subtype
  have hne : Nonempty {t // pr L₁ L₂ g t = b₀} := ⟨⟨((1 : Γ) : Γ ⧸ L₁), by rw [cosetProjection_mk hg, one_mul]⟩⟩
  refine ⟨Nat.card {t // pr L₁ L₂ g t = b₀}, Nat.card_pos.ne', fun b => ?_⟩
  obtain ⟨y, rfl⟩ : ∃ y : Γ, y • b₀ = b := by
    refine ⟨b.out * g⁻¹, ?_⟩
    conv_rhs => rw [← QuotientGroup.out_eq' b]
    show ((b.out * g⁻¹ * g : Γ) : Γ ⧸ L₂) = _
    rw [inv_mul_cancel_right]
  refine (Nat.card_congr (Equiv.subtypeEquiv (MulAction.toPerm y) fun t => ?_)).symm
  show _ ↔ pr L₁ L₂ g (y • t) = y • b₀
  rw [cosetProjection_smul hg, smul_left_cancel_iff]

theorem exists_orbitSum_rightTranslation_eq_mul {𝓛 : Set (Subgroup Γ)} (S : Sys Δ 𝓛) (h₁ : L₁ ∈ 𝓛) (h₂ : L₂ ∈ 𝓛)
    (hg : ∀ l ∈ L₁, g⁻¹ * l * g ∈ L₂) :
    ∃ c : ℕ, c ≠ 0 ∧ ∀ f ∈ DoubleCosetFunctions L₂ Δ, G Δ L₁ (rt Γ g f) = c * G Δ L₂ f := by
  obtain ⟨c, c0, hc⟩ := fib S h₁ h₂ hg
  refine ⟨c, c0, fun f hf => ?_⟩
  have := S.orb _ h₁
  have := S.orb _ h₂
  have e : bar L₁ (rt Γ g f) = bar L₂ f ∘ pr L₁ L₂ g := by
    ext t
    show f (t.out * g) = bar L₂ f ((t.out * g : Γ) : Γ ⧸ L₂)
    rw [bar_mk hf]
  unfold G
  rw [e]
  exact fubini_weightedOrbitSum_comp_of_card_fiber (S.finiteStabilizer _ h₂) _ (fun d a => cosetProjection_smul hg (d : Γ) a) c c0 hc _ (bar_inv hf)

theorem one_mem (L : Subgroup Γ) : (1 : Γ → ℂ) ∈ DoubleCosetFunctions L Δ :=
  (mem_doubleCosetFunctions Δ).2 ⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩

theorem rightTranslation_one₂ (g : Γ) : rt Γ g (1 : Γ → ℂ) = 1 := rfl

variable (Δ) in
def mean (L : Subgroup Γ) (f : Γ → ℂ) : ℂ := G Δ L f / G Δ L 1

theorem mean_rightTranslation {𝓛 : Set (Subgroup Γ)} (S : Sys Δ 𝓛) (h₁ : L₁ ∈ 𝓛) (h₂ : L₂ ∈ 𝓛)
    (hg : ∀ l ∈ L₁, g⁻¹ * l * g ∈ L₂) {f : Γ → ℂ} (hf : f ∈ DoubleCosetFunctions L₂ Δ) :
    mean Δ L₁ (rt Γ g f) = mean Δ L₂ f := by
  obtain ⟨c, c0, hc⟩ := exists_orbitSum_rightTranslation_eq_mul S h₁ h₂ hg
  have e := hc 1 (one_mem _)
  rw [rightTranslation_one₂] at e
  unfold mean
  rw [hc f hf, e, mul_div_mul_left _ _ (Nat.cast_ne_zero.2 c0)]

theorem mean_le {𝓛 : Set (Subgroup Γ)} (S : Sys Δ 𝓛) (h₁ : L₁ ∈ 𝓛) (h₂ : L₂ ∈ 𝓛) (h : L₁ ≤ L₂)
    {f : Γ → ℂ} (hf : f ∈ DoubleCosetFunctions L₂ Δ) : mean Δ L₁ f = mean Δ L₂ f := by
  have := mean_rightTranslation S (g := 1) h₁ h₂ (fun l hl => by simpa using h hl) hf
  rwa [map_one] at this

theorem mean_eq {𝓛 : Set (Subgroup Γ)} (S : Sys Δ 𝓛) (h₁ : L₁ ∈ 𝓛) (h₂ : L₂ ∈ 𝓛)
    {f : Γ → ℂ} (hf : f ∈ DoubleCosetFunctions L₁ Δ) (hf' : f ∈ DoubleCosetFunctions L₂ Δ) : mean Δ L₁ f = mean Δ L₂ f := by
  rw [← mean_le S (S.inf _ h₁ _ h₂) h₁ inf_le_left hf, mean_le S (S.inf _ h₁ _ h₂) h₂ inf_le_right hf']
end pr
end UnitarySimilitudeShimura.AdelicSimilitudeGroup
end
end
section
open scoped Classical ComplexConjugate
open MulAction
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitarySimilitudeShimura.AdelicSimilitudeGroup
open WeightedOrbitSum₂ Hk
variable {Γ : Type} [Group Γ] {Δ : Subgroup Γ} {𝓛 : Set (Subgroup Γ)}

theorem AF_antitone {L M : Subgroup Γ} (h : M ≤ L) : DoubleCosetFunctions L Δ ≤ DoubleCosetFunctions M Δ := fun _ hf =>
  (mem_doubleCosetFunctions Δ).2 ⟨fun a ha => ((mem_doubleCosetFunctions Δ).1 hf).1 a (h ha), ((mem_doubleCosetFunctions Δ).1 hf).2⟩

theorem rightTranslation_mem_doubleCosetFunctions {L : Subgroup Γ} {f : Γ → ℂ} (hf : f ∈ DoubleCosetFunctions L Δ) (g : Γ) : rt Γ g f ∈ DoubleCosetFunctions (cg g L) Δ := by
  refine (mem_doubleCosetFunctions Δ).2 ⟨fun a ha x => ?_, fun γ hγ x => ?_⟩
  · have h1 := ((mem_doubleCosetFunctions Δ).1 hf).1 _ (mem_cg.1 ha) (x * g)
    show f (x * a * g) = f (x * g)
    rw [← h1]
    congr 1
    group
  · show f (γ * x * g) = f (x * g)
    rw [mul_assoc]
    exact ((mem_doubleCosetFunctions Δ).1 hf).2 _ hγ _

def sm (S : Sys Δ 𝓛) : Submodule ℂ (Γ → ℂ) where
  carrier := {f | ∃ L ∈ 𝓛, f ∈ DoubleCosetFunctions L Δ}
  add_mem' := by
    rintro f f' ⟨L, hL, hf⟩ ⟨M, hM, hf'⟩
    exact ⟨_, S.inf _ hL _ hM, add_mem (AF_antitone inf_le_left hf) (AF_antitone inf_le_right hf')⟩
  zero_mem' := by
    obtain ⟨L, hL⟩ := S.ne
    exact ⟨L, hL, zero_mem _⟩
  smul_mem' := by
    rintro c f ⟨L, hL, hf⟩
    exact ⟨L, hL, Submodule.smul_mem _ c hf⟩

theorem common (S : Sys Δ 𝓛) {f f' : Γ → ℂ} (hf : f ∈ sm S) (hf' : f' ∈ sm S) :
    ∃ L ∈ 𝓛, f ∈ DoubleCosetFunctions L Δ ∧ f' ∈ DoubleCosetFunctions L Δ := by
  obtain ⟨L, hL, h1⟩ := hf
  obtain ⟨M, hM, h2⟩ := hf'
  exact ⟨_, S.inf _ hL _ hM, AF_antitone inf_le_left h1, AF_antitone inf_le_right h2⟩

variable (Δ 𝓛) in
def I (f : Γ → ℂ) : ℂ := if h : ∃ L ∈ 𝓛, f ∈ DoubleCosetFunctions L Δ then mean Δ h.choose f else 0

theorem I_eq (S : Sys Δ 𝓛) {L : Subgroup Γ} (hL : L ∈ 𝓛) {f : Γ → ℂ} (hf : f ∈ DoubleCosetFunctions L Δ) :
    I Δ 𝓛 f = mean Δ L f := by
  have h : ∃ L ∈ 𝓛, f ∈ DoubleCosetFunctions L Δ := ⟨L, hL, hf⟩
  unfold I
  rw [dif_pos h]
  exact mean_eq S h.choose_spec.1 hL h.choose_spec.2 hf

theorem mean_add (S : Sys Δ 𝓛) {L : Subgroup Γ} (hL : L ∈ 𝓛) (f f' : Γ → ℂ) :
    mean Δ L (f + f') = mean Δ L f + mean Δ L f' := by
  have := S.orb _ hL
  unfold mean G
  rw [← add_div, ← weightedOrbitSum_add]
  rfl

theorem mean_mul (S : Sys Δ 𝓛) {L : Subgroup Γ} (hL : L ∈ 𝓛) (c : ℂ) (f : Γ → ℂ) :
    mean Δ L (c • f) = c * mean Δ L f := by
  have := S.orb _ hL
  unfold mean G
  rw [← mul_div_assoc, ← weightedOrbitSum_const_mul]
  rfl

theorem mean_conj (S : Sys Δ 𝓛) {L : Subgroup Γ} (hL : L ∈ 𝓛) (f : Γ → ℂ) :
    conj (mean Δ L f) = mean Δ L (fun x => conj (f x)) := by
  have := S.orb _ hL
  unfold mean G
  rw [map_div₀, conj_weightedOrbitSum, conj_weightedOrbitSum]
  congr 2
  ext t
  simp [bar]

theorem mean_real (S : Sys Δ 𝓛) {L : Subgroup Γ} (hL : L ∈ 𝓛) (r : Γ → ℝ) (hr : ∀ x, 0 ≤ r x)
    (hf : (fun x => (r x : ℂ)) ∈ DoubleCosetFunctions L Δ) :
    ∃ R : ℝ, 0 ≤ R ∧ mean Δ L (fun x => (r x : ℂ)) = R ∧ (R = 0 → ∀ x, r x = 0) := by
  have := S.orb _ hL
  obtain ⟨R, h0, h1, h2⟩ := weightedOrbitSum_nonneg_real (D := Δ) (S.finiteStabilizer _ hL) (fun t : Γ ⧸ L => r t.out) (fun _ => hr _)
    (fun d t => by
      have h : ((r (Quotient.out (d • t)) : ℝ) : ℂ) = (r (Quotient.out t) : ℝ) := bar_inv hf d t
      exact_mod_cast h)
  obtain ⟨T, t0, t1, t2⟩ := weightedOrbitSum_nonneg_real (D := Δ) (S.finiteStabilizer _ hL) (fun _ : Γ ⧸ L => (1 : ℝ)) (fun _ => zero_le_one)
    (fun _ _ => rfl)
  have hT : T ≠ 0 := fun h => one_ne_zero (t2 h ((1 : Γ) : Γ ⧸ L))
  have e1 : G Δ L (fun x => (r x : ℂ)) = R := h1
  have e2 : G Δ L 1 = T := by
    rw [← t1]
    unfold G
    congr 1
  refine ⟨R / T, div_nonneg h0 t0, ?_, fun h x => ?_⟩
  · unfold mean
    rw [e1, e2]
    push_cast
    rfl
  · rw [div_eq_zero_iff, or_iff_left hT] at h
    have h3 := h2 h (x : Γ ⧸ L)
    have h4 : ((r (Quotient.out (x : Γ ⧸ L)) : ℝ) : ℂ) = (r x : ℝ) := bar_mk hf x
    rw [h3] at h4
    exact_mod_cast h4.symm

theorem I_add (S : Sys Δ 𝓛) {f f' : Γ → ℂ} (hf : f ∈ sm S) (hf' : f' ∈ sm S) :
    I Δ 𝓛 (f + f') = I Δ 𝓛 f + I Δ 𝓛 f' := by
  obtain ⟨L, hL, h1, h2⟩ := common S hf hf'
  rw [I_eq S hL h1, I_eq S hL h2, I_eq S hL (add_mem h1 h2), mean_add S hL]

theorem I_mul (S : Sys Δ 𝓛) (c : ℂ) {f : Γ → ℂ} (hf : f ∈ sm S) :
    I Δ 𝓛 (c • f) = c * I Δ 𝓛 f := by
  obtain ⟨L, hL, h1⟩ := hf
  rw [I_eq S hL h1, I_eq S hL (Submodule.smul_mem _ c h1), mean_mul S hL]

theorem conj_mem {L : Subgroup Γ} {f : Γ → ℂ} (hf : f ∈ DoubleCosetFunctions L Δ) : (fun x => conj (f x)) ∈ DoubleCosetFunctions L Δ :=
  (mem_doubleCosetFunctions Δ).2 ⟨fun a ha x => by simp only [((mem_doubleCosetFunctions Δ).1 hf).1 a ha x],
    fun a ha x => by simp only [((mem_doubleCosetFunctions Δ).1 hf).2 a ha x]⟩

theorem I_conj (S : Sys Δ 𝓛) {f : Γ → ℂ} (hf : f ∈ sm S) :
    conj (I Δ 𝓛 f) = I Δ 𝓛 (fun x => conj (f x)) := by
  obtain ⟨L, hL, h1⟩ := hf
  rw [I_eq S hL h1, I_eq S hL (conj_mem h1), mean_conj S hL]

theorem invariantIntegral_rightTranslation (S : Sys Δ 𝓛) (g : Γ) {f : Γ → ℂ} (hf : f ∈ sm S) : I Δ 𝓛 (rt Γ g f) = I Δ 𝓛 f := by
  obtain ⟨L, hL, h1⟩ := hf
  rw [I_eq S hL h1, I_eq S (S.cj g _ hL) (rightTranslation_mem_doubleCosetFunctions h1 g)]
  exact mean_rightTranslation S (S.cj g _ hL) hL (fun l hl => mem_cg.1 hl) h1

theorem conj_mul_mem_doubleCosetFunctions {L : Subgroup Γ} {f f' : Γ → ℂ} (hf : f ∈ DoubleCosetFunctions L Δ) (hf' : f' ∈ DoubleCosetFunctions L Δ) :
    (fun x => conj (f x) * f' x) ∈ DoubleCosetFunctions L Δ :=
  (mem_doubleCosetFunctions Δ).2 ⟨fun a ha x => by
      simp only [((mem_doubleCosetFunctions Δ).1 hf).1 a ha x, ((mem_doubleCosetFunctions Δ).1 hf').1 a ha x],
    fun a ha x => by simp only [((mem_doubleCosetFunctions Δ).1 hf).2 a ha x, ((mem_doubleCosetFunctions Δ).1 hf').2 a ha x]⟩

theorem conj_mul_mem_smoothFunctions (S : Sys Δ 𝓛) {f f' : Γ → ℂ} (hf : f ∈ sm S) (hf' : f' ∈ sm S) :
    (fun x => conj (f x) * f' x) ∈ sm S := by
  obtain ⟨L, hL, h1, h2⟩ := common S hf hf'
  exact ⟨L, hL, conj_mul_mem_doubleCosetFunctions h1 h2⟩

theorem norm_real (S : Sys Δ 𝓛) {f : Γ → ℂ} (hf : f ∈ sm S) :
    ∃ R : ℝ, 0 ≤ R ∧ I Δ 𝓛 (fun x => conj (f x) * f x) = R ∧ (R = 0 → f = 0) := by
  obtain ⟨L, hL, h1⟩ := hf
  have e : (fun x => conj (f x) * f x) = fun x => ((Complex.normSq (f x) : ℝ) : ℂ) := by
    ext x
    rw [mul_comm, Complex.mul_conj]
  have h2 := conj_mul_mem_doubleCosetFunctions h1 h1
  rw [e] at h2 ⊢
  obtain ⟨R, h3, h4, h5⟩ := mean_real S hL _ (fun x => Complex.normSq_nonneg _) h2
  refine ⟨R, h3, by rw [I_eq S hL h2, h4], fun h => ?_⟩
  ext x
  exact Complex.normSq_eq_zero.1 (h5 h x)

@[reducible] def core (S : Sys Δ 𝓛) : InnerProductSpace.Core ℂ (sm S) where
  inner f f' := I Δ 𝓛 (fun x => conj (f.1 x) * f'.1 x)
  conj_inner_symm f f' := by
    rw [I_conj S (conj_mul_mem_smoothFunctions S f'.2 f.2)]
    congr 1
    ext x
    simp [mul_comm]
  re_inner_nonneg f := by
    obtain ⟨R, h1, h2, -⟩ := norm_real S f.2
    show 0 ≤ (I Δ 𝓛 (fun x => conj (f.1 x) * f.1 x)).re
    rw [h2]
    exact h1
  add_left f f' f'' := by
    have e := I_add S (conj_mul_mem_smoothFunctions S f.2 f''.2) (conj_mul_mem_smoothFunctions S f'.2 f''.2)
    rw [← e]
    congr 1
    ext x
    simp [add_mul]
  smul_left f f' c := by
    have e := I_mul S (conj c) (conj_mul_mem_smoothFunctions S f.2 f'.2)
    rw [← e]
    congr 1
    ext x
    simp [mul_assoc]
  definite f h := by
    obtain ⟨R, h1, h2, h3⟩ := norm_real S f.2
    have h' : I Δ 𝓛 (fun x => conj (f.1 x) * f.1 x) = 0 := h
    rw [h2] at h'
    exact Subtype.ext (h3 (by exact_mod_cast h'))

end UnitarySimilitudeShimura.AdelicSimilitudeGroup
end
end
section
open scoped Classical ComplexConjugate
open MulAction
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitarySimilitudeShimura.AdelicSimilitudeGroup
open WeightedOrbitSum₂ Hk HS
variable {Γ : Type} [Group Γ] {Δ : Subgroup Γ} {𝓛 : Set (Subgroup Γ)}

def rs (S : Sys Δ 𝓛) : Γ →* Module.End ℂ (sm S) where
  toFun g := (rt Γ g).restrict (p := sm S) (q := sm S) fun _ ⟨L, hL, hf⟩ => ⟨_, S.cj g _ hL, rightTranslation_mem_doubleCosetFunctions hf g⟩
  map_one' := by ext; simp
  map_mul' g h := by ext; simp

theorem coe_smoothRightTranslation (S : Sys Δ 𝓛) (g : Γ) (f : sm S) : ((rs S g f : sm S) : Γ → ℂ) = rt Γ g f := rfl

theorem mem_fix (S : Sys Δ 𝓛) {L : Subgroup Γ} (f : sm S) :
    f ∈ subgroupFixedVectors L (rs S) ↔ (f : Γ → ℂ) ∈ subgroupFixedVectors L (rt Γ) := by
  rw [mem_subgroupFixedVectors₂, mem_subgroupFixedVectors₂]
  exact forall₂_congr fun a _ => Subtype.ext_iff

theorem mem_doubleCosetFunctions_of_mem_fixedVectors (S : Sys Δ 𝓛) {L : Subgroup Γ} {f : Γ → ℂ} (hf : f ∈ sm S) (h : f ∈ subgroupFixedVectors L (rt Γ)) :
    f ∈ DoubleCosetFunctions L Δ := by
  obtain ⟨M, -, hM⟩ := hf
  refine (mem_doubleCosetFunctions Δ).2 ⟨fun a ha x => ?_, ((mem_doubleCosetFunctions Δ).1 hM).2⟩
  exact congrFun (mem_subgroupFixedVectors₂.1 h a ha) x

theorem mem_fixK_of_mem_AF {L : Subgroup Γ} {f : Γ → ℂ} (h : f ∈ DoubleCosetFunctions L Δ) : f ∈ subgroupFixedVectors L (rt Γ) := h.1

theorem rep_eq {L : Subgroup Γ} {f : Γ → ℂ} (hA : f ∈ DoubleCosetFunctions L Δ) (u : Γ) :
    f u = bar L f (Quotient.out (Quotient.mk'' ((u : Γ) : Γ ⧸ L) : orbitRel.Quotient Δ (Γ ⧸ L))) := by
  obtain ⟨d, hd⟩ := out_mem (D := Δ) ((u : Γ) : Γ ⧸ L)
  have h2 := bar_inv hA d (Quotient.out (Quotient.mk'' ((u : Γ) : Γ ⧸ L) :
      orbitRel.Quotient Δ (Γ ⧸ L)))
  have h3 : d • (Quotient.out (Quotient.mk'' ((u : Γ) : Γ ⧸ L) :
      orbitRel.Quotient Δ (Γ ⧸ L))) = ((u : Γ) : Γ ⧸ L) := hd
  rw [h3, bar_mk hA] at h2
  exact h2

theorem fd_fix (S : Sys Δ 𝓛) {L : Subgroup Γ} (hL : L ∈ 𝓛) : Module.Finite ℂ (subgroupFixedVectors L (rs S)) := by
  have := S.orb _ hL
  let φ : subgroupFixedVectors L (rs S) →ₗ[ℂ] (orbitRel.Quotient Δ (Γ ⧸ L) → ℂ) :=
    { toFun := fun x ω => (x.1.1 : Γ → ℂ) (Quotient.out (Quotient.out ω))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine Module.Finite.of_injective φ fun x y hxy => ?_
  refine Subtype.ext (Subtype.ext (funext fun u => ?_))
  rw [rep_eq (mem_doubleCosetFunctions_of_mem_fixedVectors S x.1.2 ((mem_fix S _).1 x.2)) u, rep_eq (mem_doubleCosetFunctions_of_mem_fixedVectors S y.1.2 ((mem_fix S _).1 y.2)) u]
  exact congrFun hxy _

def IsIrreducibleConstituent (Δ : Subgroup Γ) (𝓛 : Set (Subgroup Γ)) (P : Submodule ℂ (Γ → ℂ)) : Prop :=
  (∀ f ∈ P, ∃ L ∈ 𝓛, f ∈ DoubleCosetFunctions L Δ) ∧ P ≠ ⊥ ∧ (∀ g, ∀ f ∈ P, rt Γ g f ∈ P) ∧
    ∀ P' ≤ P, (∀ g, ∀ f ∈ P', rt Γ g f ∈ P') → P' = ⊥ ∨ P' = P

theorem isIrreducibleConstituent_map_subtype (S : Sys Δ 𝓛) {P : Submodule ℂ (sm S)} (h : Irr (rs S) P) :
    IsIrreducibleConstituent Δ 𝓛 (P.map (sm S).subtype) := by
  obtain ⟨h0, h1, h2⟩ := h
  refine ⟨?_, fun hb => h0 ?_, ?_, fun P' hP' hs => ?_⟩
  · rintro _ ⟨x, -, rfl⟩
    exact x.2
  · exact Submodule.map_injective_of_injective (Submodule.subtype_injective _) (by simpa using hb)
  · rintro g _ ⟨x, hx, rfl⟩
    exact ⟨_, h1 g x hx, rfl⟩
  · have hr : P' ≤ LinearMap.range (sm S).subtype :=
      hP'.trans (LinearMap.map_le_range)
    have e := Submodule.map_comap_eq_of_le hr
    have hR : P'.comap (sm S).subtype ≤ P := fun x hx => by
      obtain ⟨y, hy, e⟩ := hP' hx
      rwa [← Subtype.ext (a1 := y) (a2 := x) e]
    rcases h2 _ hR (fun g x hx => hs g _ hx) with h | h
    · left
      rw [← e, h, Submodule.map_bot]
    · right
      rw [← e, h]

theorem indep_map (S : Sys Δ 𝓛) {n : ℕ} {P : Fin n → Submodule ℂ (sm S)} (h : iSupIndep P) :
    iSupIndep fun i => (P i).map (sm S).subtype := by
  rw [iSupIndep_def] at h ⊢
  intro i
  rw [disjoint_iff]
  simp_rw [← Submodule.map_iSup]
  rw [← Submodule.map_inf _ (Submodule.subtype_injective _), disjoint_iff.1 (h i), Submodule.map_bot]

theorem map_fix (S : Sys Δ 𝓛) {L K' : Subgroup Γ} (hK : K' ∈ 𝓛) (hL : K' ≤ L) :
    (subgroupFixedVectors L (rs S)).map (sm S).subtype = DoubleCosetFunctions L Δ := by
  refine le_antisymm ?_ fun f hf => ?_
  · rintro _ ⟨x, hx, rfl⟩
    exact mem_doubleCosetFunctions_of_mem_fixedVectors S x.2 ((mem_fix S _).1 hx)
  · exact ⟨⟨f, K', hK, AF_antitone hL hf⟩, (mem_fix S _).2 (mem_fixK_of_mem_AF hf), rfl⟩

theorem map_inf_fix (S : Sys Δ 𝓛) {L : Subgroup Γ} (P : Submodule ℂ (sm S)) :
    (P ⊓ subgroupFixedVectors L (rs S)).map (sm S).subtype = P.map (sm S).subtype ⊓ subgroupFixedVectors L (rt Γ) := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨⟨x, hx.1, rfl⟩, (mem_fix S _).1 hx.2⟩
  · rintro _ ⟨⟨x, hx, rfl⟩, h⟩
    exact ⟨x, ⟨hx, (mem_fix S _).2 h⟩, rfl⟩

theorem dec_sys (S : Sys Δ 𝓛) {K' : Subgroup Γ} (hK : K' ∈ 𝓛) :
    ∃ (n : ℕ) (P : Fin n → Submodule ℂ (Γ → ℂ)), (∀ i, IsIrreducibleConstituent Δ 𝓛 (P i)) ∧ iSupIndep P ∧
      ∀ L, K' ≤ L → DoubleCosetFunctions L Δ = ⨆ i, P i ⊓ subgroupFixedVectors L (rt Γ) := by
  obtain ⟨n, P, h1, h2, h3⟩ := dec_core (core S) (rs S) 𝓛
    (fun g x y => invariantIntegral_rightTranslation S g (conj_mul_mem_smoothFunctions S x.2 y.2))
    (fun v => by
      obtain ⟨L, hL, h⟩ := v.2
      exact ⟨L, hL, (mem_fix S _).2 (mem_fixK_of_mem_AF h)⟩)
    (fun L hL => fd_fix S hL) S.idx hK
  refine ⟨n, fun i => (P i).map (sm S).subtype, fun i => isIrreducibleConstituent_map_subtype S (h1 i), indep_map S h2, fun L hL => ?_⟩
  rw [← map_fix S hK hL, h3 L hL, Submodule.map_iSup]
  exact iSup_congr fun i => map_inf_fix S _

end UnitarySimilitudeShimura.AdelicSimilitudeGroup
end
end
