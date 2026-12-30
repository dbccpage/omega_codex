import Mathlib
import Gln.AnabelianGeometry.GrothendieckTeichmuller.Statements.GaloisAction.Topology
import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.GrothendieckTeichmuller.Part05

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory.GaloisActionOnCovers
open Polynomial

theorem map_mem_iff_of_Lf_equiv {τ : ℂ ≃+* ℂ} {S S' : Set ℂ} (t : Lf S ≃ Lf S') (ht : ∀ z, (t z).1 = τ z.1)
    (x : ℂ) : τ x ∈ S' ↔ x ∈ S := by
  constructor
  · intro h
    by_contra hx
    exact (t ⟨x, hx⟩).2 (by rw [ht]; exact h)
  · intro h
    by_contra hx
    have e := ht (t.symm ⟨τ x, hx⟩)
    rw [Equiv.apply_symm_apply] at e
    exact (t.symm ⟨τ x, hx⟩).2 (by rw [← τ.injective e]; exact h)

theorem eq_image_of_map_mem_iff {τ : ℂ ≃+* ℂ} {S S' : Set ℂ} (h : ∀ x, τ x ∈ S' ↔ x ∈ S) : S' = τ '' S := by
  ext y
  obtain ⟨x, rfl⟩ := τ.surjective y
  rw [h, τ.injective.mem_set_image]

theorem exists_map_ex_eq_pow (τ : ℂ ≃+* ℂ) (N : ℕ) (hN : 0 < N) :
    ∃ k : ℕ, τ (ex (1 / N)) = ex (1 / N) ^ k := by
  have hp : IsPrimitiveRoot (ex (1 / N)) N := by
    have := Complex.isPrimitiveRoot_exp N hN.ne'
    convert this using 1
    unfold ex
    congr 1
    push_cast
    ring
  haveI : NeZero N := ⟨hN.ne'⟩
  obtain ⟨k, -, hk⟩ := hp.eq_pow_of_pow_eq_one (ξ := τ (ex (1 / N)))
    (by rw [← map_pow, hp.pow_eq_one, map_one])
  exact ⟨k, hk.symm⟩

theorem map_lp_eq_map_pow {H Γ : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [CompactSpace H] [TotallyDisconnectedSpace H] [Group Γ] [TopologicalSpace Γ] (hX : X1)
    (ρ : H →ₜ* Γ) {N k : ℕ} (hN : ∀ a : Γ, a ^ N = 1) {m w : ProfiniteInt₃}
    (h : lp one m = one ^ k * w ^ N) (g : H) : ρ (lp g m) = ρ (g ^ k) := by
  obtain ⟨-, -, h3, h4, -⟩ := hX.2 H H (ContinuousMonoidHom.id H) g g m
  have hp : ∀ (a : ProfiniteInt₃) (n : ℕ), zp g (a ^ n) = zp g a ^ n := fun a n => map_pow (Hat.lift _) a n
  rw [h3, h, K.profinitePow_mul, hp, hp, h4, map_mul, map_pow ρ (zp g w), hN, mul_one]

theorem cuspImplication_holds : galoisTopologyStatement10 := by
  intro hL hPW hA hR hLIM hX τ m S S' t E b z γ z' γ' hchi hE hc hc'
  have key := hLIM (G (Lf S')) (G (Lf S')) Unit (P z' (t z))
    (fun _ ε => ε * lp (cls γ') m * ε⁻¹) (fun _ => {E (cls γ)}) (P.compact _ _)
    (fun _ => by fun_prop) (fun _ => isClosed_singleton) ?_
  · obtain ⟨c, hc, h⟩ := key
    exact ⟨c, hc, (h ()).symm⟩
  intro Γ _ _ _ _ ρ
  have hN : 0 < Nat.card Γ := Nat.card_pos
  have hΓ : ∀ a : Γ, a ^ Nat.card Γ = 1 := fun a => pow_card_eq_one'
  generalize Nat.card Γ = N at hN hΓ
  obtain ⟨k, hk⟩ := exists_map_ex_eq_pow τ N hN
  obtain ⟨ω, hω⟩ := hchi N k hN hk
  have hS := map_mem_iff_of_Lf_equiv t hE.2.1
  have hS' : S'.Finite := by rw [eq_image_of_map_mem_iff hS]; exact hE.1.image _
  obtain ⟨T, T0, w, i, o, hT, hw, hpw⟩ := hPW S b N hE.1 hc.1 hN
  obtain ⟨T', T0', w', i', o', hT', -, hpw'⟩ := hPW S' (τ b) N hS' hc'.1 hN
  obtain ⟨R, p1⟩ := hpw 1
  obtain ⟨R', pk⟩ := hpw' k
  obtain ⟨v, rfl⟩ := hw z
  obtain ⟨-, δ, hδ, ha⟩ := hA S T T0 b N w i o v γ hc (hpw 0)
  obtain ⟨v', hv', α, hα, hwα, hiα⟩ := ha 1 R p1
  have eT : ∀ x, τ x ∈ T' ↔ x ∈ T := fun x => by
    rw [p1.hT, pk.hT, Set.mem_setOf_eq, Set.mem_setOf_eq, ← hS, map_add, map_pow]
  have eT0 : ∀ x, τ x ∈ T0' ↔ x ∈ T0 := fun x => by
    rw [p1.hT0, pk.hT0, Set.mem_diff, Set.mem_diff, eT]
    simp
  have hT0 : T0.Finite := by rw [p1.hT0]; exact hT.diff
  obtain ⟨l1, l2, l3⟩ := hL τ
  obtain ⟨u, F, hF⟩ := l1 T T' hT (eq_image_of_map_mem_iff eT)
  obtain ⟨u0, F0, hF0⟩ := l1 T0 T0' hT0 (eq_image_of_map_mem_iff eT0)
  have nw := l3 T T' S S' u t F E (C b + X ^ N) w w' hF hE (fun z => by simp [p1.hw])
    (fun z => by simp [pk.hw])
  have ni := l3 T T' T0 T0' u u0 F F0 X i i' hF hF0 (fun z => by simp [p1.hi])
    (fun z => by simp [pk.hi])
  have nR := l3 T0 T0' T0 T0' u0 u0 F0 F0 (C (ex (1 / N)) * X) R R' hF0 hF0
    (fun z => by rw [p1.hR, pow_one, eval_mul, eval_C, eval_X])
    (fun z => by
      rw [pk.hR, ← hk, Polynomial.map_mul, map_C, map_X, eval_mul, eval_C, eval_X]; rfl)
  have ci : ∀ x, i' (u x) = u0 (i x) := fun x =>
    Subtype.ext (by rw [pk.hi, hF.2.1, hF0.2.1, p1.hi])
  have cw : w' (u v) = t (w v) :=
    Subtype.ext (by rw [pk.hw, hF.2.1, hE.2.1, p1.hw, map_add, map_pow])
  have cR : ∀ x, R' (u0 x) = u0 (R x) := fun x =>
    Subtype.ext (by rw [pk.hR, hF0.2.1, hF0.2.1, p1.hR, pow_one, map_mul, hk])
  have co : u0 o = o' := Subtype.ext (by rw [hF0.2.1, p1.ho, pk.ho, map_zero])
  have hδ' : F0 δ ∈ P o' (i' (u v)) := by
    rw [ci, ← co]; exact ((l2 _ _ _ _ hF0).2 _ _).mapsTo hδ
  obtain ⟨ε, hε, hr⟩ := hR S' T' T0' (τ b) N w' i' o' z' γ' hc' (hpw' 0) (u v) (F0 δ) hδ'
  have h := hr k R' pk (u v') (by rw [ci, ci, cR, hv']) (F α)
    (((l2 _ _ _ _ hF).2 _ _).mapsTo hα) (by rw [ni, nR, hiα, map_mul, map_inv]) Γ ρ hΓ
  refine ⟨ε, cw ▸ hε, fun _ => ⟨_, rfl, ?_⟩⟩
  rw [nw, hwα, pow_one] at h
  rw [h, map_mul, map_mul, map_mul, map_mul, map_lp_eq_map_pow hX ρ hΓ hω]

end PadicSections.GrothendieckTeichmullerTheory.GaloisActionOnCovers
