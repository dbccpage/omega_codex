import Gln.AbelianVarieties.MumfordTate.TateForms.LinearAlgebra.TensorPowers.Defs02
import Gln.AbelianVarieties.MumfordTate.TateForms.LinearAlgebra.PadicOrbits.OrbitLattice

open Matrix

namespace MumfordTateTateForms

theorem orbit_max {Γ I : Type} [Group Γ] [Fintype I] [DecidableEq I] {l : ℕ} (hl : l.Prime)
    (r : ∀ a : ℕ, Γ →* Matrix I I (ZMod (l ^ a)))
    (hr : ∀ a b (h : l ^ a ∣ l ^ b) γ, (r b γ).map (ZMod.castHom h (ZMod (l ^ a))) = r a γ) (v : I → ℤ)
    (w : ∀ a : ℕ, Γ → I → ZMod (l ^ a)) (hw : ∀ a γ, w a γ = r a γ *ᵥ fun x => (v x : ZMod (l ^ a)))
    {ρ : ℕ} (γ : Fin ρ → Γ) (h : ∃ c : ℕ, ∀ (a : ℕ) (x : Fin ρ → ZMod (l ^ a)),
      ∑ k, x k • w a (γ k) = 0 → ∀ k, (l : ZMod (l ^ a)) ^ c * x k = 0) :
    ∃ (ρ' : ℕ) (γ' : Fin ρ' → Γ) (c : ℕ), ρ ≤ ρ' ∧ ∀ a : ℕ,
      (∀ δ (y : Fin ρ' → ZMod (l ^ a)), ∃ Z : I → ZMod (l ^ a), ∀ k, ∑ x, w a (δ * γ' k) x * Z x = l ^ c * y k) ∧
      ∀ b, ∃ H : Subgroup Γ, H.index ≠ 0 ∧ H.index ≤ l ^ ((b + c) * ρ') ∧ (∀ δ, r a δ = 1 → δ ∈ H) ∧
        ∀ k δ, δ * γ' k ∈ H → ∃ x : Fin ρ' → ZMod (l ^ a), (fun x => (v x : ZMod (l ^ a))) =
          w a (δ * γ' k) + ∑ k', (((l ^ b : ℕ) : ZMod (l ^ a)) * x k') • w a (δ * γ' k') := by
  classical
  haveI := Fact.mk hl
  have hwmul : ∀ a δ g, w a (δ * g) = r a δ *ᵥ w a g := by
    intro a δ g
    rw [hw, hw, map_mul, mulVec_mulVec]
  have hinv : ∀ a δ, r a δ⁻¹ * r a δ = 1 := by
    intro a δ
    rw [← map_mul, inv_mul_cancel, map_one]
  have hcomp : ∀ g x a b (h : l ^ a ∣ l ^ b), ZMod.castHom h (ZMod (l ^ a)) (w b g x) = w a g x := by
    intro g x a b h
    rw [hw, hw]
    simp only [mulVec, dotProduct, map_sum, map_mul, map_intCast]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← hr a b h g]
    rfl
  choose W hW using fun g x => POrbit_seq (p := l) (fun a => w a g x) (hcomp g x)
  obtain ⟨c0, hc0⟩ := h
  have hind : ∀ x : Fin ρ → ℤ_[l], ∑ k, x k • W (γ k) = 0 → ∀ k, x k = 0 := by
    intro x hx k
    have hl0 : (l : ℤ_[l]) ^ c0 ≠ 0 := pow_ne_zero _ (by exact_mod_cast hl.ne_zero)
    have key : (l : ℤ_[l]) ^ c0 * x k = 0 := by
      rw [← PadicInt.ext_of_toZModPow]
      intro a
      have hsum : ∑ k, (fun k => PadicInt.toZModPow a (x k)) k • w a (γ k) = 0 := by
        funext t
        have := congrArg (fun f => PadicInt.toZModPow a (f t)) hx
        simpa [Finset.sum_apply, map_sum, hW] using this
      have ha := hc0 a _ hsum k
      simpa using ha
    exact (mul_eq_zero.mp key).resolve_left hl0
  obtain ⟨ρ', γ', c, V, hρ, hV1, hV2⟩ := POrbit_lattice W γ hind
  refine ⟨ρ', γ', 2 * c, hρ, fun a => ?_⟩
  set va : I → ZMod (l ^ a) := fun x => (v x : ZMod (l ^ a)) with hva
  have hw' : ∀ g, w a g = r a g *ᵥ va := fun g => hw a g
  have F1 : ∀ k j, ∑ x, w a (γ' k) x * PadicInt.toZModPow a (V x j) =
      if k = j then (l : ZMod (l ^ a)) ^ c else 0 := by
    intro k j
    have := congrArg (PadicInt.toZModPow a) (hV1 k j)
    simp only [map_sum, map_mul, hW] at this
    rw [this]
    split_ifs <;> simp
  have F2 : ∀ g, (l : ZMod (l ^ a)) ^ c • w a g =
      ∑ k, (∑ x, w a g x * PadicInt.toZModPow a (V x k)) • w a (γ' k) := by
    intro g
    funext t
    have := congrArg (fun f => PadicInt.toZModPow a (f t)) (hV2 g)
    simpa [Finset.sum_apply, map_sum, hW] using this
  refine ⟨fun δ y => ?_, fun b => ?_⟩
  · let Z0 : I → ZMod (l ^ a) := fun x => ∑ j, PadicInt.toZModPow a (V x j) * ((l : ZMod (l ^ a)) ^ c * y j)
    refine ⟨(r a δ⁻¹)ᵀ *ᵥ Z0, fun k => ?_⟩
    have h1 : ∑ x, w a (δ * γ' k) x * ((r a δ⁻¹)ᵀ *ᵥ Z0) x = ∑ x, w a (γ' k) x * Z0 x := by
      change w a (δ * γ' k) ⬝ᵥ ((r a δ⁻¹)ᵀ *ᵥ Z0) = w a (γ' k) ⬝ᵥ Z0
      rw [dotProduct_mulVec, vecMul_transpose, hwmul, mulVec_mulVec, hinv, one_mulVec]
    rw [h1]
    have h2 : ∀ x, w a (γ' k) x * Z0 x =
        ∑ j, (w a (γ' k) x * PadicInt.toZModPow a (V x j)) * ((l : ZMod (l ^ a)) ^ c * y j) := by
      intro x
      simp only [Z0, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    simp_rw [h2]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, F1]
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    push_cast
    ring
  · set L : ZMod (l ^ a) := ((l ^ b : ℕ) : ZMod (l ^ a)) with hL
    let E : Submodule (ZMod (l ^ a)) (I → ZMod (l ^ a)) :=
      ⨅ δ : Γ, Submodule.span (ZMod (l ^ a)) (Set.range fun k => L • w a (δ * γ' k))
    have hEstab : ∀ g m, m ∈ E → r a g *ᵥ m ∈ E := by
      intro g m hm
      rw [Submodule.mem_iInf] at hm ⊢
      intro δ
      obtain ⟨t, ht⟩ := (Submodule.mem_span_range_iff_exists_fun (ZMod (l ^ a))).mp (hm (g⁻¹ * δ))
      rw [Submodule.mem_span_range_iff_exists_fun]
      refine ⟨t, ?_⟩
      rw [← ht]
      have e : ∀ u : I → ZMod (l ^ a), r a g *ᵥ u = (r a g).mulVecLin u := fun u => rfl
      rw [e, map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_smul, map_smul, ← e, ← hwmul, show g * (g⁻¹ * δ * γ' k) = δ * γ' k by group]
    have hE0 : ∀ g0, ((l : ZMod (l ^ a)) ^ c) • (L • w a g0) ∈ E := by
      intro g0
      rw [Submodule.mem_iInf]
      intro δ
      rw [Submodule.mem_span_range_iff_exists_fun]
      refine ⟨fun k => ∑ x, w a (δ⁻¹ * g0) x * PadicInt.toZModPow a (V x k), ?_⟩
      have h3 : ∀ g', (r a δ).mulVecLin (w a g') = w a (δ * g') := fun g' => (hwmul a δ g').symm
      have h2 := congrArg (fun u => (r a δ).mulVecLin u) (F2 (δ⁻¹ * g0))
      simp only [map_smul, map_sum, h3, mul_inv_cancel_left] at h2
      rw [smul_comm, h2, Finset.smul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [smul_comm]
    let H : Subgroup Γ :=
      { carrier := {g | va - w a g ∈ E}
        one_mem' := by
          show va - w a 1 ∈ E
          rw [hw', map_one, one_mulVec, sub_self]
          exact E.zero_mem
        mul_mem' := by
          intro g1 g2 h1 h2
          show va - w a (g1 * g2) ∈ E
          have e : va - w a (g1 * g2) = (va - w a g1) + r a g1 *ᵥ (va - w a g2) := by
            rw [hwmul, mulVec_sub, ← hw']
            abel
          rw [e]
          exact E.add_mem h1 (hEstab _ _ h2)
        inv_mem' := by
          intro g hg
          show va - w a g⁻¹ ∈ E
          have e : va - w a g⁻¹ = -(r a g⁻¹ *ᵥ (va - w a g)) := by
            rw [mulVec_sub, hw' g, mulVec_mulVec, hinv, one_mulVec, ← hw']
            abel
          rw [e]
          exact E.neg_mem (hEstab _ _ hg) }
    have hmemH : ∀ g, g ∈ H ↔ va - w a g ∈ E := fun g => Iff.rfl
    have hker : ∀ δ, r a δ = 1 → δ ∈ H := by
      intro δ hδ
      rw [hmemH, hw' δ, hδ, one_mulVec, sub_self]
      exact E.zero_mem
    have hP : ∀ k δ, δ * γ' k ∈ H → ∃ x : Fin ρ' → ZMod (l ^ a), va =
        w a (δ * γ' k) + ∑ k', (((l ^ b : ℕ) : ZMod (l ^ a)) * x k') • w a (δ * γ' k') := by
      intro k δ hk
      have hk' : va - w a (δ * γ' k) ∈ E := hk
      rw [Submodule.mem_iInf] at hk'
      obtain ⟨t, ht⟩ := (Submodule.mem_span_range_iff_exists_fun (ZMod (l ^ a))).mp (hk' δ)
      refine ⟨t, ?_⟩
      rw [← sub_eq_iff_eq_add', ← ht]
      refine Finset.sum_congr rfl fun k' _ => ?_
      rw [smul_smul, mul_comm]
    haveI : NeZero (l ^ (b + 2 * c)) := ⟨pow_ne_zero _ hl.ne_zero⟩
    let f : Γ → (Fin ρ' → ZMod (l ^ (b + 2 * c))) :=
      fun g k => PadicInt.toZModPow (b + 2 * c) (∑ x, W g x * V x k)
    have hf : ∀ g g', f g = f g' → g⁻¹ * g' ∈ H := by
      intro g g' hgg
      have ht : ∀ k, ∃ t : ℤ_[l], (∑ x, W g x * V x k) - (∑ x, W g' x * V x k) =
          (l : ℤ_[l]) ^ (b + 2 * c) * t := by
        intro k
        have h1 : (∑ x, W g x * V x k) - (∑ x, W g' x * V x k) ∈
            RingHom.ker (PadicInt.toZModPow (p := l) (b + 2 * c)) := by
          rw [RingHom.mem_ker, map_sub, sub_eq_zero]
          exact congrFun hgg k
        rw [PadicInt.ker_toZModPow, Ideal.mem_span_singleton'] at h1
        obtain ⟨t, ht⟩ := h1
        exact ⟨t, by rw [← ht, mul_comm]⟩
      choose t ht using ht
      have hdiff : W g - W g' = ((l : ℤ_[l]) ^ (b + c)) • ∑ k, t k • W (γ' k) := by
        have hl0 : (l : ℤ_[l]) ^ c ≠ 0 := pow_ne_zero _ (by exact_mod_cast hl.ne_zero)
        apply smul_right_injective (M := I → ℤ_[l]) hl0
        simp only
        rw [smul_sub, hV2 g, hV2 g', ← Finset.sum_sub_distrib]
        simp_rw [← sub_smul, ht]
        rw [smul_smul, Finset.smul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [smul_smul]
        congr 1
        ring
      have hdiffa : w a g - w a g' =
          ((l : ZMod (l ^ a)) ^ (b + c)) • ∑ k, (PadicInt.toZModPow a (t k)) • w a (γ' k) := by
        funext x
        have := congrArg (fun u => PadicInt.toZModPow a (u x)) hdiff
        simpa [Finset.sum_apply, map_sum, hW] using this
      rw [hmemH]
      have e : va - w a (g⁻¹ * g') = r a g⁻¹ *ᵥ (w a g - w a g') := by
        rw [mulVec_sub, hwmul, hw' g, mulVec_mulVec, hinv, one_mulVec]
      rw [e]
      apply hEstab
      rw [hdiffa, Finset.smul_sum]
      apply Submodule.sum_mem
      intro k _
      convert E.smul_mem (PadicInt.toZModPow a (t k)) (hE0 (γ' k)) using 1
      rw [smul_smul, smul_smul, smul_smul, hL]
      congr 1
      push_cast
      ring
    let F : Γ ⧸ H → (Fin ρ' → ZMod (l ^ (b + 2 * c))) := fun q => f q.out
    have hF : Function.Injective F := by
      intro q1 q2 hq
      rw [← QuotientGroup.out_eq' q1, ← QuotientGroup.out_eq' q2, QuotientGroup.eq]
      exact hf _ _ hq
    haveI : Finite (Γ ⧸ H) := Finite.of_injective F hF
    refine ⟨H, Subgroup.index_ne_zero_of_finite, ?_, hker, hP⟩
    calc H.index = Nat.card (Γ ⧸ H) := rfl
      _ ≤ Nat.card (Fin ρ' → ZMod (l ^ (b + 2 * c))) := Nat.card_le_card_of_injective F hF
      _ = l ^ ((b + 2 * c) * ρ') := by
        rw [Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card, Fintype.card_fin, ← pow_mul]

end MumfordTateTateForms
