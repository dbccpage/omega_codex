import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SharpCountStatements

noncomputable section
namespace ProPGrothendieck.SurfaceActionLimitTower.J
open ProPGrothendieck.NodalCurveReduction Finset
open scoped Classical

theorem exists_mul_self_pow_eq_of_isPGroup {p : ℕ} {Γ : Type} [Group Γ] (hp : p.Prime) (h2 : p ≠ 2) (hΓ : IsPGroup p Γ) (γ : Γ) : ∃ n : ℕ, (γ * γ) ^ n = γ := by
  obtain ⟨e, he⟩ := hΓ γ
  obtain ⟨m, hm⟩ := (hp.odd_of_ne_two h2).pow (n := e)
  refine ⟨m + 1, ?_⟩
  rw [← sq, ← pow_mul, show 2 * (m + 1) = p ^ e + 1 by omega, pow_succ, he, one_mul]

theorem three_le_card_of_ne {α : Type} {s : Finset α} {a b c : α} (ha : a ∈ s) (hb : b ∈ s) (hc : c ∈ s) (h1 : a ≠ b) (h2 : a ≠ c) (h3 : b ≠ c) : 3 ≤ #s :=
  Finset.two_lt_card.2 ⟨a, ha, b, hb, c, hc, h1, h2, h3⟩

theorem genusGrowthRamifiedEdges_holds : GenusGrowthRamifiedEdges := by
  intro p Y Γ _ _ A G Z q r hp h2 hΓ _ hC hr v hv
  have := Fintype.ofFinite Γ
  set D : Finset Γ := {γ | γ ∈ G ∧ A.V γ v = v} with hD
  set S : Finset Y.H := {η | Y.s η = v} with hS
  set T : Finset Z.H := {θ | Z.s θ = q v} with hT
  have hc : ∀ θ : S.image r, ∃ η, Y.s η = v ∧ r η = θ := fun θ => by
    obtain ⟨η, h1, h3⟩ := mem_image.1 θ.2
    exact ⟨η, (mem_filter.1 h1).2, h3⟩
  choose c c1 c2 using hc
  have k1 : 3 * #S ≤ #(D ×ˢ (univ : Finset (S.image r))) := by
    refine mul_card_image_le_card_of_maps_to (f := fun x => A.H x.1 (c x.2)) (fun x hx => ?_) 3 fun b hb => ?_
    · simp only [hD, hS, mem_product, mem_filter, mem_univ, true_and, and_true] at hx ⊢
      rw [A.s, c1, hx.2]
    · have hb' : Y.s b = v := by simpa [hS] using hb
      let θ : S.image r := ⟨r b, mem_image_of_mem r hb⟩
      obtain ⟨γ, g1, g2⟩ := (hC.sr.2 _ _).1 (c2 θ)
      obtain ⟨δ, d1, d2, d3⟩ := hr b
      have m : ∀ ε ∈ G, A.H ε b = b → (ε * γ, θ) ∈ {a ∈ D ×ˢ (univ : Finset (S.image r)) | A.H a.1 (c a.2) = b} := fun ε e1 e2 => by
        have e : A.H (ε * γ) (c θ) = b := by rw [map_mul, Equiv.Perm.mul_apply, g2, e2]
        simp only [hD, mem_product, mem_filter, mem_univ, true_and, and_true]
        exact ⟨⟨G.mul_mem e1 g1, by have := A.s (ε * γ) (c θ); rwa [e, c1, hb', eq_comm] at this⟩, e⟩
      obtain ⟨n, hn⟩ := exists_mul_self_pow_eq_of_isPGroup hp h2 hΓ δ
      refine three_le_card_of_ne (m 1 G.one_mem (by simp)) (m δ d1 d3) (m (δ * δ) (G.mul_mem d1 d1) (by rw [map_mul, Equiv.Perm.mul_apply, d3, d3])) (by simpa using d2) (fun e => d2 ?_) (by simpa using d2)
      have : δ * δ = 1 := (mul_right_cancel (congrArg Prod.fst e)).symm
      rw [← hn, this, one_pow]
  have k2 : #(S.image r) ≤ #T := card_le_card fun θ hθ => by
    obtain ⟨η, h1, rfl⟩ := mem_image.1 hθ
    simp only [hT, hS, mem_filter, mem_univ, true_and] at h1 ⊢
    rw [(hC.s η).1, h1]
  rw [card_product, card_univ, Fintype.card_coe] at k1
  have k3 : 3 * (#S : ℤ) ≤ #D * #T := by exact_mod_cast k1.trans (Nat.mul_le_mul_left _ k2)
  have e1 : {γ ∈ G | A.V γ v = v}.ncard = #D := by rw [← Set.ncard_coe_finset]; congr 1; ext; simp [hD]
  have e2 : {η | Y.s η = v}.ncard = #S := by rw [← Set.ncard_coe_finset]; congr 1; ext; simp [hS]
  have e3 : {η | Z.s η = q v}.ncard = #T := by rw [← Set.ncard_coe_finset]; congr 1; ext; simp [hT]
  have hu := hC.hu v
  have hz : 0 < Z.dg (q v) := pos_of_mul_pos_right (hu ▸ hv) (Nat.cast_nonneg _)
  unfold GenusWeightedGraph.dg at hu hv hz
  rw [e1, e2, e3] at hu; rw [e3] at hz; rw [e2] at hv
  have d0 : (0 : ℤ) ≤ #D := Nat.cast_nonneg _
  have g0 : (0 : ℤ) ≤ Z.g (q v) := Nat.cast_nonneg _
  have s0 : (0 : ℤ) ≤ #S := Nat.cast_nonneg _
  constructor
  · have : (0 : ℤ) ≤ #D * (6 * Z.g (q v) - 6 + 2 * #T) := mul_nonneg d0 (by omega)
    have : (1 : ℤ) ≤ Y.g v := by nlinarith
    exact_mod_cast this
  · intro h1
    have : (0 : ℤ) ≤ #D * (2 * Z.g (q v) - 2) := mul_nonneg d0 (by omega)
    have : (1 : ℤ) < Y.g v := by nlinarith
    exact_mod_cast this

theorem flowOverEdgeExists_holds : FlowOverEdgeExists := by
  intro p Y Γ _ _ A G Z q r hp h2 hΓ _ hC hr η
  have k : ∀ θ : Z.H, 3 * #(({x | r x = θ} : Finset Y.H).image Y.s) ≤ #({x | r x = θ} : Finset Y.H) := fun θ => by
    refine mul_card_image_le_card _ 3 fun b hb => ?_
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hb
    obtain ⟨γ, g1, g2, g3⟩ := hr x
    have m : ∀ y ∈ {a ∈ ({x | r x = θ} : Finset Y.H) | Y.s a = Y.s x}, A.H γ y ∈ {a ∈ ({x | r x = θ} : Finset Y.H) | Y.s a = Y.s x} := fun y hy => by
      simp only [mem_filter, mem_univ, true_and] at hy ⊢
      exact ⟨((hC.sr.2 _ _).2 ⟨γ, g1, rfl⟩).symm.trans hy.1, by rw [A.s, hy.2, g2]⟩
    have m0 : x ∈ {a ∈ ({x | r x = θ} : Finset Y.H) | Y.s a = Y.s x} := mem_filter.2 ⟨hx, rfl⟩
    refine three_le_card_of_ne m0 (m _ m0) (m _ (m _ m0)) g3.symm (fun e => g3 ?_) fun e => g3 ((A.H γ).injective e).symm
    obtain ⟨n, hn⟩ := exists_mul_self_pow_eq_of_isPGroup hp h2 hΓ γ
    rw [← hn, map_pow]
    exact Equiv.Perm.pow_apply_eq_self_of_apply_eq_self (by rw [map_mul]; exact e.symm) n
  set O : Finset Y.H := {x | r x = r η} with hO
  set O' : Finset Y.H := {x | r x = Z.ι (r η)} with hO'
  have io : ∀ x, Y.ι x ∈ O → x ∈ O' := fun x hx => by
    simp only [hO, hO', mem_filter, mem_univ, true_and] at hx ⊢
    rw [← hx, (hC.s _).2, (Y.inv x).1]
  have c1 : #O' ≤ #O := card_le_card_of_injOn Y.ι (fun x hx => by
    simp only [hO, hO', coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hx ⊢
    rw [← (hC.s _).2, hx, (Z.inv _).1]) fun x _ y _ e => by rw [← (Y.inv x).1, e, (Y.inv y).1]
  have c2 : 0 < #O := card_pos.2 ⟨η, by simp [hO]⟩
  set U := O.image Y.s ∪ O'.image Y.s with hU
  have c3 : #U < #O := by
    have a1 := k (r η); have a2 := k (Z.ι (r η)); have := card_union_le (O.image Y.s) (O'.image Y.s)
    rw [← hO] at a1; rw [← hO'] at a2; rw [← hU] at this; omega
  let Ψ : (Y.H → ℚ) →ₗ[ℚ] ((Oᶜ : Finset Y.H) → ℚ) × (U → ℚ) := LinearMap.prod (LinearMap.pi fun x => LinearMap.proj x.1)
    (LinearMap.pi fun v => ∑ x with Y.s x = v.1, ((LinearMap.proj x : (Y.H → ℚ) →ₗ[ℚ] ℚ) - (LinearMap.proj (Y.ι x) : (Y.H → ℚ) →ₗ[ℚ] ℚ)))
  obtain ⟨b, b1, b0⟩ : ∃ b, Ψ b = 0 ∧ b ≠ 0 := by
    by_contra hc
    push Not at hc
    have := LinearMap.finrank_le_finrank_of_injective (LinearMap.ker_eq_bot.1 (LinearMap.ker_eq_bot'.2 hc))
    simp only [Module.finrank_prod, Module.finrank_fintype_fun_eq_card, Fintype.card_coe, card_compl] at this
    have := card_le_univ O
    omega
  have z1 : ∀ x ∉ O, b x = 0 := fun x hx => congrFun (congrArg Prod.fst b1) ⟨x, mem_compl.2 hx⟩
  have z2 : ∀ v, ∑ x with Y.s x = v, (b x - b (Y.ι x)) = 0 := fun v => by
    by_cases hv : v ∈ U
    · have := congrFun (congrArg Prod.snd b1) ⟨v, hv⟩
      simpa [Ψ] using this
    · refine sum_eq_zero fun x hx => ?_
      have e := (mem_filter.1 hx).2
      rw [z1 x fun h => hv (mem_union_left _ (e ▸ mem_image_of_mem _ h)), z1 _ fun h => hv (mem_union_right _ (e ▸ mem_image_of_mem _ (io x h))), sub_zero]
  obtain ⟨x, hx⟩ := Function.ne_iff.1 b0
  have xo : x ∈ O := by_contra fun h => hx (z1 x h)
  have xr : r x = r η := by simpa [hO] using xo
  obtain ⟨γ, g1, rfl⟩ := (hC.sr.2 _ _).1 xr.symm
  refine ⟨fun θ => b (A.H γ θ) - b (Y.ι (A.H γ θ)), ⟨fun θ => ?_, fun v => ?_⟩, ?_, fun θ hθ => ?_⟩
  · simp only [← A.ι, (Y.inv _).1, neg_sub]
  · rw [← z2 (A.V γ v)]
    exact sum_equiv (A.H γ) (fun θ => by simp [A.s]) fun _ _ => rfl
  · show b (A.H γ η) - b (Y.ι (A.H γ η)) ≠ 0
    rw [z1 (Y.ι (A.H γ η)) fun h => ?_, sub_zero]
    · exact hx
    · have := io _ h
      simp only [hO', mem_filter, mem_univ, true_and] at this
      exact (Z.inv _).2 (this.symm.trans xr)
  · rw [(hC.sr.2 θ (A.H γ θ)).2 ⟨γ, g1, rfl⟩]
    by_contra hc
    push Not at hc
    exact hθ (sub_eq_zero.2 ((z1 _ fun h => hc.1 (mem_filter.1 h).2).trans (z1 _ fun h => hc.2 (mem_filter.1 (io _ h)).2).symm))
end ProPGrothendieck.SurfaceActionLimitTower.J
