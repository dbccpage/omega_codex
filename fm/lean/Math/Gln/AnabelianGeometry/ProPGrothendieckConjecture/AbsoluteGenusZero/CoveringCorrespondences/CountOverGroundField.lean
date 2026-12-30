import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CoveringCorrespondences.EquivariantMapsBound

noncomputable section
namespace ProPGrothendieck.AbsoluteGenusZero.N
open Module Function Polynomial IntermediateField

theorem s3_count {K V : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (N : ℕ) (Q : Fin 2 → End K V)
    (hQ : ∀ i, Injective (Q i)) (ha : Q 0 * Q 1 = -(Q 1 * Q 0)) (v : Fin N → V) (hv : ∀ s, v s ≠ 0)
    (ht : ∀ i i', i ≠ i' → ∃ w : End K V, ∃ c : Fin N → K, (∀ k, Commute w (Q k)) ∧ c i ≠ c i' ∧
      ∀ s, w (v s) = c s • v s) : 2 * N ≤ finrank K V := by
  classical
  choose! w c hq hc hw using ht
  let D : Fin N → Submodule K V := fun s =>
    { carrier := {x | ∀ i i', i ≠ i' → w i i' x = c i i' s • x}
      add_mem' := fun hx hy i i' h => by rw [map_add, hx i i' h, hy i i' h, smul_add]
      zero_mem' := fun i i' _ => by simp
      smul_mem' := fun a x hx i i' h => by rw [map_smul, hx i i' h, smul_comm] }
  have hDQ : ∀ s k, ∀ x ∈ D s, Q k x ∈ D s := by
    intro s k x hx i i' h
    have : w i i' (Q k x) = Q k (w i i' x) := LinearMap.congr_fun (hq i i' h k).eq x
    rw [this, hx i i' h, map_smul]
  have h2 : ∀ s, 2 ≤ finrank K (D s) := fun s =>
    s1_two Q hQ ha _ (hDQ s) _ (hv s) fun i i' h => hw i i' h s
  let φ : (∀ s, D s) →ₗ[K] V := ∑ s, (D s).subtype ∘ₗ LinearMap.proj s
  have hφ : ∀ x, φ x = ∑ s, (x s : V) := fun x => by simp [φ]
  have hinj : Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    ext s
    simpa using s1_proj w c hc ⊥ (fun i i' x hx => by simp_all) Finset.univ (fun s => x s)
      (fun s => (x s).2) (by rw [← hφ, hx]; simp) s (Finset.mem_univ _)
  have hle := LinearMap.finrank_le_finrank_of_injective hinj
  rw [Module.finrank_pi_fintype] at hle
  have hge : ∑ _s : Fin N, 2 ≤ ∑ s, finrank K (D s) := Finset.sum_le_sum fun s _ => h2 s
  have hs2 : ∑ _s : Fin N, 2 = 2 * N := by simp [mul_comm]
  omega

theorem s3_gal {k F : Type*} [Field k] [Field F] [Algebra k F] [FiniteDimensional k F] (ζ : F)
    (h : ∀ f, (∀ τ : F ≃ₐ[k] F, τ ζ = ζ → τ f = f) → f ∈ k⟮ζ⟯) (τ : F ≃ₐ[k] F) (hτ : τ ζ = ζ) :
    τ ^ finrank k⟮ζ⟯ F = 1 := by
  let H : Subgroup (F ≃ₐ[k] F) := MulAction.stabilizer _ ζ
  have e : fixedField H = k⟮ζ⟯ := by
    refine le_antisymm (fun f hf => h f fun τ hτ => ?_) ?_
    · exact (mem_fixedField_iff H f).1 hf τ hτ
    · rw [adjoin_simple_le_iff, mem_fixedField_iff]
      exact fun τ hτ => hτ
  rw [← e, finrank_fixedField_eq_card]
  exact congrArg Subtype.val (pow_card_eq_one' (x := (⟨τ, hτ⟩ : H)))

theorem s3_conj {k F A : Type*} [Field k] [Field F] [Algebra k F] [FiniteDimensional k F] [Ring A]
    [Algebra k A] [Nontrivial A] (ι : F →ₐ[k] A) (u v : A) (huv : u * v = 1) (hvu : v * u = 1)
    (h : ∀ f, ∃ f', ι f' = u * ι f * v) : ∃ τ : F ≃ₐ[k] F, ∀ f, ι (τ f) = u * ι f * v := by
  choose t ht using h
  have hi : Injective ι := ι.toRingHom.injective
  let τ : F →ₐ[k] F :=
    { toFun := t
      map_one' := hi (by rw [ht, map_one, mul_one, huv])
      map_mul' := fun a b => hi (by
        rw [map_mul, ht, ht, ht, map_mul]
        calc _ = u * ι a * (v * u) * ι b * v := by rw [hvu]; noncomm_ring
          _ = _ := by noncomm_ring)
      map_zero' := hi (by simp [ht])
      map_add' := fun a b => hi (by rw [map_add, ht, ht, ht, map_add]; noncomm_ring)
      commutes' := fun a => hi (by
        rw [ht, ι.commutes, ← Algebra.commutes, mul_assoc, huv, mul_one]) }
  exact ⟨AlgEquiv.ofBijective τ τ.bijective, ht⟩

theorem s3_dvd {k F V : Type*} [Field k] [Field F] [Algebra k F] [AddCommGroup V] [Module k V]
    (ι : F →ₐ[k] End k V) : finrank k F ∣ finrank k V := by
  let _ : Module F V := Module.compHom V ι.toRingHom
  have : IsScalarTower k F V := ⟨fun a b x => by
    change ι (a • b) x = a • ι b x
    rw [map_smul]; rfl⟩
  exact ⟨_, (Module.finrank_mul_finrank k F V).symm⟩

theorem s3_mid {k F V : Type*} [Field k] [CharZero k] [Field F] [Algebra k F] [AddCommGroup V]
    [Module k V] [FiniteDimensional k V] (ρ : F →ₐ[k] End k V) (N : ℕ) (Q : Fin 2 → End k V)
    (hQ : ∀ i, Injective (Q i)) (ha : Q 0 * Q 1 = -(Q 1 * Q 0)) (hQρ : ∀ i f, Commute (Q i) (ρ f))
    (v : Fin N → V) (hv : ∀ s, v s ≠ 0)
    (ht : ∀ i i', i ≠ i' → ∃ w : End k V, ∃ c : Fin N → F, (∀ f, Commute w (ρ f)) ∧
      (∀ e, Commute w (Q e)) ∧ c i ≠ c i' ∧ ∀ s, w (v s) = ρ (c s) (v s)) :
    finrank k F * (2 * N) ≤ finrank k V := by
  let _ : Module F V := Module.compHom V ρ.toRingHom
  have : IsScalarTower k F V := ⟨fun a b x => by
    change ρ (a • b) x = a • ρ b x
    rw [map_smul]; rfl⟩
  have : FiniteDimensional F V := Module.Finite.of_restrictScalars_finite k F V
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
  have lin : ∀ f : End k V, (∀ c, Commute f (ρ c)) → ∃ A : End F V, ∀ x, A x = f x := fun f hf =>
    ⟨{ toFun := f, map_add' := f.map_add, map_smul' := fun c x =>
        LinearMap.congr_fun (hf c).eq x }, fun _ => rfl⟩
  choose Q' hQ' using fun i => lin (Q i) (hQρ i)
  rw [← Module.finrank_mul_finrank k F V]
  refine Nat.mul_le_mul_left _ (s3_count N Q' (fun i a b e => hQ i (by rwa [hQ', hQ'] at e))
    (by ext x; simpa [hQ'] using LinearMap.congr_fun ha x) v hv fun i i' h => ?_)
  obtain ⟨w, c, h1, h2, h3, h4⟩ := ht i i' h
  obtain ⟨w', hw⟩ := lin w h1
  exact ⟨w', c, fun e => by ext x; simpa [hQ', hw] using LinearMap.congr_fun (h2 e).eq x, h3,
    fun s => by rw [hw]; exact h4 s⟩
end ProPGrothendieck.AbsoluteGenusZero.N
