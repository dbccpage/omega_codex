import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Purity.Lemmas
namespace ArtinSoluble.L.Purity₂.Mod.HolomorphyAverages
variable {k Γ W V Y J : Type} [Field k] [Group Γ] [Group W] [AddCommGroup V] [Module k V] [AddCommGroup Y] [Module k Y]

theorem kill (f : V →ₗ[k] Y) {a b : kˣ} {v w : V} (h : a.1 • f w = f v) (e : b.1 • w = v) (ne : f v ≠ 0) : b = a :=
  Units.ext (smul_left_injective k (right_ne_zero_of_smul (h.trans_ne ne)) (by simp only [h, ← e, map_smul]))

variable [CharZero k] (σ : Representation k Γ V) {U G : Subgroup Γ} [U.FiniteIndex] (le : U ≤ G) (γ : W →* Γ) (dense : ∀ t, ∃ s, (γ s)⁻¹ * t ∈ U)
  (τ : Γ → Y →ₗ[k] Y) (mul : ∀ a ∈ G, ∀ b ∈ G, ∀ y, τ (a * b) y = τ a (τ b y)) (𝒢 : Submodule k Y) (st : ∀ s, γ s ∈ G → ∀ y ∈ 𝒢, τ (γ s) y ∈ 𝒢)
include le dense mul st

theorem exists_avg (A : V →ₗ[k] Y) (h1 : ∀ v, A v ∈ 𝒢) (h2 : ∀ u ∈ U, ∀ v, A (σ u v) = τ u (A v)) :
    ∃ Λ : V →ₗ[k] Y, (∀ v, Λ v ∈ 𝒢) ∧ (∀ g ∈ G, ∀ v, Λ (σ g v) = τ g (Λ v)) ∧ ∀ {H : Type} [AddCommGroup H] [Module k H] (f : Y →ₗ[k] H) (v w),
      (∀ s, γ s ∈ G → f (τ (γ s) (A (σ (γ s)⁻¹ v))) = w) → f (Λ v) = w := by
  have := Fintype.ofFinite (G ⧸ U.subgroupOf G)
  obtain ⟨T, hT⟩ : ∃ T : G ⧸ U.subgroupOf G → V →ₗ[k] Y, ∀ (g : G) v, T g v = τ g (A (σ g.1⁻¹ v)) :=
    ⟨fun q => τ q.out.1 ∘ₗ A ∘ₗ σ q.out.1⁻¹, fun g v => by
      obtain ⟨u, e⟩ := QuotientGroup.mk_out_eq_mul (U.subgroupOf G) g
      simp [e, mul _ g.2 _ u.1.2, ← h2 u.1.1 u.2]⟩
  have rp (q) : ∃ s, γ s ∈ G ∧ ∀ v, T q v = τ (γ s) (A (σ (γ s)⁻¹ v)) := by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨s, h⟩ := dense g
    have m := G.inv_mem_iff.1 ((G.mul_mem_cancel_right g.2).1 (le h))
    exact ⟨s, m, (QuotientGroup.eq (s := U.subgroupOf G) (a := ⟨_, m⟩) (b := g)).2 h ▸ hT _⟩
  choose s m e using rp
  refine ⟨(Fintype.card (G ⧸ U.subgroupOf G) : k)⁻¹ • ∑ q, T q, ?_⟩
  simp only [LinearMap.smul_apply, LinearMap.sum_apply, map_smul, map_sum]
  refine ⟨fun v => 𝒢.smul_mem _ (sum_mem fun q _ => e q v ▸ st _ (m q) _ (h1 _)),
    fun g h v => congrArg _ (Fintype.sum_equiv (MulAction.toPerm (⟨g, h⟩ : G)) _ _ fun q => ?_).symm, fun f v w h => ?_⟩
  · obtain ⟨q, rfl⟩ := QuotientGroup.mk_surjective q
    simp [hT, mul _ h _ q.2]
  · simp [e, h _ (m _), ← Nat.cast_smul_eq_nsmul k]

theorem exists_equiv [Fintype J] (ev : Y →ₗ[k] V) (hev : ∀ g y, ev (τ g y) = σ g (ev y)) (ξ : J → Γ → kˣ)
    (inj : ∀ i j, (∀ u ∈ U, ξ i u = ξ j u) → i = j) (e : J → V →ₗ[k] V) (e1 : ∀ j, ∀ u ∈ U, ∀ v, (ξ j u).1 • e j (σ u v) = e j v)
    (e2 : ∀ j v, ∀ u ∈ U, (ξ j u).1 • σ u (e j v) = e j v) (X : Set V) (sX : ∀ s, γ s ∈ G → ∀ w ∈ X, σ (γ s) w ∈ X)
    (hX : ∀ w ∈ X, ∃ j, e j w = w ∧ ∃ y ∈ 𝒢, ev y = w ∧ ∀ u ∈ U, (ξ j u).1 • τ u y = y) :
    ∃ Λ : V →ₗ[k] Y, (∀ v, Λ v ∈ 𝒢) ∧ (∀ g ∈ G, ∀ v, Λ (σ g v) = τ g (Λ v)) ∧ ∀ {H : Type} [AddCommGroup H] [Module k H] (f : V →ₗ[k] H),
      (∀ T : V →ₗ[k] V, (∀ g ∈ G, ∀ v, T (σ g v) = σ g (T v)) → (∀ w ∈ X, T w = w) → ∀ s, γ s ∈ G → ∀ v,
        ∑ j, f (σ (γ s) (T (e j v))) = f (σ (γ s) v)) → ∀ v, f (ev (Λ v)) = f v := by
  have ex (S : Submodule k Y) : ∃ x : V →ₗ[k] Y, (∀ v, x v ∈ S) ∧ ∀ y ∈ S, ev (x (ev y)) = ev y := by
    obtain ⟨a, ha⟩ := (ev.submoduleMap S).exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 (ev.submoduleMap_surjective S))
    obtain ⟨b, rfl⟩ := a.exists_extend
    exact ⟨S.subtype ∘ₗ b, fun v => (b v).2, fun y h => congrArg Subtype.val (LinearMap.congr_fun ha ⟨_, y, h, rfl⟩)⟩
  choose x x1 x2 using fun j => ex (𝒢 ⊓ ⨅ u ∈ U, LinearMap.eqLocus ((ξ j u).1 • τ u) LinearMap.id)
  simp only [Submodule.mem_inf, Submodule.mem_iInf, LinearMap.mem_eqLocus, LinearMap.smul_apply, LinearMap.id_apply] at x1 x2
  have avg := exists_avg σ le γ dense τ mul 𝒢 st
  have a := avg (∑ j, x j ∘ₗ e j)
  simp only [LinearMap.sum_apply, LinearMap.comp_apply, map_sum] at a
  obtain ⟨A, a1, a2, a3⟩ := a (fun v => sum_mem fun j _ => (x1 ..).1) fun u h v => Finset.sum_congr rfl fun j _ => by
    rw [← (ξ j u).isUnit.smul_left_cancel, (x1 ..).2 u h, ← map_smul, e1 j u h]
  replace a := avg (∑ j, A ∘ₗ e j)
  simp only [LinearMap.sum_apply, LinearMap.comp_apply, map_sum] at a
  obtain ⟨Λ, b1, b2, b3⟩ := a (fun v => sum_mem fun j _ => a1 _) fun u h v => Finset.sum_congr rfl fun j _ => by
    rw [← a2 u (le h), (ξ j u).isUnit.smul_left_cancel.1 ((e1 j u h v).trans (e2 j v u h).symm)]
  refine ⟨Λ, b1, b2, fun f h v => b3 (f ∘ₗ ev) _ _ fun s m => ?_⟩
  suffices ∀ w ∈ X, ev (A w) = w by simpa [hev] using h (ev ∘ₗ A) (fun g h v => by simp [a2 g h, hev]) this s m (σ (γ s)⁻¹ v)
  refine fun w hw => a3 ev _ _ fun s m => ?_
  obtain ⟨j, h1, y, h2, h3, h4⟩ := hX _ (sX s⁻¹ (by simpa) w hw)
  rw [← h3] at h1
  rw [← map_inv, ← h3, Fintype.sum_eq_single j fun i ne => ?_]
  · rw [hev, h1, x2 j y ⟨h2, h4⟩, h3]; simp
  · rw [show e i (ev y) = 0 from by_contra fun n => ne (inj _ _ fun u h => kill (e i) (e1 i u h _) (by simpa only [h1] using e2 j (ev y) u h) n).symm]
    simp

end ArtinSoluble.L.Purity₂.Mod.HolomorphyAverages
