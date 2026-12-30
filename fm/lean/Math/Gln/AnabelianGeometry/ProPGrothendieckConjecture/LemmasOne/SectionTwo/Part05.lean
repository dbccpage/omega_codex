import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasOne.SectionTwo.Part03

namespace ProPGrothendieck.ProPGrothendieckLemmas
open Module Function
open scoped Classical
variable {C K E Z Z' V A X : Type} [Field C] [Field K] [CharZero K] [AddCommGroup E] [Module C E] [AddCommGroup Z] [Module C Z] [AddCommGroup Z'] [Module C Z'] [AddCommGroup V] [Module C V] [AddCommGroup A] [Module K A] {m n₀ n' n : ℕ} {L : AddSubgroup (Z →ₗ[C] E)}
  {J : Fin n₀ → Z →ₗ[C] E} {J' : Fin n₀ → E →ₗ[C] Z} {ι : Fin m → V →ₗ[C] Z}
theorem exists_integer_relations_sum_eq_smul (pr : ∀ j : Fin m → L, ∃ N ≠ (0 : ℤ), ∃ ν : Fin m × Fin n₀ → ℤ, ∑ i, (∑ t, ν (i, t) • J t) ∘ₗ ι i = N • ∑ i, (j i).1 ∘ₗ ι i ∧ ∀ j : Fin m → L, ∑ i, (j i).1 ∘ₗ ι i = 0 → ∑ i, (j i).1 ∘ₗ ∑ t, ν (i, t) • J' t = 0)
    (lg : Z →+ A) {π : Z ≃ₗ[C] Z} {c : ℤ} (ei : ∀ t e, π (J' t e) = c • J' t e) (pk : ∀ z : Fin (n + 1) → Fin m → Z, (∀ q, (∀ i, π (z q i) = c • z q i) ∧ ∀ j : Fin m → L, ∑ i, (j i).1 ∘ₗ ι i = 0 → ∑ i, (j i).1 (z q i) = 0) → ¬ LinearIndependent K fun q i => lg (z q i))
    {η : Fin n' → X → Fin n₀ → A} {e : Fin 2 → E} (hη : ∀ s γ, ∃ d : Fin 2 → K, ∀ t, η s γ t = ∑ p, d p • lg (J' t (e p))) (f : X → Z' →+ K) (U : Fin n' → E →ₗ[C] Z') (P : V → Fin m → A →ₗ[K] K) (hP : ∀ s γ t v i, P v i (η s γ t) = f γ (U s (J t (ι i v))))
    (L₀ : E →+ K) (l0 : Fin n' → ⇑L₀ ∈ Submodule.span K (Set.range fun (x : Fin n' × X) e => f x.2 (U x.1 e))) {I : Type} (j₀ : I → Fin m → L) (rk : n ≤ finrank K (Submodule.span K (Set.range fun q v => L₀ ((∑ i, (j₀ q i).1 ∘ₗ ι i) v))))
    (j : Fin n' → Fin m → L) (hz : ∀ γ v, f γ (∑ s, U s (∑ i, (j s i).1 (ι i v))) = 0) :
    ∃ N ≠ (0 : ℤ), ∃ ν : Fin m → Fin n' × Fin n₀ → ℤ, (∀ i γ, ∑ p, ν i p • η p.1 γ p.2 = 0) ∧ ∀ v, ∑ i, ∑ p, U p.1 ((ν i p • J p.2) (ι i v)) = N • ∑ s, U s (∑ i, (j s i).1 (ι i v)) := by
  let Q : (Fin m → A) →ₗ[K] V → K := .pi fun v => ∑ i, P v i ∘ₗ .proj i
  have P1 : ∀ (ν : Fin m × Fin n₀ → ℤ) s γ v, Q (fun i => ∑ t, ν (i, t) • η s γ t) v = f γ (U s ((∑ i, (∑ t, ν (i, t) • J t) ∘ₗ ι i) v)) := fun ν s γ v => by
    simp only [Q, LinearMap.pi_apply, LinearMap.proj_apply, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.smul_apply, map_sum, map_zsmul, hP]
  let B := {y : Fin m → A | ∃ z : Fin m → Z, ((∀ i, π (z i) = c • z i) ∧ ∀ j : Fin m → L, ∑ i, (j i).1 ∘ₗ ι i = 0 → ∑ i, (j i).1 (z i) = 0) ∧ y = fun i => lg (z i)}
  have P2 : ∀ ν : Fin m × Fin n₀ → ℤ, (∀ j : Fin m → L, ∑ i, (j i).1 ∘ₗ ι i = 0 → ∑ i, (j i).1 ∘ₗ ∑ t, ν (i, t) • J' t = 0) → ∀ s γ, (fun i => ∑ t, ν (i, t) • η s γ t) ∈ Submodule.span K B := fun ν h s γ => by
    obtain ⟨d, u⟩ := hη s γ
    refine Set.mem_of_eq_of_mem (funext fun i => ?_) (sum_mem fun p (_ : p ∈ Finset.univ) => Submodule.smul_mem _ (d p) (Submodule.subset_span (s := B) ⟨fun i => (∑ t, ν (i, t) • J' t) (e p), ⟨fun i => by
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_zsmul, ei, Finset.smul_sum, smul_comm c], fun j o => (LinearMap.sum_apply ..).symm.trans (LinearMap.congr_fun (h j o) _)⟩, rfl⟩))
    simp only [u, Fin.sum_univ_two, Pi.add_apply, Pi.smul_apply, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_zsmul, Finset.smul_sum, smul_add, Finset.sum_add_distrib, smul_comm (d _)]
  obtain ⟨N, n1, ν, hν⟩ := exists_common_ne_zero_multiple (· • ·) (fun s N x c o => ⟨by simp only [Pi.smul_apply, smul_assoc, ← Finset.smul_sum, LinearMap.smul_comp, o.1, mul_smul], fun j u => by
    simp only [Pi.smul_apply, smul_assoc, ← Finset.smul_sum, LinearMap.comp_smul, o.2 j u, smul_zero]⟩) fun s => pr (j s)
  refine ⟨N, n1, fun i p => ν p.1 (i, p.2), fun i γ => ?_, fun v => ?_⟩
  · obtain rfl | n0 := eq_or_ne n' 0
    · simp
    refine .trans (by rw [Fintype.sum_prod_type, Finset.sum_apply]) (congrFun (eq_zero_of_mem_span_of_le_finrank (fun y u o => ?_) Q (Submodule.span_le.2 ?_) rk (sum_mem fun s (_ : s ∈ Finset.univ) => P2 _ (hν s).2 s γ) (funext fun v => ?_)) i)
    · choose z z1 z2 using u
      obtain rfl := funext z2
      exact pk z z1 o
    · rintro _ ⟨q, rfl⟩
      obtain ⟨N, u, ξ, y, z⟩ := pr (j₀ q)
      have := Submodule.span_le (p := ((Submodule.span K B).map Q).comap (LinearMap.funLeft K K (N • ∑ i, (j₀ q i).1 ∘ₗ ι i :))).2 (by rintro _ ⟨p, rfl⟩; exact ⟨_, P2 ξ z p.1 p.2, funext fun v => by rw [P1, y]; rfl⟩) (l0 ⟨0, n0.bot_lt⟩)
      refine (Submodule.smul_mem_iff _ (Int.cast_ne_zero.2 u : (N : K) ≠ 0)).1 (Set.mem_of_eq_of_mem (funext fun v => ?_) this)
      simp only [LinearMap.funLeft_apply, LinearMap.smul_apply, map_zsmul, Pi.smul_apply, Int.cast_smul_eq_zsmul]
    simp only [map_sum Q, Finset.sum_apply, P1, fun s => (hν s).1, LinearMap.smul_apply, map_zsmul, ← Finset.smul_sum, LinearMap.sum_apply, LinearMap.comp_apply]
    rw [← map_sum, hz, smul_zero, Pi.zero_apply]
  simp only [Fintype.sum_prod_type]
  rw [Finset.sum_comm, Finset.smul_sum]
  exact Finset.sum_congr rfl fun s _ => by simpa only [LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.smul_apply, map_sum, map_zsmul] using congrArg (fun f => U s (f v)) (hν s).1
theorem exists_fin_sum_eq_sum_nsmul {I : Type} [Fintype I] (ν : I → ℕ) : ∃ (k : ℕ) (E : Fin k → I), ∀ {H : Type} [AddCommMonoid H] (f : I → H), ∑ u, f (E u) = ∑ s, ν s • f s :=
  ⟨_, fun u => ((Fintype.equivFin (Σ p, Fin (ν p))).symm u).1, fun f => by rw [Equiv.sum_comp _ fun u : Σ p, Fin (ν p) => f u.1, Fintype.sum_sigma]; simp only [Finset.sum_const, Finset.card_fin]⟩
theorem exists_natAbs_smul_eq_zsmul_of_neg {H H' : Type} [AddCommGroup H] [AddCommGroup H'] {P : H → H' → Prop} {x y} (a : P x y) (b : P (-x) (-y)) (z : ℤ) : ∃ u v, P u v ∧ z.natAbs • u = z • x ∧ z.natAbs • v = z • y := by
  obtain ⟨z, rfl | rfl⟩ := z.eq_nat_or_neg
  exacts [⟨_, _, a, by simp, by simp⟩, ⟨_, _, b, by simp, by simp⟩]
theorem sum_mul_smul_mem_addSubgroup {Y : Type} [AddCommGroup Y] (B : AddSubgroup (Y × Z)) {y : Fin m → Y} {z : Fin m → Z} {N N' : ℤ} {w} (h : ∀ i, (y i, N • z i) ∈ B) (e : ∑ i, z i = N' • w) : (∑ i, y i, (N * N') • w) ∈ B := by
  rw [mul_smul, ← e, Finset.smul_sum, prod_mk_sum]; exact sum_mem fun i _ => h i
end ProPGrothendieck.ProPGrothendieckLemmas
