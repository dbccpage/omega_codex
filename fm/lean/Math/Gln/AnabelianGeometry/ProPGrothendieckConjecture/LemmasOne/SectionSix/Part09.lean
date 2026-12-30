import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasOne.SectionSix.Part04

namespace ProPGrothendieck.ProPGrothendieckLemmas
theorem g_sum {H I : Type} [AddCommGroup H] [Fintype I] {A : AddSubgroup H} {x : I → H} (h : ∀ i, ∃ N : ℤ, N ≠ 0 ∧ N • x i ∈ A) : ∃ N : ℤ, N ≠ 0 ∧ N • ∑ i, x i ∈ A := by
  classical
  choose N n h using h
  refine ⟨∏ i, N i, Finset.prod_ne_zero_iff.2 fun i _ => n i, ?_⟩
  rw [Finset.smul_sum]
  refine sum_mem fun i _ => ?_
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i), mul_smul]
  exact zsmul_mem (h i) _
variable {k V U Z Z' E E' S : Type} [Field k] [AddCommGroup V] [Module k V] [AddCommGroup U] [Module k U] [AddCommGroup Z] [Module k Z] [AddCommGroup Z'] [Module k Z'] [AddCommGroup E] [Module k E] [AddCommGroup E'] [Module k E']
  [SetLike S (U →ₗ[k] E)] {L : S} {m : ℕ} (ι : Fin m → V →ₗ[k] U) (κ : U →ₗ[k] Z) (η : E ≃ₗ[k] E') {X : AddSubgroup (Z →ₗ[k] E')}
theorem g_eq {ι' : Fin m → V →ₗ[k] Z} {g : V →ₗ[k] V} {a : Z →ₗ[k] Z} {b : E' →ₗ[k] E'} (e : ∀ i, ι' i ∘ₗ g = a ∘ₗ ι' i) (w : ∀ j ∈ X, j ∘ₗ a = b ∘ₗ j) (j : Fin m → X) : (∑ i, (j i).1 ∘ₗ ι' i) ∘ₗ g = b ∘ₗ ∑ i, (j i).1 ∘ₗ ι' i := LinearMap.ext fun v => by
  simp only [LinearMap.comp_apply, LinearMap.sum_apply, map_sum]
  exact Finset.sum_congr rfl fun i _ => (congrArg _ (LinearMap.congr_fun (e i) v)).trans (LinearMap.congr_fun (w _ (j i).2) _)
theorem g_rk {n : ℕ} (b : ∀ j' ∈ X, ∃ j ∈ L, ∀ v, j' (κ v) = η (j v)) (rk : ∀ j : Fin n → Fin m → L, ¬ LinearIndependent ℤ fun q => ∑ i, (j q i).1 ∘ₗ ι i) (y : Fin n → Fin m → X) : ¬ LinearIndependent ℤ fun q => ∑ i, (y q i).1 ∘ₗ κ ∘ₗ ι i := fun o => by
  choose y' y1 y2 using fun q i => b _ (y q i).2
  refine rk (fun q i => ⟨y' q i, y1 q i⟩) (.of_comp (LinearMap.llcomp k _ _ _ η.toLinearMap).toAddMonoidHom.toIntLinearMap ?_)
  convert o using 1
  · exact funext fun q => LinearMap.ext fun v => by simp [y2]
  all_goals rfl
variable (b : ∀ j ∈ L, ∃ N ≠ (0 : ℤ), ∃ j' ∈ X, ∀ v, j' (κ v) = N • η (j v))
include b
theorem g_dn (j : Fin m → L) : ∃ N ≠ (0 : ℤ), ∃ j' : Fin m → X, ∀ v, ∑ i, (j' i).1 (κ (ι i v)) = N • η (∑ i, (j i).1 (ι i v)) := by
  choose N n y y1 y2 using fun i => b _ (j i).2
  refine ⟨∏ i, N i, Finset.prod_ne_zero_iff.2 fun i _ => n i, fun i => (∏ s ∈ Finset.univ.erase i, N s) • ⟨y i, y1 i⟩, fun v => ?_⟩
  rw [map_sum, Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i), mul_smul, ← y2]; rfl
theorem exists_linearIndependent_sum_comp [CharZero k] {n : ℕ} {j : Fin n → Fin m → L} (h : LinearIndependent k fun q => ∑ i, (j q i).1 ∘ₗ ι i) : ∃ j' : Fin n → Fin m → X, LinearIndependent k fun q => ∑ i, (j' q i).1 ∘ₗ κ ∘ₗ ι i := by
  choose N n j' e using fun q => g_dn ι κ η b (j q)
  refine ⟨j', ?_⟩
  convert (h.map' (LinearMap.llcomp k _ _ _ η.toLinearMap) (LinearMap.ker_eq_bot.2 fun x y o => LinearMap.ext fun v => η.injective (LinearMap.congr_fun o v))).units_smul fun q => Units.mk0 (N q : k) (Int.cast_ne_zero.2 (n q)) using 1
  · exact funext fun q => LinearMap.ext fun v => by simpa [Int.cast_smul_eq_zsmul] using e q v
  all_goals rfl
theorem g_ex {I : Type} [Fintype I] {n N : ℕ} (ψ : V →ₗ[k] U) (κ' : U →ₗ[k] Z') (Φ : Fin n → E' →ₗ[k] Z') (J : I → Z' →ₗ[k] E') (P : I → E' →ₗ[k] Z') (n0 : N ≠ 0) (w : ∀ v, N • κ' (ψ v) = ∑ s, P s (J s (κ' (ψ v))))
    (b' : ∀ s, ∃ j ∈ L, ∀ v, J s (κ' v) = η (j v)) (p : ∀ s, ∃ N : ℤ, N ≠ 0 ∧ N • P s ∈ AddSubgroup.closure (Set.range Φ)) (h : ∀ j' ∈ L, ∃ j : Fin m → L, j' ∘ₗ ψ = ∑ i, (j i).1 ∘ₗ ι i) :
    ∃ D ≠ (0 : ℤ), ∃ x : Fin n → Fin m → X, ∀ v, ∑ s, Φ s (∑ i, (x s i).1 ((κ ∘ₗ ι i) v)) = κ' (D • ψ v) := by
  let H : (Fin n → Fin m → X) →+ V → Z' := .mk' (fun x v => ∑ s, Φ s (∑ i, (x s i).1 (κ (ι i v)))) fun _ _ => funext fun v => by simp [Finset.sum_add_distrib]
  obtain ⟨D, D0, x, e⟩ := g_sum (A := H.range) (x := fun s v => P s (J s (κ' (ψ v)))) fun s => by
    obtain ⟨y, y1, y2⟩ := b' s
    obtain ⟨x, x1⟩ := h y y1
    obtain ⟨A, A0, x', x2⟩ := g_dn ι κ η b x
    obtain ⟨B, B0, o⟩ := p s
    obtain ⟨r, o⟩ := r_cl o
    refine ⟨A * B, mul_ne_zero A0 B0, fun t => r t • x', funext fun v => ?_⟩
    show ∑ t, Φ t (∑ i, r t • (x' i).1 _) = (A * B) • P s _
    rw [mul_smul, ← LinearMap.smul_apply B, o, y2, show y (ψ v) = ∑ i, (x i).1 (ι i v) by simpa using LinearMap.congr_fun x1 v, ← map_zsmul, ← x2, LinearMap.sum_apply]
    exact Finset.sum_congr rfl fun t _ => by rw [← Finset.smul_sum, map_zsmul]; rfl
  refine ⟨D * N, mul_ne_zero D0 (Nat.cast_ne_zero.2 n0), x, fun v => (congrFun e v).trans ?_⟩
  rw [map_zsmul, mul_smul, natCast_zsmul, w, Pi.smul_apply, Finset.sum_apply]
end ProPGrothendieck.ProPGrothendieckLemmas
