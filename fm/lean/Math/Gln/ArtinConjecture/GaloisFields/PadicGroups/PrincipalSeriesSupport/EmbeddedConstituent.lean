import Gln.ArtinConjecture.GaloisFields.Statements.PrincipalSeries.Basic
import Mathlib.RingTheory.Polynomial.Vieta
set_option autoImplicit false
open Matrix Polynomial
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.BlockSatakeValues
open ArtinGalois.PrincipalSeriesJacquet
variable {x : LocalCorrespondence.LF} {n : ℕ}

theorem esymm_eq {s t : Multiset ℂ} (hc : s.card = t.card) (h : ∀ j, 1 ≤ j → j ≤ s.card → s.esymm j = t.esymm j) :
    s = t := by
  have e : (s.map fun a => X - C a).prod = (t.map fun a => X - C a).prod := by
    rw [Multiset.prod_X_sub_X_eq_sum_esymm, Multiset.prod_X_sub_X_eq_sum_esymm, ← hc]
    refine Finset.sum_congr rfl fun j hj => ?_
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · simp [Multiset.esymm]
    · rw [h j hj0 (by simpa using hj)]
  simpa [Polynomial.roots_multiset_prod_X_sub_C] using congrArg Polynomial.roots e

theorem fin_match {m : ℕ} {ι : Type} [Fintype ι] (f : Fin m → ℂ) (g : ι → ℂ)
    (h : Finset.univ.val.map f = Finset.univ.val.map g) : ∃ e : Fin m ≃ ι, ∀ k, g (e k) = f k := by
  have hc : ∀ z : ℂ, Fintype.card {k // f k = z} = Fintype.card {k // g k = z} := fun z => by
    have := congrArg (Multiset.count z) h
    simp only [Multiset.count_map] at this
    rw [Fintype.card_subtype, Fintype.card_subtype]
    simpa [eq_comm, Finset.card_def, Finset.filter_val] using this
  exact ⟨Equiv.ofFiberEquiv (fun z => (Fintype.equivOfCardEq (hc z))), fun k => Equiv.ofFiberEquiv_map _ k⟩

theorem agree_of {ϖ : x.Kˣ} (hw : RamanujanSelberg.Unif x.v ϖ) {A : x.K →*₀ ℂ} {c : x.Kˣ →* ℂˣ}
    (h0 : A ϖ = (c ϖ : ℂ)) (h1 : ∀ u : x.Kˣ, Valued.v (u : x.K) = 1 → A u = (c u : ℂ)) : Agree A c := by
  intro z
  obtain ⟨k, hk⟩ : ∃ k : ℤ, Valued.v (z : x.K) = WithZero.exp k :=
    ⟨_, (WithZero.exp_log (show Valued.v (z : x.K) ≠ 0 by simp)).symm⟩
  have hu : Valued.v ((z * ϖ ^ k : x.Kˣ) : x.K) = 1 := by
    rw [Units.val_mul, map_mul, Units.val_zpow_eq_zpow_val, map_zpow₀, hk, show Valued.v (ϖ : x.K) = _ from hw,
      ← WithZero.exp_zsmul, ← WithZero.exp_add]
    simp
  have e : z = (z * ϖ ^ k) * (ϖ ^ k)⁻¹ := by group
  have hA : A (z : x.K) = A ((z * ϖ ^ k : x.Kˣ) : x.K) * (A (ϖ : x.K) ^ k)⁻¹ := by
    conv_lhs => rw [e]
    rw [Units.val_mul, map_mul, Units.val_inv_eq_inv_val, map_inv₀, Units.val_zpow_eq_zpow_val, map_zpow₀]
  have hc : c z = c (z * ϖ ^ k) * (c ϖ ^ k)⁻¹ := by
    rw [← map_zpow, ← map_inv, ← map_mul, mul_inv_cancel_right]
  rw [hA, h0, h1 _ hu, hc, Units.val_mul, Units.val_inv_eq_inv_val, Units.val_zpow_eq_zpow_val]

theorem isAB_of_sphericalValues_eq {i : ℕ} (hi : i ≤ n) {ϖ : x.Kˣ} (hw : RamanujanSelberg.Unif x.v ϖ) {C : Fin n → (x.Kˣ →* ℂˣ)}
    {A : Fin i → x.K →*₀ ℂ} {B : Fin (n - i) → x.K →*₀ ℂ} (s : Equiv.Perm (Fin n))
    (h1 : ∀ j, 1 ≤ j → j ≤ i → (Finset.univ.val.map fun k => A k ϖ).esymm j =
      (Finset.univ.val.map fun a : {a : Fin n // a.val < i} => (C (s a) ϖ : ℂ)).esymm j)
    (h2 : ∀ j, 1 ≤ j → j ≤ n - i → (Finset.univ.val.map fun k => B k ϖ).esymm j =
      (Finset.univ.val.map fun a : {a : Fin n // ¬ a.val < i} => (C (s a) ϖ : ℂ)).esymm j)
    (u1 : ∀ k (a : Fin n), a.val < i → ∀ u : x.Kˣ, Valued.v (u : x.K) = 1 → A k u = (C (s a) u : ℂ))
    (u2 : ∀ k (a : Fin n), ¬ a.val < i → ∀ u : x.Kˣ, Valued.v (u : x.K) = 1 → B k u = (C (s a) u : ℂ)) :
    IsOrderingOfConcatenation C A B := by
  have c1 : Fintype.card {a : Fin n // a.val < i} = i :=
    (Fintype.card_congr ⟨fun a => (⟨a.1, a.2⟩ : Fin i), fun a => ⟨⟨a, by omega⟩, a.2⟩,
      fun a => rfl, fun a => rfl⟩).trans (Fintype.card_fin i)
  have c2 : Fintype.card {a : Fin n // ¬ a.val < i} = n - i := by
    rw [Fintype.card_subtype_compl, c1, Fintype.card_fin]
  obtain ⟨e1, he1⟩ := fin_match _ _ (esymm_eq (by simp [c1]) fun j hj hj' => h1 j hj (by simpa using hj'))
  obtain ⟨e2, he2⟩ := fin_match _ _ (esymm_eq (by simp only [Multiset.card_map, Finset.card_val, Finset.card_univ, c2, Fintype.card_fin]) fun j hj hj' => h2 j hj (by simpa using hj'))
  refine ⟨((e1.sumCongr e2).trans (Equiv.sumCompl _)).trans s, fun k => ?_, fun k => ?_⟩
  · exact agree_of hw (he1 k).symm (u1 k _ (e1 k).2)
  · exact agree_of hw (he2 k).symm (u2 k _ (e2 k).2)

theorem con_of (σ : LocalCorrespondence.Irr x n) {C : Fin n → (x.Kˣ →* ℂˣ)} {T : σ.V →ₗ[ℂ] (GL (Fin n) x.K → ℂ)}
    (ht : Function.Injective T) (he : ∀ g a, T (σ.π g a) = rr g (T a)) (hp : ∀ a, T a ∈ PS C) : Con C σ := by
  obtain ⟨r, hr⟩ := T.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 ht)
  have hr' : ∀ a, r (T a) = a := fun a => LinearMap.congr_fun hr a
  refine ⟨⊥, LinearMap.range T, ?_, bot_le, fun g f hf => ?_, ?_, r, ?_, ?_, ?_⟩
  · rintro _ ⟨a, rfl⟩; exact hp a
  · rw [(Submodule.mem_bot ℂ).1 hf, map_zero]; exact Submodule.zero_mem _
  · rintro g _ ⟨a, rfl⟩; exact ⟨σ.π g a, he g a⟩
  · exact Set.eq_univ_of_forall fun a => ⟨T a, ⟨a, rfl⟩, hr' a⟩
  · rintro _ ⟨a, rfl⟩; rw [hr', Submodule.mem_bot, ← map_zero T, ht.eq_iff]
  · rintro g _ ⟨a, rfl⟩; rw [← he, hr', hr']

end ArtinGaloisProofs.BlockSatakeValues
