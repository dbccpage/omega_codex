import Mathlib

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.GoodReductionTowerFrames
open Module
theorem v2_fs {R M ι : Type} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R] [AddCommGroup M] [Module R M] [IsTorsionFree R M] [Fintype ι] [DecidableEq ι] (A : ι → Submodule R M) (ind : iSupIndep A)
    (fin : ∀ i, Module.Finite R (A i)) : finrank R ↥(⨆ i, A i) = ∑ i, finrank R (A i) := by
  have inj : Function.Injective (DFinsupp.lsum ℕ fun i => (A i).subtype) := ind.dfinsupp_lsum_injective
  rw [Submodule.iSup_eq_range_dfinsupp_lsum A, LinearMap.finrank_range_of_inj inj]
  exact finrank_directSum R fun i => A i
theorem v2_rk {R M ι : Type} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R] [AddCommGroup M] [Module R M] [IsTorsionFree R M] [Finite ι] (A B : ι → Submodule R M) (le : ∀ i, B i ≤ A i) (ind : iSupIndep A)
    (fin : ∀ i, Module.Finite R (A i)) (h : ∀ i, finrank R (A i) ≤ 2 * finrank R (B i)) : finrank R ↥(⨆ i, A i) ≤ 2 * finrank R ↥(⨆ i, B i) := by
  classical
  have := Fintype.ofFinite ι
  have fb : ∀ i, Module.Finite R (B i) := fun i => by
    have : IsNoetherian R (A i) := inferInstance
    exact Module.Finite.of_injective (Submodule.inclusion (le i)) (Submodule.inclusion_injective _)
  rw [v2_fs A ind fin, v2_fs B (ind.mono le) fb, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => h i
theorem v2_cs {G A : Type} [Group G] [AddCommMonoid A] (K : Subgroup G) [K.Normal] [Fintype (G ⧸ K)] {l : ℕ} (hl : l.Prime) (hi : K.index = l) {s : G} (hs : s ∉ K) (φ : G → A) (inv : ∀ u, ∀ h ∈ K, φ (u * h) = φ u) :
    ∑ j ∈ Finset.range l, φ (s ^ j) = ∑ q : G ⧸ K, φ q.out := by
  classical
  have cd : Nat.card (G ⧸ K) = l := hi
  have o : orderOf (s : G ⧸ K) = l := ((Nat.dvd_prime hl).1 (cd ▸ orderOf_dvd_natCard _)).resolve_left fun e => hs ((QuotientGroup.eq_one_iff s).1 (orderOf_eq_one_iff.1 e))
  have ij : Set.InjOn (fun j : ℕ => (s : G ⧸ K) ^ j) (Finset.range l : Set ℕ) := by
    have := pow_injOn_Iio_orderOf (x := (s : G ⧸ K))
    rwa [o, ← Finset.coe_range] at this
  have im : (Finset.range l).image (fun j : ℕ => (s : G ⧸ K) ^ j) = Finset.univ := Finset.eq_univ_of_card _ (by
    rw [Finset.card_image_of_injOn ij, Finset.card_range, ← Nat.card_eq_fintype_card, cd])
  rw [← im, Finset.sum_image ij]
  refine Finset.sum_congr rfl fun j _ => ?_
  obtain ⟨h, e⟩ := QuotientGroup.mk_out_eq_mul K (s ^ j)
  rw [← QuotientGroup.mk_pow, e, inv _ _ h.2]
end ProPGrothendieck.MotivicMarkedExtensions.T1.GoodReductionTowerFrames
