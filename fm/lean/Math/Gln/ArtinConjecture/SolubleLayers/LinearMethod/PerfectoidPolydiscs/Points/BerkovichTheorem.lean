import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.Points.NullstellensatzLattice
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.Points.AxLemma

noncomputable section
open Filter Topology

namespace ArtinSoluble.L.BerkovichSpaces.BerkovichPoints
variable {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R] [Algebra ℂ_[p] R]

section
variable {μ : RingSeminorm R} (const : ∀ c, μ (algebraMap ℂ_[p] R c) ≤ ‖c‖)
include const

theorem seminorm_smul (c : ℂ_[p]) (a) : μ (c • a) = ‖c‖ * μ a :=
  map_smul_eq_mul (Seminorm.ofSMulLE (𝕜 := ℂ_[p]) μ (map_zero μ) (map_add_le_add μ) fun c a => by
    grw [Algebra.smul_def, map_mul_le_mul, const]) c a

theorem le_seminorm (x : Pt p R) (h : ∀ a, μ a ≤ 1 → x a ≤ 1) (a) : x a ≤ μ a :=
  le_of_norms p (apply_nonneg μ a) fun c => by simpa only [seminorm_smul const, x.smul] using h (c • a)

theorem exists_zero (na : IsNonarchimedean μ) {I : Ideal R} (h : ∀ a ∈ I, 1 ≤ μ (1 - a)) :
    ∃ x : Pt p R, (∀ a, x a ≤ μ a) ∧ ∀ a ∈ I, x a = 0 := by
  let A : Subring R :=
    { carrier := {a | μ a ≤ 1}, zero_mem' := by simp, one_mem' := by simpa using const 1
      neg_mem' := by simp
      add_mem' a b := (na _ _).trans (max_le a b)
      mul_mem' a b := (map_mul_le_mul μ _ _).trans (mul_le_one₀ a (apply_nonneg _ _) b) }
  have lat : Lattice ℂ_[p] (A.map (Ideal.Quotient.mk I)) := by
    refine ⟨fun c => ⟨fun ⟨a, ha, e⟩ => ?_, fun h => ⟨_, (const c).trans h, rfl⟩⟩, Ideal.Quotient.mk_surjective.forall.2 fun a =>
      (eventually_small p (μ a) one_pos).mono fun c h => ⟨c • a, (seminorm_smul const c a).trans_le h, rfl⟩⟩
    obtain rfl | c0 := eq_or_ne c 0
    · simp
    have := h _ (I.smul_of_tower_mem c⁻¹ ((Ideal.Quotient.eq (x := algebraMap _ R c)).1 e.symm))
    rw [smul_sub, Algebra.algebraMap_eq_smul_one, inv_smul_smul₀ c0, sub_sub_cancel, seminorm_smul const, norm_inv,
      one_le_inv_mul₀ (norm_pos_iff.2 c0)] at this
    exact this.trans ha
  obtain ⟨x, le, -⟩ := lat.exists_pt
  exact ⟨x.comap (Ideal.Quotient.mkₐ _ I), le_seminorm const _ fun a h => le _ ⟨a, h, rfl⟩, fun a h => by simp [Ideal.Quotient.eq_zero_iff_mem.2 h]⟩

theorem exists_max (na : IsNonarchimedean μ) (pm : IsPowMul μ) {g : R} (g0 : 0 < μ g) : ∃ x : Pt p R, (∀ a, x a ≤ μ a) ∧ x g = μ g := by
  obtain ⟨S, _, _, i, ⟨w, hw⟩, surj, ker⟩ : ∃ (S : Type) (_ : CommRing S) (_ : Algebra ℂ_[p] S) (i : R →ₐ[ℂ_[p]] S), (∃ w, w * i g = 1) ∧
      (∀ z, ∃ (n : ℕ) (a : R), z * i g ^ n = i a) ∧ ∀ a b, i a = i b → ∃ n : ℕ, g ^ n * a = g ^ n * b :=
    ⟨Localization.Away g, _, _, IsScalarTower.toAlgHom _ R _, (IsLocalization.Away.algebraMap_isUnit g).exists_left_inv,
      IsLocalization.Away.surj g, fun _ _ => IsLocalization.Away.exists_of_eq g⟩
  have mul {a b} {n m : ℕ} (ha : μ a ≤ μ g ^ n) (hb : μ b ≤ μ g ^ m) : μ (a * b) ≤ μ g ^ (n + m) := by grw [map_mul_le_mul, ha, hb, pow_add]
  have pw : ∀ n : ℕ, μ (g ^ n) ≤ μ g ^ n := map_pow_le_pow' (by simpa using const 1) g
  let A : Subring S :=
    { carrier := {z | ∃ (n : ℕ) (a : R), μ a ≤ μ g ^ n ∧ i a = z * i g ^ n}, zero_mem' := ⟨0, 0, by simp⟩, one_mem' := ⟨0, _, pw 0, by simp⟩
      neg_mem' := fun ⟨n, a, h⟩ => ⟨n, -a, by simpa using h⟩
      add_mem' := fun ⟨n, a, h, e⟩ ⟨m, b, h', e'⟩ => ⟨n + m, _, (na _ _).trans (max_le (mul h (pw m)) (mul (pw n) h')), by
        simp only [map_add, map_mul, map_pow, e, e']; ring⟩
      mul_mem' := fun ⟨n, a, h, e⟩ ⟨m, b, h', e'⟩ => ⟨_, _, mul h h', by rw [map_mul, e, e']; ring⟩ }
  have mem {a} (h : μ a ≤ 1) : i a ∈ A := ⟨0, a, by simpa⟩
  have lat : Lattice ℂ_[p] A := by
    refine ⟨fun c => ⟨fun ⟨n, a, h, e⟩ => ?_, fun h => i.commutes c ▸ mem ((const c).trans h)⟩, fun z => ?_⟩
    · obtain ⟨m, hm⟩ := ker a (c • g ^ n) (by simp [e, Algebra.smul_def])
      have := mul (pw 1) (mul (pw m) h)
      simp only [hm, mul_smul_comm, ← pow_add, seminorm_smul const] at this
      rwa [pm g (by omega), mul_le_iff_le_one_left (by positivity)] at this
    · obtain ⟨n, a, e⟩ := surj z
      exact (eventually_small p (μ a) (pow_pos g0 n)).mono fun c h => ⟨n, c • a, (seminorm_smul const c a).trans_le h, by simp [e]⟩
  obtain ⟨x, le, -⟩ := lat.exists_pt
  have all := le_seminorm const (x.comap i) fun a h => le _ (mem h)
  refine ⟨_, all, (all g).antisymm (not_lt.1 fun lt => ?_)⟩
  obtain ⟨t, t1, t2⟩ := exists_between lt
  obtain ⟨c, c1, c2⟩ := C.Rec.Ser.exists_norm_btwn p ((Pt.nonneg _ _).trans_lt t1) t2
  have e : algebraMap _ S c = c • w * i g := by rw [smul_mul_assoc, hw, Algebra.algebraMap_eq_smul_one]
  refine (t1.trans c1).not_ge ?_
  rw [← x.const, e, map_mul]
  exact mul_le_of_le_one_left (x.nonneg _) (le _ ⟨1, algebraMap _ _ c, by grw [const, c2, pow_one], by rw [i.commutes, e, pow_one]⟩)
end

open Polynomial in
theorem ax_field (k : Type) [NontriviallyNormedField k] [CompleteSpace k] [IsUltrametricDist k] [NormedAlgebra ℂ_[p] k] {Ω : Geo p}
    [NormedAlgebra k Ω] [IsScalarTower ℂ_[p] k Ω] {s c : Ω} (c0 : 0 < ‖c‖)
    (h : ∀ (F : Geo p) (i j : Ω →ₐ[ℂ_[p]] F), (∀ a, ‖i a‖ = ‖a‖) → (∀ a, ‖j a‖ = ‖a‖) →
      (∀ a, i (algebraMap k Ω a) = j (algebraMap k Ω a)) → dist (i s) (j s) < ‖c‖) : ∃ a, dist s (algebraMap k Ω a) ≤ p ^ 2 * ‖c‖ := by
  have key {a b : Ω} (e : ∀ P : k[X], ‖aeval a P‖ = ‖aeval b P‖) : ∃ r < ‖c‖, dist s b ≤ max r (dist s a) := by
    obtain ⟨F, i, j, hi, hj, e⟩ := amalgamate ((aeval (R := k) a).restrictScalars ℂ_[p]) ((aeval (R := k) b).restrictScalars ℂ_[p]) (Pt.ext e)
    refine ⟨_, h F j i hj hi fun a => by simpa using (e (.C a)).symm, ?_⟩
    rw [← (AddMonoidHomClass.isometry_of_norm j hj).dist_eq, ← (AddMonoidHomClass.isometry_of_norm i hi).dist_eq, show i a = j b by simpa using e X]
    exact IsUltrametricDist.dist_triangle_max ..
  obtain ⟨a, ha, d⟩ : ∃ a, IsIntegral k a ∧ dist s a ≤ ‖c‖ := by
    by_contra! n
    obtain ⟨r, lt, le⟩ := @key s (s + c) fun P => by
      rw [norm_aeval, norm_aeval, Multiset.map_congr rfl]
      intro a ha
      have := n a (IsAlgebraic.isIntegral ⟨P, mem_aroots.1 ha⟩)
      simp only [dist_eq_norm] at this ⊢
      rw [add_sub_right_comm, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm this.ne', max_eq_left this.le]
    simp [lt.not_ge, c0.not_ge] at le
  refine (ax_lemma p ha c0 fun b hb => ?_).imp fun z => dist_le (d.trans
    (le_mul_of_one_le_left c0.le (one_le_pow₀ (Nat.one_le_cast.2 (Fact.out : p.Prime).pos))))
  obtain ⟨r, lt, le⟩ := key (norm_conj ha hb)
  exact dist_le (dist_comm s a ▸ d) (le.trans (max_le lt.le d))

end ArtinSoluble.L.BerkovichSpaces.BerkovichPoints
