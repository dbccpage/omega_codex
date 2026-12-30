import Gln.ArtinConjecture.GaloisFields.PadicGroups.CompactInduction.WhittakerPairing
import Gln.ArtinConjecture.GaloisFields.PadicGroups.CompactInduction.InducedSpace
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.ContragredientWhittakerVector
open LocalCorrespondence LocalCorrespondence.LF ArtinGalois.EllipticWhittakerLocal ArtinGaloisProofs.a5_e1b

variable {x : LocalCorrespondence.LF} {n : ℕ}

theorem levelSubgroup_acts_trivially (L : Lam x n) {ϖ : x.Kˣ} (h : RamanujanSelberg.Unif x.v ϖ) {e : ℕ} (he : 2 ≤ e)
    (ψ₀ : AddChar (ArtinGalois.EllipticPrimeRank.LocalResidueField₂ x) ℂ) {β : Matrix (Fin n) (Fin n) (ArtinGalois.EllipticPrimeRank.LocalResidueField₂ x)} (hβ : Irreducible β.charpoly)
    (hL : L.Has e ϖ ψ₀ β) {X : IntegralLocalMatrix x n} {g : x.G n} (hg : InCongruenceSubgroup₂ ϖ e X g) : L.ρ g = LinearMap.id := by
  obtain ⟨a₀, ha₀, hev⟩ := hL
  let S : Submodule ℂ L.V :=
    { carrier := {v | ∀ (X : IntegralLocalMatrix x n) (g : x.G n), InCongruenceSubgroup₂ ϖ e X g → L.ρ g v = v}
      add_mem' := fun {v w} hv hw X g hX => by rw [map_add, hv X g hX, hw X g hX]
      zero_mem' := fun X g _ => map_zero _
      smul_mem' := fun r v hv X g hX => by rw [map_smul, hv X g hX] }
  have hmem : a₀ ∈ S := fun X g hX => by
    rw [hev _ g (inKm_pow_smul_of_le h (by omega : e - 1 ≤ e) hX), thetaV_deep h ψ₀ β (by omega), one_smul]
  have hst : ∀ k ∈ CenterMulIntegralPoints x n, ∀ v ∈ S, L.ρ k v ∈ S := by
    intro k hk v hv X g hX
    obtain ⟨β', -, hc⟩ := levelCharacter_conj_centreCompact (ϖ := ϖ) (e := e + 1) ψ₀ hβ hk
    obtain ⟨Y, hY, -⟩ := hc X g (by simpa using hX)
    have hY' : InCongruenceSubgroup₂ ϖ e Y (k⁻¹ * g * k) := by simpa using hY
    have hgz : g ∈ CenterMulIntegralPoints x n := mem_ZK_of_inKm h (by omega) hX
    have hz : k⁻¹ * g * k ∈ CenterMulIntegralPoints x n := centreCompact_mul_mem (centreCompact_mul_mem (centreCompact_inv_mem hk) hgz) hk
    rw [← rho_mul L hgz hk, show g * k = k * (k⁻¹ * g * k) by group, rho_mul L hk hz, hv Y _ hY']
  rcases L.irr S hst with hS | hS
  · rw [hS] at hmem
    exact absurd ((Submodule.mem_bot ℂ).1 hmem) ha₀
  · refine LinearMap.ext fun v => ?_
    have : v ∈ S := hS ▸ Submodule.mem_top
    exact this X g hg

def F2 (L : Lam x n) (t : x.G n) (P : Module.Dual ℂ L.V) : x.G n → Module.Dual ℂ L.V :=
  fun g => if g * t ∈ CenterMulIntegralPoints x n then P.comp (L.ρ (g * t)⁻¹) else 0

theorem F2_right (L : Lam x n) (t : x.G n) (P : Module.Dual ℂ L.V) {h : x.G n}
    (hz : t⁻¹ * h * t ∈ CenterMulIntegralPoints x n) (hid : L.ρ (t⁻¹ * h * t) = LinearMap.id) (g : x.G n) :
    F2 L t P (g * h) = F2 L t P g := by
  have e1 : g * h * t = g * t * (t⁻¹ * h * t) := by group
  unfold F2
  by_cases hg : g * t ∈ CenterMulIntegralPoints x n
  · have hid' : L.ρ (t⁻¹ * h * t)⁻¹ = LinearMap.id := by
      have h1 := L.mul _ (centreCompact_inv_mem hz) _ hz
      rw [inv_mul_cancel, L.one, hid, LinearMap.comp_id] at h1
      exact h1.symm
    rw [e1, if_pos (centreCompact_mul_mem hg hz), if_pos hg, _root_.mul_inv_rev, L.mul _ (centreCompact_inv_mem hz) _ (centreCompact_inv_mem hg), hid',
      LinearMap.id_comp]
  · have : ¬ g * h * t ∈ CenterMulIntegralPoints x n := fun h2 => hg (by
      have h3 := centreCompact_mul_mem (e1 ▸ h2) (centreCompact_inv_mem hz)
      rwa [mul_inv_cancel_right] at h3)
    rw [if_neg this, if_neg hg]

theorem F2_ne (L : Lam x n) (t : x.G n) (P : Module.Dual ℂ L.V) {g : x.G n} (hg : F2 L t P g ≠ 0) :
    g * t ∈ CenterMulIntegralPoints x n := by
  by_contra hn
  exact hg (if_neg hn)

theorem F2_mem (L : Lam x n) (t : x.G n) (P : Module.Dual ℂ L.V) : F2 L t P ∈ cIndDSet L := by
  obtain ⟨ϖL, mL, hL, rL⟩ := L.smooth
  obtain ⟨M, hM, hc⟩ := conj_level hL t (mL + 1)
  refine ⟨fun k hk g => ?_, ⟨{t⁻¹}, fun g hg =>
    ⟨t⁻¹, Finset.mem_singleton_self _, g * t, F2_ne L t P hg, by group⟩⟩, ϖL, M, hL, fun X h g hX => ?_⟩
  · unfold F2
    by_cases hg : g * t ∈ CenterMulIntegralPoints x n
    · rw [mul_assoc, if_pos (centreCompact_mul_mem hk hg), if_pos hg, _root_.mul_inv_rev, L.mul _ (centreCompact_inv_mem hg) _ (centreCompact_inv_mem hk),
        LinearMap.comp_assoc]
    · have : ¬ k * g * t ∈ CenterMulIntegralPoints x n := fun h2 => hg (by
        have h3 := centreCompact_mul_mem (centreCompact_inv_mem hk) h2
        rwa [mul_assoc, inv_mul_cancel_left] at h3)
      rw [if_neg this, if_neg hg, LinearMap.zero_comp]
  · obtain ⟨Y, hY⟩ := hc X h hX
    exact F2_right L t P (mem_ZK_of_inKm hL (by omega) hY) (rL _ _ (inKm_pow_smul_of_le hL (by omega : mL ≤ mL + 1) hY)) g

def Uni (x : LocalCorrespondence.LF) (n : ℕ) : Subgroup (x.G n) where
  carrier := {u | IsUpperUnitriangularLocal u}
  one_mem' := ⟨by rw [Units.val_one]; exact Matrix.blockTriangular_one, fun i => by simp⟩
  mul_mem' := by
    intro u v hu hv
    refine ⟨by rw [Units.val_mul]; exact hu.1.mul hv.1, fun i => ?_⟩
    rw [Units.val_mul, Matrix.mul_apply, Finset.sum_eq_single i]
    · rw [hu.2, hv.2, mul_one]
    · intro k _ hk
      rcases lt_or_gt_of_ne hk with hl | hl
      · rw [hu.1 hl, zero_mul]
      · rw [hv.1 hl, mul_zero]
    · exact fun hn => absurd (Finset.mem_univ i) hn
  inv_mem' := by
    intro u hu
    have := Units.invertible u
    have hb : (u⁻¹).val.BlockTriangular id := by
      rw [Matrix.coe_units_inv]
      exact Matrix.blockTriangular_inv_of_blockTriangular hu.1
    refine ⟨hb, fun i => ?_⟩
    have h1 : (u.val * (u⁻¹).val) i i = 1 := by rw [Units.mul_inv]; exact Matrix.one_apply_eq i
    rw [Matrix.mul_apply, Finset.sum_eq_single i, hu.2, one_mul] at h1
    · exact h1
    · intro k _ hk
      rcases lt_or_gt_of_ne hk with hl | hl
      · rw [hu.1 hl, zero_mul]
      · rw [hb hl, mul_zero]
    · exact fun hn => absurd (Finset.mem_univ i) hn

def sd (u : x.G n) : x.K := ∑ i : Fin n, ∑ j : Fin n, if i.val + 1 = j.val then u.val i j else 0

theorem sd_one : sd (1 : x.G n) = 0 := by
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
  split_ifs with h
  · rw [Units.val_one]
    exact Matrix.one_apply_ne (fun h2 => by subst h2; omega)
  · rfl

theorem sd_mul {u v : x.G n} (hu : IsUpperUnitriangularLocal u) (hv : IsUpperUnitriangularLocal v) : sd (u * v) = sd u + sd v := by
  unfold sd
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs with h
  · have hne : i ≠ j := fun h2 => by subst h2; omega
    rw [Units.val_mul, Matrix.mul_apply, Fintype.sum_eq_add i j hne, hu.2, hv.2, one_mul, mul_one, add_comm]
    intro k hk
    rcases lt_or_gt_of_ne hk.1 with hl | hl
    · rw [hu.1 hl, zero_mul]
    · have : j < k := by
        rcases lt_or_gt_of_ne hk.2 with h3 | h3
        · exfalso; rw [Fin.lt_def] at h3 hl; omega
        · exact h3
      rw [hv.1 this, mul_zero]
  · rw [add_zero]

theorem conj_int (hn : 1 ≤ n) {t u : x.G n} (hu : IsUpperUnitriangularLocal u) (hz : t⁻¹ * u * t ∈ CenterMulIntegralPoints x n) :
    ∀ i j, ‖(t⁻¹ * u * t).val i j‖ ≤ 1 := by
  obtain ⟨z, k, hk, he⟩ := hz
  obtain ⟨k₀, rfl⟩ := mem_maximalCompact_iff_mem_integralGL.1 hk
  have hd : u.val.det = 1 := by
    rw [Matrix.det_of_isUpperTriangular hu.1]
    exact Finset.prod_eq_one fun i _ => hu.2 i
  have hv : (t⁻¹ * u * t).val = (z : x.K) • k₀.val.map (ιO x) := by
    rw [he, Units.val_mul, scalarMatrix_val_eq_smul, Matrix.smul_mul, Matrix.one_mul]
    rfl
  have hdet : (t⁻¹ * u * t).val.det = 1 := by
    rw [Units.val_mul, Units.val_mul, Matrix.det_mul, Matrix.det_mul, hd, mul_one, ← Matrix.det_mul, Units.inv_mul,
      Matrix.det_one]
  rw [hv, Matrix.det_smul, Fintype.card_fin, ← RingHom.mapMatrix_apply, ← RingHom.map_det] at hdet
  have hu1 : ‖ιO x k₀.val.det‖ = 1 := norm_unit (GeneralLinearGroup.det k₀)
  have hz1 : ‖(z : x.K)‖ = 1 := by
    have h2 := congrArg norm hdet
    rw [norm_mul, norm_pow, norm_one, hu1, mul_one] at h2
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by omega)).1 h2
  intro i j
  rw [hv, Matrix.smul_apply, smul_eq_mul, norm_mul, hz1, one_mul]
  exact norm_le_one_O _

end ArtinGaloisProofs.ContragredientWhittakerVector
