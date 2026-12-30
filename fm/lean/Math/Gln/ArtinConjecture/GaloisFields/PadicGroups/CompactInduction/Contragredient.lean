import Gln.ArtinConjecture.GaloisFields.PadicGroups.CompactInduction.InvariantPairing
import Gln.ArtinConjecture.GaloisFields.PadicGroups.WhittakerPeriods.CosetVector
import Gln.ArtinConjecture.GaloisFields.PadicGroups.CompactInduction.IsotypicProjector
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.ContragredientInducingRep
open LocalCorrespondence LocalCorrespondence.LF ArtinGalois.EllipticWhittakerLocal ArtinGaloisProofs.a5_e1b

variable {x : LocalCorrespondence.LF} {n : ℕ}

theorem charpoly_neg_irr {R : Type} [CommRing R] {m : ℕ} {M : Matrix (Fin m) (Fin m) R}
    (h : Irreducible M.charpoly) : Irreducible (-M).charpoly := by
  have h1 : Irreducible (Polynomial.algEquivAevalNegX (R := R) M.charpoly) :=
    (MulEquiv.irreducible_iff (Polynomial.algEquivAevalNegX (R := R))).2 h
  have h2 : Polynomial.algEquivAevalNegX (R := R) M.charpoly = (-1) ^ m * (-M).charpoly := by
    rw [Matrix.charpoly, AlgEquiv.map_det]
    have : (Polynomial.algEquivAevalNegX (R := R)).mapMatrix M.charmatrix = -(-M).charmatrix := by
      ext i j : 1
      by_cases hij : i = j
      · subst hij
        simp [AlgEquiv.mapMatrix_apply, Matrix.charmatrix_apply_eq]
        ring
      · simp [AlgEquiv.mapMatrix_apply, Matrix.charmatrix_apply_ne, hij]
    rw [this, Matrix.det_neg, Fintype.card_fin, Matrix.charpoly]
  rw [h2] at h1
  exact (irreducible_isUnit_mul ((isUnit_one.neg).pow m)).1 h1

def dual (L : Lam x n) : Lam x n where
  V := Module.Dual ℂ L.V
  ρ g := (L.ρ g⁻¹).dualMap
  one := by rw [inv_one, L.one, LinearMap.dualMap_id]
  mul g hg h hh := by
    rw [_root_.mul_inv_rev, L.mul _ (centreCompact_inv_mem hh) _ (centreCompact_inv_mem hg), LinearMap.dualMap_comp_dualMap]
  smooth := by
    obtain ⟨ϖ, m, h, r⟩ := L.smooth
    refine ⟨ϖ, m + 1, h, fun X g hX => ?_⟩
    obtain ⟨Y, hY⟩ := inv_mem (s := Kg h (m + 1) (by omega)) (show g ∈ Kg h (m + 1) (by omega) from ⟨X, hX⟩)
    rw [r _ g⁻¹ (inKm_pow_smul_of_le h (Nat.le_succ m) hY), LinearMap.dualMap_id]
  nontriv := by
    have := L.nontriv
    obtain ⟨a, ha⟩ := exists_ne (0 : L.V)
    by_contra hN
    rw [not_nontrivial_iff_subsingleton] at hN
    exact ha ((Module.forall_dual_apply_eq_zero_iff ℂ a).1 fun φ => by rw [Subsingleton.elim φ 0]; rfl)
  irr S hS := by
    have hU : ∀ g ∈ CenterMulIntegralPoints x n, ∀ a ∈ S.dualCoannihilator, L.ρ g a ∈ S.dualCoannihilator := by
      intro g hg a ha
      rw [Submodule.mem_dualCoannihilator] at ha ⊢
      intro φ hφ
      have h1 := hS g⁻¹ (centreCompact_inv_mem hg) φ hφ
      rw [inv_inv] at h1
      exact ha _ h1
    have e := Subspace.dualCoannihilator_dualAnnihilator_eq (W := S)
    rcases L.irr _ hU with h | h
    · right; rw [← e, h]; exact Submodule.dualAnnihilator_bot
    · left; rw [← e, h]; exact Submodule.dualAnnihilator_top

theorem dual_set (L : Lam x n) : cIndSet (dual L) = cIndDSet L := rfl

theorem thetaChar_one {ϖ : x.Kˣ} (h : RamanujanSelberg.Unif x.v ϖ) {e : ℕ} (he : 2 ≤ e) (ψ₀ : AddChar (ArtinGalois.EllipticPrimeRank.LocalResidueField₂ x) ℂ)
    (β : Matrix (Fin n) (Fin n) (ArtinGalois.EllipticPrimeRank.LocalResidueField₂ x)) : thG ϖ e ψ₀ β (1 : x.G n) = 1 := by
  have h1 : (1 : x.G n) ∈ (LevelCongruenceSet₂ ϖ (e - 1) : Set (x.G n)) := one_mem (Kg h (e - 1) (by omega))
  have h2 := levelCharacter_mul h he ψ₀ β h1 h1
  rw [one_mul] at h2
  exact (mul_eq_left₀ (levelCharacter_ne_zero ϖ e ψ₀ β (1 : x.G n))).1 h2.symm

theorem thetaChar_neg_mul {ϖ : x.Kˣ} {e : ℕ} (ψ₀ : AddChar (ArtinGalois.EllipticPrimeRank.LocalResidueField₂ x) ℂ)
    (β : Matrix (Fin n) (Fin n) (ArtinGalois.EllipticPrimeRank.LocalResidueField₂ x)) {g : x.G n} (hg : g ∈ (LevelCongruenceSet₂ ϖ (e - 1) : Set (x.G n))) :
    thG ϖ e ψ₀ (-β) g * thG ϖ e ψ₀ β g = 1 := by
  obtain ⟨X, hX⟩ := hg
  rw [levelCharacter_eq hX, levelCharacter_eq hX]
  unfold thetaV
  rw [← AddChar.map_add_eq_mul, Matrix.neg_mul, Matrix.trace_neg, neg_add_cancel, AddChar.map_zero_eq_one]

theorem dual_has (L : Lam x n) {ϖ : x.Kˣ} (h : RamanujanSelberg.Unif x.v ϖ) {e : ℕ} (he : 2 ≤ e)
    (ψ₀ : AddChar (ArtinGalois.EllipticPrimeRank.LocalResidueField₂ x) ℂ) {β : Matrix (Fin n) (Fin n) (ArtinGalois.EllipticPrimeRank.LocalResidueField₂ x)} (hβ : Irreducible β.charpoly)
    (hL : L.Has e ϖ ψ₀ β) : (dual L).Has e ϖ ψ₀ (-β) := by
  obtain ⟨a₀, ha₀, hev⟩ := id hL
  obtain ⟨P, hP⟩ : ∃ P : Module.Dual ℂ L.V, P a₀ ≠ 0 := by
    by_contra hN
    push Not at hN
    exact ha₀ ((Module.forall_dual_apply_eq_zero_iff ℂ a₀).1 hN)
  let φ : x.G n → Module.Dual ℂ L.V := fun g => if g ∈ CenterMulIntegralPoints x n then P.comp (L.ρ g⁻¹) else 0
  have hφ : ∀ k ∈ (LevelCongruenceSet₂ ϖ e : Set (x.G n)), ∀ g, φ (g * k) = φ g := by
    intro k hk g
    obtain ⟨X, hX⟩ := id hk
    have hkz : k ∈ CenterMulIntegralPoints x n := mem_ZK_of_inKm h (by omega) hX
    obtain ⟨Y, hY⟩ := inv_mem (s := Kg h e (by omega)) hk
    show (if g * k ∈ CenterMulIntegralPoints x n then P.comp (L.ρ (g * k)⁻¹) else 0) = if g ∈ CenterMulIntegralPoints x n then P.comp (L.ρ g⁻¹) else 0
    by_cases hg : g ∈ CenterMulIntegralPoints x n
    · rw [if_pos (centreCompact_mul_mem hg hkz), if_pos hg, _root_.mul_inv_rev, L.mul _ (centreCompact_inv_mem hkz) _ (centreCompact_inv_mem hg),
        ArtinGaloisProofs.ContragredientWhittakerVector.levelSubgroup_acts_trivially L h he ψ₀ hβ hL hY, LinearMap.id_comp]
    · rw [if_neg hg, if_neg fun h2 => hg (by simpa using centreCompact_mul_mem h2 (centreCompact_inv_mem hkz))]
  have hkey := fun (u : x.G n) (hu : u ∈ (LevelCongruenceSet₂ ϖ (e - 1) : Set (x.G n))) =>
    Pr_isotypic_of_mem_levelSubgroup h he le_rfl ψ₀ (-β) φ hφ hu 1
  set Q := (fin_quot h (n := n) (by omega : 1 ≤ e - 1) (by omega : 1 ≤ e)).toFinset with hQ
  have hmem : ∀ q ∈ Q, q.out ∈ (LevelCongruenceSet₂ ϖ (e - 1) : Set (x.G n)) := fun q hq =>
    out_mem h (by omega) (by omega) (by omega) ((Set.Finite.mem_toFinset _).1 hq)
  have hz : ∀ q ∈ Q, q.out ∈ CenterMulIntegralPoints x n := fun q hq => by
    obtain ⟨X, hX⟩ := hmem q hq
    exact mem_ZK_of_inKm h (by omega) hX
  have hval : ∀ u ∈ CenterMulIntegralPoints x n, UnnormalisedIsotypicProjector ϖ e ψ₀ (-β) Q φ u = (UnnormalisedIsotypicProjector ϖ e ψ₀ (-β) Q φ 1).comp (L.ρ u⁻¹) := by
    intro u hu
    refine LinearMap.ext fun v => ?_
    simp only [UnnormalisedIsotypicProjector, one_mul, LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.smul_apply]
    refine Finset.sum_congr rfl fun q hq => ?_
    simp only [φ, if_pos (centreCompact_mul_mem hu (hz q hq)), if_pos (hz q hq), _root_.mul_inv_rev, LinearMap.comp_apply,
      rho_mul L (centreCompact_inv_mem (hz q hq)) (centreCompact_inv_mem hu)]
  refine ⟨UnnormalisedIsotypicProjector ϖ e ψ₀ (-β) Q φ 1, fun h0 => ?_, fun X u hu => ?_⟩
  · have h1 : ∀ q ∈ Q, ((thG ϖ e ψ₀ (-β) q.out)⁻¹ • φ (1 * q.out)) a₀ = P a₀ := by
      intro q hq
      have hi : (q.out)⁻¹ ∈ (LevelCongruenceSet₂ ϖ (e - 1) : Set (x.G n)) := inv_mem (s := Kg h (e - 1) (by omega)) (hmem q hq)
      have h2 := levelCharacter_mul h he ψ₀ β hi (hmem q hq)
      rw [inv_mul_cancel, thetaChar_one h he] at h2
      have h3 := thetaChar_neg_mul ψ₀ β (hmem q hq)
      have h4 : thG ϖ e ψ₀ β (q.out)⁻¹ = thG ϖ e ψ₀ (-β) q.out := by
        calc thG ϖ e ψ₀ β (q.out)⁻¹
            = thG ϖ e ψ₀ β (q.out)⁻¹ * (thG ϖ e ψ₀ (-β) q.out * thG ϖ e ψ₀ β q.out) := by rw [h3, mul_one]
          _ = (thG ϖ e ψ₀ β (q.out)⁻¹ * thG ϖ e ψ₀ β q.out) * thG ϖ e ψ₀ (-β) q.out := by ring
          _ = _ := by rw [← h2, one_mul]
      obtain ⟨Y, hY⟩ := hi
      simp only [φ, one_mul, if_pos (hz q hq), LinearMap.smul_apply, LinearMap.comp_apply, hev Y _ hY, map_smul]
      rw [← levelCharacter_eq hY, h4, smul_smul, inv_mul_cancel₀ (levelCharacter_ne_zero ϖ e ψ₀ (-β) q.out), one_smul]
    have h0' : (∑ q ∈ Q, (thG ϖ e ψ₀ (-β) q.out)⁻¹ • φ (1 * q.out) : Module.Dual ℂ L.V) = 0 := h0
    have h5 := LinearMap.congr_fun h0' a₀
    rw [LinearMap.sum_apply] at h5
    rw [Finset.sum_congr rfl h1] at h5
    have h6 : (0 : Module.Dual ℂ L.V) a₀ = 0 := rfl
    rw [Finset.sum_const] at h5
    have hne : Q.card ≠ 0 := by
      refine Finset.card_ne_zero.2 ⟨QuotientGroup.mk 1, (Set.Finite.mem_toFinset _).2 ⟨1, ?_, rfl⟩⟩
      exact one_mem (Kg h (e - 1) (by omega))
    exact (smul_ne_zero hne hP) (h5.trans h6)
  · have hu' : u ∈ (LevelCongruenceSet₂ ϖ (e - 1) : Set (x.G n)) := ⟨X, hu⟩
    have h1 := hkey u hu'
    rw [one_mul, hval u (mem_ZK_of_inKm h (by omega) hu), levelCharacter_eq hu] at h1
    exact h1

end ArtinGaloisProofs.ContragredientInducingRep
