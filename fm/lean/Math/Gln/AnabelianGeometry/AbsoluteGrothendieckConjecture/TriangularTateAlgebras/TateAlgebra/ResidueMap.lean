import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TriangularTateAlgebras.IntermediateStatements

namespace AbsoluteGrothendieck.UltrametricPolydiscs

noncomputable section

variable {p : ℕ} [Fact p.Prime] {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K]

theorem nonempty_residueMap_of_norm_p_lt_one (hp : ‖(p : K)‖ < 1) : Nonempty (Red p K) := by
  classical
  let A : ValuationSubring K := (NormedField.valuation (K := K)).valuationSubring
  have memA : ∀ x : K, x ∈ A ↔ ‖x‖ ≤ 1 := fun x => by
    show NormedField.valuation x ≤ 1 ↔ _
    rw [NormedField.valuation_apply, ← NNReal.coe_le_coe, coe_nnnorm, NNReal.coe_one]
  have memM : ∀ x : A, x ∈ IsLocalRing.maximalIdeal A ↔ ‖(x : K)‖ < 1 := by
    intro x
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    constructor
    · intro hx
      by_contra hlt
      push Not at hlt
      have h1 : ‖(x : K)‖ = 1 := le_antisymm ((memA x).mp x.2) hlt
      have hx0 : (x : K) ≠ 0 := by intro h; rw [h, norm_zero] at h1; exact zero_ne_one h1
      apply hx
      have hy : (x : K)⁻¹ ∈ A := (memA _).mpr (by rw [norm_inv, h1, inv_one])
      refine isUnit_iff_exists_inv.mpr ⟨⟨(x : K)⁻¹, hy⟩, ?_⟩
      apply Subtype.ext
      show (x : K) * (x : K)⁻¹ = 1
      exact mul_inv_cancel₀ hx0
    · intro hlt hu
      obtain ⟨y, hy⟩ := hu.exists_right_inv
      have e : (x : K) * (y : K) = 1 := congrArg Subtype.val hy
      have e2 := congrArg norm e
      rw [norm_mul, norm_one] at e2
      have hy1 : ‖(y : K)‖ ≤ 1 := (memA y).mp y.2
      nlinarith [norm_nonneg (x : K), norm_nonneg (y : K)]
  let res : K → IsLocalRing.ResidueField A := fun x =>
    if h : ‖x‖ ≤ 1 then IsLocalRing.residue A ⟨x, (memA x).mpr h⟩ else 0
  have hres : ∀ (x : K) (h : ‖x‖ ≤ 1), res x = IsLocalRing.residue A ⟨x, (memA x).mpr h⟩ :=
    fun x h => dif_pos h
  have hchr : CharP (IsLocalRing.ResidueField A) p := by
    refine (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).mpr ?_
    rw [← map_natCast (IsLocalRing.residue A), IsLocalRing.residue_eq_zero_iff, memM]
    simpa using hp
  refine ⟨Red.mk (p := p) (K := K) (k := IsLocalRing.ResidueField A) (chr := hchr) res
    ?_ ?_ ?_ ?_ ?_⟩
  · intro x y hx hy
    rw [hres x hx, hres y hy, hres (x + y) ((IsUltrametricDist.norm_add_le_max x y).trans
      (max_le hx hy)), ← map_add]
    rfl
  · intro x y hx hy
    rw [hres x hx, hres y hy, hres (x * y) (by rw [norm_mul]; exact mul_le_one₀ hx (norm_nonneg _) hy),
      ← map_mul]
    rfl
  · rw [hres 1 (by simp), ← map_one (IsLocalRing.residue A)]
    rfl
  · intro x hx
    rw [hres x hx, IsLocalRing.residue_eq_zero_iff, memM]
  · intro c
    obtain ⟨a, ha⟩ := IsLocalRing.residue_surjective c
    refine ⟨(a : K), (memA _).mp a.2, ?_⟩
    rw [hres _ ((memA _).mp a.2)]
    exact ha

end

end AbsoluteGrothendieck.UltrametricPolydiscs
