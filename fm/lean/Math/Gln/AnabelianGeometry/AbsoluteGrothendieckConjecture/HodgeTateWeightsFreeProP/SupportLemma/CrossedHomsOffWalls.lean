import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.SupportLemma.Characters
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.FreeProPGroups.FreeBases
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.RankOne.Statement

namespace AbsoluteGrothendieck.FreeProPHodgeTateWeights

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt Filter Topology

noncomputable section

variable (p : ℕ) [Fact p.Prime]

section

variable {F : Type} [Group F] [TopologicalSpace F]

theorem crossedHomSubmodule_map_mul {V : Subgroup F} {ψ : V →* ℂ_[p]ˣ} {φ : V → ℂ_[p]} (h : φ ∈ crossedHomSubmodule p V ψ)
    (u v : V) : φ (u * v) = φ u + (ψ u : ℂ_[p]) * φ v := h.2 u v

theorem crossedHom_subgroup_map_one {V : Subgroup F} {ψ : V →* ℂ_[p]ˣ} {φ : V → ℂ_[p]} (h : φ ∈ crossedHomSubmodule p V ψ) :
    φ 1 = 0 := by
  have := crossedHomSubmodule_map_mul p h 1 1
  rw [mul_one, map_one, Units.val_one, one_mul] at this
  linear_combination -this

theorem crossedHomSubmodule_map_inv {V : Subgroup F} {ψ : V →* ℂ_[p]ˣ} {φ : V → ℂ_[p]} (h : φ ∈ crossedHomSubmodule p V ψ)
    (u : V) : φ u⁻¹ = -(ψ u : ℂ_[p])⁻¹ * φ u := by
  have h1 := crossedHomSubmodule_map_mul p h u u⁻¹
  rw [mul_inv_cancel, crossedHom_subgroup_map_one p h] at h1
  have hne : (ψ u : ℂ_[p]) ≠ 0 := (ψ u).ne_zero
  field_simp
  linear_combination -h1

theorem crossedHom_commutator_of_eq_zero {V : Subgroup F} {ψ : V →* ℂ_[p]ˣ} {φ : V → ℂ_[p]} (h : φ ∈ crossedHomSubmodule p V ψ)
    (a b : V) (hb : φ b = 0) : φ (a * b * a⁻¹ * b⁻¹) = φ a * (1 - (ψ b : ℂ_[p])) := by
  rw [crossedHomSubmodule_map_mul p h, crossedHomSubmodule_map_mul p h, crossedHomSubmodule_map_mul p h, crossedHomSubmodule_map_inv p h, crossedHomSubmodule_map_inv p h b, hb]
  have hne : (ψ a : ℂ_[p]) ≠ 0 := (ψ a).ne_zero
  simp only [map_mul, Units.val_mul]
  field_simp
  ring

end

section

variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
  [T2Space F] [TotallyDisconnectedSpace F] {x y : F}

theorem normalisedCrossedHom_ex (hp2 : p ≠ 2) (m : ℕ) (hF : isFreeProPOnPair p F x y)
    (δ : F →* Multiplicative ℤ_[p]) (hδ : Continuous δ) (s : ZMod (p ^ m)) :
    ∃ φ : (⊤ : Subgroup F) → ℂ_[p], φ ∈ crossedHomSubmodule p ⊤ (scaledAddCharOnTop p hp2 m δ s) ∧
      φ (toTopSubgroup x) = 1 ∧ φ (toTopSubgroup y) = 0 := by
  obtain ⟨φ, hφ, hφg⟩ := AbsoluteGrothendieck.FreeProPHodgeTateWeights.RootsOfUnityAffineGroup₂.cross_exists (isFreeProPBasis_top_pair p x y hF)
    (scaledAddCharOnTop p hp2 m δ s) (scaledAddCharOnTop_isChar p hp2 m δ hδ s) ![1, 0]
  exact ⟨φ, hφ, hφg 0, hφg 1⟩

def normalisedCrossedHom (hp2 : p ≠ 2) (m : ℕ) (hF : isFreeProPOnPair p F x y) (δ : F →* Multiplicative ℤ_[p])
    (hδ : Continuous δ) (s : ZMod (p ^ m)) : (⊤ : Subgroup F) → ℂ_[p] :=
  Classical.choose (normalisedCrossedHom_ex p hp2 m hF δ hδ s)

theorem normalisedCrossedHom_spec (hp2 : p ≠ 2) (m : ℕ) (hF : isFreeProPOnPair p F x y)
    (δ : F →* Multiplicative ℤ_[p]) (hδ : Continuous δ) (s : ZMod (p ^ m)) :
    normalisedCrossedHom p hp2 m hF δ hδ s ∈ crossedHomSubmodule p ⊤ (scaledAddCharOnTop p hp2 m δ s) ∧
      normalisedCrossedHom p hp2 m hF δ hδ s (toTopSubgroup x) = 1 ∧
      normalisedCrossedHom p hp2 m hF δ hδ s (toTopSubgroup y) = 0 :=
  Classical.choose_spec (normalisedCrossedHom_ex p hp2 m hF δ hδ s)

def generatorCommutator (x y : F) : F := x * y * x⁻¹ * y⁻¹

theorem generatorCommutator_top (x y : F) :
    toTopSubgroup (generatorCommutator x y) = toTopSubgroup x * toTopSubgroup y * (toTopSubgroup x)⁻¹ * (toTopSubgroup y)⁻¹ := rfl

theorem generatorCommutator_ker (δ : F →* Multiplicative ℤ_[p]) (m : ℕ) : generatorCommutator x y ∈ kerModPPow p δ m := by
  rw [mem_kerModPPow_iff]
  simp only [generatorCommutator, map_mul, map_inv, toAdd_mul, toAdd_inv]
  abel

theorem normalisedCrossedHom_v0 (hp2 : p ≠ 2) (m : ℕ) (hF : isFreeProPOnPair p F x y)
    (δ : F →* Multiplicative ℤ_[p]) (hδ : Continuous δ) (s : ZMod (p ^ m)) :
    normalisedCrossedHom p hp2 m hF δ hδ s (toTopSubgroup (generatorCommutator x y)) =
      1 - (scaledAddCharOnTop p hp2 m δ s (toTopSubgroup y) : ℂ_[p]) := by
  obtain ⟨h, hx, hy⟩ := normalisedCrossedHom_spec p hp2 m hF δ hδ s
  rw [generatorCommutator_top, crossedHom_commutator_of_eq_zero p h _ _ hy, hx, one_mul]

theorem not_pow_two_mul_dvd_mul {n u w : ℕ} (hu : ¬ p ^ n ∣ u) (hw : ¬ p ^ n ∣ w) :
    ¬ p ^ (2 * n) ∣ u * w := by
  have hu0 : u ≠ 0 := by rintro rfl; exact hu (dvd_zero _)
  have hw0 : w ≠ 0 := by rintro rfl; exact hw (dvd_zero _)
  rw [padicValNat_dvd_iff_le hu0, not_le] at hu
  rw [padicValNat_dvd_iff_le hw0, not_le] at hw
  rw [padicValNat_dvd_iff_le (mul_ne_zero hu0 hw0), padicValNat.mul hu0 hw0, not_le]
  omega

theorem not_dvd_val {n m : ℕ} (hnm : n ≤ m) (z : ℤ_[p]) (hz : ¬ (p : ℤ_[p]) ^ n ∣ z) :
    ¬ p ^ n ∣ (PadicInt.toZModPow m z).val := by
  intro h
  apply hz
  have h1 : (p : ℤ_[p]) ^ m ∣ z - (((PadicInt.toZModPow m z).val : ℕ) : ℤ_[p]) := by
    have hk : z - (((PadicInt.toZModPow m z).val : ℕ) : ℤ_[p]) ∈
        RingHom.ker (PadicInt.toZModPow (p := p) m) := by
      rw [RingHom.mem_ker, map_sub, map_natCast, ZMod.natCast_zmod_val, sub_self]
    rw [PadicInt.ker_toZModPow, Ideal.mem_span_singleton] at hk
    exact hk
  have h2 : (p : ℤ_[p]) ^ n ∣ (((PadicInt.toZModPow m z).val : ℕ) : ℤ_[p]) := by
    obtain ⟨k, hk⟩ := h
    rw [hk]; push_cast; exact dvd_mul_right _ _
  have h3 : (p : ℤ_[p]) ^ n ∣ (p : ℤ_[p]) ^ m := pow_dvd_pow _ hnm
  have := dvd_add (h3.trans h1) h2
  rwa [sub_add_cancel] at this

theorem scaledAddCharOnTop_ne_one (hp2 : p ≠ 2) {n : ℕ} (hn : 1 ≤ n) (δ : F →* Multiplicative ℤ_[p])
    (s : ZMod (p ^ (2 * n))) (hs : ¬ p ^ n ∣ s.val) (g : F)
    (hg : ¬ (p : ℤ_[p]) ^ n ∣ Multiplicative.toAdd (δ g)) :
    scaledAddCharOnTop p hp2 (2 * n) δ s (toTopSubgroup g) ≠ 1 := by
  intro h
  have h1 := congrArg (fun u : ℂ_[p]ˣ => (u : ℂ_[p])) h
  simp only [scaledAddCharOnTop_apply, Units.val_one] at h1
  rw [primitiveRootAddChar_eq_one p hp2 (by omega)] at h1
  set t := Multiplicative.toAdd (homModPrimePow p δ (2 * n) (toTopSubgroup g : F)) with ht
  have htv : ¬ p ^ n ∣ t.val := not_dvd_val p (by omega) _ hg
  have e : s * t = ((s.val * t.val : ℕ) : ZMod (p ^ (2 * n))) := by
    push_cast; rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  rw [e, ZMod.natCast_eq_zero_iff] at h1
  exact not_pow_two_mul_dvd_mul p hs htv h1

end

end

end AbsoluteGrothendieck.FreeProPHodgeTateWeights
