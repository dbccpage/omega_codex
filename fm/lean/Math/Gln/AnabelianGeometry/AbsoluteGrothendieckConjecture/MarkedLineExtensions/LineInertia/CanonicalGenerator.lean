import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedLineExtensions.LineInertia.InertiaElements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.PlaceStabilizer

namespace AbsoluteGrothendieck.LocalLinesDensityOne.LineInertia
open Polynomial AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch AbsoluteGrothendieck.CurveSurfaceGroup
noncomputable section
set_option synthInstance.maxHeartbeats 200000
variable {K : Type} [Field K] [CharZero K] {Ω : Type} [Field Ω] [Algebra K Ω] [Algebra (RatFunc K) Ω]
  [IsScalarTower K (RatFunc K) Ω] [IsAlgClosure (RatFunc K) Ω]

theorem exists_stabiliser_compatible_roots_uniformiser {O : ValuationSubring Ω} (hK : ∀ c : K, algebraMap K Ω c ∈ O)
    (hne : O.comap (algebraMap (RatFunc (AA K Ω)) Ω) ≠ ⊤) {u : RatFunc (AA K Ω)} (hu : IsUnif (pl O hK hne) u)
    {ζ : ℕ+ → Ω} (hζ : ∀ M : ℕ+, IsPrimitiveRoot (ζ M) (M : ℕ)) (hc : ∀ M N : ℕ+, ζ (M * N) ^ (N : ℕ) = ζ M) :
    ∃ γ : Ω ≃ₐ[RatFunc (AA K Ω)] Ω, (∀ z, z ∈ O ↔ γ z ∈ O) ∧
      ∀ (M : ℕ+) (r : Ω), r ^ (M : ℕ) = algebraMap (RatFunc (AA K Ω)) Ω u → γ r = ζ M * r := by
  classical
  have := ge_gal (K := K) (Ω := Ω)
  choose ζA hζA hζAp using fun M : ℕ+ ↦ ge_root_A (K := K) M.pos (hζ M)
  let ε : ℕ → AA K Ω := fun m ↦ ζA m.toPNat'
  have coe : ∀ m : ℕ, 0 < m → ((m.toPNat' : ℕ+) : ℕ) = m := fun m h ↦ by simp [Nat.toPNat'_coe, h]
  have hε : ∀ M : ℕ+, ε M = ζA M := fun M ↦ by simp only [ε, PNat.coe_toPNat']
  obtain ⟨ν, hν1, hν2⟩ := stab (k := AA K Ω) (F := RatFunc (AA K Ω)) Ω {m | 0 < m} ε O (pl O hK hne) u
    (fun E hE _ d hd ↦ Nat.pos_of_dvd_of_pos hd Module.finrank_pos)
    (fun m hm ↦ by
      have h := hζAp m.toPNat'
      rwa [coe m hm] at h)
    (fun m n hm hmn ↦ by
      have hm' : 0 < m := hm
      have hmn' : 0 < m * n := hmn
      have hn : 0 < n := Nat.pos_of_mul_pos_left hmn'
      have e : (m * n).toPNat' = m.toPNat' * n.toPNat' :=
        PNat.eq (by rw [PNat.mul_coe, coe _ hmn', coe _ hm', coe _ hn])
      show ζA (m * n).toPNat' ^ n = ζA m.toPNat'
      rw [e]
      apply (algebraMap (AA K Ω) Ω).injective
      rw [map_pow, hζA, hζA]
      have h := hc m.toPNat' n.toPNat'
      rwa [coe _ hn] at h)
    rfl hu
  have hstb : ∀ z, z ∈ O ↔ ν z ∈ O := (hν1 ν).1 (subset_closure (Subgroup.mem_zpowers ν))
  refine ⟨ν, hstb, fun M r hr ↦ ?_⟩
  have hr0 : r ≠ 0 := by
    rintro rfl
    rw [zero_pow M.pos.ne'] at hr
    exact ((_root_.map_ne_zero _).2 hu.1) hr.symm
  have hfix : (ν r) ^ (M : ℕ) = r ^ (M : ℕ) := by rw [← map_pow, hr, AlgEquiv.commutes]
  obtain ⟨ξ, -, hξ⟩ := exists_rootOfUnity_mul_of_pow_eq (k := AA K Ω) M.pos hr0 hfix
  have hv := hν2 r M (by rw [← map_pow, hr])
  rw [hξ, mul_div_cancel_right₀ _ hr0, hε, ← map_sub] at hv
  have hd : ξ - ζA M = 0 := by
    by_contra hd
    have hinv : (algebraMap (AA K Ω) Ω (ξ - ζA M))⁻¹ ∈ O := by rw [← map_inv₀]; exact ge_A_mem hK _
    exact ((valuation_lt_one_iff_inv_not_mem₃ O ((_root_.map_ne_zero _).2 hd)).1 hv) hinv
  rw [hξ, sub_eq_zero.1 hd, hζA]

theorem exists_inertia_compatible_roots_X_sub : ∀ (K : Type) [Field K] [CharZero K] (Ω : Type) [Field Ω] [Algebra K Ω] [Algebra (RatFunc K) Ω]
    [IsScalarTower K (RatFunc K) Ω] [IsAlgClosure (RatFunc K) Ω] (O : ValuationSubring Ω) (a : Ω) (ζ : ℕ+ → Ω),
    IsPlaceOverPoint K O a → (∀ M : ℕ+, IsPrimitiveRoot (ζ M) (M : ℕ)) → (∀ M N : ℕ+, ζ (M * N) ^ (N : ℕ) = ζ M) →
    ∃ ν : Ω ≃ₐ[RatFunc K] Ω, Ine K O ν ∧
      ∀ (M : ℕ+) (r : Ω), r ^ (M : ℕ) = algebraMap (RatFunc K) Ω RatFunc.X - a → ν r = ζ M * r := by
  intro K _ _ Ω _ _ _ _ _ O a ζ hO hζ hc
  obtain ⟨a', rfl, hne, -, hu⟩ := ge_at hO
  obtain ⟨γ, hγO, hγr⟩ := exists_stabiliser_compatible_roots_uniformiser hO.2.1 hne hu hζ hc
  exact ⟨iota K Ω γ, inertia_iota_of_stabilizes hγO, fun M r hr ↦ hγr M r (by rw [algebraMap_xm_eq_X_sub]; exact hr)⟩

theorem exists_inertia_compatible_roots_X_inv : ∀ (K : Type) [Field K] [CharZero K] (Ω : Type) [Field Ω] [Algebra K Ω] [Algebra (RatFunc K) Ω]
    [IsScalarTower K (RatFunc K) Ω] [IsAlgClosure (RatFunc K) Ω] (O : ValuationSubring Ω) (ζ : ℕ+ → Ω),
    ((∀ c : K, algebraMap K Ω c ∈ O) ∧ algebraMap (RatFunc K) Ω RatFunc.X ∉ O) →
    (∀ M : ℕ+, IsPrimitiveRoot (ζ M) (M : ℕ)) → (∀ M N : ℕ+, ζ (M * N) ^ (N : ℕ) = ζ M) →
    ∃ ν : Ω ≃ₐ[RatFunc K] Ω, Ine K O ν ∧
      ∀ (M : ℕ+) (r : Ω), r ^ (M : ℕ) = (algebraMap (RatFunc K) Ω RatFunc.X)⁻¹ → ν r = ζ M * r := by
  intro K _ _ Ω _ _ _ _ _ O ζ hO hζ hc
  obtain ⟨hne, hu⟩ := ge_inf hO.1 hO.2
  obtain ⟨γ, hγO, hγr⟩ := exists_stabiliser_compatible_roots_uniformiser hO.1 hne hu hζ hc
  exact ⟨iota K Ω γ, inertia_iota_of_stabilizes hγO, fun M r hr ↦ hγr M r (by rw [map_inv₀, ge_phi_X]; exact hr)⟩

end
end AbsoluteGrothendieck.LocalLinesDensityOne.LineInertia
