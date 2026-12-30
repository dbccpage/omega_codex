import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.PeriodRings.TensorShapiro
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Periods.CanonicalTopology
import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.Embeddings
namespace ArtinSoluble.P.DeRhamPeriods₂
open PadicHodge
variable {p : ℕ} [hp : Fact p.Prime] {s g : Γ p} {f : ℕ} {τ : ZMod f}

theorem over_mul (h : Over f g 0) : Over f (s * g) τ ↔ Over f s τ :=
  forall₂_congr fun x hx => by simp [h x hx]

open Classical in
theorem component_idempotent (f0 : 0 < f) : cp s (idem p f τ) = if Over f s τ then 1 else 0 := by
  have q1 := Nat.one_lt_pow f0.ne' hp.1.one_lt
  have n0 : NeZero (p ^ f - 1) := ⟨by omega⟩
  have R : ∀ {R : Type} [CommRing R] [IsDomain R] {x : R}, x ≠ 0 → (x ^ p ^ f = x ↔ x ^ (p ^ f - 1) = 1) := fun h => by
    rw [← pow_sub_one_mul (NeZero.ne _), mul_eq_right₀ h]
  obtain ⟨ξ, hξ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (Qp p) (p ^ f - 1)
  have ξ0 := hξ.ne_zero n0.1
  obtain ⟨y, y1, e⟩ := C.Rec.ReciprocityPeriods.fD_digit_eq_teichmuller f0 ((R ξ0).2 hξ.1)
  have u : ∀ i : ℕ, ((y ^ i).untilt : ℂ_[p]) = (ξ ^ i : Qp p) := fun i => by
    rw [← theta_teichmuller_eq_untilt₂, ← PadicHodge.G.thetaBdR_ainfToBdRPlus, ← PadicHodge.G.thetaBdR_algClosureToBdRPlus, map_pow (PadicHodge.G.fD p), e, ← map_pow]; simp only [tm, map_pow]
  have hy : IsPrimitiveRoot y (p ^ f - 1) :=
    ⟨(R fun z => ξ0 (coe_inj (by simpa [z, untilt_zero] using (u 1).symm))).1 y1, fun l h => hξ.2 l (coe_inj (by rw [← u, h, map_one]; rfl))⟩
  have : cp s (idem p f τ) = al (((p : Qp p) ^ f - 1)⁻¹ * ∑ i ∈ Finset.range (p ^ f - 1), (s ξ / ξ ^ p ^ τ.val) ^ i) := by
    rw [idem, ← finsum_mem_eq_of_bijOn (s := (Finset.range (p ^ f - 1) : Set ℕ)) (fun i => (ξ ^ i, y ^ i)) ?_ fun _ _ => rfl,
      finsum_mem_coe_finset, component_smul, map_mul, map_sum, map_sum]
    · refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
      have : aD p (tm (y ^ i)) = PadicHodge.G.fD p (ξ ^ i) := by simp only [tm, map_pow, e]
      rw [component_tmul]
      change _ * σD s (PadicHodge.W.dD p (aD p (tm (y ^ i)))) = _
      rw [this, dD_fD_eq_al, galois_al, ← map_mul, map_pow s, div_pow, pow_right_comm, inv_mul_eq_div]
    · refine ⟨fun i _ => ⟨by simp [pow_right_comm y i, hy.1], u i⟩, fun i hi j hj h => hξ.injOn_pow hi hj congr($h.1), fun ⟨a, x⟩ ⟨h, k⟩ => ?_⟩
      obtain ⟨i, l, rfl⟩ := hy.eq_pow_of_pow_eq_one (ξ := x) h
      exact ⟨i, by simpa using l, Prod.ext (coe_inj ((u i).symm.trans k)) rfl⟩
  rw [this]
  split_ifs with h
  · have : (p : Qp p) ^ f - 1 ≠ 0 := sub_ne_zero.2 (mod_cast q1.ne')
    rw [h ξ ((R ξ0).2 hξ.1), div_self (pow_ne_zero _ ξ0), ← map_one al]
    exact congrArg _ (by simp [Nat.cast_sub q1.le, this])
  · rw [geom_sum_eq fun e => h fun x hx => ?_, div_pow, ← map_pow, pow_right_comm ξ, hξ.1]; · simp
    by_cases x0 : x = 0
    · simp [x0, hp.1.ne_zero]
    obtain ⟨i, -, rfl⟩ := hξ.eq_pow_of_pow_eq_one ((R x0).1 hx)
    rw [map_pow, eq_of_div_eq_one e, pow_right_comm]

end ArtinSoluble.P.DeRhamPeriods₂
