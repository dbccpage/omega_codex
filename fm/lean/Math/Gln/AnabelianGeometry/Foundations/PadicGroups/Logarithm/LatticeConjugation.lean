import Gln.AnabelianGeometry.Foundations.PadicGroups.Logarithm.PrimePowerCongruence

noncomputable section

namespace PadicSections
namespace G
namespace Hzk
namespace PadicLogLattice

open PadicDivisibilityPowers

variable {p : ℕ} [hp : Fact p.Prime] {AA : Type} [Ring AA] [Algebra ℤ_[p] AA]

theorem tmin {f g : ℕ → ℕ} (hf : Filter.Tendsto f Filter.atTop Filter.atTop)
    (hg : Filter.Tendsto g Filter.atTop Filter.atTop) :
    Filter.Tendsto (fun x => min (f x) (g x)) Filter.atTop Filter.atTop :=
  Filter.tendsto_atTop.2 (fun b => ((Filter.tendsto_atTop.1 hf b).and
    (Filter.tendsto_atTop.1 hg b)).mono (fun _ hx => le_min hx.1 hx.2))

theorem gm1 {m c : ℕ} {g X : AA} (h : IsDivisibleByPrimePow p (m + c) (g - 1 - ((p : ℤ_[p]) ^ m) • X)) :
    IsDivisibleByPrimePow p m (g - 1) := by
  have e : g - 1 = (g - 1 - ((p : ℤ_[p]) ^ m) • X) + ((p : ℤ_[p]) ^ m) • X := by abel
  rw [e]; exact pDiv_add (pDiv_of_le (by first | omega | (dsimp only; omega)) h) (pDiv_pow_smul_self m X)

theorem zero_mem (Ga : Subgroup AAˣ) : (0 : AA) ∈ LL p Ga :=
  ⟨fun _ => 1, fun m => m, fun _ => Ga.one_mem, Filter.tendsto_id,
    fun m => by simp only [Units.val_one, sub_self, smul_zero]; exact pDiv_zero _⟩

theorem add_mem {Ga : Subgroup AAˣ} {X Y : AA} (hX : X ∈ LL p Ga) (hY : Y ∈ LL p Ga) :
    X + Y ∈ LL p Ga := by
  obtain ⟨g, c, hg, hc, hgX⟩ := hX
  obtain ⟨h, d, hh, hd, hhY⟩ := hY
  refine ⟨fun m => g m * h m, fun m => min m (min (c m) (d m)), fun m => Ga.mul_mem (hg m) (hh m),
    tmin Filter.tendsto_id (tmin hc hd), fun m => ?_⟩
  have e : ((g m * h m : AAˣ) : AA) - 1 - ((p : ℤ_[p]) ^ m) • (X + Y) =
      ((g m : AA) - 1) * ((h m : AA) - 1) + ((g m : AA) - 1 - ((p : ℤ_[p]) ^ m) • X) +
        ((h m : AA) - 1 - ((p : ℤ_[p]) ^ m) • Y) := by
    rw [Units.val_mul, smul_add]; noncomm_ring
  rw [e]
  refine pDiv_add (pDiv_add ?_ ?_) ?_
  · exact pDiv_of_le (by first | omega | (dsimp only; omega)) (pDiv_mul (gm1 (hgX m)) (gm1 (hhY m)))
  · exact pDiv_of_le (by first | omega | (dsimp only; omega)) (hgX m)
  · exact pDiv_of_le (by first | omega | (dsimp only; omega)) (hhY m)

theorem smul_mem {Ga : Subgroup AAˣ} (a : ℤ_[p]) {X : AA} (hX : X ∈ LL p Ga) :
    a • X ∈ LL p Ga := by
  obtain ⟨g, c, hg, hc, hgX⟩ := hX
  refine ⟨fun m => g m ^ PadicInt.appr a m, fun m => min m (c m),
    fun m => Ga.pow_mem (hg m) _, tmin Filter.tendsto_id hc, fun m => ?_⟩
  set n := PadicInt.appr a m
  obtain ⟨t, ht⟩ := Ideal.mem_span_singleton.1 (PadicInt.appr_spec m a)
  obtain ⟨Q, hQ⟩ := pow_sq_form ((g m : AA) - 1) n
  rw [show (1 : AA) + ((g m : AA) - 1) = (g m : AA) by abel] at hQ
  have ha' : a = (n : ℤ_[p]) + (p : ℤ_[p]) ^ m * t := by rw [← ht]; ring
  have e : ((g m ^ n : AAˣ) : AA) - 1 - ((p : ℤ_[p]) ^ m) • (a • X) =
      ((g m : AA) - 1) * ((g m : AA) - 1) * Q +
        (n : ℤ_[p]) • ((g m : AA) - 1 - ((p : ℤ_[p]) ^ m) • X) -
        ((p : ℤ_[p]) ^ m) • (((p : ℤ_[p]) ^ m * t) • X) := by
    rw [← hQ, Units.val_pow_eq_pow_val, ha', add_smul, smul_add, smul_sub,
      smul_comm ((p : ℤ_[p]) ^ m) (n : ℤ_[p]) X, ← smul_cast (p := p)]
    abel
  rw [e]
  refine pDiv_sub (pDiv_add ?_ ?_) ?_
  · have := gm1 (hgX m)
    exact pDiv_of_le (by first | omega | (dsimp only; omega)) (pDiv_mul_right (pDiv_mul this this) Q)
  · exact pDiv_of_le (by first | omega | (dsimp only; omega)) (pDiv_smul _ (hgX m))
  · exact pDiv_of_le (by first | omega | (dsimp only; omega)) (pDiv_add_pow_smul (k := m) m (by rw [mul_smul]; exact pDiv_pow_smul_self m _))

theorem conj_mem {Ga : Subgroup AAˣ} (u : AAˣ) (hu : ∀ g ∈ Ga, u * g * u⁻¹ ∈ Ga) {X : AA}
    (hX : X ∈ LL p Ga) : (u : AA) * X * (↑u⁻¹ : AA) ∈ LL p Ga := by
  obtain ⟨g, c, hg, hc, hgX⟩ := hX
  refine ⟨fun m => u * g m * u⁻¹, c, fun m => hu _ (hg m), hc, fun m => ?_⟩
  have e : ((u * g m * u⁻¹ : AAˣ) : AA) - 1 - ((p : ℤ_[p]) ^ m) • ((u : AA) * X * (↑u⁻¹ : AA)) =
      (u : AA) * ((g m : AA) - 1 - ((p : ℤ_[p]) ^ m) • X) * (↑u⁻¹ : AA) := by
    have h1 : (u : AA) * (↑u⁻¹ : AA) = 1 := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    rw [Units.val_mul, Units.val_mul, mul_sub, sub_mul, mul_sub, sub_mul, mul_one, h1,
      mul_smul_comm, smul_mul_assoc]
  rw [e]; exact pDiv_mul_right (pDiv_mul_left _ (hgX m)) _

end PadicLogLattice
end Hzk
end G
end PadicSections
