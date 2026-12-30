import Gln.ForMathlib.NumberTheory.NumberField.ResidueField

noncomputable section
namespace AlgebraicNumberTheory
open NumberField IsDedekindDomain
open scoped Classical Pointwise

set_option linter.unusedSectionVars false

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

theorem inertiaDeg_dvd_of_forall_pow_eq (w : NonzeroPrime L) (k : ℕ)
    (h : ∀ x : 𝓞 L ⧸ w.asIdeal, x ^ (Ideal.absNorm (w.under (𝓞 K)).asIdeal ^ k) = x) : w.asIdeal.inertiaDeg (𝓞 K) ∣ k := by
  have hf : 0 < w.asIdeal.inertiaDeg (𝓞 K) := Ideal.inertiaDeg_pos _ _
  have h1 : ∀ (m : ℕ) (x : 𝓞 L ⧸ w.asIdeal), x ^ (Ideal.absNorm w.asIdeal ^ m) = x := by
    intro m x
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ, pow_mul, ih, pow_absNorm_eq_self]
  by_contra hd
  have hr : 0 < k % w.asIdeal.inertiaDeg (𝓞 K) := Nat.pos_of_ne_zero fun h0 => hd (Nat.dvd_of_mod_eq_zero h0)
  refine absurd (inertiaDeg_le_of_forall_pow_eq w _ hr fun x => ?_) (not_le.mpr (Nat.mod_lt _ hf))
  have := h x
  rwa [← Nat.div_add_mod k (w.asIdeal.inertiaDeg (𝓞 K)), pow_add, pow_mul, pow_mul (Ideal.absNorm _), Ideal.absNorm_pow_inertiaDeg, h1] at this

def IsFrobeniusPowerAt (j : ℕ) (w : NonzeroPrime L) (g : Gal(L/K)) : Prop :=
  ∀ x : 𝓞 L, Ideal.Quotient.mk w.asIdeal (g • x) = Ideal.Quotient.mk w.asIdeal x ^ (Ideal.absNorm (w.under (𝓞 K)).asIdeal ^ j)

theorem isFrobeniusPowerAt_one_iff (w : NonzeroPrime L) (g : Gal(L/K)) : IsFrobeniusPowerAt 1 w g ↔ IsArithFrobAt (𝓞 K) g w.asIdeal := by
  refine forall_congr' fun x => ?_
  rw [pow_one, ← map_pow, Ideal.Quotient.eq]
  rfl

theorem isFrobeniusPowerAt_zero_iff (w : NonzeroPrime L) (g : Gal(L/K)) : IsFrobeniusPowerAt 0 w g ↔ g ∈ w.asIdeal.inertia Gal(L/K) := by
  refine forall_congr' fun x => ?_
  rw [pow_zero, pow_one, Ideal.Quotient.eq]
  rfl

theorem IsFrobeniusPowerAt.mul_iff {j k : ℕ} {w : NonzeroPrime L} {g : Gal(L/K)} (hg : IsFrobeniusPowerAt j w g) (h : Gal(L/K)) :
    IsFrobeniusPowerAt (j + k) w (g * h) ↔ IsFrobeniusPowerAt k w h := by
  refine forall_congr' fun x => ?_
  constructor
  · intro H
    have h1 := hg (h • x - x ^ (Ideal.absNorm (w.under (𝓞 K)).asIdeal ^ k))
    rw [smul_sub, map_sub, ← mul_smul, H, hg, map_pow, ← pow_mul, ← pow_add, add_comm k j, sub_self] at h1
    have h2 := pow_eq_zero_iff (pow_ne_zero j (by have := NumberField.HeightOneSpectrum.one_lt_absNorm (w.under (𝓞 K)); omega)) |>.mp h1.symm
    rwa [map_sub, sub_eq_zero, map_pow] at h2
  · intro H
    rw [mul_smul, hg, H, ← pow_mul, ← pow_add, add_comm]

theorem isFrobeniusPowerAt_inertiaDeg_add_iff (j : ℕ) (w : NonzeroPrime L) (g : Gal(L/K)) :
    IsFrobeniusPowerAt (w.asIdeal.inertiaDeg (𝓞 K) + j) w g ↔ IsFrobeniusPowerAt j w g := by
  refine forall_congr' fun x => ?_
  rw [pow_add, pow_mul, Ideal.absNorm_pow_inertiaDeg, pow_absNorm_eq_self]

theorem isFrobeniusPowerAt_smul_conj_iff (j : ℕ) (w : NonzeroPrime L) (τ g : Gal(L/K)) : IsFrobeniusPowerAt j (τ • w) (τ * g * τ⁻¹) ↔ IsFrobeniusPowerAt j w g := by
  unfold IsFrobeniusPowerAt
  rw [under_gal_smul]
  refine ((MulAction.toPerm τ : Equiv.Perm (𝓞 L)).forall_congr fun x => ?_).symm
  rw [← map_pow (Ideal.Quotient.mk _), ← map_pow (Ideal.Quotient.mk _), Ideal.Quotient.eq, Ideal.Quotient.eq, asIdeal_gal_smul, MulAction.toPerm_apply,
    mul_smul, mul_smul, inv_smul_smul, ← smul_pow', ← smul_sub, Ideal.smul_mem_pointwise_smul_iff]

section
variable [IsGalois K L]

theorem exists_isFrobeniusPowerAt (j : ℕ) (w : NonzeroPrime L) : ∃ g : Gal(L/K), IsFrobeniusPowerAt j w g := by
  obtain ⟨σ, hσ⟩ := exists_isArithFrobAt (K := K) w
  induction j with
  | zero => exact ⟨1, (isFrobeniusPowerAt_zero_iff w 1).mpr (one_mem _)⟩
  | succ j ih =>
    obtain ⟨g, hg⟩ := ih
    exact ⟨g * σ, (hg.mul_iff σ).mpr ((isFrobeniusPowerAt_one_iff w σ).mpr hσ)⟩

end

section
variable {E : Type} [Field E] [NumberField E] [Algebra K E] [Algebra E L] [IsScalarTower K E L]

theorem isFrobeniusPowerAt_restrictScalars_iff (k : ℕ) (u : NonzeroPrime L) (h : Gal(L/E)) :
    IsFrobeniusPowerAt ((u.under (𝓞 E)).asIdeal.inertiaDeg (𝓞 K) * k) u (h.restrictScalars K) ↔ IsFrobeniusPowerAt k u h := by
  unfold IsFrobeniusPowerAt
  rw [pow_mul, ← under_under_eq (L := E), Ideal.absNorm_pow_inertiaDeg]
  rfl

theorem IsFrobeniusPowerAt.inertiaDeg_dvd {j : ℕ} {u : NonzeroPrime L} {h : Gal(L/E)} (H : IsFrobeniusPowerAt j u (h.restrictScalars K)) :
    (u.under (𝓞 E)).asIdeal.inertiaDeg (𝓞 K) ∣ j := by
  refine inertiaDeg_dvd_of_forall_pow_eq _ _ fun x => ?_
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  have h1 := H (algebraMap (𝓞 E) (𝓞 L) a)
  have h2 : h.restrictScalars K • algebraMap (𝓞 E) (𝓞 L) a = algebraMap (𝓞 E) (𝓞 L) a :=
    Subtype.ext (h.commutes (a : E))
  rw [h2, ← map_pow, ← map_pow, eq_comm, Ideal.Quotient.eq, ← map_sub] at h1
  rw [under_under_eq, ← map_pow, Ideal.Quotient.eq]
  exact h1

end

def inertiaCard (K : Type) [Field K] [NumberField K] [Algebra K L] (w : NonzeroPrime L) : ℕ :=
  Nat.card (w.asIdeal.inertia Gal(L/K))

theorem natCast_inertiaCard_ne_zero (w : NonzeroPrime L) : (inertiaCard K w : ℂ) ≠ 0 := by
  have : 0 < inertiaCard K w := Nat.card_pos
  exact_mod_cast this.ne'

theorem sum_gal_smul_eq_sum_primes [IsGalois K L] (w : NonzeroPrime L) (F : NonzeroPrime L → ℂ) (s : Finset (NonzeroPrime L))
    (hs : ∀ u, u ∈ s ↔ u.under (𝓞 K) = w.under (𝓞 K)) :
    ∑ g : Gal(L/K), F (g • w) = ∑ u ∈ s, (inertiaCard K u : ℂ) * u.asIdeal.inertiaDeg (𝓞 K) * F u := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := s) (g := fun g : Gal(L/K) => g • w)
    (fun g _ => (hs _).mpr (under_gal_smul g w))]
  refine Finset.sum_congr rfl fun u hu => ?_
  rw [Finset.sum_congr rfl (g := fun _ => F u) (fun g hg => by rw [(Finset.mem_filter.mp hg).2]),
    Finset.sum_const, nsmul_eq_mul, ← Nat.cast_mul, inertiaCard,
    ← Ideal.card_stabilizer_eq_card_inertia_mul_finrank (u.under (𝓞 K)).asIdeal u.asIdeal]
  congr 2
  obtain ⟨g₀, rfl⟩ := exists_gal_smul_eq_of_under_eq ((hs u).mp hu)
  rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  refine Nat.card_congr (Equiv.subtypeEquiv (Equiv.mulRight g₀⁻¹) fun g => ?_)
  rw [MulAction.mem_stabilizer_iff, ← asIdeal_gal_smul, Equiv.coe_mulRight, mul_smul, inv_smul_smul]
  exact ⟨fun h => by rw [h], fun h => HeightOneSpectrum.ext h⟩

end AlgebraicNumberTheory
