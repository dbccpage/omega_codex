import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.CanonicalLift
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.PrincipalSeries.Modulus
noncomputable section
open Filter Topology
namespace ArtinSoluble.L.BerkovichSpaces.Lift
open Multivectors.PS (md modulus_eq_one_of_norm_eq_one modul_eq)
variable {p : ℕ} [Fact p.Prime] {K : PField p} [FiniteDimensional ℚ_[p] K] {N : ℕ} {M B A : Type} [AddCommGroup M] [Module ℂ_[p] M]
  [AddCommGroup B] [Module ℂ_[p] B] [CommRing A] [Algebra ℂ_[p] A] (η : Fin N → Kˣ →* Aˣ) (ε : Fin N → Kˣ →ₜ* ℂ_[p]ˣ)

def borel₂ (s : Bool) : (Fin N → Kˣ) →* A where
  toFun := Multivectors.borel η s
  map_one' := by simp only [Multivectors.borel, modul_eq]; simp
  map_mul' a b := by
    simp only [Multivectors.borel, modul_eq, ← Finset.prod_mul_distrib]
    simp only [Pi.mul_apply, map_mul, mul_pow, Units.val_mul, smul_mul_smul_comm]
theorem borel_eq (s d) : Multivectors.borel η s d = borel₂ η s d := rfl
def vl (s : Bool) : (Fin N → Kˣ) →* ℂ_[p] := borel₂ (1 : Fin N → Kˣ →* ℂ_[p]ˣ) s
theorem borelVolume_apply (s) (d : Fin N → Kˣ) : vl s d = ∏ k, md (d k) ^ (if s then k.rev else k : ℕ) := by
  simp only [vl, ← borel_eq, Multivectors.borel, modul_eq, Pi.one_apply, MonoidHom.one_apply, Units.val_one, smul_eq_mul, mul_one]
theorem borelVolume_ne_zero (s) (d : Fin N → Kˣ) : vl s d ≠ 0 := ((Group.isUnit d).map (vl s)).ne_zero
theorem borelVolume_eq_one_of_mem (s) {d} (h : d ∈ T0 K N) : vl s d = 1 := by simp [borelVolume_apply, modulus_eq_one_of_norm_eq_one (h _)]
theorem bor_eq_smul_prod (s d) : borel₂ η s d = vl s d • ∏ k, (η k (d k) : A) := by
  simp only [borelVolume_apply, ← borel_eq, Multivectors.borel, modul_eq, Finset.prod_smul]
theorem bor_mulSingle (s k) (u : Kˣ) : borel₂ η s (Pi.mulSingle k u) = md u ^ (if s then k.rev else k : ℕ) • (η k u : A) := by
  simp only [← borel_eq, Multivectors.borel, modul_eq]
  rw [Fintype.prod_eq_single k fun j h => by simp [h], Pi.mulSingle_eq_same]

def torusPairCharacter₂ : TT K N →* A := (borel₂ η true).coprod ((borel₂ η false).comp invMonoidHom)
theorem torusPairCharacter_apply (t : TT K N) : torusPairCharacter₂ η t = borel₂ η true t.1 * borel₂ η false t.2⁻¹ := rfl

def Agree : Prop := ∀ k (u : Kˣ), ‖(u : K)‖ = 1 → (η k u : A) = algebraMap ℂ_[p] A (ε k u)

structure IsForm (ρ : Representation ℂ_[p] (GG K N) M) (z : M →ₗ[ℂ_[p]] A) : Prop where
  diag : ∀ t m, z (ρ (inc t) m) = torusPairCharacter₂ η t * z m
  unip : ∀ g g', Multivectors.Upper g 1 → Multivectors.Upper g' 1 → ∀ m, z (ρ (g, g') m) = z m

variable {η ε} {ρ : Representation ℂ_[p] (GG K N) M} {z : M →ₗ[ℂ_[p]] A}
theorem IsForm.alg (h : IsForm η ρ z) (x m) : z ((tor ρ).asAlgebraHom x m) = MonoidAlgebra.lift ℂ_[p] _ _ (torusPairCharacter₂ η) x * z m := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y u v => simp only [map_add, LinearMap.add_apply, u, v, add_mul]
  | single g c => simp [h.diag]

theorem IsForm.proj (h : IsForm η ρ z) (a : Agree η ε) (J : Proj ε) (s : Jacquet.Smooth ρ) (m) : z (J.P ρ m) = z m := by
  refine (LinearMap.sub_mem_ker_iff.1 (killed_le (fun g g' u v m => LinearMap.sub_mem_ker_iff.2 (h.unip g g' u v m)) (fun t ht m => ?_) (J.sub_mem s m))).symm
  have u : t.1 ∈ T0 K N := ht.1
  have v : t.2⁻¹ ∈ T0 K N := (T0 K N).inv_mem ht.2
  rw [LinearMap.sub_mem_ker_iff, h.diag, map_smul, Algebra.smul_def]
  simp only [torusPairCharacter_apply, bor_eq_smul_prod, borelVolume_eq_one_of_mem _ u, borelVolume_eq_one_of_mem _ v, a _ _ (u _), a _ _ (v _), one_smul, ← map_prod, ← map_mul]
  congr 2; simp [torusPairCharacter]

theorem IsForm.can {Δ : MonoidAlgebra ℂ_[p] (TT K N)} {X : Res M B Δ} (h : IsForm η X.ρ z) (a : Agree η ε) (J : Proj ε) (m) :
    z (X.can J (X.r m)) = MonoidAlgebra.lift ℂ_[p] _ _ (torusPairCharacter₂ η) Δ ^ 3 * z m := by
  rw [X.can_apply, ← X.r_alg, X.lift_eq J (X.r_alg Δ _), h.proj a J X.smooth, h.alg, h.alg, h.alg]; ring

theorem exists_unit_mul {π : Kˣ} (lt : ‖(π : K)‖ < 1) (mx : ∀ a : K, ‖a‖ < 1 → ‖a‖ ≤ ‖(π : K)‖) (u : Kˣ) :
    ∃ (n : ℤ) (v : Kˣ), ‖(v : K)‖ = 1 ∧ u = v * π ^ n := by
  have pos : 0 < ‖(π : K)‖ := norm_pos_iff.2 π.ne_zero
  obtain ⟨n, h1, h2⟩ := exists_mem_Ioc_zpow (norm_pos_iff.2 u.ne_zero) ((one_lt_inv₀ pos).2 lt)
  refine ⟨-(n + 1), u * π ^ (n + 1), ?_, by group⟩
  have := mx (u * π ^ (n + 1)).1
  rw [Units.val_mul, norm_mul, Units.val_zpow_eq_zpow_val, norm_zpow] at this ⊢
  rw [inv_zpow, inv_lt_iff_one_lt_mul₀ (zpow_pos pos _)] at h1
  rw [inv_zpow, ← one_div, le_div_iff₀ (zpow_pos pos _)] at h2
  refine h2.eq_of_not_lt fun l => (this l).not_gt ?_
  rw [zpow_add_one₀ pos.ne', ← mul_assoc]; exact lt_mul_of_one_lt_left pos h1

theorem exists_eps [FiniteDimensional ℂ_[p] A] [IsLocalRing A] (hη : Multivectors.SmoothChars η) (gen : Multivectors.Generic η)
    {π : Kˣ} (lt : ‖(π : K)‖ < 1) (mx : ∀ a : K, ‖a‖ < 1 → ‖a‖ ≤ ‖(π : K)‖) :
    ∃ ε u, Agree η ε ∧ (∀ k, IsLocallyConstant (ε k)) ∧
      ∀ L : List (Fin N × Fin N × ℤ), (∀ x ∈ L, x.1 ≠ x.2.1) → IsUnit (MonoidAlgebra.lift ℂ_[p] _ _ (torusPairCharacter₂ η) (Delta u L)) := by
  obtain ⟨q, hq⟩ : ∃ q : A →ₐ[ℂ_[p]] ℂ_[p], ∀ a, IsUnit a ↔ q a ≠ 0 :=
    ⟨(IsAlgClosed.lift (S := IsLocalRing.ResidueField A)).comp (IsScalarTower.toAlgHom _ A _), fun a => by simp⟩
  obtain ⟨ε, l, e⟩ : ∃ ε : Fin N → Kˣ →ₜ* ℂ_[p]ˣ, (∀ k, IsLocallyConstant (ε k)) ∧ ∀ k u, q (η k u) = ε k u :=
    ⟨fun k => ⟨(Units.map q.toMonoidHom).comp (η k), ((hη k).comp (Units.map q.toMonoidHom)).continuous⟩,
      fun k => (hη k).comp (Units.map q.toMonoidHom), fun _ _ => rfl⟩
  have key (i k : Fin N) (n : i ≠ k) : ∃ u : Kˣ, ∀ r : ℤ, (ε i u : ℂ_[p]) ≠ md u ^ r * ε k u := by
    by_contra! c
    obtain ⟨r, hr⟩ := c π
    obtain ⟨u, hu⟩ := gen i k n r
    obtain ⟨n, v, hv, rfl⟩ := exists_unit_mul lt mx u
    obtain ⟨r', hr'⟩ := c v
    rw [hq, map_sub, map_smul, e, e, modul_eq] at hu
    apply hu
    simp only [map_mul, map_zpow, Units.val_mul, Units.val_zpow_eq_zpow_val, hr, hr', modulus_eq_one_of_norm_eq_one hv, one_zpow, mul_zpow, zpow_comm _ r n, smul_eq_mul]
    ring
  choose! u hu using key
  refine ⟨ε, u, fun k v hv => ?_, l, fun L hL => ?_⟩
  · have : CompactSpace {u : Kˣ | ‖(u : K)‖ = 1} := isCompact_iff_compactSpace.1 isCompact_units
    obtain ⟨n, pos, hn⟩ := (finite_powers (a := η k v).1 (((hη k).comp_continuous
      (continuous_subtype_val (p := (· ∈ {u : Kˣ | ‖(u : K)‖ = 1})))).range_finite.subset (by
        rintro _ ⟨n, rfl⟩; exact ⟨⟨v ^ n, show ‖(v ^ n).1‖ = 1 by rw [Units.val_pow_eq_pow_val, norm_pow, hv, one_pow]⟩, map_pow _ _ _⟩))).exists_pow_eq_one
    have h1 : (η k v : A) ^ n = 1 := by simpa using congrArg Units.val hn
    have := geom_sum₂_mul (η k v : A) (algebraMap ℂ_[p] A (ε k v)) n
    rw [← map_pow, show (ε k v : ℂ_[p]) ^ n = 1 by rw [← e, ← map_pow, h1, map_one], h1, map_one, sub_self] at this
    refine sub_eq_zero.1 (((hq _).2 ?_).mul_right_eq_zero.1 this)
    simp [e, geom_sum₂_self, pos.ne']
  · rw [Delta, map_list_prod, List.map_map]
    refine List.prod_isUnit (List.forall_mem_map.2 fun ⟨i, k, r⟩ hx => (hq _).2 fun c => hu i k (hL _ hx) (r + (k : ℕ) - (i.rev : ℕ)) ?_)
    simp only [Function.comp_apply, map_sub, map_smul, MonoidAlgebra.lift_of, map_one, torusPairCharacter_apply, theta, ← Pi.mulSingle_inv, bor_mulSingle,
      map_mul, e, inv_inv, if_true, Bool.false_eq_true, if_false] at c
    simp only [map_inv, Units.val_inv_eq_inv_val, inv_pow, smul_eq_mul, modul_eq] at c
    have := Multivectors.PS.modulus_ne_zero₂ (u i k)
    rw [zpow_sub₀ this, zpow_add₀ this, zpow_natCast, zpow_natCast]
    field_simp at c ⊢
    linear_combination -c
end ArtinSoluble.L.BerkovichSpaces.Lift
