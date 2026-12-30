import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.NewVectorLines.Defs
noncomputable section
namespace ArtinSoluble.L.Multivectors.PS
variable {p : ℕ} [hp : Fact p.Prime] {K : PField p}

open Polynomial in
theorem isIntegral_of_norm_le {z : PadicAlgCl p} (h : ‖z‖ ≤ 1) : IsIntegral ℤ_[p] z := by
  have m := minpoly.monic (Algebra.IsIntegral.isIntegral (R := ℚ_[p]) z)
  obtain ⟨P, e, -, hP⟩ := Polynomial.lifts_and_degree_eq_and_monic (f := algebraMap ℤ_[p] ℚ_[p])
    ((Polynomial.lifts_iff_coeff_lifts (minpoly ℚ_[p] z)).2 fun n => ⟨⟨_, (spectralValue_le_one_iff m).1 h n⟩, rfl⟩) m
  exact ⟨P, hP, by rw [← Polynomial.aeval_def, ← Polynomial.aeval_map_algebraMap ℚ_[p], e, minpoly.aeval]⟩

theorem isIntegral_iff {a : K} : IsIntegral ℤ_[p] a ↔ ‖a‖ ≤ 1 := by
  rw [← isIntegral_algHom_iff (K.val.restrictScalars ℤ_[p]) Subtype.val_injective]
  refine ⟨fun h => ?_, isIntegral_of_norm_le (z := a.1)⟩
  let v := NormedField.valuation (K := PadicAlgCl p)
  have : ∀ x : ℤ_[p], algebraMap _ (PadicAlgCl p) x ∈ v.integer := fun x => (norm_algebraMap' (PadicAlgCl p) (x : ℚ_[p])).trans_le x.2
  exact (Valuation.integer.integers v).mem_of_integral (IsIntegral.map_of_comp_eq ((algebraMap _ _).codRestrict _ this) (.id (PadicAlgCl p)) rfl h)

theorem card_quot {a : ℤ_[p]} (h : a ≠ 0) : (Nat.card (ℤ_[p] ⧸ Ideal.span {a}) : ℝ) = ‖a‖⁻¹ := by
  conv_lhs => rw [PadicInt.unitCoeff_spec h, Ideal.span_singleton_mul_left_unit (Units.isUnit _), ← PadicInt.ker_toZModPow,
    Nat.card_congr (RingHom.quotientKerEquivOfSurjective (ZMod.ringHom_surjective _)).toEquiv]
  simp [PadicInt.norm_eq_zpow_neg_valuation h]

def ball (r : K) : AddSubgroup K :=
  .ofSub {x | ‖x‖ ≤ ‖r‖} ⟨r, le_refl ‖r‖⟩ fun x a y b => (IsUltrametricDist.norm_add_le_max x (-y)).trans (max_le a ((norm_neg y).trans_le b))

theorem mem_ball {r x : K} : x ∈ ball r ↔ ‖x‖ ≤ ‖r‖ := .rfl

variable [FiniteDimensional ℚ_[p] K]

def md : Kˣ →* ℂ_[p] where
  toFun u := modul u.1
  map_one' := by simp [modul]
  map_mul' a b := by simp [modul, Padic.valuation_mul, zpow_add₀ (NeZero.ne (p : ℂ_[p])), mul_comm]

theorem modul_eq (u : Kˣ) : modul u.1 = md u := rfl

@[simp] theorem modulus_ne_zero₂ (u : Kˣ) : md u ≠ 0 := ((Group.isUnit u).map md).ne_zero

theorem relIndex_ball (r : Kˣ) {u : Kˣ} (h : ‖u.1‖ ≤ 1) : ((ball (r * u).1).relIndex (ball r.1) : ℂ_[p]) = (md u)⁻¹ := by
  obtain ⟨O, _, _, _, _, _, _⟩ : ∃ (O : Type) (_ : CommRing O) (_ : IsDomain O) (_ : Algebra ℤ_[p] O) (_ : Algebra O K),
    IsScalarTower ℤ_[p] O K ∧ IsIntegralClosure O ℤ_[p] K :=
    ⟨integralClosure ℤ_[p] K, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance⟩
  have : Module.IsTorsionFree ℤ_[p] K := .trans_faithfulSMul ℤ_[p] ℚ_[p] K
  have := IsIntegralClosure.finite ℤ_[p] ℚ_[p] K O
  have := IsIntegralClosure.module_free ℤ_[p] ℚ_[p] K O
  have := IsIntegralClosure.isLocalization ℤ_[p] ℚ_[p] K O
  have mem : ∀ (r : Kˣ) x, x ∈ ball r.1 ↔ ∃ a : O, r * algebraMap O K a = x := fun r x => by
    rw [mem_ball, ← div_le_one r.norm_pos, ← norm_div, ← isIntegral_iff, IsIntegralClosure.isIntegral_iff (A := O)]
    simp only [eq_div_iff r.ne_zero, mul_comm]
  obtain ⟨a, e⟩ := (IsIntegralClosure.isIntegral_iff (A := O)).1 (isIntegral_iff.2 h)
  have a0 : a ≠ 0 := fun z => u.ne_zero (by rw [← e, z, map_zero])
  let f := (AddMonoidHom.mulLeft r.1).comp (algebraMap O K).toAddMonoidHom
  rw [show ball r.1 = f.range from AddSubgroup.ext (mem r), ← AddSubgroup.index_comap,
    show (ball (r * u).1).comap f = (Ideal.span {a}).toAddSubgroup from AddSubgroup.ext fun x => (mem _ _).trans
      (Iff.trans (exists_congr fun y => by simp [f, ← (IsIntegralClosure.algebraMap_injective O ℤ_[p] K).eq_iff, e, mul_assoc, eq_comm])
        (Ideal.mem_span_singleton.trans dvd_def).symm)]
  let b := Module.finBasis ℤ_[p] O
  have : (Nat.card (O ⧸ Ideal.span {a}) : ℝ) = ‖Algebra.norm ℚ_[p] u.1‖⁻¹ := by
    obtain ⟨v, hv⟩ := associated_norm_prod_smith b a0
    rw [Nat.card_congr (Ideal.quotientEquivPiSpan _ b (Ideal.span_singleton_eq_bot.not.2 a0)).toEquiv, Nat.card_pi, Nat.cast_prod,
      Finset.prod_congr rfl fun i _ => card_quot (Ideal.smithCoeffs_ne_zero b _ _ i), Finset.prod_inv_distrib, ← norm_prod, ← hv, ← e,
      Algebra.norm_localization ℤ_[p] (nonZeroDivisors ℤ_[p])]
    simp
  rw [Padic.norm_eq_zpow_neg_valuation (by simp)] at this
  have : (Nat.card (O ⧸ Ideal.span {a}) : ℚ) = p ^ (Algebra.norm ℚ_[p] u.1).valuation := Rat.cast_injective (α := ℝ) (by simpa using this)
  show (Nat.card (O ⧸ Ideal.span {a}) : ℂ_[p]) = _
  simpa [md, modul] using congrArg (Rat.cast (K := ℂ_[p])) this

theorem modulus_eq_one_of_norm_eq_one {u : Kˣ} (h : ‖u.1‖ = 1) : md u = 1 := by
  rw [← inv_eq_one, ← relIndex_ball 1 h.le, AddSubgroup.relIndex_eq_one.2 fun x m => by rwa [mem_ball, Units.val_mul, norm_mul, h, mul_one], Nat.cast_one]

theorem eventually_unit : ∀ᶠ u : Kˣ in nhds 1, ‖u.1‖ = 1 :=
  (((IsUltrametricDist.isOpen_sphere (0 : K) one_ne_zero).preimage Units.continuous_val).eventually_mem (by simp)).mono fun _ => mem_sphere_zero_iff_norm.1

theorem locConst_of_one {G M : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [Monoid M] {f : G →* M} (h : ∀ᶠ u in nhds 1, f u = 1) :
    IsLocallyConstant f := (IsLocallyConstant.iff_eventually_eq _).2 fun g => by
  rw [← map_mul_left_nhds_one, Filter.eventually_map]; exact h.mono fun u e => by rw [map_mul, e, mul_one]

end ArtinSoluble.L.Multivectors.PS
