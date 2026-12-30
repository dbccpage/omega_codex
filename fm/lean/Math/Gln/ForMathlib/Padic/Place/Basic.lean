import Gln.ForMathlib.NumberField.Place.AbsoluteValue
import Gln.ForMathlib.NumberField.Place.ValuationRing
import Gln.ForMathlib.Height.Absolute
import Gln.ForMathlib.Valuation.Inertia.Lift
import Gln.ForMathlib.Padic.Place.Dense
later_mathlib

open IsLocalRing

noncomputable section

namespace PadicComplex

variable {p : ℕ} [Fact p.Prime]

variable (p) in
open Cardinal in
theorem cardinalMk_eq : #ℂ_[p] = 𝔠 := by
  let ι : AlgebraicClosure ℚ →ₐ[ℚ] ℂ_[p] := IsAlgClosed.lift
  have injective : Function.Injective fun (z : ℂ_[p]) a ↦ dist z (ι a) := fun z z' eq ↦ by
    simpa using congrFun ((denseRange_of_isAlgClosed ι.toRingHom).equalizer
      (g := dist z) (h := dist z') (by fun_prop) (by fun_prop) eq) z'
  exact ((mk_le_of_injective injective).trans (by simp [mk_real])).antisymm
    (continuum_le_cardinal_of_nontriviallyNormedField ℂ_[p])

end PadicComplex

structure PadicPlace (p : ℕ) [Fact p.Prime] where
  equiv : ℂ ≃+* ℂ_[p]

namespace PadicPlace

variable {p : ℕ} [Fact p.Prime] (v : PadicPlace p)

def abs : AbsoluteValue ℂ ℝ :=
  (NormedField.toAbsoluteValue ℂ_[p]).comp (f := v.equiv.toRingHom) v.equiv.injective

def ofPadic : ℚ_[p] →+* ℂ := v.equiv.symm.toRingHom.comp (algebraMap ℚ_[p] ℂ_[p])

theorem abs_apply (a : ℂ) : v.abs a = ‖v.equiv a‖ := rfl

variable {v} in
theorem equiv_ofPadic (a : ℚ_[p]) : v.equiv (v.ofPadic a) = algebraMap ℚ_[p] ℂ_[p] a :=
  v.equiv.apply_symm_apply _

variable {v} in
theorem abs_ofPadic (a : ℚ_[p]) : v.abs (v.ofPadic a) = ‖a‖ := by
  rw [abs_apply, equiv_ofPadic, norm_algebraMap']

theorem isPadic_abs : v.abs.IsPadic p where
  prime := Fact.out
  isNonarchimedean a b := by
    simpa only [abs_apply, map_add] using IsUltrametricDist.norm_add_le_max (v.equiv a) (v.equiv b)
  apply_prime := by rw [← map_natCast v.ofPadic, abs_ofPadic, Padic.norm_p]

variable {v} in
theorem apply_eq_ofPadic {w : PadicPlace p} {K : Type*} [Field K] [CharZero K] {φ ι : K →+* ℂ}
    (same : ∀ a, v.abs (φ a) = w.abs (ι a)) {a : K} {t : ℚ_[p]} (eq : w.ofPadic t = ι a) :
    φ a = v.ofPadic t := by
  by_contra ne
  obtain ⟨x, close⟩ := Padic.rat_dense p t (v.abs.pos (sub_ne_zero.2 ne))
  have image : v.abs (φ a - x) = ‖t - x‖ := by simpa [← w.abs_ofPadic, eq] using same (a - x)
  have near : v.abs (v.ofPadic t - x) = ‖t - x‖ := by simp [← v.abs_ofPadic]
  simpa using v.isPadic_abs.isNonarchimedean.abs_sub_lt (image.trans_lt close) (near.trans_lt close)

variable {v} in
theorem apply_ofPadic_of_isometry {τ : ℂ ≃+* ℂ} (isometry : ∀ a, v.abs (τ a) = v.abs a)
    (a : ℚ_[p]) : τ (v.ofPadic a) = v.ofPadic a :=
  apply_eq_ofPadic (φ := τ.toRingHom) (ι := .id ℂ) isometry rfl

instance : Fact (IsNonarchimedean v.abs) := ⟨v.isPadic_abs.isNonarchimedean⟩

def ring : ValuationSubring ℂ := v.abs.valuationSubring v.isPadic_abs.isNonarchimedean

theorem mem_ring_iff {a : ℂ} : a ∈ v.ring ↔ v.abs a ≤ 1 := .rfl

variable {v} in
theorem ring_valuation_le_iff {a b : ℂ} :
    v.ring.valuation a ≤ v.ring.valuation b ↔ v.abs a ≤ v.abs b :=
  AbsoluteValue.valuation_le_valuation_iff

variable {v} in
theorem ring_valuation_eq_iff {a b : ℂ} :
    v.ring.valuation a = v.ring.valuation b ↔ v.abs a = v.abs b :=
  AbsoluteValue.valuation_eq_valuation_iff

variable {v} in
theorem ring_valuation_lt_one_iff {a : ℂ} : v.ring.valuation a < 1 ↔ v.abs a < 1 :=
  AbsoluteValue.valuation_lt_one_iff

abbrev Residue : Type := ResidueField v.ring

variable {v} in
theorem residue_eq_residue_iff {a b : v.ring} :
    residue v.ring a = residue v.ring b ↔ v.abs (a - b) < 1 :=
  v.ring.residue_eq_iff_valuation_sub_lt_one.trans ring_valuation_lt_one_iff

instance : CharP v.Residue p :=
  v.ring.charP_residueField Fact.out (ring_valuation_lt_one_iff.2 v.isPadic_abs.apply_prime_lt_one)

instance instNonempty : Nonempty (PadicPlace p) :=
  (IsAlgClosed.ringEquiv_of_equiv_of_charZero (by simpa using Cardinal.aleph0_lt_continuum)
    (Cardinal.eq.1 (Cardinal.mk_complex.trans (PadicComplex.cardinalMk_eq p).symm))).map mk

theorem exists_abs_eq {K : Type*} [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K] (ι : K →+* ℂ)
    {u : AbsoluteValue K ℝ} (hu : u.IsPadic p) : ∃ v : PadicPlace p, ∀ x, v.abs (ι x) = u x := by
  obtain ⟨v⟩ : Nonempty (PadicPlace p) := inferInstance
  obtain ⟨e, abs_eq⟩ := hu.exists_ringHom_apply_eq v.isPadic_abs
  obtain ⟨σ, extends_e⟩ := Complex.exists_ringEquiv_apply_eq ι e
  exact ⟨⟨σ.trans v.equiv⟩, fun x ↦ (congrArg v.abs (extends_e x)).trans (abs_eq x)⟩

open NumberField in
theorem exists_isBelow {K : Type*} [Field K] [NumberField K] [Algebra K ℂ]
    (𝔭 : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) [Fact 𝔭.residueChar.Prime] :
    ∃ v : PadicPlace 𝔭.residueChar, (Place.finite 𝔭).IsBelow v.abs :=
  exists_abs_eq _ (Place.isPadic_abs_finite 𝔭)

structure IsFrobeniusPow (f : ℕ) (σ : ℂ ≃+* ℂ) : Prop where
  abs_map : ∀ a, v.abs (σ a) = v.abs a
  abs_sub_lt : ∀ a, v.abs a ≤ 1 → v.abs (σ a - a ^ p ^ f) < 1

abbrev IsFrobenius (σ : ℂ ≃+* ℂ) : Prop := v.IsFrobeniusPow 1 σ

theorem isFrobeniusPow_refl : v.IsFrobeniusPow 0 (.refl ℂ) where
  abs_map _ := rfl
  abs_sub_lt a _ := by simp

namespace IsFrobeniusPow

variable {v} {f g : ℕ} {ρ σ τ : ℂ ≃+* ℂ}

theorem trans (hσ : v.IsFrobeniusPow f σ) (hτ : v.IsFrobeniusPow g τ) :
    v.IsFrobeniusPow (f + g) (σ.trans τ) where
  abs_map a := (hτ.abs_map _).trans (hσ.abs_map a)
  abs_sub_lt a ha := by
    have congr_σ : v.abs (τ (σ a - a ^ p ^ f)) < 1 := (hτ.abs_map _).trans_lt (hσ.abs_sub_lt a ha)
    have congr_τ : v.abs (τ (a ^ p ^ f) - (a ^ p ^ f) ^ p ^ g) < 1 :=
      hτ.abs_sub_lt _ (by simpa using pow_le_one₀ (v.abs.nonneg a) ha)
    simpa [pow_add, pow_mul] using v.isPadic_abs.isNonarchimedean.abs_add_lt congr_σ congr_τ

theorem pow (hτ : v.IsFrobeniusPow f τ) (m : ℕ) : v.IsFrobeniusPow (f * m) (τ ^ m) := by
  induction m with
  | zero => exact v.isFrobeniusPow_refl
  | succ m ih => exact pow_succ' τ m ▸ ih.trans hτ

theorem trans_symm (hρ : v.IsFrobeniusPow (f + g) ρ) (hτ : v.IsFrobeniusPow g τ) :
    v.IsFrobeniusPow f (ρ.trans τ.symm) where
  abs_map a := by simpa [← hτ.abs_map (τ.symm _)] using hρ.abs_map a
  abs_sub_lt a ha := by
    have congr_τ : v.abs (τ (a ^ p ^ f) - (a ^ p ^ f) ^ p ^ g) < 1 :=
      hτ.abs_sub_lt _ (by simpa using pow_le_one₀ (v.abs.nonneg a) ha)
    rw [← hτ.abs_map]
    simpa [pow_add, pow_mul] using
      v.isPadic_abs.isNonarchimedean.abs_sub_lt (hρ.abs_sub_lt a ha) congr_τ

theorem conj {w : PadicPlace p} (hσ : w.IsFrobeniusPow f σ)
    (isometry : ∀ a, v.abs (τ a) = w.abs a) :
    v.IsFrobeniusPow f (τ.symm.trans (σ.trans τ)) := by
  have abs_symm (a : ℂ) : w.abs (τ.symm a) = v.abs a := by simpa using (isometry (τ.symm a)).symm
  refine ⟨fun a ↦ by simp [isometry, hσ.abs_map, abs_symm], fun a ha ↦ ?_⟩
  simpa using (isometry _).trans_lt (hσ.abs_sub_lt (τ.symm a) ((abs_symm a).trans_le ha))

theorem symm_trans (hρ : v.IsFrobeniusPow (f + g) ρ) (hτ : v.IsFrobeniusPow g τ) :
    v.IsFrobeniusPow f (τ.symm.trans ρ) := by
  convert (hρ.trans_symm hτ).conj hτ.abs_map
  ext
  simp

theorem symm (hσ : v.IsFrobeniusPow 0 σ) : v.IsFrobeniusPow 0 σ.symm :=
  trans_symm (g := 0) v.isFrobeniusPow_refl hσ

theorem mem_inertia (hσ : v.IsFrobeniusPow 0 σ) : σ ∈ v.ring.inertia (ℂ ≃+* ℂ) := fun a ha ↦
  ring_valuation_lt_one_iff.2 (by simpa using hσ.abs_sub_lt a ha)

theorem apply_rootOfUnity (hσ : v.IsFrobeniusPow f σ) {n : ℕ} {ζ : ℂ} (not_dvd : ¬ p ∣ n)
    (root : ζ ^ n = 1) : σ ζ = ζ ^ p ^ f :=
  have unit : v.abs ζ = 1 := v.abs.apply_eq_one_of_pow_eq_one (by rintro rfl; simp at not_dvd) root
  (v.abs.toValuation v.isPadic_abs.isNonarchimedean).eq_of_pow_eq_one_of_map_sub_lt_one
    (NNReal.eq (v.isPadic_abs.apply_natCast_eq_one_iff.2 not_dvd))
      (by rw [← map_pow, root, map_one])
    (by rw [pow_right_comm, root, one_pow]) (hσ.abs_sub_lt ζ unit.le)

end IsFrobeniusPow

theorem _root_.PadicComplex.exists_isometry_comp_eq_of_norm_eq {K : Type*} [Field K] [IsAlgClosed K]
    (ι ι' : K →+* ℂ_[p]) (norm_eq : ∀ x, ‖ι' x‖ = ‖ι x‖) :
    ∃ τ : ℂ_[p] ≃+* ℂ_[p], (∀ a, ‖τ a‖ = ‖a‖) ∧ ∀ x, τ (ι x) = ι' x := by
  let := NormedField.induced K ℂ_[p] ι ι.injective
  have dense := PadicComplex.denseRange_of_isAlgClosed ι
  have inducing := (AddMonoidHomClass.isometry_of_norm ι fun _ ↦ rfl).isUniformInducing
  have uniform := (AddMonoidHomClass.isometry_of_norm ι' norm_eq).uniformContinuous
  let τ := IsDenseInducing.extendRingHom inducing dense uniform
  have τ_apply (x : K) : τ (ι x) = ι' x := uniformly_extend_of_ind inducing dense uniform x
  have continuous : Continuous τ :=
    (uniformContinuous_uniformly_extend inducing dense uniform).continuous
  have norm_τ (a : ℂ_[p]) : ‖τ a‖ = ‖a‖ :=
    dense.induction_on a (isClosed_eq continuous.norm continuous_norm) (by simp [τ_apply, norm_eq])
  have onto (a : ℂ_[p]) : a ∈ Set.range τ :=
    (PadicComplex.denseRange_of_isAlgClosed ι').induction_on a
      (AddMonoidHomClass.isometry_of_norm τ norm_τ).isClosedEmbedding.isClosed_range
      fun x ↦ ⟨ι x, τ_apply x⟩
  exact ⟨.ofBijective τ ⟨τ.injective, onto⟩, norm_τ, τ_apply⟩

theorem exists_isometry_comp_eq_of_abs_eq {w : PadicPlace p} {K : Type*} [Field K] [IsAlgClosed K]
    (ι ι' : K →+* ℂ) (abs_eq : ∀ x, v.abs (ι' x) = w.abs (ι x)) :
    ∃ τ : ℂ ≃+* ℂ, (∀ a, v.abs (τ a) = w.abs a) ∧ ∀ x, τ (ι x) = ι' x := by
  obtain ⟨ρ, norm_ρ, ρ_apply⟩ :=
    PadicComplex.exists_isometry_comp_eq_of_norm_eq (w.equiv.toRingHom.comp ι)
    (v.equiv.toRingHom.comp ι') abs_eq
  exact ⟨(w.equiv.trans ρ).trans v.equiv.symm, fun a ↦ by simpa [abs_apply] using norm_ρ _,
    fun x ↦ v.equiv.symm_apply_eq.2 (ρ_apply x)⟩

theorem exists_abs_sub_lt_of_isAlgClosed {K : Type*} [Field K] [IsAlgClosed K] (ι : K →+* ℂ) (a : ℂ)
    {r : ℝ} (pos : 0 < r) : ∃ x, v.abs (a - ι x) < r := by
  simpa [abs_apply, dist_eq_norm] using (PadicComplex.denseRange_of_isAlgClosed
    (v.equiv.toRingHom.comp ι)).exists_dist_lt (v.equiv a) pos

theorem exists_isFrobeniusPow_apply_eq {K : Type*} [Field K] (ι ι' : K →+* ℂ) {f : ℕ}
    (congruent : ∀ x, v.abs (ι x) ≤ 1 → v.abs (ι' x - ι x ^ p ^ f) < 1) :
    ∃ τ : ℂ ≃+* ℂ, v.IsFrobeniusPow f τ ∧ ∀ x, τ (ι x) = ι' x := by
  have padic := v.isPadic_abs
  have ultrametric := padic.isNonarchimedean
  let O := v.ring
  have := ι.charZero
  let Ω := AlgebraicClosure K
  have lift (χ : K →+* ℂ) : ∃ χ' : Ω →+* ℂ, ∀ x, χ' (algebraMap K Ω x) = χ x :=
    let := χ.toAlgebra
    let χ' : Ω →ₐ[K] ℂ := IsAlgClosed.lift
    ⟨χ', χ'.commutes⟩
  obtain ⟨ψ, hψ⟩ := lift ι
  obtain ⟨φ₀, hφ₀⟩ := lift ι'
  obtain ⟨σ, hσ⟩ : ∃ σ : Gal(Ω/K), ∀ x, ψ x ∈ O → O.valuation (φ₀ (σ x) - ψ x ^ p ^ f) < 1 := by
    refine O.exists_valuation_smul_sub_pow_lt_one (AlgEquiv.isLocallyConstant_smul K)
      (fun _ _ ↦ add_pow_char_pow ..) φ₀ ψ fun x : K ↦ ?_
    rw [hψ, hφ₀, ring_valuation_lt_one_iff]
    exact congruent x
  let φ := φ₀.comp (σ : Ω →+* Ω)
  have same_ball : ∀ x, φ x ∈ O ↔ ψ x ∈ O :=
    O.map_mem_iff_of_valuation_sub_pow_lt_one (NeZero.ne _) hσ
  have abs_eq : v.abs.comp φ.injective = v.abs.comp ψ.injective :=
    (padic.comp φ).eq_of_forall_le_one_iff (padic.comp ψ) same_ball
  obtain ⟨τ, abs_τ, τ_apply⟩ := v.exists_isometry_comp_eq_of_abs_eq ψ φ (DFunLike.congr_fun abs_eq)
  refine ⟨τ, ⟨abs_τ, fun a ha ↦ ?_⟩, fun x ↦ by simpa [φ, hψ, hφ₀] using τ_apply (algebraMap K Ω x)⟩
  show v.abs (τ a - a ^ p ^ f) < 1
  obtain ⟨x, close⟩ := v.exists_abs_sub_lt_of_isAlgClosed ψ a one_pos
  have x_le : v.abs (ψ x) ≤ 1 := by simpa using ultrametric.abs_sub_le ha close.le
  have τ_close : v.abs (τ a - φ x) < 1 := by rwa [← τ_apply, ← map_sub, abs_τ]
  have φ_close : v.abs (φ x - ψ x ^ p ^ f) < 1 := ring_valuation_lt_one_iff.1 (hσ x x_le)
  have pow_close : v.abs (a ^ p ^ f - ψ x ^ p ^ f) < 1 :=
    ((v.abs.toValuation ultrametric).map_pow_sub_pow_lt (γ := 1) close x_le _).trans_eq (one_pow _)
  simpa using ultrametric.abs_sub_lt (ultrametric.abs_add_lt τ_close φ_close) pow_close

abbrev valuation : Valuation ℂ NNReal := v.abs.toValuation v.isPadic_abs.isNonarchimedean

theorem _root_.Padic.norm_sub_pow_lt_one {a : ℚ_[p]} (le_one : ‖a‖ ≤ 1) : ‖a - a ^ p‖ < 1 := by
  let b : ℤ_[p] := ⟨a, le_one⟩
  have mem_ker : b - b ^ p ∈ RingHom.ker PadicInt.toZMod := by simp
  rwa [PadicInt.ker_toZMod, mem_maximalIdeal, PadicInt.mem_nonunits] at mem_ker

theorem exists_isFrobenius_apply_ofPadic :
    ∃ σ : ℂ ≃+* ℂ, v.IsFrobenius σ ∧ ∀ a, σ (v.ofPadic a) = v.ofPadic a := by
  refine v.exists_isFrobeniusPow_apply_eq v.ofPadic v.ofPadic fun a le_one ↦ ?_
  rw [pow_one, ← map_pow, ← map_sub, abs_ofPadic]
  exact Padic.norm_sub_pow_lt_one (abs_ofPadic a ▸ le_one)

end PadicPlace
