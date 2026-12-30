import Gln.ArtinConjecture.GaloisFields.PadicGroups.BorelCoinvariants.ExchangeOfAdjacentPlaces
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.RingTheory.Polynomial.Vieta
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Finset
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.BorelFunctionalGoodOrdering
open ArtinGalois.CyclicBaseChangeInputs ArtinGalois.ParahoricJacquetModule ArtinGalois.PrincipalSeriesJacquet ArtinGaloisProofs.JacquetOperatorsCommute ArtinGaloisProofs.GenEigenPartAdditive SymplecticTransfer AdelicSymplecticBasics LocalHarmonicAnalysis LocalHarmonicAnalysis.Sph
variable {x : LocalCorrespondence.LF} {n m : ℕ}

def ModulusExponent {n : ℕ} (k : Fin n) : ℤ := (n : ℤ) - 1 - 2 * (k.val : ℤ)

theorem perm_of {f g : Fin m → ℂ} (h : (univ : Finset (Fin m)).val.map f = univ.val.map g) :
    ∃ e : Fin m ≃ Fin m, ∀ k, f (e k) = g k := by
  have hc : ∀ y, Fintype.card {k // g k = y} = Fintype.card {k // f k = y} := fun y => by
    have := congrArg (Multiset.count y) h
    rw [Multiset.count_map, Multiset.count_map] at this
    rw [Fintype.card_subtype, Fintype.card_subtype]
    simp only [eq_comm (a := y)] at this
    exact this.symm
  exact ⟨Equiv.ofFiberEquiv fun y => Fintype.equivOfCardEq (hc y), fun k => Equiv.ofFiberEquiv_map _ k⟩

theorem esymm_inj {s t : Multiset ℂ} (hc : Multiset.card s = Multiset.card t)
    (h : ∀ j, 1 ≤ j → j ≤ Multiset.card s → s.esymm j = t.esymm j) : s = t := by
  have key : (s.map fun r => Polynomial.X + Polynomial.C r).prod = (t.map fun r => Polynomial.X + Polynomial.C r).prod := by
    rw [Multiset.prod_X_add_C_eq_sum_esymm, Multiset.prod_X_add_C_eq_sum_esymm, hc]
    refine Finset.sum_congr rfl fun j hj => ?_
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · simp [Multiset.esymm]
    · rw [h j hj0 (by have := Finset.mem_range.1 hj; omega)]
  have e : ∀ u : Multiset ℂ, (u.map fun r => Polynomial.X + Polynomial.C r).prod.roots = u.map Neg.neg := fun u => by
    rw [← Polynomial.roots_multiset_prod_X_sub_C (u.map Neg.neg), Multiset.map_map]
    simp [Function.comp_def]
  exact Multiset.map_injective neg_injective (by rw [← e s, key, e t])

theorem prod_Lj_zpow_eq_pow {r : ℕ} (hr : r ≤ m) :
    ∏ a ∈ UnitarySimilitudeShimura.HeckePolynomialTransfer.Lj m r, sq x ^ (-((m : ℤ) - 1 - 2 * a.val)) = sq x ^ (r * (m - r)) := by
  rw [← zpow_natCast]
  induction r with
  | zero =>
    have : UnitarySimilitudeShimura.HeckePolynomialTransfer.Lj m 0 = ∅ := by
      ext a; simp [UnitarySimilitudeShimura.HeckePolynomialTransfer.Lj]
    simp [this]
  | succ r ih =>
    have hn : (⟨m - r - 1, by omega⟩ : Fin m) ∉ UnitarySimilitudeShimura.HeckePolynomialTransfer.Lj m r := by simp [UnitarySimilitudeShimura.HeckePolynomialTransfer.Lj]; omega
    have : UnitarySimilitudeShimura.HeckePolynomialTransfer.Lj m (r + 1) = insert ⟨m - r - 1, by omega⟩ (UnitarySimilitudeShimura.HeckePolynomialTransfer.Lj m r) := by
      ext a; simp [UnitarySimilitudeShimura.HeckePolynomialTransfer.Lj, Fin.ext_iff]; omega
    rw [this, Finset.prod_insert hn, ih (by omega), ← zpow_add₀ sq_ne]
    congr 1
    show -((m : ℤ) - 1 - 2 * ((m - r - 1 : ℕ) : ℤ)) + _ = _
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (show r ≤ m by omega), Nat.cast_sub hr,
      Nat.cast_sub (show 1 ≤ m - r by omega), Nat.cast_sub (show r ≤ m by omega)]
    push_cast; ring

theorem norm_zpow_cpow {r : ℝ} (hr : 0 ≤ r) (N : ℤ) : (r : ℂ) ^ ((N : ℂ) / 2) = (Real.sqrt r : ℂ) ^ N := by
  rw [show ((N : ℂ) / 2) = (((N : ℝ) / 2 : ℝ) : ℂ) by push_cast; rfl, ← Complex.ofReal_cpow hr, ← Complex.ofReal_zpow,
    ← Real.rpow_intCast, Real.sqrt_eq_rpow, ← Real.rpow_mul hr]
  congr 2; ring

variable {σ : LocalCorrespondence.Irr x n} {i : ℕ} {χ : x.K →*₀ ℂ}

theorem lowerBlockDet_diagonal (i : ℕ) (d : Fin n → x.Kˣ) :
    secondBlockDet i (dd d) = ∏ a ∈ univ.filter (fun a : Fin n => i ≤ a.val), (d a : x.K) := by
  rw [secondBlockDet, diagonalGL_val₅, submatrix_diagonal _ _ Subtype.val_injective, det_diagonal]
  exact (Finset.prod_subtype _ (by simp) fun a => (d a : x.K)).symm

theorem lowerBlockDet_diagonal_mulSingle (i : ℕ) (k : Fin n) (z : x.Kˣ) :
    secondBlockDet i (dd (Pi.mulSingle k z)) = if i ≤ k.val then (z : x.K) else 1 := by
  rw [lowerBlockDet_diagonal]
  simp [Pi.mulSingle_apply, apply_ite (Units.val (α := x.K)), Finset.prod_ite_eq']

theorem character_lowerBlockDet_diagonal_ne_zero (d : Fin n → x.Kˣ) : χ (secondBlockDet i (dd d)) ≠ 0 := by
  rw [_root_.map_ne_zero, lowerBlockDet_diagonal]
  exact Finset.prod_ne_zero_iff.2 fun a _ => (d a).ne_zero

variable (ψ : TorusCoinvariantAlgebra σ i χ →ₐ[ℂ] ℂ)

def th : (Fin n → x.Kˣ) →* ℂ where
  toFun d := χ (secondBlockDet i (dd d)) * ψ (TorusElement σ i χ d)
  map_one' := by rw [map_one (dd (x := x) (n := n)), det2_one, map_one, Te_map_one, map_one, one_mul]
  map_mul' d e := by
    rw [map_mul (dd (x := x) (n := n)), det2_mul (show dd d ∈ Lev x n i from diag_lev i d), map_mul, Te_map_mul, map_mul]
    ring

def coordinateCharacterHom (k : Fin n) : x.Kˣ →* ℂ where
  toFun z := th ψ (Pi.mulSingle k z) * (Real.sqrt ‖(z : x.K)‖ : ℂ) ^ (-ModulusExponent k)
  map_one' := by simp
  map_mul' y z := by
    rw [Pi.mulSingle_mul, map_mul, Units.val_mul, norm_mul, Real.sqrt_mul (norm_nonneg _), Complex.ofReal_mul, mul_zpow]
    ring

def OccurringCharacter (k : Fin n) : x.Kˣ →* ℂˣ := (coordinateCharacterHom ψ k).toHomUnits

theorem Cs_apply (k : Fin n) (z : x.Kˣ) :
    ((OccurringCharacter ψ k z : ℂˣ) : ℂ) = th ψ (Pi.mulSingle k z) * (Real.sqrt ‖(z : x.K)‖ : ℂ) ^ (-ModulusExponent k) := rfl

def cv (k : Fin n) : ℂ := ψ (TorusElement σ i χ (Pi.mulSingle k (unif x.v))) * sq x ^ ModulusExponent k

variable {ψ} {y : JacquetModuleOfRep σ.π i}

theorem Cs_unit (hy : IsCompactLeviFixed σ χ y) (h : CharacterOccursAt (TorusCoinvariantAlgebra σ i χ) (jacquetToBorelCoinvariants σ i y) ψ) (k : Fin n) {u : x.Kˣ}
    (hu : Valued.v (u : x.K) = 1) : ((OccurringCharacter ψ k u : ℂˣ) : ℂ) = if i ≤ k.val then χ u else 1 := by
  have e : ψ (TorusElement σ i χ (Pi.mulSingle k u)) = 1 :=
    ev_unit hy h fun a => by rw [Pi.mulSingle_apply]; split_ifs <;> simp [hu]
  have hn : ‖(u : x.K)‖ = 1 := by rw [SymplecticTransfer.norm_of_val x.v (k := 0) (by rw [hu]; rfl)]; simp
  rw [Cs_apply, hn, th, MonoidHom.coe_mk, OneHom.coe_mk, e, lowerBlockDet_diagonal_mulSingle]
  split_ifs <;> simp

theorem Cs_unif (hy : IsCompactLeviFixed σ χ y) (h : CharacterOccursAt (TorusCoinvariantAlgebra σ i χ) (jacquetToBorelCoinvariants σ i y) ψ) (k : Fin n) {ϖ : x.Kˣ} (hϖ : Valued.v (ϖ : x.K) = WithZero.exp (-1 : ℤ))
    (hχ : χ ϖ = 1) : ((OccurringCharacter ψ k ϖ : ℂˣ) : ℂ) = cv ψ k := by
  have e : ψ (TorusElement σ i χ (Pi.mulSingle k ϖ)) = ψ (TorusElement σ i χ (Pi.mulSingle k (unif x.v))) := by
    have e1 : Valued.v ((ϖ * (unif x.v)⁻¹ : x.Kˣ) : x.K) = 1 := by
      rw [Units.val_mul, map_mul, Units.val_inv_eq_inv_val, map_inv₀, hϖ, UnitarySimilitudeShimura.HeckePolynomialTransfer.val_unif, mul_inv_cancel₀ (by simp)]
    have := ev_unit hy h (d := Pi.mulSingle k (ϖ * (unif x.v)⁻¹)) fun a => by
      rw [Pi.mulSingle_apply]; split_ifs
      · exact e1
      · simp
    rw [← mul_one (ψ (TorusElement σ i χ (Pi.mulSingle k (unif x.v)))), ← this, ← map_mul, ← Te_map_mul, ← Pi.mulSingle_mul,
      mul_comm ϖ, mul_inv_cancel_left]
  have hn : (Real.sqrt ‖(ϖ : x.K)‖ : ℂ) = (sq x)⁻¹ := by
    rw [SymplecticTransfer.norm_of_val x.v hϖ, _root_.zpow_neg_one, Real.sqrt_inv, Complex.ofReal_inv]; rfl
  rw [Cs_apply, hn, _root_.inv_zpow', neg_neg, th, MonoidHom.coe_mk, OneHom.coe_mk, e, lowerBlockDet_diagonal_mulSingle, cv]
  split_ifs <;> simp [hχ]

theorem characterValue_ne_zero₂ (k : Fin n) : cv ψ k ≠ 0 := by
  refine mul_ne_zero (fun h => ?_) (zpow_ne_zero _ sq_ne)
  have := congrArg ψ (Te_map_one σ i χ)
  rw [← mul_inv_cancel (Pi.mulSingle k (unif x.v) : Fin n → x.Kˣ), Te_map_mul, map_mul, h, zero_mul, map_one] at this
  exact zero_ne_one this

theorem block_val {f : Fin m ↪ Fin n} {r : ℕ} (hr : r ≤ m) {s : ℤ}
    (hs : ∀ a : Fin m, ModulusExponent (f a) = ((m : ℤ) - 1 - 2 * a.val) + s) {u : BorelCoinvariantModule σ} (h : CharacterOccursAt (TorusCoinvariantAlgebra σ i χ) u ψ) {c : ℂ}
    (hk : ∃ k : ℕ, ((BlockOperatorOnCoinvariants σ χ i f r - c • 1) ^ k) u = 0) :
    c = sq x ^ (r * (m - r)) * (sq x ^ (-s)) ^ r * ((univ : Finset (Fin m)).val.map fun a => cv ψ (f a)).esymm r := by
  let P : TorusCoinvariantAlgebra σ i χ := (δnh x.v (ind (UnitarySimilitudeShimura.HeckePolynomialTransfer.Lj m r)) : ℂ) • ∑ S ∈ powersetCard r univ, ((δnh x.v (ind S) : ℂ))⁻¹ •
    TorusElement σ i χ (Function.extend f (fun a => unif x.v ^ ind S a) fun _ => 1)
  have hP : P.1 = BlockOperatorOnCoinvariants σ χ i f r := by
    simp only [P, BlockOperatorOnCoinvariants, Subalgebra.coe_smul, AddSubmonoidClass.coe_finset_sum, TorusElement]
  obtain ⟨k, hk⟩ := hk
  rw [← h.nil (r := P) (c := c) (k := k) (by rw [hP]; exact hk)]
  simp only [P, map_smul, map_sum, smul_eq_mul, Finset.esymm_map_val, modulusNegHalf_indicator_eq_prod, prod_Lj_zpow_eq_pow hr]
  rw [mul_assoc, Finset.mul_sum _ _ ((sq x ^ (-s)) ^ r)]
  refine congrArg _ (Finset.sum_congr rfl fun S hS => ?_)
  have e : Function.extend f (fun a => unif x.v ^ ind S a) (fun _ => 1) = ∏ a ∈ S, Pi.mulSingle (f a) (unif x.v) := by
    funext c
    rw [Finset.prod_apply]
    by_cases hc : ∃ a, f a = c
    · obtain ⟨a, rfl⟩ := hc
      rw [f.injective.extend_apply]
      simp [Pi.mulSingle_apply, ind, Finset.prod_ite_eq]
    · rw [Function.extend_apply' _ _ _ hc, Finset.prod_eq_one]
      exact fun a _ => Pi.mulSingle_eq_of_ne (fun e => hc ⟨a, e.symm⟩) _
  let TeH : (Fin n → x.Kˣ) →* TorusCoinvariantAlgebra σ i χ := ⟨⟨TorusElement σ i χ, Te_map_one σ i χ⟩, Te_map_mul σ i χ⟩
  rw [e, show ∀ d, ψ (TorusElement σ i χ d) = ((ψ : TorusCoinvariantAlgebra σ i χ →* ℂ).comp TeH) d from fun _ => rfl, map_prod, ← (Finset.mem_powersetCard.1 hS).2, ← Finset.prod_const,
    ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun a _ => ?_
  show _ * ψ (TorusElement σ i χ _) = sq x ^ (-s) * (ψ (TorusElement σ i χ _) * sq x ^ ModulusExponent (f a))
  rw [hs, zpow_add₀ sq_ne, ← _root_.zpow_neg, neg_neg, _root_.zpow_neg]
  have := zpow_ne_zero s (sq_ne (x := x))
  field_simp

end ArtinGaloisProofs.BorelFunctionalGoodOrdering
