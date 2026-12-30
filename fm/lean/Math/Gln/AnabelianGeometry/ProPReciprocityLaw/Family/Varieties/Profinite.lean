import Gln.AnabelianGeometry.ProPReciprocityLaw.Family.Varieties.Basic
import Gln.AnabelianGeometry.ProPReciprocityLaw.Motives.FaltingsDictionary
import Gln.AnabelianGeometry.TeichmullerForms.Siegel.ConjugateTorus.Torsion
import Gln.AnabelianGeometry.TeichmullerForms.Siegel.Galois.Moduli
import Gln.AnabelianGeometry.TeichmullerForms.Siegel.Galois.Products
import Gln.AnabelianGeometry.TeichmullerForms.Siegel.StrongApproximation

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Family.Varieties.Profinite
open Matrix Motives.Adelic
open Forms.Siegel hiding theta theta_eq_realTheta
open Forms.Siegel.Galois hiding IsConjugate IsHom
open AbelianUniformBounds (ProfiniteIntegerRing)

variable {g a b c N : ℕ} {R : Type} [CommRing R] {σ : ℂ ≃+* ℂ}
  {Ω Ω' : Matrix (Fin g) (Fin g) ℂ}

theorem riemannForm_eq_pairing (x y : Fin (g + g) → R) :
    x ⬝ᵥ riemannForm R g *ᵥ y = pairing (toForms x) (toForms y) := by
  simp [riemannForm, pairing, toForms, dotProduct, mulVec, Fin.sum_univ_add, one_apply,
    Finset.sum_add_distrib, add_comm, -Fin.natAdd_eq_addNat]

theorem toForms_surjective : Function.Surjective (toForms (g := g) (R := R)) := fun y =>
  ⟨Fin.append (fun i => -y (.inr i)) fun i => y (.inl i), by
    ext (i | i) <;> simp [toForms, -Fin.natAdd_eq_addNat]⟩

theorem toForms_add (x y : Fin (g + g) → R) : toForms (x + y) = toForms x + toForms y := by
  ext (i | i) <;> simp [toForms, add_comm]

theorem ofForms_J : ofForms (J (Fin g) R) = -riemannForm R g := by
  rw [eq_comm, neg_eq_iff_eq_neg, ← map_neg, J, fromBlocks_neg, ofForms_fromBlocks]
  simp [riemannForm]

theorem ofForms_transpose (u : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) R) :
    ofForms uᵀ = (ofForms u)ᵀ := by
  rw [← fromBlocks_toBlocks u]
  simp [fromBlocks_transpose, ofForms_fromBlocks]

theorem scales_iff_riemannForm {ν : R} {u : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) R} :
    Scales ν u ↔ (ofForms u)ᵀ * riemannForm R g * ofForms u = ν • riemannForm R g := by
  rw [scales_iff, ← ofForms.injective.eq_iff]
  simp only [map_mul, map_smul, ofForms_J, ofForms_transpose, mul_neg, neg_mul, smul_neg, neg_inj]

def homOfForms : Matrix (Fin b ⊕ Fin b) (Fin a ⊕ Fin a) R ≃ Matrix (Fin (b + b)) (Fin (a + a)) R :=
  .trans ⟨fun φ => J (Fin b) R * φ * -J (Fin a) R, fun φ => J (Fin b) R * φ * -J (Fin a) R,
    fun φ => by simp [Matrix.mul_assoc, J_squared, ← Matrix.mul_assoc (J (Fin b) R) (J (Fin b) R)],
    fun φ => by simp [Matrix.mul_assoc, J_squared, ← Matrix.mul_assoc (J (Fin b) R) (J (Fin b) R)]⟩
    (reindex finSumFinEquiv finSumFinEquiv)

theorem homOfForms_apply (φ : Matrix (Fin b ⊕ Fin b) (Fin a ⊕ Fin a) R) :
    homOfForms φ = reindex finSumFinEquiv finSumFinEquiv (J (Fin b) R * φ * -J (Fin a) R) := rfl

theorem homOfForms_square (u : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) R) : homOfForms u = ofForms u := rfl

theorem homOfForms_mul (ψ : Matrix (Fin c ⊕ Fin c) (Fin b ⊕ Fin b) R)
    (φ : Matrix (Fin b ⊕ Fin b) (Fin a ⊕ Fin a) R) : homOfForms (ψ * φ) = homOfForms ψ * homOfForms φ := by
  simp only [homOfForms_apply, reindex_apply, submatrix_mul_equiv]
  simp [Matrix.mul_assoc, J_squared, ← Matrix.mul_assoc (J (Fin b) R) (J (Fin b) R)]

theorem homOfForms_ofInt (φ : Matrix (Fin b ⊕ Fin b) (Fin a ⊕ Fin a) ℤ) :
    homOfForms (ofInt R φ) = ofInt R (homOfForms φ) := by
  simp only [homOfForms_apply, ← J_transpose]
  rw [← ofInt_J, ← ofInt_J (ι := Fin a), ← ofInt_transpose, ← ofInt_mul, ← ofInt_mul]
  rfl

theorem isHom_homOfForms {A : Matrix (Fin a) (Fin a) ℂ} {B : Matrix (Fin b) (Fin b) ℂ}
    (hA : IsPeriodMatrix A) (hB : IsPeriodMatrix B) {φ} : IsHom A B (homOfForms φ) ↔ Galois.IsHom A B φ := by
  rw [Motives.Subvarieties.isHom_iff hA hB, Galois.IsHom, ← homOfForms.injective.eq_iff]
  simp only [homOfForms_mul, homOfForms_square, ofForms_complexStructure, homOfForms_ofInt,
    Matrix.mul_neg, Matrix.neg_mul, neg_inj]
  rfl

theorem congr_ofForms {u U} (h : Congr N u (ofInt ProfiniteIntegerRing U)) :
    Congr N (ofForms (g := g) u) (ofInt ProfiniteIntegerRing (ofForms U)) := by
  rw [← homOfForms_square U, ← homOfForms_ofInt]
  exact fun _ _ => ((Congr.refl (J (Fin g) ProfiniteIntegerRing)).mul h).mul (.refl (-J (Fin g) ProfiniteIntegerRing)) _ _

theorem map_mulVec_div (φ : Matrix (Fin b) (Fin a) ℤ) (m : Fin a → ℤ) (t : ℝ) :
    (φ.map (Int.cast : ℤ → ℝ) *ᵥ fun i => m i / t) = fun i => (φ *ᵥ m) i / t := by
  ext i
  simp [mulVec, dotProduct, Finset.sum_div, mul_div_assoc]

theorem coord_apply_zero (x : Fin (g + g) → ℝ) : coord Ω x 0 = theta Ω x := by
  simp [coord, ← Pi.zero_def]

theorem e_pow (z : ℂ) (k : ℕ) : e z ^ k = e (k * z) := by
  rw [e, e, ← Complex.exp_nat_mul, mul_left_comm]

theorem isPrimitiveRoot_e (hN : N ≠ 0) : IsPrimitiveRoot (e (1 / N)) N := by
  simpa only [e, mul_one_div] using Complex.isPrimitiveRoot_exp N hN

theorem map_eq_pow (hN : N ≠ 0) (f : ProfiniteIntegerRing →+* ZMod N) (σ : ℂ ≃+* ℂ) {ζ : ℂ} (hζ : ζ ^ N = 1) :
    σ ζ = ζ ^ (f (cyclotomic σ)).val := by
  have : NeZero N := ⟨hN⟩
  obtain ⟨i, -, rfl⟩ := (isPrimitiveRoot_e hN).eq_pow_of_pow_eq_one hζ
  obtain ⟨k, hk⟩ := exists_int (cyclotomic σ) hN.bot_lt
  rw [map_pow, pow_right_comm, (cyclotomic_spec hN.bot_lt).2 hk, e_pow (1 / N), mul_one_div,
    ← Int.cast_natCast (ZMod.val _)]
  congr 1
  rw [e_div_eq_iff hN.bot_lt, ← ZMod.intCast_eq_intCast_iff_dvd_sub]
  simpa [sub_eq_zero] using map_dvd f hk

theorem toPadic_cyclotomic (l : ℕ) [hl : Fact l.Prime] (σ : ℂ ≃+* ℂ) :
    toPadic l (cyclotomic σ) = cyclotomicCharacter ℂ l σ := by
  refine PadicInt.ext_of_toZModPow.1 fun n => ZMod.val_injective _ ?_
  have hN := pow_ne_zero n hl.out.ne_zero
  have hζ := isPrimitiveRoot_e hN
  exact hζ.pow_inj (ZMod.val_lt _) (ZMod.val_lt _)
    ((map_eq_pow hN ((PadicInt.toZModPow n).comp (toPadic l)) σ hζ.1).symm.trans
      (cyclotomicCharacter.spec l σ _ hζ.1))

theorem isConjugate_of_realTheta (h : IsPeriodMatrix Ω) (h' : IsPeriodMatrix Ω') {γ} (hγ : Scales 1 γ)
    {κ : ℂ} (hκ : κ ≠ 0) (H : ∀ y, realTheta Ω y = κ * realTheta Ω' (ofInt ℝ γ *ᵥ y)) :
    Galois.IsConjugate 1 Ω Ω' (ofInt ProfiniteIntegerRing γ) := by
  refine ⟨h, h', by simpa [ofInt] using hγ.map (Int.castRingHom ProfiniteIntegerRing), κ, hκ, fun y => ?_⟩
  rw [RingAut.one_apply, adelicTheta_ofInt, ratTheta, ratTheta, H]
  congr 2
  ext i
  simp [mulVec, dotProduct]

theorem exists_congr_one (h : IsPeriodMatrix Ω) (hσ : ∀ ζ : ℂ, ζ ^ 32 = 1 → σ ζ = ζ) :
    ∃ Ω' u, Galois.IsConjugate σ Ω Ω' u ∧ Congr 32 u 1 := by
  obtain ⟨τ, u, k⟩ := Galois.exists_isConjugate σ (τ := Ω) h
  have hw := k.isSimilitude 2
  have hd := (isSimilitude_diagonal (padicCyclotomic 2 σ)).mul hw.inv
  rw [mul_inv_cancel] at hd
  have nhd (w : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ_[2]) : {B | Congr (2 ^ 5) B w} ∈ nhds w :=
    (hasBasis_congr w).mem_iff.2 ⟨5, trivial, le_rfl⟩
  obtain ⟨γ, hγ, near⟩ := hd.exists_int_near (nhd _)
  obtain ⟨hτ, κ, hκ, -, H, -⟩ := transformation 2 (Fin g) γ hγ τ k.target
  refine ⟨_, _, (isConjugate_of_realTheta k.target hτ hγ.pairing_eq (inv_ne_zero hκ)
    fun y => (eq_inv_mul_iff_mul_eq₀ hκ).2 (H y).symm).mul k, ?_⟩
  have hν := map_dvd (toPadic 2) ((cyclotomic_spec (σ := σ) (N := 32) (k := 1) (by norm_num)).1
    (by rw [hσ _ (isPrimitiveRoot_e (by norm_num)).1, Int.cast_one]))
  rw [map_natCast, Int.cast_one, map_sub, map_one] at hν
  have H : Congr (2 ^ 5) ((ofInt ProfiniteIntegerRing γ * u).map (toPadic 2)) ((toPadic 2).mapMatrix 1) := by
    rw [Matrix.map_mul, ofInt_map, map_one]
    refine (Congr.mul near.out (.refl (u.map (toPadic 2)))).trans ?_
    rw [nonsing_inv_mul_cancel_right _ _ ((isUnit_iff_isUnit_det _).1 hw.isUnit), ← fromBlocks_one]
    rintro (i | i) (j | j)
    · simpa only [one_smul] using! Congr.smul hν (1 : Matrix (Fin g) (Fin g) ℤ_[2]) i j
    all_goals exact ⟨0, (sub_self _).trans (mul_zero _).symm⟩
  refine fun i j => ConjugateTorus.dvd_of_dvd_toPadic (p := 2) (r := 5) ?_
  rw [map_sub, ← Nat.cast_pow]
  exact H i j

structure IsMatrix (σ : ℂ ≃+* ℂ) (Ω Ω' : Matrix (Fin g) (Fin g) ℂ)
    (u : Matrix (Fin (g + g)) (Fin (g + g)) ProfiniteIntegerRing) : Prop where
  forms : Galois.IsConjugate σ Ω Ω' (ofForms.symm u)
  level : ∀ N : ℕ, N ≠ 0 → ∃ U, Congr N u (ofInt ProfiniteIntegerRing U) ∧ ∃ κ : ℂ, ∀ m : Fin (g + g) → ℤ,
    σ ∘ coord Ω (fun i => m i / N) = κ • coord Ω' fun i => (U *ᵥ m) i / N

theorem isMatrix_of_congr {u} (h : Galois.IsConjugate σ Ω Ω' u) (hu : Congr 32 u 1) :
    IsMatrix σ Ω Ω' (ofForms u) := by
  refine ⟨by rwa [ofForms.symm_apply_apply], fun N hN => ?_⟩
  have h8 : 0 < 8 * N := by omega
  obtain ⟨U, hU⟩ : ∃ U, Congr (2 * (4 * (8 * N)) ^ 2) u (ofInt ProfiniteIntegerRing U) :=
    let ⟨_, hU⟩ := exists_represents u
    ⟨_, hU _ (by positivity)⟩
  obtain ⟨κ, hκ⟩ := map_torsionCoord h h8 hU
  have hU₁ : Congr 32 U 1 :=
    congr_ofInt.1 ((hU.of_dvd ⟨(8 * N) ^ 2, by ring⟩).symm.trans (by simpa using hu))
  refine ⟨_, congr_ofForms (hU.of_dvd ⟨2048 * N, by ring⟩), κ, fun m => funext fun β => ?_⟩
  have H (τ : Matrix (Fin g) (Fin g) ℂ) (m : Fin (g + g) → ℤ) :
      (coord τ fun i => m i / N) = torsionPoint τ (8 * N) m :=
    congrArg _ (funext fun i => by push_cast; ring)
  obtain ⟨w, hw⟩ := hU₁.mulVec (toForms fun i => (β i : ℕ))
  rw [H, H, Function.comp_apply, Pi.smul_apply, smul_eq_mul, torsionPoint_eq h8.ne',
    torsionPoint_eq h8.ne', hκ, toForms_mulVec, funext hw]
  congr 1
  simpa [pairing] using
    torsionCoord_add (Ω := Ω') h8.ne' (U *ᵥ toForms m) (toForms fun i => (β i : ℕ)) 0 w

theorem factor_ne_zero (h : IsPeriodMatrix Ω) {x} {κ : ℂ} {v} (k : σ ∘ coord Ω x = κ • v) : κ ≠ 0 := by
  rintro rfl
  exact coord_ne_zero h x (funext fun β => by simpa using congrFun k β)

theorem proportional_of_carries (h : IsPeriodMatrix Ω) {Ω'' x x' x''} (k' : Carries σ Ω Ω' x x')
    (k'' : Carries σ Ω Ω'' x x'') : ∃ κ : ℂ, coord Ω' x' = κ • coord Ω'' x'' := by
  obtain ⟨κ', k'⟩ := k'
  obtain ⟨κ'', k''⟩ := k''
  exact ⟨κ'⁻¹ * κ'', by rw [mul_smul, ← k'', k', inv_smul_smul₀ (factor_ne_zero h k')]⟩

theorem exists_isMatrix (h : IsPeriodMatrix Ω) (h' : IsPeriodMatrix Ω') (k : IsConjugate σ Ω Ω') :
    ∃ u, IsMatrix σ Ω Ω' u := by
  obtain ⟨τ, u, hu, h32⟩ := exists_congr_one h k.1
  obtain ⟨t, ht⟩ := proportional_of_carries h (map_null hu h32) k.2
  obtain ⟨W, hW, -, H⟩ := exists_of_null_eq h' hu.target ht
  refine ⟨ofInt ProfiniteIntegerRing W * ofForms u, ?_, fun N hN => ?_⟩
  · obtain ⟨W, rfl⟩ := ofForms.surjective W
    rw [ofInt, ← ofForms_ofInt, ← map_mul, ofForms.symm_apply_apply]
    refine (isConjugate_of_realTheta hu.target h' (scales_iff_riemannForm.2 (by rwa [one_smul]))
      (factor_ne_zero (σ := 1) hu.target ht) (toForms_surjective.forall.2 fun x => ?_)).mul hu
    simpa only [Pi.smul_apply, smul_eq_mul, coord_apply_zero, theta_eq_realTheta, ← ofForms_ofInt,
      toForms_mulVec] using congrFun (H x) 0
  · obtain ⟨U, hU, κ, hκ⟩ := (isMatrix_of_congr hu h32).level N hN
    refine ⟨W * U, by rw [ofInt_mul]; exact (Congr.refl _).mul hU, κ * t, fun m => ?_⟩
    rw [hκ, H, smul_smul, map_mulVec_div, mulVec_mulVec]

def point (N : ℕ) (m : Fin a → ℤ) : Fin a → ℝ := fun i => m i / (N / 4)

theorem point_two_smul (m : Fin a → ℤ) : point N (2 • m) = fun i => 8 * (m i : ℝ) / N := by
  ext i
  simp [point, div_div_eq_mul_div]
  ring

theorem map_mulVec_point (φ : Matrix (Fin b) (Fin a) ℤ) (m : Fin a → ℤ) :
    φ.map (Int.cast : ℤ → ℝ) *ᵥ point N m = point N (φ *ᵥ m) := map_mulVec_div ..

theorem cast_mulVec (φ : Matrix (Fin b) (Fin a) ℤ) (m : Fin a → ℤ) :
    (fun i => ((φ *ᵥ m) i : R)) = ofInt R φ *ᵥ fun i => (m i : R) := by
  ext i
  simp [mulVec, dotProduct]

namespace IsMatrix
variable {u : Matrix (Fin (g + g)) (Fin (g + g)) ProfiniteIntegerRing}

theorem multiplier (k : IsMatrix σ Ω Ω' u) (f : ProfiniteIntegerRing →+* R) :
    (u.map f)ᵀ * riemannForm R g * u.map f = f (cyclotomic σ) • riemannForm R g := by
  simpa only [← ofForms_map, ofForms.apply_symm_apply] using
    scales_iff_riemannForm.1 (k.forms.scales.map f)

theorem carries_iff (k : IsMatrix σ Ω Ω' u) (hN : N ≠ 0) (f : ProfiniteIntegerRing →+* ZMod N) {m x'} :
    Carries σ Ω Ω' (point N m) x' ↔ ∃ m', x' = point N m' ∧
      (fun i => (m' i : ZMod N)) = u.map f *ᵥ fun i => (m i : ZMod N) := by
  obtain ⟨U, hU, κ, hκ⟩ := k.level N hN
  have H : σ ∘ coord Ω (point N m) = κ • coord Ω' (point N (U *ᵥ m)) := by
    have (m : Fin (g + g) → ℤ) : point N m = fun i => (((4 : ℤ) • m) i : ℤ) / (N : ℝ) := by
      ext i
      simp [point, div_div_eq_mul_div, mul_comm]
    rw [this, this, hκ, mulVec_smul]
  rw [map_eq_of_congr hU, ← cast_mulVec]
  constructor
  · intro hx
    obtain ⟨w, hw⟩ := (coord_eq_smul_iff k.forms.target _ _).1
      (proportional_of_carries k.forms.source hx ⟨κ, H⟩)
    refine ⟨fun i => (U *ᵥ m) i + N * w i, funext fun i => ?_, by simp⟩
    rw [sub_eq_iff_eq_add'.1 (hw i), point, point]
    push_cast
    field_simp
  · rintro ⟨m', rfl, hm⟩
    choose w hw using fun i => (ZMod.intCast_eq_intCast_iff_dvd_sub ..).1 (congrFun hm i)
    obtain ⟨t, ht⟩ := (coord_eq_smul_iff k.forms.target (point N (U *ᵥ m)) (point N m')).2
      ⟨w, fun i => by rw [point, point, ← sub_div, ← Int.cast_sub, hw]; push_cast; field_simp⟩
    exact ⟨κ * t, by rw [H, ht, smul_smul]⟩

theorem isTateMatrix (k : IsMatrix σ Ω Ω' u) (l : ℕ) [hl : Fact l.Prime] :
    IsTateMatrix σ Ω Ω' (u.map (toPadic l)) := fun n m m' hm => by
  rw [torsionPoint, torsionPoint, ← point_two_smul, ← point_two_smul]
  refine (k.carries_iff (pow_ne_zero n hl.out.ne_zero)
    ((PadicInt.toZModPow n).comp (toPadic l))).2 ⟨_, rfl, ?_⟩
  simp only [two_nsmul, Pi.add_apply, Int.cast_add]
  exact (congrArg₂ (· + ·) hm hm).trans (mulVec_add ..).symm

theorem exists_hom {A A' : Matrix (Fin a) (Fin a) ℂ} {v φ} (kA : IsMatrix σ A A' v) (k : IsMatrix σ Ω Ω' u)
    (hφ : IsHom A Ω φ) : ∃ φ', IsHom A' Ω' φ' ∧ u * ofInt ProfiniteIntegerRing φ = ofInt ProfiniteIntegerRing φ' * v := by
  obtain ⟨φ, rfl⟩ := homOfForms.surjective φ
  obtain ⟨φ', hφ', H⟩ := kA.forms.exists_hom k.forms
    ((isHom_homOfForms kA.forms.source k.forms.source).1 hφ)
  refine ⟨_, (isHom_homOfForms kA.forms.target k.forms.target).2 hφ', ?_⟩
  simpa only [homOfForms_mul, homOfForms_ofInt, homOfForms_square, AlgEquiv.apply_symm_apply] using
    congrArg homOfForms H

end IsMatrix

theorem coord_intCast (m : Fin (g + g) → ℤ) (β : Quarter g) :
    ∃ ζ : ℂ, ζ ^ 32 = 1 ∧ ∀ Ω, coord Ω (fun i => m i) β = ζ * null Ω β := by
  obtain ⟨t, ht⟩ : ∃ t : ℤ,
      t = pairing (toForms fun i => ((β i : ℕ) : ℤ)) (toForms m) + 2 * splitForm (toForms m) := ⟨_, rfl⟩
  refine ⟨e (t / 4), by rw [e_pow]; exact Theta.e_eq_one_iff.2 ⟨8 * t, by push_cast; ring⟩, fun Ω => ?_⟩
  simp only [null, coord, mulVec_zero, dotProduct_zero, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
    one_mul, zero_add, theta_eq_realTheta]
  rw [toForms_add, add_comm (toForms _), toForms_intCast, realTheta_add_int, ← mul_assoc, e, e,
    ← Complex.exp_add, riemannForm_eq_pairing, ht]
  congr 2
  simp only [pairing, splitForm, toForms, Sum.elim_inl, Sum.elim_inr]
  push_cast
  simp only [Finset.mul_sum, Finset.sum_div, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem IsMatrix.map_four {u} (k : IsMatrix σ Ω Ω' u) (h : IsConjugate σ Ω Ω') (f : ProfiniteIntegerRing →+* ZMod 4) :
    u.map f = 1 := by
  refine Matrix.ext_iff_mulVec.2 (ZMod.intCast_surjective.comp_left.forall.2 fun m => ?_)
  obtain ⟨t, ht⟩ := h.2
  have hp (m : Fin (g + g) → ℤ) : point 4 m = fun i => (m i : ℝ) := by ext; simp [point]
  obtain ⟨m', hm, H⟩ := (k.carries_iff four_ne_zero f (m := m) (x' := point 4 m)).1 ⟨t, funext fun β => by
    obtain ⟨ζ, hζ, H⟩ := coord_intCast m β
    rw [hp, Function.comp_apply, Pi.smul_apply, H, H, map_mul, h.1 ζ hζ, ← mul_smul_comm]
    exact congrArg _ (congrFun ht β)⟩
  obtain rfl : m = m' := by simpa [hp, funext_iff] using hm
  exact H.symm.trans (one_mulVec _).symm

end MainClauses.AnabelianReciprocity.ProP.Family.Varieties.Profinite
