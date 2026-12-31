import Gln.ArtinConjecture.AllFields.PatchedComplexes.Measures.LinearForms
import Gln.ArtinConjecture.AllFields.EveryField.BlockStep.XiMeasureDefs
import Gln.ArtinConjecture.AllFields.Monodromy.Lemmas
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Representations.Basic
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.XiDerivativeEvaluation
open ArtinSoluble Iwasawa IsLocalRing ArtinAllFields ArtinAllFields.CyclicPatchedModules ArtinAllFields.EF.BlockStep₂
variable {p n : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {T T' : F.Lev} {O : Type} [CommRing O] [CA.IsCNL O]
  {χ : F.G →* Oˣ}

theorem toG_out (x : ClassGroupModTorsion T) : toG T (ClassGroupModTorsion.out x) = x := Function.surjInv_eq (toG_surjective T) x

section
variable (hT : ∀ g, toG T g = 1 → χ g = 1)
include hT

omit [CA.IsCNL O] in
theorem chi_congr {g g' : F.G} (e : toG T g = toG T g') : χ g = χ g' := by
  have := hT (g'⁻¹ * g) (by rw [map_mul, map_inv, e, inv_mul_cancel])
  rw [map_mul, map_inv, inv_mul_eq_one] at this
  exact this.symm

omit [CA.IsCNL O] in
theorem chi_out (g : F.G) : χ (ClassGroupModTorsion.out (toG T g)) = χ g := chi_congr hT (toG_out _)

omit [CA.IsCNL O] in
theorem psi_mul (x y : ClassGroupModTorsion T) : χ⁻¹ (ClassGroupModTorsion.out (x * y)) = χ⁻¹ (ClassGroupModTorsion.out x) * χ⁻¹ (ClassGroupModTorsion.out y) := by
  simp only [MonoidHom.inv_apply, ← mul_inv]
  rw [← map_mul, chi_congr hT (g := ClassGroupModTorsion.out (x * y)) (g' := ClassGroupModTorsion.out x * ClassGroupModTorsion.out y) (by simp [map_mul, toG_out])]

omit [CA.IsCNL O] in
theorem psi_one : χ⁻¹ (ClassGroupModTorsion.out (1 : ClassGroupModTorsion T)) = 1 := by
  have := psi_mul hT (1 : ClassGroupModTorsion T) 1
  rwa [one_mul, left_eq_mul] at this

omit [CA.IsCNL O] in
theorem psi_pow (x : ClassGroupModTorsion T) : ∀ m : ℕ, χ⁻¹ (ClassGroupModTorsion.out (x ^ m)) = χ⁻¹ (ClassGroupModTorsion.out x) ^ m
  | 0 => by rw [pow_zero, pow_zero, psi_one hT]
  | m + 1 => by rw [pow_succ, pow_succ, psi_mul hT, psi_pow x m]

end

omit [CA.IsCNL O] in
theorem cast_val_add (hp : (p : O) = 0) (a b : ZMod p) : ((a + b).val : O) = a.val + b.val := by
  rw [ZMod.val_add, ← Nat.cast_add]
  conv_rhs => rw [← Nat.mod_add_div (a.val + b.val) p, Nat.cast_add, Nat.cast_mul, hp, zero_mul, add_zero]

variable (T χ) in
def lo : ClassGroupModTorsion T → O := fun x => (χ⁻¹ (ClassGroupModTorsion.out x) : O)

variable (χ) in
def ld (η : ClassGroupModTorsion T →* Multiplicative (ZMod p)) : ClassGroupModTorsion T → O := fun x => ((η x).toAdd.val : O) * χ⁻¹ (ClassGroupModTorsion.out x)

theorem der_one (μ : Iwasawa O (ClassGroupModTorsion T)) : der χ μ 1 = integ μ (lo T χ) := by
  refine congrArg (integ μ) (funext fun x => ?_)
  simp [lo, ZMod.val_one]

theorem der_hom (μ : Iwasawa O (ClassGroupModTorsion T)) (η : ClassGroupModTorsion T →* Multiplicative (ZMod p)) :
    der χ μ (fun g => (η (toG T g)).toAdd) = integ μ (ld χ η) := by
  refine congrArg (integ μ) (funext fun x => ?_)
  simp [ld, toG_out]

variable (hp : (p : O) = 0) (hs : ∀ g, ¬ IsUnit ((χ g : O) - 1)) (hT : ∀ g, toG T g = 1 → χ g = 1)
include hp hs hT

theorem lo_letter : IsLetter (lo T χ) := fun m => by
  have : CharP O p := (CharP.charP_iff_prime_eq_zero Fact.out).2 hp
  refine ⟨⟨_, IsFiniteZpModule.isOpen_range_pow (p := p) (ClassGroupModTorsion T) m⟩, ?_⟩
  rintro g _ ⟨x, rfl⟩
  have hx : (χ⁻¹ (ClassGroupModTorsion.out x) : O) - 1 ∈ maximalIdeal O := by
    have := hs (ClassGroupModTorsion.out x)⁻¹
    rwa [map_inv, ← MonoidHom.inv_apply] at this
  simp only [lo, powMonoidHom_apply, psi_mul hT, psi_pow hT, Units.val_mul, Units.val_pow_eq_pow_val]
  rw [← mul_sub_one]
  refine Ideal.mul_mem_left _ _ (Ideal.pow_le_pow_right (Nat.lt_pow_self (Fact.out : p.Prime).one_lt).le ?_)
  rw [show (χ⁻¹ (ClassGroupModTorsion.out x) : O) ^ p ^ m - 1 = ((χ⁻¹ (ClassGroupModTorsion.out x) : O) - 1) ^ p ^ m by rw [sub_pow_char_pow, one_pow]]
  exact Ideal.pow_mem_pow hx _

theorem isLetter_ld (η : ClassGroupModTorsion T →* Multiplicative (ZMod p)) : IsLetter (ld χ η) := by
  refine IsLetter.mul (l := fun x => ((η x).toAdd.val : O)) (fun m => ?_) (lo_letter hp hs hT)
  refine ⟨⟨_, IsFiniteZpModule.isOpen_range_pow (p := p) (ClassGroupModTorsion T) 1⟩, ?_⟩
  rintro g _ ⟨x, rfl⟩
  simp

theorem conv_lo (μ : Iwasawa O (ClassGroupModTorsion T)) : conv μ (lo T χ) = integ μ (lo T χ) • lo T χ := funext fun g => by
  have h := lo_letter hp hs hT
  rw [conv, show (fun x => lo T χ (g * x)) = lo T χ g • lo T χ from funext fun x => by simp [lo, psi_mul hT], h.integ_smul]
  simp [mul_comm]

theorem integ_lo_mul (μ ν : Iwasawa O (ClassGroupModTorsion T)) : integ (μ * ν) (lo T χ) = integ μ (lo T χ) * integ ν (lo T χ) := by
  have h := lo_letter hp hs hT
  rw [← h.integ_conv, conv_lo hp hs hT, h.integ_smul]

theorem integ_mul_ld_leibniz (η : ClassGroupModTorsion T →* Multiplicative (ZMod p)) (μ ν : Iwasawa O (ClassGroupModTorsion T)) :
    integ (μ * ν) (ld χ η) = integ μ (ld χ η) * integ ν (lo T χ) + integ μ (lo T χ) * integ ν (ld χ η) := by
  have h := lo_letter hp hs hT
  have d := isLetter_ld hp hs hT η
  have c : conv μ (ld χ η) = integ μ (ld χ η) • lo T χ + integ μ (lo T χ) • ld χ η := funext fun g => by
    rw [conv, show (fun x => ld χ η (g * x)) = ld χ η g • lo T χ + lo T χ g • ld χ η from funext fun x => by
      simp [ld, lo, psi_mul hT, cast_val_add hp]; ring, (h.smul _).integ_add μ (d.smul _), h.integ_smul, d.integ_smul]
    simp; ring
  rw [← d.integ_conv, c, (h.smul _).integ_add ν (d.smul _), h.integ_smul, d.integ_smul]

theorem exists_eval : ∃ e : Iwasawa O (ClassGroupModTorsion T) →ₐ[O] O, (∀ g, e (of O (toG T g)) = χ⁻¹ g) ∧ (∀ μ, der χ μ 1 = e μ) ∧
    ∀ η : ClassGroupModTorsion T →* Multiplicative (ZMod p), ∃ D : Iwasawa O (ClassGroupModTorsion T) →ₗ[O] O, (∀ μ, der χ μ (fun g => (η (toG T g)).toAdd) = D μ) ∧
      ∀ μ ν, D (μ * ν) = D μ * e ν + e μ * D ν := by
  have h := lo_letter hp hs hT
  refine ⟨AlgHom.ofLinearMap h.integ_linear.mk' ?_ (integ_lo_mul hp hs hT), fun g => ?_, der_one, fun η =>
    ⟨(isLetter_ld hp hs hT η).integ_linear.mk', fun μ => der_hom μ η, integ_mul_ld_leibniz hp hs hT η⟩⟩
  · change integ 1 (lo T χ) = 1
    rw [← map_one (of O), h.integ_of]
    simp [lo, psi_one hT]
  · change integ (of O (toG T g)) (lo T χ) = _
    rw [h.integ_of]
    simp [lo, MonoidHom.inv_apply, chi_out hT]

variable (π : ClassGroupModTorsion T' →ₜ* ClassGroupModTorsion T) (eπ : ∀ g, π (toG T' g) = toG T g)
include eπ

theorem der_push_one (μ : Iwasawa O (ClassGroupModTorsion T')) : der χ (push O π μ) 1 = der χ μ 1 := by
  rw [der_one, der_one, (lo_letter hp hs hT).integ_push π]
  refine congrArg (integ μ) (funext fun x => ?_)
  obtain ⟨g, rfl⟩ := toG_surjective T' x
  have hT' : ∀ g, toG T' g = 1 → χ g = 1 := fun g h => hT g (by rw [← eπ, h, map_one])
  simp [lo, eπ, MonoidHom.inv_apply, chi_out hT, chi_out hT']

theorem der_push_hom (η : ClassGroupModTorsion T →* Multiplicative (ZMod p)) (μ : Iwasawa O (ClassGroupModTorsion T')) :
    der χ (push O π μ) (fun g => (η (toG T g)).toAdd) = der χ μ (fun g => ((η.comp π.toMonoidHom) (toG T' g)).toAdd) := by
  rw [der_hom, der_hom, (isLetter_ld hp hs hT η).integ_push π]
  refine congrArg (integ μ) (funext fun x => ?_)
  obtain ⟨g, rfl⟩ := toG_surjective T' x
  have hT' : ∀ g, toG T' g = 1 → χ g = 1 := fun g h => hT g (by rw [← eπ, h, map_one])
  simp [ld, eπ, MonoidHom.inv_apply, chi_out hT, chi_out hT']

theorem simple_up [IsDomain O] {μ : Iwasawa O (ClassGroupModTorsion T')} {ν a : Iwasawa O (ClassGroupModTorsion T)} (as : Associated (push O π μ) (a * ν))
    (ha : der χ a 1 ≠ 0) (z : der χ ν 1 = 0) (s : Smooth χ ν) : der χ μ 1 = 0 ∧ Smooth χ μ := by
  obtain ⟨e, -, he, hd⟩ := exists_eval hp hs hT
  obtain ⟨u, hu⟩ := as.symm
  rw [he] at z ha
  obtain ⟨η, hη⟩ := s
  refine ⟨?_, η.comp π.toMonoidHom, ?_⟩
  · rw [← der_push_one hp hs hT π eπ, he, ← hu, map_mul, map_mul, z, mul_zero, zero_mul]
  · obtain ⟨D, hD, hm⟩ := hd η
    rw [hD] at hη
    rw [← der_push_hom hp hs hT π eπ, hD, ← hu, hm, hm, map_mul, z, mul_zero, mul_zero, zero_add, zero_mul, add_zero]
    exact mul_ne_zero (mul_ne_zero ha hη) (u.isUnit.map e).ne_zero

omit π eπ

theorem der_euler_ne {ρ : MatRep F.G (Fin n) O} {φ : F.G} (h0 : (ρ φ).charpoly.eval (χ φ : O) ≠ 0) :
    der χ (1 - ρ.twistBy (toG T) φ).det 1 ≠ 0 := by
  obtain ⟨e, he0, he, -⟩ := exists_eval hp hs hT
  intro h
  rw [he, AlgHom.map_det] at h
  refine h0 ?_
  rw [Matrix.eval_charpoly]
  have : Matrix.scalar (Fin n) (χ φ : O) - ρ φ = (χ φ : O) • e.mapMatrix (1 - ρ.twistBy (toG T) φ) := by
    ext i j
    have k : (χ φ : O) * (χ⁻¹ φ : O) = 1 := by simp [MonoidHom.inv_apply]
    simp [AlgHom.mapMatrix_apply, MatRep.twistBy_apply, he0, Matrix.one_apply, Matrix.diagonal_apply, mul_sub, ← mul_assoc]
  rw [this, Matrix.det_smul, h, mul_zero]

end ArtinAllFieldsProofs.XiDerivativeEvaluation
