import Gln.GaussianModel.Foundations.Motives.Arithmetic.Main
import Mathlib.Analysis.Polynomial.CauchyBound
import Mathlib.RingTheory.Polynomial.GaussLemma

noncomputable section
namespace FiniteCoverTheory.DivisibilityMarkings.ChebotarevSplittingField
open GaussianFoundations GaussianFoundations.Motives Polynomial NumberField MulAction
open scoped Classical
variable {F : ℤ[X]} {p : ℕ} {σ : GalQ} {M : ℝ}

def whole (x : F.rootSet Qbar) : 𝓞 Qbar := ⟨F.leadingCoeff • x.1, isIntegral_leadingCoeff_smul F _ (aeval_eq_zero_of_mem_rootSet x.2)⟩

@[simp] theorem coe_whole (x : F.rootSet Qbar) : algebraMap _ Qbar (whole x) = F.leadingCoeff * x.1 := zsmul_eq_mul ..

theorem whole_smul (x : F.rootSet Qbar) : whole (σ • x) = σ • whole x := RingOfIntegers.ext (map_zsmul σ ..).symm

variable (F) in
theorem exists_disc : ∃ n : ℤ, n = ∏ x ∈ Finset.univ.offDiag, (whole (F := F) x.1 - whole x.2) := by
  refine (Arithmetic.exists_int_of_fixed (∏ x ∈ Finset.univ.offDiag, (whole (F := F) x.1 - whole x.2)).2 fun σ => ?_).imp fun n e => RingOfIntegers.ext e
  refine congrArg Subtype.val (show σ • ∏ x ∈ Finset.univ.offDiag, (whole (F := F) x.1 - whole x.2) = _ from ?_)
  rw [Finset.smul_prod']
  exact Finset.prod_equiv (toPerm σ) (by simp) fun x _ => by simp [smul_sub, whole_smul]

variable (F) in
def disc : ℤ := F.leadingCoeff * (exists_disc F).choose

theorem disc_ne_zero (n : F ≠ 0) : disc F ≠ 0 := by
  refine mul_ne_zero (by simpa) (Int.cast_ne_zero (α := 𝓞 Qbar) |>.1 ?_)
  rw [(exists_disc F).choose_spec, Finset.prod_ne_zero_iff]
  exact fun x m e => (Finset.mem_offDiag.1 m).2.2 (Subtype.ext (by simpa [n] using congrArg (algebraMap _ Qbar) (sub_eq_zero.1 e)))

section
variable (hp : p.Prime) {𝔭 : Ideal (𝓞 Qbar)} [𝔭.IsPrime] (m : (p : 𝓞 Qbar) ∈ 𝔭) (good : ¬(p : ℤ) ∣ disc F)
include hp

include m in
theorem intCast_mem {n : ℤ} : (n : 𝓞 Qbar) ∈ 𝔭 ↔ (p : ℤ) ∣ n := by
  rw [← Ideal.mem_span_singleton, (Arithmetic.liesOver hp m).over]; simp

include good

include m in
theorem eq_of_congruent {x y : F.rootSet Qbar} (h : whole x - whole y ∈ 𝔭) : x = y := by
  by_contra n
  refine good (.mul_left ((intCast_mem hp m).1 ?_) _)
  rw [(exists_disc F).choose_spec]
  exact Ideal.IsPrime.prod_mem_iff.2 ⟨(x, y), by simpa, h⟩

omit hp good in
theorem isOpen_stabilizer (x : F.rootSet Qbar) : IsOpen (stabilizer GalQ x : Set GalQ) := by
  convert GalQ.isOpen_apply x x; exact Set.ext fun _ => Subtype.ext_iff

theorem inertia_le_stabilizer (x : F.rootSet Qbar) : inertia p ≤ stabilizer GalQ x :=
  (inertia_le (Subgroup.isClosed_of_isOpen _ (isOpen_stabilizer x))).2 fun _ ⟨_, _, m, h⟩ => eq_of_congruent hp m good (whole_smul x ▸ h _)

theorem card_roots_le (f : IsFrobMod p σ) : Nat.card {z : ZMod p // F.aeval z = 0} ≤ Nat.card {x : F.rootSet Qbar // σ • x = x} := by
  obtain ⟨τ, ⟨𝔭, _, m, frob⟩, i⟩ := f
  have := Fact.mk hp
  have n : F ≠ 0 := fun e => good (by simp [disc, e])
  have split := IsAlgClosed.splits (F.map (algebraMap ℤ Qbar))
  have (z : {z : ZMod p // F.aeval z = 0}) : ∃ (a : ℤ) (x : F.rootSet Qbar), a = z.1 ∧ (F.leadingCoeff * a : ℤ) - whole x ∈ 𝔭 := by
    obtain ⟨a, e⟩ := ZMod.intCast_surjective z.1
    have dvd : (p : ℤ) ∣ F.eval a := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, ← z.2, ← e]; exact (aeval_algebraMap_apply_eq_algebraMap_eval a F).symm
    obtain ⟨s, roots⟩ : ∃ s : Multiset (F.rootSet Qbar), s.map (↑) = F.aroots Qbar := CanLift.prf _ fun x h => by simpa [rootSet_def] using h
    have : (F.leadingCoeff ^ s.card * F.eval a : ℤ) = F.leadingCoeff * (s.map fun x => (F.leadingCoeff * a : ℤ) - whole x).prod := by
      have := split.eval_eq_prod_roots a
      rw [← aroots_def, ← roots, leadingCoeff_map_of_injective (RingHom.injective_int _)] at this
      apply RingOfIntegers.coe_injective
      simp only [eval_intCast_map, eq_intCast, Int.cast_id, Multiset.map_map, Function.comp_def] at this
      simp [map_multiset_prod, ← mul_sub, Multiset.prod_map_mul, this]
      ring
    have mem := (intCast_mem hp m).2 (dvd.mul_left (F.leadingCoeff ^ s.card))
    rw [this, Ideal.IsPrime.mul_mem_iff_mem_or_mem ‹_›, intCast_mem hp m, Ideal.IsPrime.multiset_prod_mem_iff_exists_mem ‹_›] at mem
    obtain ⟨_, k, mem⟩ := mem.resolve_left fun h => good (h.mul_right _)
    obtain ⟨x, -, rfl⟩ := Multiset.mem_map.1 k
    exact ⟨a, x, e, mem⟩
  choose a x e near using this
  refine Nat.card_le_card_of_injective (fun z => ⟨x z, ?_⟩) fun z z' h => Subtype.ext ?_
  · rw [← mul_inv_cancel_left τ σ, mul_smul, mem_stabilizer_iff.1 (inertia_le_stabilizer hp good _ i)]
    have := sub_mem (near z) (add_mem (frob ((F.leadingCoeff * a z : ℤ) - whole (x z))) (𝔭.pow_mem_of_mem (near z) p hp.pos))
    rw [sub_add_cancel, smul_sub, show τ • ((F.leadingCoeff * a z : ℤ) : 𝓞 Qbar) = _ from map_intCast (MulSemiringAction.toRingHom _ _ τ) _,
      sub_sub_sub_cancel_left, ← whole_smul] at this
    exact eq_of_congruent hp m good this
  · have := sub_mem (near z) (near z')
    rw [Subtype.mk.inj h, sub_sub_sub_cancel_right, ← Int.cast_sub, intCast_mem hp m, ← mul_sub] at this
    rw [← e, ← e, eq_comm, ZMod.intCast_eq_intCast_iff_dvd_sub]
    exact ((Nat.prime_iff_prime_int.1 hp).dvd_or_dvd this).resolve_left fun h => good (h.mul_right _)

end

theorem card_rootSet_le : Fintype.card (F.rootSet Qbar) ≤ F.natDegree := by
  simpa [← Nat.card_eq_fintype_card] using ncard_rootSet_le F Qbar

theorem index_stabilizer (i : Irreducible F) (d : 0 < F.natDegree) (x : F.rootSet Qbar) : (stabilizer GalQ x).index = Fintype.card (F.rootSet Qbar) := by
  have min (x : F.rootSet Qbar) := minpoly.eq_of_irreducible (x := x.1)
    ((i.isPrimitive d.ne').irreducible_iff_irreducible_map_fraction_map (K := ℚ) |>.1 i) (by rw [aeval_map_algebraMap]; exact aeval_eq_zero_of_mem_rootSet x.2)
  have : IsPretransitive GalQ (F.rootSet Qbar) :=
    ⟨fun x y => ((Normal.minpoly_eq_iff_mem_orbit Qbar).1 ((min y).symm.trans (min x))).imp fun _ e => Subtype.ext e⟩
  rw [index_stabilizer_of_transitive, Nat.card_eq_fintype_card]

variable (d : 0 < F.natDegree) (one : 1 ≤ M) (small : ∀ k, |(F.coeff k : ℝ)| ≤ Real.exp M)
include d one small

theorem abs_disc_le : |(disc F : ℝ)| ≤ Real.exp (5 * M * F.natDegree ^ 2) := by
  have n := ne_zero_of_natDegree_gt d
  let φ : Qbar →ₐ[ℚ] ℂ := IsAlgClosed.lift
  have two : 2 ≤ Real.exp M := by linarith [Real.add_one_le_exp M]
  have root (x : F.rootSet Qbar) : ‖φ x‖ ≤ Real.exp M * Real.exp M := by
    have inj := RingHom.injective_int (algebraMap ℤ ℂ)
    have r : (F.map (algebraMap ℤ ℂ)).IsRoot (φ x) := by
      rw [IsRoot, eval_map_algebraMap]
      exact (aeval_algHom_apply (φ.restrictScalars ℤ) x.1 F).trans (by simp [aeval_eq_zero_of_mem_rootSet x.2])
    have : cauchyBound (F.map (algebraMap ℤ ℂ)) ≤ ‖Real.exp M‖₊ + 1 := by
      rw [cauchyBound, add_le_add_iff_right, leadingCoeff_map_of_injective inj]
      refine (div_le_self zero_le ?_).trans (Finset.sup_le fun k _ => by simpa [← NNReal.coe_le_coe, Int.norm_eq_abs] using small k)
      simpa [← NNReal.coe_le_coe, Int.norm_eq_abs] using Int.cast_le (R := ℝ) |>.2 (Int.one_le_abs (leadingCoeff_ne_zero.2 n))
    have : ‖φ x‖ ≤ ‖Real.exp M‖ + 1 := (r.norm_lt_cauchyBound ((Polynomial.map_ne_zero_iff inj).2 n)).le.trans this
    rw [Real.norm_of_nonneg (Real.exp_nonneg M)] at this
    nlinarith
  have each (x : F.rootSet Qbar) : ‖φ (algebraMap _ _ (whole x))‖ ≤ Real.exp M ^ 3 := by
    rw [coe_whole, map_mul, map_intCast, norm_mul, Complex.norm_intCast, pow_three]
    exact mul_le_mul (small _) (root x) (norm_nonneg _) (Real.exp_nonneg _)
  have : |((exists_disc F).choose : ℝ)| ≤ (Real.exp M ^ 4) ^ F.natDegree ^ 2 := by
    rw [← Complex.norm_intCast, ← map_intCast φ, ← map_intCast (algebraMap (𝓞 Qbar) Qbar), (exists_disc F).choose_spec, map_prod, map_prod, norm_prod]
    calc _ ≤ ∏ _ ∈ (Finset.univ (α := F.rootSet Qbar)).offDiag, Real.exp M ^ 4 := by
          gcongr with x
          rw [map_sub, map_sub]
          exact (norm_sub_le_of_le (each _) (each _)).trans (by nlinarith [pow_pos (Real.exp_pos M) 3])
      _ ≤ _ := by
          rw [Finset.prod_const, Finset.offDiag_card, sq]
          exact pow_le_pow_right₀ (one_le_pow₀ (by linarith)) ((Nat.sub_le ..).trans (Nat.mul_le_mul card_rootSet_le card_rootSet_le))
  rw [disc, Int.cast_mul, abs_mul]
  refine (mul_le_mul (small _) this (abs_nonneg _) (Real.exp_nonneg _)).trans ?_
  rw [← pow_mul, ← pow_succ', ← Real.exp_nat_mul, Real.exp_le_exp]
  have : (1 : ℝ) ≤ F.natDegree ^ 2 := one_le_pow₀ (Nat.one_le_cast.2 d)
  push_cast
  nlinarith

theorem sum_bad_le : ∑ p ∈ (disc F).natAbs.primeFactors, Real.log p ≤ 5 * M * F.natDegree ^ 2 := by
  have pos (p) (m : p ∈ (disc F).natAbs.primeFactors) : (0 : ℝ) < p := Nat.cast_pos.2 (Nat.pos_of_mem_primeFactors m)
  rw [← Real.log_prod fun p m => (pos p m).ne', Real.log_le_iff_le_exp (Finset.prod_pos pos)]
  refine le_trans ?_ (abs_disc_le d one small)
  simpa using Nat.cast_le (α := ℝ) |>.2 <|
    Nat.le_of_dvd (Int.natAbs_pos.2 (disc_ne_zero (ne_zero_of_natDegree_gt d))) (Nat.prod_primeFactors_dvd _)

theorem exists_field : ∃ (E : IntermediateField ℚ Qbar) (_ : NumberField E), IsGalois ℚ E ∧
    E.fixingSubgroup = ⨅ x : F.rootSet Qbar, stabilizer GalQ x ∧ genus E ≤ 7 * M * F.natDegree ^ 2 := by
  have ker : (toPermHom GalQ (F.rootSet Qbar)).ker = ⨅ x : F.rootSet Qbar, stabilizer GalQ x := by
    ext; simp [Subgroup.mem_iInf, Equiv.ext_iff]
  obtain ⟨_, _, e⟩ := GalQ.fixedField_spec (toPermHom GalQ (F.rootSet Qbar)).ker
    (by rw [ker, Subgroup.coe_iInf]; exact isOpen_iInter_of_finite isOpen_stabilizer)
  refine ⟨_, ‹_›, ‹_›, e.trans ker, (genus_le _ (disc F).natAbs.primeFactors fun p n hp => ?_).trans ?_⟩
  · rw [e, ker]
    exact le_iInf (inertia_le_stabilizer hp fun h => n (by simp [hp, Int.natCast_dvd.1 h, disc_ne_zero (ne_zero_of_natDegree_gt d)]))
  have deg : Module.finrank ℚ (IntermediateField.fixedField (toPermHom GalQ (F.rootSet Qbar)).ker) ≤ F.natDegree ^ F.natDegree := by
    rw [IntermediateField.finrank_eq_fixingSubgroup_index, e, Subgroup.index_ker]
    refine (Subgroup.card_le_card_group _).trans ?_
    rw [Nat.card_perm, Nat.card_eq_fintype_card]
    exact (Nat.factorial_le card_rootSet_le).trans (Nat.factorial_le_pow _)
  have := Real.log_le_log (Nat.cast_pos.2 Module.finrank_pos) (Nat.cast_le.2 deg)
  rw [Nat.cast_pow, Real.log_pow] at this
  have l : (1 : ℝ) ≤ F.natDegree := Nat.one_le_cast.2 d
  nlinarith [sum_bad_le d one small, Real.log_le_self (zero_le_one.trans l), mul_le_mul_of_nonneg_right one (sq_nonneg (F.natDegree : ℝ))]

end FiniteCoverTheory.DivisibilityMarkings.ChebotarevSplittingField
