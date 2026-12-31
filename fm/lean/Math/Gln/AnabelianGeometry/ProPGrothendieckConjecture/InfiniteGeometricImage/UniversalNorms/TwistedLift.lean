import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.UniversalNorms.LiftPowers
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Cohomology.StableSubspaces
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Splittings.MinimalIdeal
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.JumpDivisors.Walls

noncomputable section
namespace ProPGrothendieck.SO.U
open ProPGrothendieck.IR ProPGrothendieck.VirtuallySolubleAction Module
open ProPGrothendieck.SO.C (IsOpenInvariant)
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open MulAut (conj)
variable {p : ℕ} [Fact p.Prime]
section
variable {V : Type} [Group V] [TopologicalSpace V] {ψ : V →* ℂ_[p]} {k : V → V} {A : End ℂ_[p] (IR.TwistedFirstCohomology ψ)}
theorem t1_on (c : Continuous k) (m : ∀ u v, k (u * v) = k u * k v) (e : ∀ y, ψ (k y) = ψ y) : ∃ A, IsActionOnCohomology ψ k A := by
  let K : End ℂ_[p] (ContinuousTwistedCocycles ψ) := (LinearMap.funLeft ℂ_[p] ℂ_[p] k).restrict fun _ => comp_mem_continuousTwistedCocycles₂ c m e
  refine ⟨Submodule.mapQ _ _ K fun z h => ?_, fun z => ⟨K z, rfl, rfl⟩⟩
  obtain ⟨s, a⟩ := Submodule.mem_span_singleton.1 h
  exact Submodule.mem_span_singleton.2 ⟨s, funext fun y => .trans (by simp only [Pi.smul_apply, e]) (congrFun a (k y))⟩
theorem twistedLift_conj [IsTopologicalGroup V] (v : V) : IsActionOnCohomology ψ (fun y => v * y * v⁻¹) (ψ v • 1) := fun z => by
  have zc := (mem_Zc_iff_continuous_cocycle.1 z.2).2
  have i : ∀ y, ψ (v * y * v⁻¹) = ψ y := fun y => by rw [map_mul, map_mul, mul_right_comm, ← map_mul, mul_inv_cancel, map_one, one_mul]
  refine ⟨⟨_, comp_mem_continuousTwistedCocycles₂ (k := fun y => v * y * v⁻¹) (by fun_prop) (fun a b => by group) i z.2⟩, rfl, ?_⟩
  rw [LinearMap.smul_apply, End.one_apply, ← Submodule.Quotient.mk_smul, eq_comm, Submodule.Quotient.eq]
  refine Submodule.mem_span_singleton.2 ⟨-z.1 v, funext fun y => ?_⟩
  have h1 := zc v v⁻¹
  rw [mul_inv_cancel, twistedCocycle_one zc] at h1
  show -z.1 v * (ψ y - 1) = z.1 (v * y * v⁻¹) - ψ v * z.1 y
  rw [zc, zc, map_mul]
  linear_combination (ψ y) * h1
theorem t1_op (a : IsActionOnCohomology ψ k A) (M : ℕ) : IsActionOnCohomology ψ (k^[M]) (A ^ M) := by
  induction M with
  | zero => exact gi_one
  | succ M i => rw [Function.iterate_succ, pow_succ']; exact gi_mul i a
theorem exists_mk_eq_sub_one_pow_mk (a : IsActionOnCohomology ψ k A) (m : ℕ) : ∀ z : ContinuousTwistedCocycles ψ, ∃ z' : ContinuousTwistedCocycles ψ, z'.1 = ((LinearMap.funLeft ℂ_[p] ℂ_[p] k - 1) ^ m) z.1 ∧ (Submodule.Quotient.mk z' : IR.TwistedFirstCohomology ψ) = ((A - 1) ^ m) (Submodule.Quotient.mk z) := by
  induction m with
  | zero => exact fun z => ⟨z, rfl, rfl⟩
  | succ m i =>
    intro z
    obtain ⟨d, e, f⟩ := a z
    obtain ⟨z', e', f'⟩ := i (d - z)
    refine ⟨z', ?_, ?_⟩
    · rw [e', pow_succ, End.mul_apply]
      exact congrArg _ (by rw [Submodule.coe_sub, e]; rfl)
    · rw [f', pow_succ, End.mul_apply, Submodule.Quotient.mk_sub, ← f]; rfl
theorem sub_smul_one_pow_eq_zero_of_det {E : Type} [AddCommGroup E] [Module ℂ_[p] E] [Module.Finite ℂ_[p] E] (A : End ℂ_[p] E) (τ : ℂ_[p]) (r : ℕ) (h : ∀ a, LinearMap.det (a • 1 - A) = (a - τ) ^ r) : (A - τ • 1) ^ r = 0 := by
  have e : A.charpoly = (Polynomial.X - Polynomial.C τ) ^ r := Polynomial.funext fun a => by
    rw [LinearMap.eval_charpoly]
    exact (h a).trans (by simp)
  have := LinearMap.aeval_self_charpoly A
  rw [e] at this
  simpa [Algebra.algebraMap_eq_smul_one] using this
end
variable {Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p} {V B : Subgroup Y.Q} {u κ : MulAut Y.Q} {ψ : V →* ℂ_[p]}
theorem t1_fd (o : IsOpen (V : Set Y.Q)) (c : Continuous ψ) (n : ψ ≠ 1) : Module.Finite ℂ_[p] (ContinuousTwistedCocycles ψ) ∧ ∃ z ∈ ContinuousTwistedCocycles ψ, z ∉ TwistedCoboundaries ψ := by
  obtain ⟨h, x, χ, u, -, -, -, -, -, -, -, f⟩ := u_as' cocycles_eq_valueSpan_and_finrank_eq Y V o
  have d : finrank ℂ_[p] (ContinuousTwistedCocycles ψ) = 2 * h - 1 := (f ⟨ψ, c⟩ n).2
  have h2 : 2 ≤ h := u.2.1.1
  refine ⟨Module.finite_of_finrank_pos (by omega), by_contra fun H => ?_⟩
  have : Module.Finite ℂ_[p] (TwistedCoboundaries ψ) := Module.Finite.span_singleton _ _
  have := Submodule.finrank_mono (show ContinuousTwistedCocycles ψ ≤ TwistedCoboundaries ψ from fun z m => by_contra fun n => H ⟨z, m, n⟩)
  have b := finrank_span_le_card (R := ℂ_[p]) ({fun u => ψ u - 1} : Set (V → ℂ_[p]))
  rw [Set.toFinset_singleton, Finset.card_singleton] at b
  have b' : finrank ℂ_[p] (TwistedCoboundaries ψ) ≤ 1 := b
  omega
theorem character_lift_eq (k : Kb V u B) (kψ : B.subgroupOf V ≤ ψ.ker) {k' : V → V} (h : ∀ y, (k' y : Y.Q) = u y) (y : V) : ψ (k' y) = ψ y := by
  have : ψ (k' y * y⁻¹) = 1 := kψ (show (k' y : Y.Q) * (y : Y.Q)⁻¹ ∈ B from h y ▸ (k.2 y).2 y.2)
  rw [← inv_mul_cancel_right (k' y) y, map_mul, this, one_mul]
theorem coe_iterate_eq_pow_apply₂ {k' : V → V} (h : ∀ y, (k' y : Y.Q) = u y) (M : ℕ) : ∀ y, ((k'^[M] y : V) : Y.Q) = (u ^ M) y := by
  induction M with
  | zero => exact fun _ => rfl
  | succ M i => exact fun y => by rw [Function.iterate_succ_apply, i, h, pow_succ, MulAut.mul_apply]
theorem t1_ex (k : Kb V u B) (kψ : B.subgroupOf V ≤ ψ.ker) : ∃ (k' : V → V) (A : _), (∀ y, (k' y : Y.Q) = u y) ∧ IsActionOnCohomology ψ k' A := by
  let k' : V → V := fun y => ⟨u y, (k.2 y).1.2 y.2⟩
  obtain ⟨A, a⟩ := t1_on (ψ := ψ) (k := k') ((k.1.comp continuous_subtype_val).subtype_mk _) (fun a b => Subtype.ext (map_mul u _ _)) (character_lift_eq k kψ fun _ => rfl)
  exact ⟨k', A, fun _ => rfl, a⟩
theorem t1_eq (o : IsOpen (V : Set Y.Q)) (ku : Kb V u B) (kκ : Kb V κ B) {M e : ℕ} {c : Y.Q} (m : c ∈ V) (hM : u ^ M = κ ^ e * conj c) {r r' : ℕ} {t : Fin r → V} {t' : V} (R : HasRootsOnCharacters V u B t) (R' : HasRootsOnCharacters V κ B fun _ : Fin r' => t')
    (cψ : Continuous ψ) (n : ψ ≠ 1) (kψ : B.subgroupOf V ≤ ψ.ker) (i : Fin r) : ψ (t i) ^ M = ψ ⟨c, m⟩ * ψ t' ^ e := by
  obtain ⟨u', A, hu, a⟩ := t1_ex ku kψ
  obtain ⟨κ', A', hκ, a'⟩ := t1_ex kκ kψ
  have := (t1_fd o cψ n).1
  obtain ⟨z, z1, z0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (LinearMap.bot_lt_ker_of_det_eq_zero ((R u' ψ A (ψ (t i)) hu cψ n kψ a).trans (Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _)))).ne'
  replace z1 : A z = ψ (t i) • z := (sub_eq_zero.1 z1).symm
  have nl := sub_smul_one_pow_eq_zero_of_det A' (ψ t') r' fun b => (R' κ' ψ A' b hκ cψ n kψ a').trans (by simp)
  have key : A ^ M = (ψ ⟨c, m⟩ • 1) * A' ^ e := gi_uniq (t1_op a M) (by
    convert gi_mul (t1_op a' e) (twistedLift_conj (ψ := ψ) ⟨c, m⟩) using 1
    exact funext fun y => Subtype.ext ((coe_iterate_eq_pow_apply₂ hu M y).trans (by rw [hM]; exact (coe_iterate_eq_pow_apply₂ hκ e (⟨c, m⟩ * y * ⟨c, m⟩⁻¹)).symm)))
  have c0 : ψ ⟨c, m⟩ ≠ 0 := fun w => one_ne_zero (α := ℂ_[p]) (by rw [← map_one ψ, ← mul_inv_cancel (⟨c, m⟩ : V), map_mul, w, zero_mul])
  have w : (A' ^ e) z = ((ψ ⟨c, m⟩)⁻¹ * ψ (t i) ^ M) • z := by
    have := (pow_apply_of_eigenvector₃ A z1 M).symm.trans (DFunLike.congr_fun key z)
    rw [End.mul_apply, LinearMap.smul_apply, End.one_apply] at this
    rw [mul_smul, this, inv_smul_smul₀ c0]
  have v := (sub_smul_one_pow_apply_of_eigenvector (A' ^ e) w (ψ t' ^ e) r').symm.trans (pow_sub_pow_smul_one_pow_apply_eq_zero A' (ψ t') (by rw [nl]; rfl) e)
  have := sub_eq_zero.1 (eq_zero_of_pow_eq_zero ((smul_eq_zero.1 v).resolve_right z0))
  rw [← this, mul_inv_cancel_left₀ c0]
theorem mem_of_forall_character_pow_eq_one (o : IsOpen (V : Set Y.Q)) (st : IsSaturatedLatticePreimage V B) {x : V} {M : ℕ} (M0 : M ≠ 0) (h : ∀ ψ : V →* ℂ_[p], Continuous ψ → ψ ≠ 1 → B.subgroupOf V ≤ ψ.ker → ψ x ^ M = 1) : x.1 ∈ B := by
  refine (st _).2 ⟨x.2, fun l a z => by_contra fun n => ?_⟩
  have : CompactSpace V := isCompact_iff_compactSpace.1 (V.isClosed_of_isOpen o).isCompact
  obtain ⟨s, s1, s2, s3⟩ := exists_mem_ch_ne_one_of_additive (c := fun y : V => l y) (a.1.comp continuous_subtype_val) (fun u v => a.2.2 _ u.2 _ v.2) (t := x ^ M) (by
    rw [Subgroup.coe_pow, u_n a x.2 M]; exact smul_ne_zero M0 n)
  exact s2 ((map_pow s x M).trans (h s s1.continuous (fun e => s2 (by rw [e]; rfl)) fun y m => s3 y (z _ m)))
theorem t1_one (o : IsOpen (V : Set Y.Q)) (st : IsSaturatedLatticePreimage V B) (ku : Kb V u B) (kκ : Kb V κ B) {M e : ℕ} (M0 : M ≠ 0) {c : Y.Q} (m : c ∈ V) (hM : u ^ M = κ ^ e * conj c) {r r' : ℕ} {t : Fin r → V} {t' : V} (R : HasRootsOnCharacters V u B t)
    (R' : HasRootsOnCharacters V κ B fun _ : Fin r' => t') : ∃ t0 : V, ∀ i, (t i * t0⁻¹).1 ∈ B := by
  rcases r with _ | r
  · exact ⟨1, fun i => i.elim0⟩
  · refine ⟨t 0, fun i => mem_of_forall_character_pow_eq_one o st M0 fun ψ c n k => ?_⟩
    rw [map_mul, mul_pow, t1_eq o ku kκ m hM R R' c n k i, ← t1_eq o ku kκ m hM R R' c n k 0, ← mul_pow, ← map_mul, mul_inv_cancel, map_one, one_pow]
theorem twisted_lift_unipotent_on_cocycles (o : IsOpen (V : Set Y.Q)) (ku : Kb V u B) {r : ℕ} {t : Fin r → V} (R : HasRootsOnCharacters V u B t) {t0 : V} (h0 : ∀ i, (t i * t0⁻¹).1 ∈ B) (cψ : Continuous ψ) (n : ψ ≠ 1) (kψ : B.subgroupOf V ≤ ψ.ker)
    {k' : V → V} (hk : ∀ y, (k' y : Y.Q) = (u * conj (t0⁻¹ : V).1) y) : ∀ z ∈ ContinuousTwistedCocycles ψ, ((LinearMap.funLeft ℂ_[p] ℂ_[p] k' - 1) ^ r) z ∈ TwistedCoboundaries ψ := by
  obtain ⟨u', A, hu, a⟩ := t1_ex ku kψ
  have := (t1_fd o cψ n).1
  have e : ∀ i, ψ (t i) = ψ t0 := fun i => by rw [← inv_mul_cancel_right (t i) t0, map_mul, show ψ (t i * t0⁻¹) = 1 from kψ (h0 i), one_mul]
  have nl := sub_smul_one_pow_eq_zero_of_det A (ψ t0) r fun b => (R u' ψ A b hu cψ n kψ a).trans (by simp [e])
  have a2 : IsActionOnCohomology ψ k' ((ψ t0⁻¹ • 1) * A) := by
    convert gi_mul a (twistedLift_conj (ψ := ψ) t0⁻¹) using 1
    exact funext fun y => Subtype.ext ((hk y).trans (hu (t0⁻¹ * y * t0⁻¹⁻¹)).symm)
  have s : ψ t0⁻¹ * ψ t0 = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
  have q : ((ψ t0⁻¹ • 1) * A - 1) ^ r = 0 := by
    rw [show (ψ t0⁻¹ • (1 : End ℂ_[p] (IR.TwistedFirstCohomology ψ))) * A - 1 = ψ t0⁻¹ • (A - ψ t0 • 1) by rw [smul_sub, smul_smul, s, one_smul, smul_mul_assoc, one_mul], smul_pow, nl, smul_zero]
  intro z hz
  obtain ⟨z', e1, e2⟩ := exists_mk_eq_sub_one_pow_mk a2 r ⟨z, hz⟩
  rw [q] at e2
  have e3 : z'.1 ∈ TwistedCoboundaries ψ := (Submodule.Quotient.mk_eq_zero ((TwistedCoboundaries ψ).submoduleOf (ContinuousTwistedCocycles ψ))).1 e2
  exact e1 ▸ e3
end ProPGrothendieck.SO.U
