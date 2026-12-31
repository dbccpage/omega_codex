import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Reductions.Part05.Part01

noncomputable section
open Matrix Module
namespace ProPGrothendieck.GrothendieckReductions.S
theorem linearMap_eq_of_eq_mod_lattice {V : Type} [AddCommGroup V] [Module ℝ V] {n : ℕ} (B : Basis (Fin n) ℝ V) (g g' : V →ₗ[ℝ] V)
    (h : ∀ z, (g z : V ⧸ (Submodule.span ℤ (Set.range B)).toAddSubgroup) = (g' z : V)) (z : V) : g z = g' z := by
  refine sub_eq_zero.1 (B.ext_elem fun i => by_contra fun a => ?_)
  rw [map_zero, Finsupp.zero_apply] at a
  obtain ⟨m, e⟩ := (B.mem_span_iff_repr_mem ℤ _).1 (QuotientAddGroup.eq_iff_sub_mem.1 (h ((2 * B.repr (g z - g' z) i)⁻¹ • z))) i
  rw [map_smul, map_smul, ← smul_sub, map_smul, Finsupp.smul_apply, smul_eq_mul, mul_inv, mul_assoc, inv_mul_cancel₀ a, eq_intCast] at e
  have : 2 * m = 1 := by exact_mod_cast (show (2 : ℝ) * m = 1 by rw [e]; norm_num)
  omega
def toMatrixRingHom {R L : Type} [CommRing R] [AddCommGroup L] [Module R L] {n : ℕ} (b : Basis (Fin n) R L) : End R L →+* Matrix (Fin n) (Fin n) R := (LinearMap.toMatrixAlgEquiv b).toRingEquiv.toRingHom
theorem lm_ab {L E O : Type} [AddCommGroup L] [Module ℤ L] {n : ℕ} (b : Basis (Fin n) ℤ L) [Field E] [CharZero E] [FiniteDimensional ℚ E] [Ring O] (j : O →+* End ℤ L) (i : O → E)
    (h : ∀ (R : Type) [Ring R] [Algebra ℚ R] (j : O →+* R), ∃ J : E →+* R, ∀ t, J (i t) = j t) (d : n = 2 * finrank ℚ E) :
    ∃ μ : L →+ Fin 2 → E, Function.Injective μ ∧ (∀ w, ∃ (n : ℕ) (z : L), n ≠ 0 ∧ μ z = n • w) ∧ ∀ t z, μ (j t z) = i t • μ z := by
  obtain ⟨J, hJ⟩ := h (End ℚ (Fin n → ℚ)) ((toLinAlgEquiv' (R := ℚ)).toRingEquiv.toRingHom.comp ((Int.castRingHom ℚ).mapMatrix.comp ((toMatrixRingHom b).comp j)))
  let _ : Module E (Fin n → ℚ) := Module.compHom _ J
  have : IsScalarTower ℚ E (Fin n → ℚ) := ⟨fun q x w => show J (q • x) w = q • J x w by rw [map_rat_smul]; rfl⟩
  have : Module.Finite E (Fin n → ℚ) := .of_restrictScalars_finite ℚ _ _
  have r : finrank E (Fin n → ℚ) = 2 := by
    have := finrank_mul_finrank ℚ E (Fin n → ℚ)
    rw [finrank_fin_fun] at this
    exact mul_left_cancel₀ (finrank_pos (R := ℚ) (M := E)).ne' (this.trans (d.trans (mul_comm _ _)))
  let e := (finBasisOfFinrankEq E _ r).equivFun
  let φ : L →+ Fin n → ℚ := AddMonoidHom.mk' (fun z k => (b.repr z k : ℤ)) fun y z => by ext; simp
  refine ⟨e.toAddEquiv.toAddMonoidHom.comp φ, e.injective.comp fun y z a => b.ext_elem fun k => Int.cast_injective (congrFun a k), fun w => ?_, fun t z => (congrArg e ?_).trans (map_smul e _ _)⟩
  · obtain ⟨w, rfl⟩ := e.surjective w
    have : ∀ k, ∃ m : ℤ, (m : ℚ) = (∏ k, (w k).den : ℕ) * w k := fun k => by
      obtain ⟨c, a⟩ := Finset.dvd_prod_of_mem (fun k => (w k).den) (Finset.mem_univ k)
      exact ⟨c * (w k).num, by rw [a]; push_cast; rw [← Rat.den_mul_eq_num]; ring⟩
    choose m hm using this
    refine ⟨∏ k, (w k).den, b.equivFun.symm m, Finset.prod_ne_zero_iff.2 fun k _ => (w k).den_nz, (congrArg e (funext fun k => ?_)).trans (map_nsmul e _ _)⟩
    rw [Pi.smul_apply, nsmul_eq_mul, ← hm]
    exact congrArg Int.cast (congrFun (b.equivFun.apply_symm_apply m) k)
  · show _ = J (i t) (φ z)
    rw [hJ]
    ext k
    exact (congrArg (fun v => ((v k : ℤ) : ℚ)) (LinearMap.toMatrix_mulVec_repr b b (j t) z)).symm.trans (RingHom.map_mulVec (Int.castRingHom ℚ) _ _ k)
theorem lm_of (oe : OE) : LM := by
  intro V _ _ Λ n B hB E O fd hO ι d hf
  subst hB
  choose F hF using hf
  have m : ∀ t, ∀ z ∈ Submodule.span ℤ (Set.range B), (F t).restrictScalars ℤ z ∈ Submodule.span ℤ (Set.range B) := fun t z a =>
    (QuotientAddGroup.eq_zero_iff (N := (Submodule.span ℤ (Set.range B)).toAddSubgroup) _).1 ((hF t z).symm.trans (by rw [(QuotientAddGroup.eq_zero_iff _).2 a, map_zero]))
  let j : O →+* End ℤ (Submodule.span ℤ (Set.range B)) :=
    { toFun := fun t => ((F t).restrictScalars ℤ).restrict (m t)
      map_one' := LinearMap.ext fun z => Subtype.ext (linearMap_eq_of_eq_mod_lattice B (F 1) .id (fun z => by rw [← hF, map_one]; rfl) z)
      map_zero' := LinearMap.ext fun z => Subtype.ext (linearMap_eq_of_eq_mod_lattice B (F 0) 0 (fun z => by rw [← hF, map_zero]; rfl) z)
      map_mul' := fun s t => LinearMap.ext fun z => Subtype.ext (linearMap_eq_of_eq_mod_lattice B (F (s * t)) (F s ∘ₗ F t) (fun z => by rw [← hF, map_mul, LinearMap.comp_apply, ← hF, ← hF]; rfl) z)
      map_add' := fun s t => LinearMap.ext fun z => Subtype.ext (linearMap_eq_of_eq_mod_lattice B (F (s + t)) (F s + F t) (fun z => by rw [← hF, map_add, LinearMap.add_apply, QuotientAddGroup.mk_add, ← hF, ← hF]; rfl) z) }
  obtain ⟨μ, a, b, c⟩ := lm_ab (E := E) (B.restrictScalars ℤ) j (fun t => ⟨t, ((hO t).1 t.2).1⟩) (fun R _ _ j => ((oe E O fd hO).2 R j).imp fun J h t => h t _ rfl) d
  exact ⟨fun t z => j t z, μ, a, b, fun t z => ⟨fun s => (hF t _).trans (congrArg _ (map_smul (F t) s z.1)), fun i => congrArg Subtype.val (congrFun (c t z) i)⟩⟩
end ProPGrothendieck.GrothendieckReductions.S
