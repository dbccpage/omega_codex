import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Statements.FilledCusp
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Measures.PadicContinuity

noncomputable section
namespace ProPGrothendieck.CuspidalExtension
open Multiplicative ProPGrothendieck.MeasureValuedCocycles
variable {p : ℕ} [Fact p.Prime] {g n : ℕ} {P F : Type} [Group P] [TopologicalSpace P] [Pf P] [Group F] [TopologicalSpace F] [Pf F] (A : FilledCuspSurfaceGroup p g n P F)

theorem exists_pow_aut_trivial_mod_openSubgroup {I : Type} [Finite I] (x : I → F) (hx : Dense (Subgroup.closure (Set.range x) : Set F)) (τ : MulAut F)
    (hτ : ∀ r : ℕ, Continuous (τ ^ r : MulAut F)) (U : OpenSubgroup F) : ∃ r, 0 < r ∧ ∀ y, y⁻¹ * (τ ^ r) y ∈ U := by
  obtain ⟨V, hV⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (G := F) U.isOpen U.one_mem
  haveI : V.toSubgroup.Normal := V.isNormal'
  haveI : Finite (F ⧸ V.toSubgroup) := V.toSubgroup.quotient_finite_of_isOpen V.isOpen'
  haveI : DiscreteTopology (F ⧸ V.toSubgroup) := QuotientGroup.discreteTopology V.isOpen'
  let f : ℕ → F →* F ⧸ V.toSubgroup := fun r => (QuotientGroup.mk' _).comp (τ ^ r).toMonoidHom
  have key : ∀ r s, r < s → (fun i => f r (x i)) = (fun i => f s (x i)) → ∃ r, 0 < r ∧ ∀ y, y⁻¹ * (τ ^ r) y ∈ U := by
    intro r s hrs h
    have e := continuous_hom_ext_of_topological_generators hx (f r) (f s) (QuotientGroup.continuous_mk.comp (hτ r)) (QuotientGroup.continuous_mk.comp (hτ s))
      (by rintro _ ⟨i, rfl⟩; exact congrFun h i)
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hrs
    refine ⟨d + 1, by omega, fun y => hV ?_⟩
    have e2 := DFunLike.congr_fun e ((τ ^ r)⁻¹ y)
    have e3 : ((τ ^ r) ((τ ^ r)⁻¹ y))⁻¹ * (τ ^ (r + d + 1)) ((τ ^ r)⁻¹ y) ∈ V.toSubgroup := QuotientGroup.eq.1 e2
    rw [show r + d + 1 = d + 1 + r by ring, pow_add, MulAut.mul_apply, MulAut.apply_inv_self] at e3
    exact e3
  obtain ⟨r, s, hne, h⟩ := Finite.exists_ne_map_eq_of_infinite fun r i => f r (x i)
  rcases lt_or_gt_of_ne hne with h1 | h1
  · exact key r s h1 h
  · exact key s r h1 h.symm

theorem exists_dense_closure_range_generators (cu : HyperbolicSurfaceCuspLemma) (S : ProPSurfaceGroup p g n F) (h : 2 < 2 * g + n) :
    ∃ x : (Fin g ⊕ Fin g) ⊕ Fin n → F, Dense (Subgroup.closure (Set.range x) : Set F) :=
  ⟨Sum.elim (Sum.elim S.a S.b) fun i => S.c i (ofAdd 1), by
    rw [Set.Sum.elim_range, Set.Sum.elim_range]; exact (cu p g n F S h).2.1⟩

theorem infinite_of_two_lt_two_mul_genus_add (cz : CentralisersProcyclicMalnormal) (cu : HyperbolicSurfaceCuspLemma) (S : ProPSurfaceGroup p g n F) (h : 2 < 2 * g + n) : Infinite F := by
  rcases Nat.eq_zero_or_pos n with h0 | h0
  · have hg : 0 < g := by omega
    have hp : IsPGroup p (Multiplicative (ZMod p)) := IsPGroup.of_card (n := 1) (by simp)
    obtain ⟨t, ⟨-, ht, -⟩, -⟩ := S.univ (Multiplicative (ZMod p)) hp (fun _ => ofAdd 1) (fun _ => 1) (fun _ => 1) (by simp [rel])
    have hd : S.a ⟨0, hg⟩ ≠ 1 := fun e => by
      have := ht ⟨0, hg⟩
      rw [e, map_one] at this
      exact one_ne_zero (α := ZMod p) (congrArg toAdd this).symm
    obtain ⟨x, hx, -⟩ := cz p g n F S _ h hd
    exact Infinite.of_injective _ hx
  · exact Infinite.of_injective _ ((cu p g n F S h).2.2 ⟨0, h0⟩).1

theorem exists_locallyConstant_separating_one (R : Type) [Zero R] [One R] [Infinite F] : ∃ (y : F) (s : F → R), IsLocallyConstant s ∧ s y = 1 ∧ s 1 = 0 := by
  obtain ⟨y, hy⟩ := exists_ne (1 : F)
  obtain ⟨U, hU, h1, h2⟩ := exists_isClopen_of_totally_separated hy
  refine ⟨y, LocallyConstant.indicator (LocallyConstant.const F (1 : R)) hU, LocallyConstant.isLocallyConstant _, ?_, ?_⟩
  · exact LocallyConstant.indicator_of_mem _ _ h1
  · exact LocallyConstant.indicator_of_notMem _ _ h2

section
variable {X : Type} [TopologicalSpace X] {m : TestFunctionFunctional p X}
theorem Mz_map_sub (hm : IsPadicMeasure₂ m) (k : ℕ) (φ ψ) : m k (φ - ψ) = m k φ - m k ψ := (AddMonoidHom.mk' (m k) (hm.1 k)).map_sub φ ψ
theorem Mz_map_sum (hm : IsPadicMeasure₂ m) (k : ℕ) {I : Type} [Fintype I] (φ : I → _) : m k (∑ i, φ i) = ∑ i, m k (φ i) :=
  map_sum (AddMonoidHom.mk' (m k) (hm.1 k)) φ _
theorem Mz_exists_total_mass (hm : IsPadicMeasure₂ m) : ∃ a : ℤ_[p], ∀ k r, m k (LocallyConstant.const _ r) = PadicInt.toZModPow k a * r := by
  obtain ⟨a, ha⟩ := exists_padicInt_of_compatible_residues₂ (fun k => m k (LocallyConstant.const _ 1)) fun k k' hk =>
    (hm.2 k' k (ZMod.castHom (pow_dvd_pow p hk) (ZMod (p ^ k))).toAddMonoidHom _ _ (fun t => (map_one (ZMod.castHom (pow_dvd_pow p hk) (ZMod (p ^ k)))).symm)).symm
  refine ⟨a, fun k r => ?_⟩
  rw [ha, hm.2 k k (AddMonoidHom.mulRight r) (LocallyConstant.const _ 1) _ (fun t => by simp)]
  rfl
theorem addMonoidHom_toZModPow_mul {k k' : ℕ} (θ : ZMod (p ^ k) →+ ZMod (p ^ k')) (b : ℤ_[p]) (r : ZMod (p ^ k)) :
    θ (PadicInt.toZModPow k b * r) = PadicInt.toZModPow k' b * θ r := by
  have h1 := PadicInt.zmod_cast_comp_toZModPow (p := p) k (k + k') (by omega)
  have h2 := PadicInt.zmod_cast_comp_toZModPow (p := p) k' (k + k') (by omega)
  obtain ⟨N, hN⟩ := ZMod.natCast_zmod_surjective (PadicInt.toZModPow (k + k') b)
  rw [← h1, ← h2]
  simp only [RingHom.comp_apply, ← hN, map_natCast, ← nsmul_eq_mul, map_nsmul]
def gsT {k : ℕ} (b : ℤ_[p]) (τ : X → X) (hτ : Continuous τ) (φ : LocallyConstant X (ZMod (p ^ k))) : LocallyConstant X (ZMod (p ^ k)) :=
  ⟨fun t => PadicInt.toZModPow k b * φ (τ t), (φ.isLocallyConstant.comp_continuous hτ).comp _⟩
theorem scaledTestFunction_apply {k : ℕ} (b : ℤ_[p]) (τ : X → X) (hτ : Continuous τ) (φ : LocallyConstant X (ZMod (p ^ k))) (t : X) :
    gsT b τ hτ φ t = PadicInt.toZModPow k b * φ (τ t) := rfl
theorem isPadicMeasure_comp_scaledTestFunction (hm : IsPadicMeasure₂ m) (b : ℤ_[p]) (τ : X → X) (hτ : Continuous τ) : IsPadicMeasure₂ (fun k φ => m k (gsT b τ hτ φ) : TestFunctionFunctional p X) := by
  refine ⟨fun k φ ψ => ?_, fun k k' θ φ ψ h => hm.2 k k' θ _ _ fun t => ?_⟩
  · refine Eq.trans (congrArg (m k) ?_) (hm.1 k _ _)
    ext t; simp [scaledTestFunction_apply, mul_add]
  · rw [scaledTestFunction_apply, scaledTestFunction_apply, h, addMonoidHom_toZModPow_mul]
theorem Mz_smul_dirac (a : ℤ_[p]) (x : X) : IsPadicMeasure₂ (fun k φ => PadicInt.toZModPow k a * φ x : TestFunctionFunctional p X) :=
  ⟨fun k φ ψ => by simp [mul_add], fun k k' θ φ ψ h => by simp only [h, addMonoidHom_toZModPow_mul]⟩
theorem padicInt_eq_zero_of_toZModPow (a : ℤ_[p]) (h : ∀ k, PadicInt.toZModPow k a = 0) : a = 0 :=
  PadicInt.ext_of_toZModPow.1 fun k => by rw [h, map_zero]
end
end ProPGrothendieck.CuspidalExtension
