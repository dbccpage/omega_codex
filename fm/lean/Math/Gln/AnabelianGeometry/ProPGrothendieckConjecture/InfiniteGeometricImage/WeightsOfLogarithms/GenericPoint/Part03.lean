import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.WeightsOfLogarithms.GenericPoint.TwistedDifference

noncomputable section
namespace ProPGrothendieck.SO.F
open PowerSeries ProPGrothendieck.VirtuallySolubleAction ProPGrothendieck.IR Module
open scoped MvPowerSeries.WithPiTopology Classical
theorem iterate_cocycle_eq_zero_on_commutator {p : ℕ} [Fact p.Prime] {V : Type} [Group V] [TopologicalSpace V] {ψ : V →* ℂ_[p]} [FiniteDimensional ℂ_[p] (ContinuousTwistedCocycles ψ)] {n : ℕ} (r : finrank ℂ_[p] (ContinuousTwistedCocycles ψ) ≤ n) {κ : V →* V} (k : Continuous κ) (e : ∀ y, ψ (κ y) = ψ y) {t : V}
    (H : ∀ A, IsActionOnCohomology ψ κ A → ψ = 1 ∨ IsNilpotent (A - ψ t • 1)) (c : ContinuousTwistedCocycles ψ) {y} (m : y ∈ commutator V) : (twistedDifferenceAlong (ψ t⁻¹) κ)^[n] c.1 y = 0 := by
  obtain ⟨ρ, hρ⟩ : ∃ ρ : End ℂ_[p] (ContinuousTwistedCocycles ψ), ∀ c, (ρ c).1 = c.1 ∘ κ := ⟨(LinearMap.funLeft _ _ κ).restrict fun c m => Submodule.subset_span ⟨(continuous_and_cocycle_of_mem_Zc₂ m).1.comp k, fun a b => (congrArg c (map_mul κ a b)).trans (((continuous_and_cocycle_of_mem_Zc₂ m).2 _ _).trans (congrArg (_ + · * _) (e a)))⟩, fun _ => rfl⟩
  rw [← Function.Semiconj.iterate_right (f := Subtype.val) (ga := ⇑(ψ t⁻¹ • ρ - 1)) (gb := twistedDifferenceAlong (ψ t⁻¹) κ) (fun d => by simp [twistedDifferenceAlong, hρ]) n c, ← End.pow_apply]
  obtain ⟨A, hA⟩ : ∃ A : End ℂ_[p] (IR.TwistedFirstCohomology ψ), ∀ d, A (Submodule.Quotient.mk d) = Submodule.Quotient.mk (ρ d) := ⟨Submodule.mapQ _ ((TwistedCoboundaries ψ).submoduleOf (ContinuousTwistedCocycles ψ)) ρ fun d o => show (ρ d).1 ∈ TwistedCoboundaries ψ from (congrArg (· ∈ TwistedCoboundaries ψ) (hρ d)).mpr <| (Submodule.span_le (p := (TwistedCoboundaries ψ).comap (LinearMap.funLeft ℂ_[p] ℂ_[p] κ))).2 (by
    rintro _ rfl; exact Submodule.subset_span (funext fun y => congrArg (· - 1) (e y))) o, fun _ => rfl⟩
  rcases H A fun d => ⟨ρ d, hρ d, hA d⟩ with rfl | h
  · generalize (((1 : V →* ℂ_[p]) t⁻¹ • ρ - 1) ^ n) c = d
    exact Abelianization.commutator_subset_ker (MonoidHom.mk' (fun y => Multiplicative.ofAdd (d.1 y)) fun a b => ((continuous_and_cocycle_of_mem_Zc₂ d.2).2 a b).trans (congrArg (_ + ·) (one_mul _))) m
  replace h := h.smul (ψ t⁻¹)
  rw [smul_sub, smul_smul, ← map_mul, inv_mul_cancel, map_one, one_smul] at h
  have z := (ψ t⁻¹ • A - 1).aeval_self_charpoly
  rw [h.charpoly_eq_X_pow_finrank, Polynomial.aeval_X_pow] at z
  have := LinearMap.congr_fun (End.commute_pow_left_of_commute (f := ((TwistedCoboundaries ψ).submoduleOf (ContinuousTwistedCocycles ψ)).mkQ) (g := ψ t⁻¹ • ρ - 1) (g₂ := ψ t⁻¹ • A - 1) (LinearMap.ext fun d => by simp [hA]) n) c
  rw [pow_eq_zero_of_le ((Submodule.finrank_quotient_le _).trans r) z, LinearMap.zero_comp, LinearMap.zero_apply, LinearMap.comp_apply, eq_comm, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at this
  generalize ((ψ t⁻¹ • ρ - 1) ^ n) c = d at this ⊢
  obtain ⟨a, q⟩ := Submodule.mem_span_singleton.1 (show d.1 ∈ TwistedCoboundaries ψ from this)
  exact (congrFun q y).symm.trans (smul_eq_zero_of_right a (sub_eq_zero.2 (congrArg Units.val (Abelianization.commutator_subset_ker ψ.toHomUnits m))))
theorem genericNilpotence_holds : GNl := by
  intro p _ Q _ _ _ _ _ _ U h z χ ψ x ev p2 hQ u _ k q ch hx x0 l0 κ t cκ xκ H a ma y m
  let f : U →* Multiplicative ℂ_[p] := .mk' (fun y => .ofAdd (x y)) fun a b => hx.2.2 _ a.2 _ b.2
  obtain ⟨i, x1⟩ : ∃ i, x (z i) ≠ 0 := not_forall.1 fun o => x0 (funext fun y => (em (y ∈ U)).elim (fun w => mem_closed_subgroup_of_generators_mem₄ (ub_of_uv hQ u) f.ker (show IsClosed {y : U | x y = 0} from isClosed_eq (hx.1.comp continuous_subtype_val) continuous_const) o ⟨y, w⟩) (hx.2.1 y))
  obtain ⟨c, l, o⟩ := exists_universal_cocycles p2 hQ u i.swap
  have sc {S : Type} [CommRing S] (v : SurfacePowerSeriesRing p h →+* S) j := Function.Semiconj.iterate_right (f := (v ∘ ·)) (ga := twistedDifferenceAlong (χ t⁻¹) κ) (gb := twistedDifferenceAlong (v (χ t⁻¹)) κ) (fun d => funext fun y => (map_sub ..).trans (congrArg (· - _) (map_mul ..))) (2 * h) (c j)
  let L : End ℂ_[p]⟦X⟧ (U → ℂ_[p]⟦X⟧) := ev (χ t⁻¹) • LinearMap.funLeft _ _ κ - 1
  let T := LinearMap.proj y ∘ₗ (L ^ (2 * h)) ∘ₗ (ContinuousTwistedCocycles (ev.toMonoidHom.comp χ)).subtype
  have hT : ∀ d, T d = (twistedDifferenceAlong (ev (χ t⁻¹)) κ)^[2 * h] d.1 y := fun d => congrFun (End.pow_apply L _ d.1) y
  refine (hT ⟨a, ma⟩).symm.trans ((smul_eq_zero_iff_right (show ev (leD p h i.swap) ≠ 0 from fun o => le_nz u q x1 (by rw [o, map_zero]))).1 ?_)
  rw [← map_smul, ← o ev k, map_sum]
  refine Finset.sum_eq_zero fun j _ => (map_smul ..).trans (smul_eq_zero_of_right _ ((hT _).trans ((congrFun (sc ev j) y).symm.trans
    (le_den (ub_of_uv hQ u) (hx.1.comp continuous_subtype_val) (fun a b => hx.2.2 _ a.2 _ b.2) ch (fun s _ b v w o => (congrFun (sc v j) y).trans ?_) k q))))
  have ln : ∀ y : U, x y = 0 → v.toMonoidHom.comp χ y = 1 := fun y e => by rw [o, MonoidHom.mul_apply, l0 y e, b y e, one_mul]
  have := FiniteDimensional.of_injective _ (le_inj (ub_of_uv hQ u) (v.toMonoidHom.comp χ))
  refine iterate_cocycle_eq_zero_on_commutator ((LinearMap.finrank_le_finrank_of_injective (le_inj (ub_of_uv hQ u) _)).trans_eq (by simp [two_mul])) cκ (fun y => ?_) (fun A => H _ A (w.comp u.2.2.1) ln) ⟨_, le_map (l j) w⟩ m
  rw [← div_mul_cancel (κ y) y, map_mul, ln _ (show f _ = 1 by rw [map_div, div_eq_one]; exact xκ y), one_mul]
end ProPGrothendieck.SO.F
