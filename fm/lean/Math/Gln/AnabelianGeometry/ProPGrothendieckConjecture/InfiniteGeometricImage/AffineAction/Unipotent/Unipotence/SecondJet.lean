import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.LogarithmWeights.Characters.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.WeightsOfLogarithms.Roots.RootInclusion
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.WeightsOfLogarithms.DerivedGroup.SquareZeroAction

noncomputable section
namespace ProPGrothendieck.SO.A.U
open Filter Topology Matrix ProPGrothendieck.VirtuallySolubleAction ProPGrothendieck.IR ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SO.F ProPGrothendieck.SO.P PadicInt
open ProPGrothendieck.SO.U (IsSaturatedLatticePreimage Kb)
open ProPGrothendieck.SurfaceGroupOuterActions (bc)
variable {p : ℕ} [hp : Fact p.Prime] {Y : ClosedProPSurfaceGroup p} {U B : Subgroup Y.Q} {k : MulAut Y.Q}
variable (Y) in
def continuousAutSubgroup : Subgroup (MulAut Y.Q) := ⟨⟨⟨{s | Continuous s}, fun {s _} u v => Continuous.comp (g := s) u v⟩, continuous_id⟩, C.continuous_inv_mulAut_of_t2⟩
theorem rw_rep (cr : MarkedSurfaceGroups.IsOpenCharacteristicSubgroup U) : ∃ (d : ℕ) (ρ : continuousAutSubgroup Y →* Matrix (Fin d) (Fin d) ℚ_[p]) (F : (Fin d → ℂ_[p]) →ₗ[ℂ_[p]] Y.Q → ℂ_[p]), (∀ x, (F x = 0 → x = 0) ∧ lgP U 3 (F x) ∧ (∀ y ∉ U, F x y = 0) ∧ ∀ e, F (bc (ρ e⁻¹) *ᵥ x) = F x ∘ e.1) ∧
    (∀ {I : Type} (𝓕 : Filter I) (e : I → continuousAutSubgroup Y) (e₀ : continuousAutSubgroup Y), (∀ y, Tendsto (fun i => (e i).1⁻¹ y) 𝓕 (𝓝 (e₀.1⁻¹ y))) → Tendsto (fun i => ρ (e i)) 𝓕 (𝓝 (ρ e₀))) ∧ ∀ φ : U → ℂ_[p], lgP ⊤ 3 φ → ∃ x, ∀ y : U, F x y = φ y := by
  have : CompactSpace U := isCompact_iff_compactSpace.1 (U.isClosed_of_isOpen cr.1).isCompact
  obtain ⟨_, _, _, sf, -⟩ := C.exists_surface_generators_dual_basis Y cr.1
  let κ : continuousAutSubgroup Y →* MulAut U := .mk' (fun e => ⟨⟨fun y => ⟨e.1 y, cr.2 _ e.2 _ y.2⟩, fun y => ⟨e.1⁻¹ y, cr.2 _ e⁻¹.2 _ y.2⟩, fun y => Subtype.ext (e.1.symm_apply_apply y), fun y => Subtype.ext (e.1.apply_symm_apply y)⟩,
    fun _ _ => Subtype.ext (map_mul e.1 _ _)⟩) fun _ _ => rfl
  obtain ⟨d, ρ, R, φ, cR, h, li, k⟩ := exists_basis_over_subfield (O := ⊤) (SurfaceGroupOuterActions.M.mk_dense (proP_of_isOpen_subgroup₅ (C.proP_surfaceGroup Y) cr.1) sf) isOpen_univ ℚ_[p] ℂ_[p] κ (fun e => continuous_induced_rng.2 (Continuous.comp (g := e.1) e.2 continuous_subtype_val)) 3 fun _ _ _ => trivial
  have a : ∀ x : _ → ℂ_[p], lgF (lex ∘ φ) x = lex (lgF φ x) := fun x => (lex_ext _ (fun y => by simp [scalarCombination_apply, lex_in]) fun y m => by simp [scalarCombination_apply, lex_out _ m]).symm
  refine ⟨d, ρ, lgF (lex ∘ φ), fun x => ?_, fun 𝓕 e e₀ t => by simp only [(h _).1]; exact (cR.tendsto _).comp (tendsto_pi_nhds.2 fun y => tendsto_subtype_rng.2 (t y)),
    fun f o => ((k f).1 o).imp fun x e y => by rw [a, lex_in, scalarCombination_apply]; exact congrFun e y⟩
  obtain ⟨c, z⟩ := (k _).2 ⟨x, (funext (scalarCombination_apply φ x)).symm⟩
  simp only [a]
  refine ⟨fun o => eq_zero_of_scalarCombination_eq_zero φ li (funext fun y => (lex_in _ y).symm.trans (congrFun o y)), ⟨continuous_extension_by_zero cr.1 c, fun L s w => funext fun y => ?_⟩, fun y => lex_out _, fun e => lex_ext _ (fun q => (lex_in _ (κ e q)).trans ?_) fun y m => lex_out _ (mt ((C.Ke_of_Cr cr e.2).2 y).1 m)⟩
  · obtain ⟨a, b, c, rfl⟩ := List.length_eq_three.1 s
    lift a to U using w a (by simp)
    lift b to U using w b (by simp)
    lift c to U using w c (by simp)
    by_cases m : y ∈ U
    · lift y to U using m
      simpa only [SurfaceGroupOuterActions.IteratedDifference₂, ← Subgroup.coe_mul, lex_in, Pi.zero_apply] using congrFun (z [a, b, c] rfl fun _ _ => trivial) y
    simp [SurfaceGroupOuterActions.IteratedDifference₂, lex_out, m, U.mul_mem_cancel_left]
  have := (h e⁻¹).2
  rw [inv_inv] at this
  simp only [scalarCombination_apply, mulVec, dotProduct, map_apply, this, map_sum, map_mul, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
variable (o : IsOpen (U : Set Y.Q)) (st : IsSaturatedLatticePreimage U B) (kb : Kb U k B) {r : ℕ} {t : Fin r → U} (rt : SO.U.HasRootsOnCharacters U k B t)
include o st kb rt
theorem exists_mul_inv_mem_of_liesOverRationalPointOutside {r'} {t' : Fin r' → U} (rt' : SO.U.HasRootsOnCharacters U k B t') {y : U} (n : y.1 ∉ B) (i) : ∃ j, (t' j * (t i)⁻¹).1 ∈ B := by
  classical
  obtain ⟨ψ, c, z, h⟩ := exists_continuous_character_separating_finset₂ o st (insert y (Finset.univ.image fun j => t' j * (t i)⁻¹))
  have m : ψ ≠ 1 := fun e => n (h y (by simp) (by simp [e]))
  exact ((tfE_iff_exists_eq_apply o kb rt' (k' := fun y => ⟨_, (kb.2 y).1.2 y.2⟩) (fun _ => rfl) c m z _).1 ((tfE_iff_exists_eq_apply o kb rt (fun _ => rfl) c m z _).2 ⟨i, rfl⟩)).imp fun j e => h _ (by simp) (by rw [map_mul, ← e, ← map_mul, mul_inv_cancel, map_one])
theorem rw_k (q : ∀ φ : U → ℂ_[p], lgP ⊤ 3 φ → ∀ (y : U) m, φ ⟨k y, m⟩ = φ y) (i) : (t i).1 ∈ B := by
  have : CompactSpace U := isCompact_iff_compactSpace.1 (U.isClosed_of_isOpen o).isCompact
  obtain ⟨h, x, χ, u⟩ := SO.U.u_as' universalStatement_holds Y U o
  obtain ⟨_, π, cπ, -, kπ⟩ := t0_pi st u
  refine kπ.ge (funext fun m => ext_of_toZModPow.1 fun n => (show (π (t i) m).toAdd ∈ RingHom.ker _ from ?_).trans (map_zero _).symm)
  let l := (Pi.evalMonoidHom _ m).comp π
  have cl : Continuous l := (continuous_apply m).comp cπ
  rw [ker_toZModPow, Ideal.mem_span_singleton]
  refine (pow_dvd_pow _ n.le_succ).trans ?_
  obtain ⟨θ, cθ, hθ⟩ := exists_character_congr_one_add_prime_pow_mul (p := p) n.succ_ne_zero
  have : (p : ℤ_[p]) ^ (n + 1 + (n + 1)) ∣ θ (l (t i)) - 1 := by_contra fun g => by
    let ψ := (zC p).toMonoidHom.comp (θ.comp l)
    have g' : ψ (t i) ≠ 1 := fun z => g (by rw [show θ _ = 1 from C.zC_injective (z.trans (map_one _).symm)]; simp)
    have c : Continuous ψ := continuous_zC.comp (cθ.comp cl)
    have z : B.subgroupOf U ≤ ψ.ker := fun y w => by simp [ψ, l, show π y = 1 from kπ.le w]
    let k' : U → U := fun y => ⟨_, (kb.2 y).1.2 y.2⟩
    obtain ⟨v, a, s, b, w⟩ := (tfE_iff_exists_eq_apply o kb rt (k' := k') (fun _ => rfl) c (fun z => g' (DFunLike.congr_fun z _)) z _).2 ⟨i, rfl⟩
    refine g (prime_pow_dvd_eigenvalue_sub_one (k := k') Y.odd (proP_of_isOpen_subgroup₅ (C.proP_surfaceGroup Y) o) u.2.1 (fun φ cφ z y => C.zC_injective (q (zC p ∘ φ) ⟨continuous_zC.comp cφ, fun L s _ => funext fun y => by
      obtain ⟨a, b, c, rfl⟩ := List.length_eq_three.1 s
      simpa [SurfaceGroupOuterActions.IteratedDifference₂] using congrArg (zC p) (z a b c y)⟩ y _)) (ψ := θ.comp l) (cθ.comp cl) (fun y => by simpa using dvd_add ((pow_dvd_pow _ (Nat.le_add_right _ _)).trans (hθ (l y).toAdd)) (dvd_mul_right _ (l y).toAdd))
      (c := fun y => (ψ (t i) - 1) * v y + b * (ψ y - 1)) (by have := (continuous_and_cocycle_of_mem_Zc₂ a).1; fun_prop) (fun y y' => show _ = _ + ψ y * _ by rw [(continuous_and_cocycle_of_mem_Zc₂ a).2, map_mul]; ring) (fun e => s (Submodule.mem_span_singleton.2 ⟨-b / (ψ (t i) - 1), funext fun y => ?_⟩))
      fun y => show _ = ψ (t i) * _ by rw [w, ← inv_mul_cancel_right (k' y) y, map_mul, z (show k' y * y⁻¹ ∈ _ from (kb.2 y).2 y.2)]; ring)
    rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, div_eq_iff (sub_ne_zero.2 g')]
    have : (ψ (t i) - 1) * v y + b * (ψ y - 1) = 0 := congrFun e y
    linear_combination -1 * this
  have := dvd_sub this (hθ (l (t i)).toAdd)
  rw [ofAdd_toAdd, sub_sub_cancel, pow_add] at this
  exact (mul_dvd_mul_iff_left (pow_ne_zero _ (Nat.cast_ne_zero.2 hp.out.ne_zero))).1 this
end ProPGrothendieck.SO.A.U
