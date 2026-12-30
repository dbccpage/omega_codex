import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.TriangularFlatStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.Centralizers.DualBasis

noncomputable section
namespace ProPGrothendieck.SO.F
open ProPGrothendieck.SO.C ProPGrothendieck.SO.U
open ProPGrothendieck.SurfaceActionWeightCriterion (ClosedProPSurfaceGroup)
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
variable {p : ℕ} [Fact p.Prime] {Y : ClosedProPSurfaceGroup p} {U : Subgroup Y.Q} {k : MulAut Y.Q}
theorem map_eq_iff_forall_apply_mem_iff : U.map k.toMonoidHom = U ↔ ∀ y, k y ∈ U ↔ y ∈ U :=
  ⟨fun e y => by
    conv_lhs => rw [← e]
    exact Subgroup.mem_map_iff_mem k.injective, fun h => Subgroup.ext fun y => ⟨fun ⟨z, m, e⟩ => e ▸ (h z).2 m, fun m => ⟨k⁻¹ y, (h _).1 (by simpa using m), k.apply_symm_apply y⟩⟩⟩
theorem exists_pow_keeps_open_subgroup (o : IsOpen (U : Set Y.Q)) (c : Continuous k) : ∃ n ≠ 0, IsOpenInvariant (k ^ n) U := by
  obtain ⟨O, cr, le⟩ := exists_Cr_subset_of_isOpen Y o U.one_mem
  have := normal_of_Cr cr
  obtain ⟨n, n0, h, -⟩ := exists_pow_trivial_on_level (p := p) (Ke_of_Cr cr c)
  exact ⟨n, n0, o, fun y => ((U.mul_mem_cancel_right (y := y) (le (h y))).symm.trans (by rw [mul_inv_cancel_left])).symm⟩
def cnS (D : Set (MulAut Y.Q)) (U : Subgroup Y.Q) : Set Y.Q := {y ∈ U | ∀ k ∈ D, ∃ n ≠ 0, U.map (k ^ (n : ℕ)).toMonoidHom = U ∧ ∀ l : Y.Q → ℂ_[p], IsZeroExtendedHom U l → l ((k ^ n) y) = l y}
theorem Xk_eq_closure (D : Set (MulAut Y.Q)) (U : Subgroup Y.Q) : LogarithmCommonKernel D U = .closure (cnS D U) := rfl
theorem commonKernel_le (D : Set (MulAut Y.Q)) (U : Subgroup Y.Q) : LogarithmCommonKernel D U ≤ U := (Subgroup.closure_le _).2 fun _ m => m.1
def fixedByPowInCoordinates {I : Type} [Fintype I] (U : Subgroup Y.Q) (k : MulAut Y.Q) (x : I → Y.Q) (n : ℕ) (w : I → ℂ_[p]) : Prop := IsOpenInvariant (k ^ n) U ∧ ∀ m : Y.Q → ℂ_[p], IsZeroExtendedHom U m → ∑ i, w i * m ((k ^ n) (x i)) = ∑ i, w i * m (x i)
theorem fixedByPowInCoordinates_mul {I : Type} [Fintype I] {x : I → Y.Q} {n : ℕ} {w : I → ℂ_[p]} (c : Continuous k) (h : fixedByPowInCoordinates U k x n w) (j : ℕ) : fixedByPowInCoordinates U k x (n * j) w := by
  induction j with
  | zero => exact ⟨⟨h.1.1, fun _ => .rfl⟩, fun _ _ => rfl⟩
  | succ j q =>
    rw [mul_add, mul_one]
    refine ⟨pow_add k _ _ ▸ q.1.mul h.1, fun m a => ?_⟩
    have := h.2 _ (isForm_comp_of_isOpenInvariant a (continuous_coe_pow c (n * j)) q.1)
    rw [pow_add, ← q.2 m a]; exact this
theorem Ke_and_form_fixed_pow_mul {n : ℕ} {y : Y.Q} (c : Continuous k) (e : IsOpenInvariant (k ^ n) U) (h : ∀ l : Y.Q → ℂ_[p], IsZeroExtendedHom U l → l ((k ^ n) y) = l y) (j : ℕ) : IsOpenInvariant (k ^ (n * j)) U ∧ ∀ l : Y.Q → ℂ_[p], IsZeroExtendedHom U l → l ((k ^ (n * j)) y) = l y := by
  induction j with
  | zero => exact ⟨⟨e.1, fun _ => .rfl⟩, fun _ _ => rfl⟩
  | succ j q =>
    rw [mul_add, mul_one]
    refine ⟨pow_add k _ _ ▸ q.1.mul e, fun m a => ?_⟩
    have := h _ (isForm_comp_of_isOpenInvariant a (continuous_coe_pow c (n * j)) q.1)
    rw [pow_add, ← q.2 m a]; exact this
theorem form_eq_zero_on_closure {l : Y.Q → ℂ_[p]} (h : IsZeroExtendedHom U l) {S : Set Y.Q} (s : S ⊆ U) (z : ∀ y ∈ S, l y = 0) : ∀ b ∈ Subgroup.closure S, l b = 0 := fun b m => by
  have o : l 1 = 0 := by simpa using h.2.2 1 U.one_mem 1 U.one_mem
  refine (Subgroup.closure_induction (p := fun b _ => b ∈ U ∧ l b = 0) (fun y m => ⟨s m, z y m⟩) ⟨U.one_mem, o⟩ (fun x y _ _ a b => ⟨mul_mem a.1 b.1, by rw [h.2.2 _ a.1 _ b.1, a.2, b.2, add_zero]⟩) (fun x _ a => ⟨inv_mem a.1, ?_⟩) m).2
  have := h.2.2 _ a.1 _ (inv_mem a.1)
  rwa [mul_inv_cancel, o, a.2, zero_add, eq_comm] at this
variable {D : Set (MulAut Y.Q)}
theorem commonKernel_saturated (hD : ∀ k ∈ D, Continuous k) (o : IsOpen (U : Set Y.Q)) : IsSaturatedLatticePreimage U (LogarithmCommonKernel D U) := fun y => ⟨fun m => ⟨commonKernel_le D U m, fun l _ z => z y m⟩, fun ⟨yU, H⟩ => Subgroup.subset_closure ⟨yU, by
  obtain ⟨h, x, l, -, b⟩ := exists_surface_generators_dual_basis Y o
  let v : Y.Q → Fin h ⊕ Fin h → ℂ_[p] := fun z i => zC p (l i z)
  let K : Submodule ℂ_[p] (Fin h ⊕ Fin h → ℂ_[p]) := ⟨⟨⟨{w | ∀ k ∈ D, ∃ n ≠ 0, fixedByPowInCoordinates U k (Subtype.val ∘ x) n w}, fun {w w'} a a' k m => by
      obtain ⟨n, n0, g⟩ := a k m
      obtain ⟨n', n0', g'⟩ := a' k m
      have g1 := fixedByPowInCoordinates_mul (hD k m) g n'
      have g2 := mul_comm n n' ▸ fixedByPowInCoordinates_mul (hD k m) g' n
      exact ⟨n * n', mul_ne_zero n0 n0', g1.1, fun f u => by simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, g1.2 f u, g2.2 f u]⟩⟩,
    fun k m => (exists_pow_keeps_open_subgroup o (hD k m)).imp fun n a => ⟨a.1, a.2, fun _ _ => by simp⟩⟩, fun t w a k m => (a k m).imp fun n g => ⟨g.1, g.2.1, fun f u => by simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, g.2.2 f u]⟩⟩
  have ev : ∀ f : Y.Q → ℂ_[p], IsZeroExtendedHom U f → ∀ z, f z = ∑ i, v z i * f (x i) := b.2
  have sp : Submodule.span ℂ_[p] (v '' cnS D U) ≤ K := Submodule.span_le.2 (by
    rintro _ ⟨z, ⟨-, a⟩, rfl⟩ k m
    obtain ⟨n, n0, e, g⟩ := a k m
    have e' : IsOpenInvariant (k ^ n) U := ⟨o, map_eq_iff_forall_apply_mem_iff.1 e⟩
    exact ⟨n, n0, e', fun f u => (ev _ (isForm_comp_of_isOpenInvariant u (continuous_coe_pow (hD k m) n) e') z).symm.trans ((g f u).trans (ev f u z))⟩)
  have mem : v y ∈ Submodule.span ℂ_[p] (v '' cnS D U) := by_contra fun no => by
    obtain ⟨f, f1, f2⟩ := Submodule.exists_le_ker_of_notMem no
    have hf : IsZeroExtendedHom U fun z => f (v z) := ⟨(LinearMap.continuous_of_finiteDimensional f).comp (continuous_pi fun i => (isForm_padicComplex_comp (b.1 i).1).1), fun z n => by
      show f (v z) = 0
      rw [show v z = 0 from funext fun i => (isForm_padicComplex_comp (b.1 i).1).2.1 z n, map_zero], fun z a z' a' => by
      show f (v (z * z')) = f (v z) + f (v z')
      rw [show v (z * z') = v z + v z' from funext fun i => (isForm_padicComplex_comp (b.1 i).1).2.2 z a z' a', map_add]⟩
    exact f1 (H _ hf (form_eq_zero_on_closure hf (fun _ m => m.1) fun z m => f2 (Submodule.subset_span ⟨z, m, rfl⟩)))
  intro k m
  obtain ⟨n, n0, e, g⟩ := sp mem k m
  exact ⟨n, n0, map_eq_iff_forall_apply_mem_iff.2 e.2, fun f u => (ev _ (isForm_comp_of_isOpenInvariant u (continuous_coe_pow (hD k m) n) e) y).trans ((g f u).trans (ev f u y).symm)⟩⟩⟩
end ProPGrothendieck.SO.F
