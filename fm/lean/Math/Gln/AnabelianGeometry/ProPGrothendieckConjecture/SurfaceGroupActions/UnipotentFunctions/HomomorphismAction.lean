import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.UnipotentFunctions.OpenSubgroupsFree
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.UniformAction.HomomorphismExtensionTrace
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.ProPGroupsOfCurves.PadicCharacters

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.K
open AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions Filter Matrix NormedSpace
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom isZeroExtendedHom_dite extendedHom_map_one isZeroExtendedHom_pow ho_conj_eq_of_mem)
variable {p : ℕ} [Fact p.Prime] {X : Fr p} {O : Subgroup X.Q}
theorem exists_dual_basis_extendedHom (o : IsOpen (O : Set X.Q)) : ∃ (g : ℕ) (z : Fin g → X.Q) (π : Fin g → X.Q → ℚ_[p]), 0 < g ∧
    (∀ j, IsZeroExtendedHom O (π j) ∧ z j ∈ O ∧ π j (z j) = 1) ∧ (∀ f : X.F, IsZeroExtendedHom O f → f = cb π (f ∘ z)) ∧
    ∀ f : X.Q → ℚ_[p], IsZeroExtendedHom O f → f = ∑ j, f (z j) • π j := by
  classical
  obtain ⟨P, g, _, z, s⟩ := isFreeProPOn_open_subgroup X O o
  have := OpenImageReduction.compactSpace_open_subgroup o
  choose l h1 h2 using fun j => ProPGroupsOfCurves.exists_padic_character_of_isAbelianizationBasis (p := p) (γ := z) (fun A _ _ _ e => s A (.of_card e)) fun i => if i = j then 1 else 0
  obtain ⟨π, a, b⟩ : ∃ π : Fin g → X.Q → ℚ_[p], (∀ j, IsZeroExtendedHom O (π j)) ∧ ∀ j i, π j (z i) = if i = j then 1 else 0 :=
    ⟨_, fun j => isZeroExtendedHom_dite o (h := fun u => ((l j u).toAdd : ℚ_[p])) (continuous_subtype_val.comp (h1 j)) fun u v => by simp, fun j i => by
      simp only [dif_pos (z i).2, h2]; split_ifs <;> rfl⟩
  have k : ∀ (A : Type) [NormedAddCommGroup A] [NormedSpace ℚ_[p] A] (f : X.Q → A), IsZeroExtendedHom O f → ∀ q, f q = ∑ j, π j q • f (z j) := fun A _ _ f h q => by
    by_cases t : q ∈ O
    · exact mem_closed_submonoid_of_generators₂ P s ⟨⟨{u | f u = ∑ j, π j u • f (z j)}, fun {x y} u v => by
        simp only [Set.mem_ofPred, Subgroup.coe_mul, h.2.2 _ x.2 _ y.2, (a _).2.2 _ x.2 _ y.2, add_smul, Finset.sum_add_distrib] at u v ⊢
        rw [← u, ← v]⟩, by simp [extendedHom_map_one h, extendedHom_map_one (a _)]⟩ (isClosed_eq (h.1.comp continuous_subtype_val)
          (continuous_finsetSum _ fun j _ => ((a j).1.comp continuous_subtype_val).smul continuous_const)) (fun i => by simp [b]) ⟨q, t⟩
    · simp [h.2.1 q t, (a _).2.1 q t]
  exact ⟨g, fun j => z j, π, Fin.pos_iff_nonempty.2 inferInstance, fun j => ⟨a j, (z j).2, by simp [b]⟩, fun f h => funext (k _ f h),
    fun f h => funext fun q => (k _ f h q).trans (by simp [mul_comm])⟩
theorem continuous_action_automorphism (e : X.E) : Continuous (X.κ e) := X.con.2.2.comp (Continuous.prodMk_right e)
theorem action_inclusion_eq_conj {i} (u : IsFibreMap X i) (y x : X.Q) : X.κ (X.j (i y)) x = y * x * y⁻¹ := by rw [(u.2.2 1 y).2, MulAut.conj_apply]
theorem normal_of_stable_of_isFibreMap {i} (u : IsFibreMap X i) (s : IsOpenStableSubgroup₂ O) : O.Normal := ⟨fun n a y => action_inclusion_eq_conj u y n ▸ s.2 _ n a⟩
def zeroExtendedHomsPadic (O : Subgroup X.Q) : Submodule ℚ_[p] (X.Q → ℚ_[p]) where
  carrier := {f | IsZeroExtendedHom O f}
  add_mem' a b := ⟨a.1.add b.1, fun x n => by simp [a.2.1 x n, b.2.1 x n], fun x u y v => by
    simp only [Pi.add_apply, a.2.2 x u y v, b.2.2 x u y v]; ring⟩
  zero_mem' := ⟨continuous_const, fun _ _ => rfl, by simp⟩
  smul_mem' c f a := ⟨a.1.const_smul c, fun x n => by simp [a.2.1 x n], fun x u y v => by simp [a.2.2 x u y v, mul_add]⟩
theorem exists_homomorphismBasis_transformsBy (pb : PointDualBasis) (s : IsOpenStableSubgroup₂ O) : ∃ (d : ℕ) (ρ : _) (φ : Fin d → _), TransformsBy₂ ρ φ ∧ IsHomomorphismBasis O φ := by
  obtain ⟨g, z, π, -, h1, -, h2⟩ := exists_dual_basis_extendedHom s.1
  have fd : FiniteDimensional ℚ_[p] (zeroExtendedHomsPadic O) := by
    have := FiniteDimensional.span_of_finite ℚ_[p] (Set.finite_range π)
    exact Submodule.finiteDimensional_of_le (S₂ := Submodule.span ℚ_[p] (Set.range π)) fun f a =>
      (h2 f a).symm ▸ Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  obtain ⟨d, ρ, φ, x, t, sp, du, -⟩ := pb p X (zeroExtendedHomsPadic O) fd fun f a => ⟨a.1, fun e => ⟨a.1.comp (continuous_action_automorphism e),
    fun x n => a.2.1 _ fun u => n (by simpa using s.2 e⁻¹ _ u), fun x u y v => by
      simpa using a.2.2 _ (s.2 e x u) _ (s.2 e y v)⟩⟩
  refine ⟨d, ρ, φ, t, s.1, Fintype.linearIndependent_iff.2 fun c e i => ?_, fun f => sp ▸ Iff.rfl⟩
  simpa [du] using congrFun e (x i)
variable {ι : Type} [Fintype ι] [DecidableEq ι] {ρ : X.E →* Matrix ι ι ℚ_[p]} {φ : ι → X.Q → ℚ_[p]}
omit [Fintype ι] [DecidableEq ι] in
theorem extendedHom_of_isHomomorphismBasis (m : IsHomomorphismBasis O φ) (i : ι) : IsZeroExtendedHom O (φ i) := (m.2.2 _).1 (Submodule.subset_span ⟨i, rfl⟩)
theorem stable_of_isHomomorphismBasis (t : TransformsBy₂ ρ φ) (m : IsHomomorphismBasis O φ) : IsOpenStableSubgroup₂ O := by
  refine ⟨m.1, fun e q a => by_contra fun n => ?_⟩
  obtain ⟨g, z, π, g0, h1, -⟩ := exists_dual_basis_extendedHom m.1
  obtain ⟨h, y, u⟩ := h1 ⟨0, g0⟩
  generalize π _ = f at h u
  generalize z _ = x at y u
  have k : IsZeroExtendedHom O (f ∘ X.κ e) := by
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 ((m.2.2 f).2 h)
    have : (∑ i, c i • φ i) ∘ X.κ e = ∑ i, c i • ∑ k, ρ e⁻¹ k i • φ k := funext fun q => by
      have := fun i => (t.2 i).2 e⁻¹ q
      simp only [inv_inv] at this
      simp [this]
    rw [this]
    exact (zeroExtendedHomsPadic O).sum_mem fun i _ => (zeroExtendedHomsPadic O).smul_mem _ ((zeroExtendedHomsPadic O).sum_mem fun k _ => (zeroExtendedHomsPadic O).smul_mem _ (extendedHom_of_isHomomorphismBasis m k))
  have o : IsOpen (O.comap (X.κ e⁻¹).toMonoidHom : Set X.Q) := m.1.preimage (continuous_action_automorphism e⁻¹)
  have := Subgroup.quotient_finite_of_isOpen _ o
  obtain ⟨r, r0, -, b⟩ := Subgroup.exists_pow_mem_of_index_ne_zero (H := O.comap (X.κ e⁻¹).toMonoidHom) Subgroup.index_ne_zero_of_finite x
  have e1 := k.2.2 q a _ b
  have e2 : X.κ e ((X.κ e⁻¹).toMonoidHom (x ^ r)) = x ^ r := by simp
  simp only [Function.comp, map_mul, e2] at e1
  rw [h.2.1 _ n, h.2.1 _ fun w => n ((O.mul_mem_cancel_right (O.pow_mem y r)).1 w), isZeroExtendedHom_pow h y, u] at e1
  rw [zero_add, nsmul_one, eq_comm, Nat.cast_eq_zero] at e1
  omega
theorem rep_eq_one_of_invariant (t : TransformsBy₂ ρ φ) (l : LinearIndependent ℚ_[p] φ) {e : X.E} (h : ∀ i q, φ i (X.κ e⁻¹ q) = φ i q) : ρ e = 1 := by
  ext k i
  refine sub_eq_zero.1 (Fintype.linearIndependent_iff.1 l (fun k => ρ e k i - (1 : Matrix ι ι ℚ_[p]) k i) (funext fun q => ?_) k)
  simp [sub_mul, ((t.2 i).2 e q).symm.trans (h i q), one_apply]
theorem rep_fibre_eq_one_of_mem {i} (u : IsFibreMap X i) (t : TransformsBy₂ ρ φ) (m : IsHomomorphismBasis O φ) (q : X.Q) (a : q ∈ O) : ρ (X.j (i q)) = 1 :=
  rep_eq_one_of_invariant t m.2.1 fun k x => by rw [← map_inv, ← map_inv, action_inclusion_eq_conj u, ho_conj_eq_of_mem (extendedHom_of_isHomomorphismBasis m k) (O.inv_mem a)]
omit [DecidableEq ι] in
theorem eq_zero_of_combination_eq_zero (l : LinearIndependent ℚ_[p] φ) {c : ι → ℂ_[p]} (h : cb φ c = 0) : c = 0 := funext fun i =>
  (Module.forall_dual_apply_eq_zero_iff ℚ_[p] _).1 fun L => Fintype.linearIndependent_iff.1 l (fun k => L (c k)) (funext fun q => by
    simpa [cb, mul_comm] using congrArg L (congrFun h q)) i
def combinationLinearMap (φ : ι → X.Q → ℚ_[p]) : (ι → ℂ_[p]) →ₗ[ℂ_[p]] X.F where
  toFun := cb φ
  map_add' a b := funext fun q => by simp [cb, Finset.sum_add_distrib]
  map_smul' a b := funext fun q => by simp [cb, Finset.mul_sum]
omit [DecidableEq ι] in
theorem exists_comb_iff_extendedHom (m : IsHomomorphismBasis O φ) (f : X.F) : (∃ c, f = cb φ c) ↔ IsZeroExtendedHom O f := by
  constructor
  · rintro ⟨c, rfl⟩
    exact ⟨continuous_finsetSum _ fun i _ => (extendedHom_of_isHomomorphismBasis m i).1.smul continuous_const, fun x n => by simp [cb, (extendedHom_of_isHomomorphismBasis m _).2.1 x n],
      fun x u y v => by simp [cb, (extendedHom_of_isHomomorphismBasis m _).2.2 x u y v, add_smul, Finset.sum_add_distrib]⟩
  · intro h
    obtain ⟨g, z, π, -, h1, h2, -⟩ := exists_dual_basis_extendedHom m.1
    choose a ha using fun j => (Submodule.mem_span_range_iff_exists_fun _).1 ((m.2.2 _).2 (h1 j).1)
    refine ⟨fun i => ∑ j, a j i • f (z j), (h2 f h).trans (funext fun q => ?_)⟩
    simp only [cb, ← ha, Finset.sum_apply, Finset.sum_smul, Finset.smul_sum, Pi.smul_apply, smul_smul, smul_eq_mul, Function.comp]
    rw [Finset.sum_comm]
    simp only [mul_comm]
theorem comb_mulVec_of_transformsBy (t : TransformsBy₂ ρ φ) (e : X.E) (c : ι → ℂ_[p]) (x : X.Q) : cb φ (bc (ρ e) *ᵥ c) x = cb φ c (X.κ e⁻¹ x) := by
  simp only [cb, (t.2 _).2 e x, mulVec, dotProduct, map_apply, Finset.sum_smul, Finset.smul_sum, ← Algebra.smul_def, smul_smul]
  rw [Finset.sum_comm]
  simp only [mul_comm]
theorem ha_of_pb : PointDualBasis → LayerCohomologyBasis := by
  refine fun pb => ⟨fun p _ X V s => exists_homomorphismBasis_transformsBy pb s, fun p _ X ι _ _ ρ φ O t m => ⟨stable_of_isHomomorphismBasis t m, (injective_iff_map_eq_zero (combinationLinearMap φ)).2 fun c => eq_zero_of_combination_eq_zero m.2.1, exists_comb_iff_extendedHom m,
    fun i u => ⟨normal_of_stable_of_isFibreMap u (stable_of_isHomomorphismBasis t m), ⟨t.1, fun e h => rep_eq_one_of_invariant t m.2.1 fun i q => ?_, ?_⟩, rep_fibre_eq_one_of_mem u t m, fun w Θ nt y => (nt.2 ι ι ρ ρ t.1 t.1).1 _ ?_⟩⟩⟩
  · rw [map_inv, MonoidHom.mem_ker.1 h]; rfl
  · have := Subgroup.quotient_finite_of_isOpen _ m.1
    have : (ρ.comp X.j).ker.FiniteIndex := ⟨ne_zero_of_dvd_ne_zero (Subgroup.index_ne_zero_of_finite (H := O)) ((Subgroup.index_dvd_of_le
      (Subgroup.map_le_iff_le_comap.2 (rep_fibre_eq_one_of_mem u t m))).trans (O.index_map_dvd u.2.1))⟩
    exact (Subgroup.isOpen_of_isClosed_of_finiteIndex (ρ.comp X.j).ker (isClosed_eq (t.1.comp X.con.1) continuous_const)).mem_nhds (one_mem _)
  · obtain ⟨q, rfl⟩ := u.2.1 y
    have c : Continuous fun e : X.E => q⁻¹ * X.κ e q := continuous_const.mul (X.con.2.2.comp (Continuous.prodMk_left q))
    filter_upwards [c.continuousAt.eventually_mem (m.1.mem_nhds (x := q⁻¹ * X.κ 1 q) (by simp))] with e a
    have k := rep_fibre_eq_one_of_mem u t m _ a
    have v : e * X.j (i q) = X.j (i q) * X.j (i (q⁻¹ * X.κ e q)) * e := by rw [← map_mul, ← map_mul, mul_inv_cancel_left, (u.2.2 e q).1, inv_mul_cancel_right]
    rw [← map_mul ρ e, v, map_mul, map_mul, k, mul_one]
end ProPGrothendieck.SurfaceGroupOuterActions.K
