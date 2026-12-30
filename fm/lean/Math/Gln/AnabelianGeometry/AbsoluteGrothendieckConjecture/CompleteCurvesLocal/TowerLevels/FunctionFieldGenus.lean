import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocal.TowerLevels.Clifford

namespace AbsoluteGrothendieck.ClosedSurfaceTowers.TowerLevelForms
open AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch AbsoluteGrothendieck.TowerFormsPoints

theorem div_mem_adjoin_ratios {k M : Type} [Field k] [Field M] [Algebra k M] {m : ℕ} (f : Fin m → M) (i0 : Fin m) (h0 : f i0 ≠ 0)
    {u u' : M} (hu : u ∈ Submodule.span k (Set.range f)) (hu' : u' ∈ Submodule.span k (Set.range f)) :
    u / u' ∈ IntermediateField.adjoin k {z : M | ∃ i j : Fin m, z = f i / f j} := by
  have key : ∀ v ∈ Submodule.span k (Set.range f),
      v / f i0 ∈ IntermediateField.adjoin k {z : M | ∃ i j : Fin m, z = f i / f j} := fun v hv => by
    induction hv using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      exact IntermediateField.subset_adjoin _ _ ⟨i, i0, rfl⟩
    | zero => rw [zero_div]; exact zero_mem _
    | add x y _ _ hx hy => rw [add_div]; exact add_mem hx hy
    | smul c x _ hx => rw [smul_div_assoc]; exact IntermediateField.smul_mem _ hx
  rw [← div_div_div_cancel_right₀ h0 u u']
  exact div_mem (key u hu) (key u' hu')

theorem proportional_sum {k M M' Ω : Type} [Field k] [Field M] [Algebra k M] [Field M'] [Algebra k M'] [Field Ω] [Algebra k Ω]
    {n : ℕ} (g : Fin n → M) (g' : Fin n → M') (φ : M →ₐ[k] Ω) (φ' : M' →ₐ[k] Ω) (a a' : Ω) (y : Fin n → Ω)
    (h : ∀ j, φ (g j) = a * y j) (h' : ∀ j, φ' (g' j) = a' * y j) (c : Fin n → k) :
    a' * φ (∑ j, algebraMap k M (c j) * g j) = a * φ' (∑ j, algebraMap k M' (c j) * g' j) := by
  simp only [map_sum, map_mul, AlgHom.commutes, Finset.mul_sum, h, h']
  exact Finset.sum_congr rfl fun j _ => by ring

theorem towerLevel_ff (k : Type) [Field k] [CharZero k] [IsAlgClosed k] (M : Type) [Field M] [Algebra (RatFunc k) M]
    [FiniteDimensional (RatFunc k) M] [Algebra k M] [IsScalarTower k (RatFunc k) M] (Ω : Type) [Field Ω]
    [CharZero Ω] [IsAlgClosed Ω] [Algebra k Ω] (n m : ℕ) (g : Fin n → M) (θ : Fin n → Ω) (f : Fin m → M)
    (Y : Finset (Fin n → Ω)) (hθ : AlgebraicIndependent k θ) (hm : 2 ≤ m) (hf : LinearIndependent k f)
    (hw : ∀ i : Fin m, f i ∈ WW (0 : Dv k M))
    (hs : Submodule.span k (Set.range f) = Submodule.span k (Set.range g))
    (hadj : IntermediateField.adjoin k {z : M | ∃ i j : Fin m, z = f i / f j} = ⊤) (hY : Y.card + 2 ≤ 2 * m)
    (hz : ∀ φ ∈ HyperplanePointSet k g θ, ∃ y ∈ Y, ∃ la : Ω, ∀ j, φ (g j) = la * y j) :
    gen k M = m ∧ Y.Nonempty ∧ ∀ y ∈ Y, ∃ (φ : M →ₐ[k] Ω) (la : Ω), la ≠ 0 ∧ ∀ j, φ (g j) = la * y j := by
  classical
  obtain ⟨hfin, hcard, -⟩ := orbitCountBound_holds₅ k M Ω n m g θ f hθ hf (by omega) hs
  rw [Set.ncard_eq_toFinset_card _ hfin] at hcard
  choose! r r1 la r2 using hz
  have hc : ∀ i, ∃ c : Fin n → k, ∑ j, algebraMap k M (c j) * g j = f i := fun i => by
    have a1 : f i ∈ Submodule.span k (Set.range g) := hs ▸ Submodule.subset_span ⟨i, rfl⟩
    simpa only [Algebra.smul_def] using (Submodule.mem_span_range_iff_exists_fun k).mp a1
  choose c hc using hc
  have hla : ∀ φ ∈ HyperplanePointSet k g θ, la φ ≠ 0 := fun φ hφ h0 => by
    refine hf.ne_zero ⟨0, by omega⟩ ?_
    rw [← hc]
    refine Finset.sum_eq_zero fun j _ => ?_
    have a1 := r2 φ hφ j
    rw [h0, zero_mul, map_eq_zero] at a1
    rw [a1, mul_zero]
  have hinj : Set.InjOn r (hfin.toFinset : Set (M →ₐ[k] Ω)) := fun φ hφ φ' hφ' e => by
    have hφ := hfin.mem_toFinset.mp hφ
    have hφ' := hfin.mem_toFinset.mp hφ'
    have a1 : ∀ i, φ (f i) = la φ / la φ' * φ' (f i) := fun i => by
      have a2 := proportional_sum g g φ φ' _ _ _ (r2 φ hφ) (e ▸ r2 φ' hφ') (c i)
      rw [hc] at a2
      rw [div_mul_eq_mul_div, eq_div_iff (hla φ' hφ'), mul_comm, a2]
    let S : IntermediateField k M :=
      (RingHom.eqLocusField (φ : M →+* Ω) (φ' : M →+* Ω)).toIntermediateField
        fun s => (φ.commutes s).trans (φ'.commutes s).symm
    have hS : ⊤ ≤ S := by
      rw [← hadj]
      refine IntermediateField.adjoin_le_iff.mpr ?_
      rintro z ⟨i, j, rfl⟩
      change φ (f i / f j) = φ' (f i / f j)
      rw [map_div₀, map_div₀, a1, a1, mul_div_mul_left _ _ (div_ne_zero (hla φ hφ) (hla φ' hφ'))]
    exact AlgHom.ext fun a => hS (IntermediateField.mem_top (x := a))
  have hsub : hfin.toFinset.image r ⊆ Y := fun y hy => by
    obtain ⟨φ, hφ, rfl⟩ := Finset.mem_image.mp hy
    exact r1 φ (hfin.mem_toFinset.mp hφ)
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_image_of_injOn hinj
  obtain ⟨h3, h4⟩ := cliffordRegularForms_holds k M m f hm hf hw hadj (by omega)
  have h5 := Finset.eq_of_subset_of_card_le hsub (by omega)
  refine ⟨h3, Finset.card_pos.mp (by omega), fun y hy => ?_⟩
  obtain ⟨φ, hφ, rfl⟩ := Finset.mem_image.mp (h5 ▸ hy)
  have hφ := hfin.mem_toFinset.mp hφ
  exact ⟨φ, la φ, hla φ hφ, r2 φ hφ⟩

end AbsoluteGrothendieck.ClosedSurfaceTowers.TowerLevelForms
