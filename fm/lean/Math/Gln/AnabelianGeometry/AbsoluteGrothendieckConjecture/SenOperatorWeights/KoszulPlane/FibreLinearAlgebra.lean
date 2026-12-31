import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.KoszulPlane.RowsAndColumns

namespace AbsoluteGrothendieck.OpenSubgroupModule.Kos2
open AbsoluteGrothendieck.T0 AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf AbsoluteGrothendieck.OpenSubgroupModule.KoszulLine MvPowerSeries
noncomputable section

section
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V] (T : V →ₗ[K] V) (W : Submodule K V)

theorem k2_fold_lin (l : List ℤ) (x y : V) (c : K) :
    l.foldr (fun (w : ℤ) z => T z - (w : K) • z) (x - c • y) =
      l.foldr (fun (w : ℤ) z => T z - (w : K) • z) x - c • l.foldr (fun (w : ℤ) z => T z - (w : K) • z) y := by
  induction l with
  | nil => rfl
  | cons w l ih =>
    simp only [List.foldr_cons, ih, map_sub, map_smul]
    module

theorem k2_fold_eig (hW : ∀ x ∈ W, T x ∈ W) (l : List ℤ) (y : V) (k : ℤ) (hy : T y - (k : K) • y ∈ W) :
    l.foldr (fun (w : ℤ) z => T z - (w : K) • z) y - (l.map fun w : ℤ => (k : K) - w).prod • y ∈ W := by
  induction l with
  | nil => simp
  | cons w l ih =>
    rw [List.foldr_cons, List.map_cons, List.prod_cons]
    generalize l.foldr (fun (w : ℤ) z => T z - (w : K) • z) y = z at ih ⊢
    generalize (l.map fun w : ℤ => (k : K) - w).prod = c at ih ⊢
    have : T z - (w : K) • z - (((k : K) - w) * c) • y =
        T (z - c • y) - (w : K) • (z - c • y) + c • (T y - (k : K) • y) := by
      rw [map_sub, map_smul]; module
    rw [this]
    exact W.add_mem (W.sub_mem (hW _ ih) (W.smul_mem _ ih)) (W.smul_mem _ hy)

theorem k2_fold_span [CharZero K] (hW : ∀ x ∈ W, T x ∈ W) (l : List ℤ) (hl : l.Nodup) (x : V)
    (hx : l.foldr (fun (w : ℤ) z => T z - (w : K) • z) x ∈ W) :
    x ∈ Submodule.span K {y | ∃ k : ℤ, T y - (k : K) • y ∈ W} := by
  induction l generalizing x with
  | nil => exact Submodule.subset_span ⟨0, by simpa using hW x hx⟩
  | cons w l ih =>
    rw [List.nodup_cons] at hl
    rw [List.foldr_cons] at hx
    have hc : (l.map fun u : ℤ => (w : K) - u).prod ≠ 0 := List.prod_ne_zero fun h0 => by
      obtain ⟨u, hu, e⟩ := List.mem_map.mp h0
      have : w = u := by exact_mod_cast sub_eq_zero.mp e
      exact hl.1 (this ▸ hu)
    have h1 := k2_fold_eig T W hW l _ w hx
    generalize (l.map fun u : ℤ => (w : K) - u).prod = c at hc h1
    have h2 := ih hl.2 (x - c⁻¹ • l.foldr (fun (w : ℤ) z => T z - (w : K) • z) x) (by
      rw [k2_fold_lin]
      have := W.smul_mem (-c⁻¹) h1
      rw [smul_sub, smul_smul, neg_mul, inv_mul_cancel₀ hc] at this
      convert this using 1
      module)
    rw [← sub_add_cancel x (c⁻¹ • l.foldr (fun (w : ℤ) z => T z - (w : K) • z) x)]
    exact Submodule.add_mem _ h2 (Submodule.smul_mem _ _ (Submodule.subset_span ⟨w, hx⟩))

theorem exists_eigenvectors_spanning_mod_submodule [CharZero K] [FiniteDimensional K V] (hW : ∀ x ∈ W, T x ∈ W) (l : List ℤ) (hl : l.Nodup)
    (hx : ∀ x, l.foldr (fun (w : ℤ) z => T z - (w : K) • z) x ∈ W) (s : ℕ)
    (hs : s + Module.finrank K W = Module.finrank K V) :
    ∃ (x : Fin s → V) (k : Fin s → ℤ), (∀ a, T (x a) - (k a : K) • x a ∈ W) ∧
      ∀ y, ∃ t : Fin s → K, y - ∑ a, t a • x a ∈ W := by
  obtain ⟨κ, a, -, h1, h2⟩ := exists_linearIndependent' K
    (fun y : {y | ∃ k : ℤ, T y - (k : K) • y ∈ W} => W.mkQ y.1)
  have h3 : Submodule.span K (Set.range fun y : {y | ∃ k : ℤ, T y - (k : K) • y ∈ W} => W.mkQ y.1) = ⊤ := by
    rw [eq_top_iff]
    intro q _
    obtain ⟨y, rfl⟩ := W.mkQ_surjective q
    have := Submodule.mem_map_of_mem (f := W.mkQ) (k2_fold_span T W hW l hl y (hx y))
    rwa [Submodule.map_span, Set.image_eq_range] at this
  haveI : Finite κ := h2.finite
  haveI := Fintype.ofFinite κ
  let b := Module.Basis.mk h2 (by rw [h1, h3])
  have hc : Fintype.card κ = s := by
    have := W.finrank_quotient_add_finrank
    rw [← Module.finrank_eq_card_basis b]
    omega
  let e := Fintype.equivFinOfCardEq hc
  refine ⟨fun i => (a (e.symm i)).1, fun i => (a (e.symm i)).2.choose, fun i => (a (e.symm i)).2.choose_spec,
    fun y => ⟨fun i => b.repr (W.mkQ y) (e.symm i), ?_⟩⟩
  rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_sub, map_sum, sub_eq_zero,
    e.symm.sum_comp (fun i => W.mkQ (b.repr (W.mkQ y) i • (a i).1))]
  conv_lhs => rw [← b.sum_repr (W.mkQ y)]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul]; simp [b]
end

variable {CC : Type} [NontriviallyNormedField CC] {m R : ℕ}

theorem k2_inv {κ : Type} [Fintype κ] [DecidableEq κ] (G : κ → Fin R → PS m CC) (hc : Fintype.card κ = R)
    (hs : ∀ s : Fin R, ∃ t : κ → CC, ∀ r, ∑ i, t i * constantCoeff (G i r) = if r = s then 1 else 0) :
    ∃ ε : κ → Fin R → PS m CC, (∀ a b, integralRowFunctional (ε a) (G b) = if a = b then 1 else 0) ∧
      ∀ x, x = ∑ a, integralRowFunctional (ε a) x • G a := by
  choose t ht using hs
  let e := Fintype.equivFinOfCardEq hc
  let A : Matrix (Fin R) (Fin R) (PS m CC) := Matrix.of fun r i => G (e.symm i) r
  have h1 : (constantCoeff (σ := Fin (m + 1)) (R := CC)).mapMatrix A * (Matrix.of fun i s => t s (e.symm i)) = 1 := by
    ext r s
    rw [Matrix.mul_apply, Matrix.one_apply, ← ht s r, ← e.symm.sum_comp]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have h2 : IsUnit A.det := isUnit_iff_constantCoeff.mpr (by
    rw [RingHom.map_det]; exact Matrix.isUnit_det_of_right_inverse h1)
  refine ⟨fun a r => A⁻¹ (e a) r, fun a b => ?_, fun x => funext fun r => ?_⟩
  · have := congrFun (congrFun (Matrix.nonsing_inv_mul A h2) (e a)) (e b)
    rw [Matrix.mul_apply, Matrix.one_apply] at this
    simpa [integralRowFunctional_apply, A] using this
  · have := congrFun (congrArg (fun B => Matrix.mulVec B x) (Matrix.mul_nonsing_inv A h2)) r
    simp only [Matrix.one_mulVec, ← Matrix.mulVec_mulVec] at this
    rw [← this, Finset.sum_apply, ← e.symm.sum_comp]
    simp only [Matrix.mulVec, dotProduct, A, Matrix.of_apply, integralRowFunctional_apply, Pi.smul_apply, smul_eq_mul,
      Equiv.apply_symm_apply]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _

end
end AbsoluteGrothendieck.OpenSubgroupModule.Kos2
