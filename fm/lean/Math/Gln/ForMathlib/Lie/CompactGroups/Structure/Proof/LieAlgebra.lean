import Gln.ForMathlib.Calculus.MatrixExpContinuous
import Gln.ForMathlib.Lie.CompactGroups.Proof.Structure
import Gln.ForMathlib.Lie.CompactGroups.Structure.Proof.Defs

open NormedSpace Filter Topology
open scoped Matrix

namespace Science.CompactGroups

open QuantumControl

attribute [local instance 100] LieRing.ofAssociativeRing

variable {G n : Type*} [Group G] [Fintype n] [DecidableEq n] {σ : G →* Matrix n n ℝ} {H S : Subgroup G}
  {X B : Matrix n n ℝ}

theorem lieAlgebra_mono (h : H ≤ S) : lieAlgebra σ H ≤ lieAlgebra σ S :=
  LieSubalgebra.lieSpan_mono fun _ hX t => Submonoid.monotone_map (f := σ) h (hX t)

theorem exp_map_conj (g : G) (X : Matrix n n ℝ) : exp (σ g * X * σ g⁻¹) = σ g * exp X * σ g⁻¹ :=
  Matrix.exp_units_conj (σ.toHomUnits g) X

theorem map_inv_eq_exp {g : G} (h : σ g = exp X) : σ g⁻¹ = exp (-X) := by
  rw [Matrix.exp_neg, ← h]
  exact (Matrix.inv_eq_left_inv (by rw [← map_mul, inv_mul_cancel, map_one])).symm

theorem map_inv_conj (g : G) (X : Matrix n n ℝ) : σ g⁻¹ * (σ g * X * σ g⁻¹) * σ g⁻¹⁻¹ = X := by
  simp only [mul_assoc, ← mul_assoc (σ g⁻¹) (σ g), ← map_mul, inv_mul_cancel, mul_inv_cancel, map_one, one_mul, mul_one]

theorem map_conj_inv (g : G) (X : Matrix n n ℝ) : σ g * (σ g⁻¹ * X * σ g⁻¹⁻¹) * σ g⁻¹ = X := by
  simpa using map_inv_conj (σ := σ) g⁻¹ X

theorem commute_map_conj (g : G) (h : Commute X B) : Commute (σ g * X * σ g⁻¹) (σ g * B * σ g⁻¹) := by
  simp only [Commute, SemiconjBy, mul_assoc, ← mul_assoc (σ g⁻¹) (σ g), ← map_mul, inv_mul_cancel, map_one, one_mul]
  rw [← mul_assoc X, h.eq, mul_assoc]

theorem exists_orthogonal_representation {G A : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A] [TopologicalSpace A] [IsTopologicalAddGroup A]
    [ContinuousSMul ℝ A] [T2Space A] (ρ : G →* A) (hρ : Continuous ρ) (inj : Function.Injective ρ) :
    ∃ (n : ℕ) (σ : G →* Matrix (Fin n) (Fin n) ℝ), Continuous σ ∧ Function.Injective σ ∧
      ∀ g, σ g ∈ Matrix.orthogonalGroup (Fin n) ℝ := by
  let L := Algebra.leftMulMatrix (Module.finBasis ℝ A)
  have cont : Continuous fun g => L (ρ g) := L.toLinearMap.continuous_of_finiteDimensional.comp hρ
  obtain ⟨Q, hQ⟩ := exists_conj_mem_orthogonalGroup (L.toRingHom.toMonoidHom.comp ρ) cont
  exact ⟨_, ⟨⟨fun g => Q.val * L (ρ g) * (Q⁻¹).val, by simp⟩, by simp [mul_assoc]⟩,
    (continuous_const.mul cont).mul continuous_const, fun _ _ h => inj (Algebra.leftMulMatrix_injective
      (Module.finBasis ℝ A) (Q.mul_right_inj.1 ((Q⁻¹).mul_left_inj.1 h))), hQ⟩

variable [TopologicalSpace G] [CompactSpace G] (hσ : Continuous σ)

include hσ

open scoped Matrix.Norms.Operator in
private theorem inverse_mem_map (closed : IsClosed (H : Set G)) :
    ∀ g ∈ H.toSubmonoid.map σ, Ring.inverse g ∈ H.toSubmonoid.map σ := fun _ =>
  inverse_mem (closed.isCompact.image hσ) (by rintro _ ⟨g, -, rfl⟩; exact (Group.isUnit g).map σ)

open scoped Matrix.Norms.Operator in
theorem mem_lieAlgebra (closed : IsClosed (H : Set G)) :
    X ∈ lieAlgebra σ H ↔ ∀ t : ℝ, ∃ g ∈ H, σ g = exp (t • X) := by
  obtain ⟨𝔤, h⟩ := exists_lieSubalgebra (G := H.toSubmonoid.map σ) (closed.isCompact.image hσ).isClosed
    (inverse_mem_map hσ closed)
  exact (congrArg (X ∈ ·) ((congrArg (LieSubalgebra.lieSpan ℝ _) h.symm).trans (LieSubalgebra.lieSpan_eq 𝔤))).to_iff.trans
    (Set.ext_iff.1 h X)

theorem exists_map_eq_exp (closed : IsClosed (H : Set G)) (hX : X ∈ lieAlgebra σ H) : ∃ g ∈ H, σ g = exp X := by
  simpa using (mem_lieAlgebra hσ closed).1 hX 1

theorem conj_mem_lieAlgebra (hH : IsClosed (H : Set G)) (hS : IsClosed (S : Set G)) {g : G}
    (h : ∀ x ∈ H, g * x * g⁻¹ ∈ S) (hX : X ∈ lieAlgebra σ H) : σ g * X * σ g⁻¹ ∈ lieAlgebra σ S :=
  (mem_lieAlgebra hσ hS).2 fun t => by
    obtain ⟨x, hx, e⟩ := (mem_lieAlgebra hσ hH).1 hX t
    exact ⟨_, h x hx, by rw [← smul_mul_assoc, ← mul_smul_comm, exp_map_conj, ← e, map_mul, map_mul]⟩

theorem mem_lieAlgebra_iff_conj_mem (hH : IsClosed (H : Set G)) (hS : IsClosed (S : Set G)) {g : G}
    (h : ∀ x, x ∈ H ↔ g * x * g⁻¹ ∈ S) : X ∈ lieAlgebra σ H ↔ σ g * X * σ g⁻¹ ∈ lieAlgebra σ S :=
  ⟨conj_mem_lieAlgebra hσ hH hS fun x => (h x).1, fun hX => map_inv_conj (σ := σ) g X ▸
    conj_mem_lieAlgebra hσ hS hH (fun x hx => (h _).2 (by simpa [mul_assoc] using hx)) hX⟩

open scoped Matrix.Norms.Operator in
theorem commute_of_mem_lieAlgebra (closed : IsClosed (H : Set G)) (h : ∀ g ∈ H, Commute (σ g) B)
    (hX : X ∈ lieAlgebra σ H) : Commute X B := by
  have d := hasDerivAt_exp_smul_const (𝕂 := ℝ) X 0
  simpa [commute_iff_eq] using (d.mul_const B).unique ((d.const_mul B).congr_of_eventuallyEq (.of_forall fun t => by
    obtain ⟨g, hg, e⟩ := (mem_lieAlgebra hσ closed).1 hX t
    exact (e ▸ h g hg : Commute (exp (t • X)) B).eq))

theorem commute_of_isMulCommutative (closed : IsClosed (H : Set G)) [IsMulCommutative H] (hX : X ∈ lieAlgebra σ H)
    (hB : B ∈ lieAlgebra σ H) : Commute X B :=
  commute_of_mem_lieAlgebra hσ closed (fun _ hg => (commute_of_mem_lieAlgebra hσ closed
    (fun _ hh => Commute.map (setLike_mul_comm hh hg) σ) hB).symm) hX

theorem transpose_eq_neg_of_mem_lieAlgebra (orth : ∀ g, σ g ∈ Matrix.orthogonalGroup n ℝ) (hX : X ∈ lieAlgebra σ H) :
    Xᵀ = -X :=
  transpose_eq_neg fun t => let ⟨g, _, e⟩ := (mem_lieAlgebra hσ (by simp)).1 (lieAlgebra_mono le_top hX) t; e ▸ orth g

variable [IsTopologicalGroup G]

theorem exists_exp_eq_of_mem (closed : IsClosed (H : Set G)) (connected : IsPreconnected (H : Set G)) {g : G}
    (hg : g ∈ H) : ∃ X ∈ lieAlgebra σ H, exp X = σ g := by
  have : CompactSpace H := isCompact_iff_compactSpace.1 closed.isCompact
  have : PreconnectedSpace H := Subtype.preconnectedSpace connected
  obtain ⟨X, hX, e⟩ := exists_exp_eq_map (σ.comp H.subtype) (hσ.comp continuous_subtype_val) ⟨g, hg⟩
  exact ⟨X, (mem_lieAlgebra hσ closed).2 fun t => let ⟨x, hx⟩ := hX t; ⟨x, x.2, hx⟩, e⟩

variable (inj : Function.Injective σ)

include inj

theorem le_of_lieAlgebra_le (hH : IsClosed (H : Set G)) (connected : IsPreconnected (H : Set G))
    (hS : IsClosed (S : Set G)) (h : lieAlgebra σ H ≤ lieAlgebra σ S) : H ≤ S := fun g hg => by
  obtain ⟨X, hX, e⟩ := exists_exp_eq_of_mem hσ hH connected hg
  obtain ⟨x, hx, e'⟩ := exists_map_eq_exp hσ hS (h hX)
  exact inj (e'.trans e) ▸ hx

omit [IsTopologicalGroup G] in
theorem mem_connectedComponentIn (closed : IsClosed (H : Set G)) (hX : X ∈ lieAlgebra σ H) {g : G} (e : σ g = exp X) :
    g ∈ connectedComponentIn (H : Set G) 1 := by
  choose u hu e' using (mem_lieAlgebra hσ closed).1 hX
  refine (isPreconnected_range (f := u) ((hσ.isClosedEmbedding inj).isInducing.continuous_iff.2 ?_)
    ).subset_connectedComponentIn ⟨0, inj (by simp [e'])⟩ (Set.range_subset_iff.2 hu) ⟨1, inj (by simp [e', e])⟩
  rw [show σ ∘ u = fun t : ℝ => exp (t • X) from funext e']
  exact continuous_exp_matrix.comp (by fun_prop)

open scoped Matrix.Norms.Operator in
theorem isOpen_subgroupOf (hH : IsClosed (H : Set G)) (hS : IsClosed (S : Set G))
    (h : lieAlgebra σ H ≤ lieAlgebra σ S) : IsOpen (S.subgroupOf H : Set H) := by
  have near := eventually_exists_exp_eq (G := H.toSubmonoid.map σ) (hH.isCompact.image hσ).isClosed
    (inverse_mem_map hσ hH) univ_mem
  refine Subgroup.isOpen_of_mem_nhds _ (g := 1)
    ((((hσ.comp continuous_subtype_val).tendsto' 1 1 (by simp)).eventually near).mono fun g hg => ?_)
  obtain ⟨X, hX, -, e⟩ := hg ⟨g, g.2, rfl⟩
  obtain ⟨x, hx, e'⟩ := exists_map_eq_exp hσ hS (h (LieSubalgebra.subset_lieSpan hX))
  exact show g.1 ∈ S from inj (e'.trans e) ▸ hx

theorem finite_quotient_subgroupOf (hH : IsClosed (H : Set G)) (hS : IsClosed (S : Set G))
    (h : lieAlgebra σ H ≤ lieAlgebra σ S) : Finite (H ⧸ S.subgroupOf H) :=
  have : CompactSpace H := isCompact_iff_compactSpace.1 hH.isCompact
  Subgroup.quotient_finite_of_isOpen _ (isOpen_subgroupOf hσ inj hH hS h)

theorem exists_isMulCommutative {𝔞 : Submodule ℝ (Matrix n n ℝ)} (le : ∀ X ∈ 𝔞, X ∈ lieAlgebra σ ⊤)
    (comm : ∀ X ∈ 𝔞, ∀ Y ∈ 𝔞, Commute X Y) : ∃ T : Subgroup G,
      (IsClosed (T : Set G) ∧ IsConnected (T : Set G) ∧ IsMulCommutative T) ∧ ∀ X ∈ 𝔞, X ∈ lieAlgebra σ T := by
  have emb := hσ.isClosedEmbedding inj
  have := emb.t2Space
  let S : Subgroup G :=
    { carrier := σ ⁻¹' (exp '' 𝔞)
      one_mem' := ⟨0, zero_mem _, by simp⟩
      mul_mem' := fun ⟨X, hX, a⟩ ⟨Y, hY, b⟩ =>
        ⟨X + Y, add_mem hX hY, by rw [Matrix.exp_add_of_commute _ _ (comm X hX Y hY), a, b, map_mul]⟩
      inv_mem' := fun ⟨X, hX, a⟩ => ⟨-X, neg_mem hX, (map_inv_eq_exp a.symm).symm⟩ }
  have abelian : ∀ g ∈ closure (S : Set G), ∀ h ∈ closure (S : Set G), g * h = h * g :=
    eqOn_closure₂ (fun _ ⟨X, hX, a⟩ _ ⟨Y, hY, b⟩ => inj (by
      rw [map_mul, map_mul, ← a, ← b]
      exact (comm X hX Y hY).exp.eq)) continuous_mul (continuous_mul.comp continuous_swap)
  refine ⟨S.topologicalClosure, ⟨S.isClosed_topologicalClosure, IsConnected.closure ⟨⟨1, S.one_mem⟩, ?_⟩,
    ⟨⟨fun a b => Subtype.ext (abelian _ a.2 _ b.2)⟩⟩⟩,
    fun X hX => (mem_lieAlgebra hσ S.isClosed_topologicalClosure).2 fun t => ?_⟩
  · refine (𝔞.convex.isPreconnected.image _ continuous_exp_matrix.continuousOn).preimage_of_isClosedMap inj
      emb.isClosedMap ?_
    rintro _ ⟨X, hX, rfl⟩
    exact (exists_map_eq_exp hσ (by simp) (le X hX)).imp fun _ h => h.2
  · obtain ⟨g, -, e⟩ := exists_map_eq_exp hσ (by simp) (le _ (𝔞.smul_mem t hX))
    exact ⟨g, S.le_topologicalClosure ⟨_, 𝔞.smul_mem t hX, e.symm⟩, e⟩

end Science.CompactGroups
