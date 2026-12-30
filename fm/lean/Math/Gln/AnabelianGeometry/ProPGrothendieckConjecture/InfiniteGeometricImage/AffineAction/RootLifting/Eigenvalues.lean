import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.RootLifting.Basic
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SymplecticForm.Row

noncomputable section
namespace ProPGrothendieck.SO.A
open ProPGrothendieck.IR Polynomial Matrix
variable {p : ℕ} [Fact p.Prime] {V : Type} [Group V]

theorem norm_kb_r_swap {h : ℕ} (ξ : Fin h ⊕ Fin h → ℂ_[p]) (i : Fin h ⊕ Fin h) : ‖symplecticRow ξ (Sum.swap i)‖ = ‖ξ i‖ := by
  rcases i with i | i <;> simp [symplecticRow]

theorem norm_kb_r_sub_le {h : ℕ} (ξ ξ' : Fin h ⊕ Fin h → ℂ_[p]) {δ : ℝ} (d : ∀ i, ‖ξ i - ξ' i‖ ≤ δ) (j : Fin h ⊕ Fin h) : ‖symplecticRow ξ j - symplecticRow ξ' j‖ ≤ δ := by
  rcases j with j | j
  · change ‖-ξ (.inr j) - -ξ' (.inr j)‖ ≤ δ
    rw [show -ξ (.inr j) - -ξ' (.inr j) = -(ξ (.inr j) - ξ' (.inr j)) by ring, norm_neg]
    exact d _
  · exact d (.inl j)

def nearOneSubgroup (ψ : V →* ℂ_[p]) (n1 : ∀ u, ‖ψ u‖ ≤ 1) (ρ : ℝ) (ρ0 : 0 ≤ ρ) : Subgroup V where
  carrier := {u | ‖ψ u - 1‖ ≤ ρ}
  mul_mem' {a b} ha hb := by
    change ‖ψ (a * b) - 1‖ ≤ ρ
    rw [map_mul, show ψ a * ψ b - 1 = ψ a * (ψ b - 1) + (ψ a - 1) by ring]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ha)
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (n1 a)).trans hb
  one_mem' := by simpa using ρ0
  inv_mem' {a} ha := by
    change ‖ψ a⁻¹ - 1‖ ≤ ρ
    have e : ψ a⁻¹ * ψ a = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
    rw [show ψ a⁻¹ - 1 = -(ψ a⁻¹ * (ψ a - 1)) by linear_combination e, norm_neg, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (n1 _)).trans ha

def nearCocyclesSubgroup {ψ θ : V →* ℂ_[p]} (n1 : ∀ u, ‖ψ u‖ ≤ 1) {δ ε : ℝ} (hδ : ∀ u, ‖ψ u - θ u‖ ≤ δ) (dε : δ ≤ ε) {c c' : V → ℂ_[p]} (b : ∀ u v, c (u * v) = c u + θ u * c v)
    (b' : ∀ u v, c' (u * v) = c' u + ψ u * c' v) (c1 : ∀ u, ‖c u‖ ≤ 1) : Subgroup V where
  carrier := {u | ‖c' u - c u‖ ≤ ε}
  mul_mem' {u v} hu hv := by
    change ‖c' (u * v) - c (u * v)‖ ≤ ε
    rw [b, b', show c' u + ψ u * c' v - (c u + θ u * c v) = (c' u - c u) + (ψ u * (c' v - c v) + (ψ u - θ u) * c v) by ring]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hu ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)))
    · rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (n1 u)).trans hv
    · rw [norm_mul]
      exact ((mul_le_of_le_one_right (norm_nonneg _) (c1 v)).trans (hδ u)).trans dε
  one_mem' := by
    have z : c 1 = 0 := by simpa using b 1 1
    have z' : c' 1 = 0 := by simpa using b' 1 1
    change ‖c' 1 - c 1‖ ≤ ε
    rw [z, z']
    simpa using ((norm_nonneg _).trans (hδ 1)).trans dε
  inv_mem' {u} hu := by
    have z : c 1 = 0 := by simpa using b 1 1
    have z' : c' 1 = 0 := by simpa using b' 1 1
    have e := b u⁻¹ u
    have e' := b' u⁻¹ u
    rw [inv_mul_cancel, z] at e
    rw [inv_mul_cancel, z'] at e'
    change ‖c' u⁻¹ - c u⁻¹‖ ≤ ε
    rw [show c' u⁻¹ - c u⁻¹ = (-(ψ u⁻¹)) * (c' u - c u) + (-(ψ u⁻¹ - θ u⁻¹)) * c u by linear_combination e - e']
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · rw [norm_mul, norm_neg]
      exact (mul_le_of_le_one_left (norm_nonneg _) (n1 _)).trans hu
    · rw [norm_mul, norm_neg]
      exact ((mul_le_of_le_one_right (norm_nonneg _) (c1 u)).trans (hδ _)).trans dε

variable [TopologicalSpace V]
theorem exists_near_cocycle_lift {h : ℕ} {x : Fin h ⊕ Fin h → V} (dn : ∀ D : Subgroup V, IsClosed (D : Set V) → (∀ i, x i ∈ D) → ∀ y, y ∈ D) {ψ θ : V →* ℂ_[p]} (cψ : Continuous ψ)
    (zψ : ∀ w, symplecticRow (ψ ∘ x - 1) ⬝ᵥ w = 0 → ∃ c ∈ ContinuousTwistedCocycles ψ, c ∘ x = w) (zθ : ∀ c ∈ ContinuousTwistedCocycles θ, symplecticRow (θ ∘ x - 1) ⬝ᵥ (c ∘ x) = 0)
    (n1 : ∀ u, ‖ψ u‖ ≤ 1) {δ : ℝ} (hδ : ∀ u, ‖ψ u - θ u‖ ≤ δ) (i₀ : Fin h ⊕ Fin h) (mx : ∀ i, ‖ψ (x i) - 1‖ ≤ ‖ψ (x i₀) - 1‖) (dr : δ < ‖ψ (x i₀) - 1‖) :
    (∀ u, ‖ψ u - 1‖ ≤ ‖ψ (x i₀) - 1‖) ∧ ∀ c ∈ ContinuousTwistedCocycles θ, (∀ u, ‖c u‖ ≤ 1) → ∃ c' ∈ ContinuousTwistedCocycles ψ, ∀ u, ‖c' u - c u‖ ≤ δ / ‖ψ (x i₀) - 1‖ := by
  classical
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = ‖ψ (x i₀) - 1‖ := ⟨_, rfl⟩
  rw [← hρ] at mx dr ⊢
  have δ0 : 0 ≤ δ := (norm_nonneg _).trans (hδ 1)
  have ρ0 : 0 < ρ := δ0.trans_lt dr
  have ρ1 : ρ ≤ 1 := hρ ▸ (norm_sub_le_max_padicComplex _ _).trans (max_le (n1 _) (by simp))
  have dε : δ ≤ δ / ρ := (le_div_iff₀ ρ0).2 (mul_le_of_le_one_right δ0 ρ1)
  refine ⟨dn (nearOneSubgroup ψ n1 ρ ρ0.le) (isClosed_le (cψ.sub continuous_const).norm continuous_const) mx, fun c cz c1 => ?_⟩
  obtain ⟨cc, b⟩ := mem_Zc_iff_continuous_cocycle.1 cz
  obtain ⟨r, hr⟩ : ∃ r, r = symplecticRow (ψ ∘ x - 1) := ⟨_, rfl⟩
  have rj : ‖r (Sum.swap i₀)‖ = ρ := by rw [hr, norm_kb_r_swap, hρ]; rfl
  have r0 : r (Sum.swap i₀) ≠ 0 := norm_pos_iff.1 (rj.symm ▸ ρ0)
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = r ⬝ᵥ (c ∘ x) := ⟨_, rfl⟩
  have σ1 : ‖σ‖ ≤ δ := by
    rw [hσ, ← sub_zero (r ⬝ᵥ (c ∘ x)), ← zθ c cz, ← sub_dotProduct, dotProduct]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg δ0 fun j _ => ?_
    rw [norm_mul, hr]
    exact (mul_le_of_le_one_right (norm_nonneg _) (c1 _)).trans (norm_kb_r_sub_le _ _ (fun i => by simpa using hδ (x i)) j)
  have q : r (Sum.swap i₀) * (σ / r (Sum.swap i₀)) = σ := by field_simp
  obtain ⟨c', z', e'⟩ := zψ (c ∘ x - Pi.single (Sum.swap i₀) (σ / r (Sum.swap i₀))) (by rw [← hr, dotProduct_sub, dotProduct_single, q, hσ, sub_self])
  refine ⟨c', z', dn (nearCocyclesSubgroup n1 hδ dε b (mem_Zc_iff_continuous_cocycle.1 z').2 c1) (isClosed_le ((mem_Zc_iff_continuous_cocycle.1 z').1.sub cc).norm continuous_const) fun i => ?_⟩
  change ‖c' (x i) - c (x i)‖ ≤ δ / ρ
  rw [show c' (x i) = _ from congrFun e' i, Pi.sub_apply, Function.comp_apply, sub_sub_cancel_left, norm_neg, Pi.single_apply]
  split_ifs
  · rw [norm_div, rj]
    exact div_le_div_of_nonneg_right σ1 ρ0.le
  · simpa using div_nonneg δ0 ρ0.le

theorem quotient_injective_iff_le_sup_map {F M : Type} [Field F] [AddCommGroup M] [Module F M] (Z B : Submodule F M) [FiniteDimensional F Z] (T : Module.End F M) (hZ : ∀ c ∈ Z, T c ∈ Z) (hB : ∀ c ∈ B, T c ∈ B) :
    (∀ c ∈ Z, T c ∈ B → c ∈ B) ↔ Z ≤ B ⊔ Z.map T := by
  let Tz : Z →ₗ[F] Z := T.restrict hZ
  let B' : Submodule F Z := B.comap Z.subtype
  let Tq : (Z ⧸ B') →ₗ[F] (Z ⧸ B') := B'.mapQ B' Tz fun c hc => hB c hc
  have mk0 : ∀ c : Z, (Submodule.Quotient.mk c : Z ⧸ B') = 0 ↔ c.1 ∈ B := fun c => Submodule.Quotient.mk_eq_zero B'
  have ap : ∀ c : Z, Tq (Submodule.Quotient.mk c) = Submodule.Quotient.mk (Tz c) := fun c => rfl
  have is := LinearMap.injective_iff_surjective (f := Tq)
  constructor
  · intro H c hc
    obtain ⟨q, hq⟩ := is.1 ((injective_iff_map_eq_zero _).2 fun q => by
      obtain ⟨e, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      rw [ap, mk0, mk0]
      exact H e e.2) (Submodule.Quotient.mk ⟨c, hc⟩)
    obtain ⟨e, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    rw [ap, ← sub_eq_zero, ← Submodule.Quotient.mk_sub, mk0] at hq
    replace hq : T e - c ∈ B := hq
    rw [show c = -(T e - c) + T e by abel]
    exact Submodule.add_mem_sup (B.neg_mem hq) (Submodule.mem_map_of_mem e.2)
  · intro H c hc hT
    have sj : Function.Surjective Tq := fun q => by
      obtain ⟨d, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      obtain ⟨b, hb, _, ⟨e, he, rfl⟩, s⟩ := Submodule.mem_sup.1 (H d.2)
      refine ⟨Submodule.Quotient.mk ⟨e, he⟩, ?_⟩
      rw [ap, ← sub_eq_zero, ← Submodule.Quotient.mk_sub, mk0]
      change T e - d.1 ∈ B
      rw [← s]
      simpa using B.neg_mem hb
    exact (mk0 _).1 ((injective_iff_map_eq_zero _).1 (is.2 sj) (Submodule.Quotient.mk ⟨c, hc⟩) (by rw [ap, mk0]; exact hT))

variable {θ : V →* ℂ_[p]} {κ : V → V}
omit [TopologicalSpace V] in
theorem comp_eq_of_mem_Bc (kθ : ∀ u, θ (κ u) = θ u) {c : V → ℂ_[p]} (m : c ∈ TwistedCoboundaries θ) : c ∘ κ = c := by
  obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.1 m
  exact funext fun u => by simp [kθ]

theorem exists_induced_cohomology_operator (hZ : ∀ c ∈ ContinuousTwistedCocycles θ, c ∘ κ ∈ ContinuousTwistedCocycles θ) (kθ : ∀ u, θ (κ u) = θ u) : ∃ A, IsActionOnCohomology θ κ A :=
  ⟨Submodule.mapQ _ _ ((LinearMap.funLeft ℂ_[p] ℂ_[p] κ).restrict hZ) fun c (m : c.1 ∈ TwistedCoboundaries θ) => show c.1 ∘ κ ∈ TwistedCoboundaries θ from (comp_eq_of_mem_Bc kθ m).symm ▸ m, fun c => ⟨⟨_, hZ c c.2⟩, rfl, rfl⟩⟩

theorem isCohomologyEigenvalue_iff_hasEigenvalue {A : Module.End ℂ_[p] (IR.TwistedFirstCohomology θ)} (on : IsActionOnCohomology θ κ A) {t : ℂ_[p]} : isCohomologyEigenvalue θ κ t ↔ A.HasEigenvalue t := by
  have mk0 : ∀ c : ContinuousTwistedCocycles θ, (Submodule.Quotient.mk c : IR.TwistedFirstCohomology θ) = 0 ↔ c.1 ∈ TwistedCoboundaries θ := fun c => Submodule.Quotient.mk_eq_zero _
  have key : ∀ c : ContinuousTwistedCocycles θ, A (Submodule.Quotient.mk c) = t • Submodule.Quotient.mk c ↔ (fun u => c.1 (κ u) - t * c.1 u) ∈ TwistedCoboundaries θ := fun c => by
    obtain ⟨c', e1, e2⟩ := on c
    rw [e2, ← sub_eq_zero, ← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_sub, mk0]
    exact Iff.of_eq (congrArg (· ∈ TwistedCoboundaries θ) (funext fun u => by simp [e1]))
  constructor
  · rintro ⟨c, cz, cb, ce⟩
    exact Module.End.hasEigenvalue_of_hasEigenvector (x := Submodule.Quotient.mk ⟨c, cz⟩) ⟨Module.End.mem_eigenspace_iff.2 ((key ⟨c, cz⟩).2 ce), fun z => cb ((mk0 _).1 z)⟩
  · intro H
    obtain ⟨v, hv, v0⟩ := H.exists_hasEigenvector
    obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective _ v
    exact ⟨c, c.2, fun z => v0 ((mk0 c).2 z), (key c).1 (Module.End.mem_eigenspace_iff.1 hv)⟩

theorem aeval_induced_operator_mk {A : Module.End ℂ_[p] (IR.TwistedFirstCohomology θ)} (on : IsActionOnCohomology θ κ A) (P : ℂ_[p][X]) : ∀ c : ContinuousTwistedCocycles θ, ∃ c' : ContinuousTwistedCocycles θ, c'.1 = aeval (LinearMap.funLeft ℂ_[p] ℂ_[p] κ) P c.1 ∧ aeval A P (Submodule.Quotient.mk c) = Submodule.Quotient.mk c' := by
  induction P using Polynomial.induction_on with
  | C a => exact fun c => ⟨a • c, by simp, by simp⟩
  | add P Q hP hQ =>
    intro c
    obtain ⟨c1, a1, b1⟩ := hP c
    obtain ⟨c2, a2, b2⟩ := hQ c
    exact ⟨c1 + c2, by simp [a1, a2], by simp [b1, b2]⟩
  | monomial n a ih =>
    intro c
    obtain ⟨d, d1, d2⟩ := on c
    obtain ⟨c', a1, b1⟩ := ih d
    refine ⟨c', ?_, ?_⟩
    · rw [pow_succ, ← mul_assoc, map_mul (aeval (LinearMap.funLeft ℂ_[p] ℂ_[p] κ)) (C a * X ^ n) X, aeval_X, Module.End.mul_apply, a1, d1]
      rfl
    · rw [pow_succ, ← mul_assoc, map_mul (aeval A) (C a * X ^ n) X, aeval_X, Module.End.mul_apply, d2, b1]

theorem exists_eigenvalues_aeval_mem_Bc [Module.Finite ℂ_[p] (IR.TwistedFirstCohomology θ)] {A : Module.End ℂ_[p] (IR.TwistedFirstCohomology θ)} (on : IsActionOnCohomology θ κ A) : ∃ s : Multiset ℂ_[p], s.card = Module.finrank ℂ_[p] (IR.TwistedFirstCohomology θ) ∧ (∀ μ ∈ s, isCohomologyEigenvalue θ κ μ) ∧
    ∀ c ∈ ContinuousTwistedCocycles θ, aeval (LinearMap.funLeft ℂ_[p] ℂ_[p] κ) (s.map fun μ => X - C μ).prod c ∈ TwistedCoboundaries θ := by
  have sp := IsAlgClosed.splits A.charpoly
  refine ⟨A.charpoly.roots, by rw [← sp.natDegree_eq_card_roots, LinearMap.charpoly_natDegree], fun μ m => (isCohomologyEigenvalue_iff_hasEigenvalue on).2 ((Module.End.hasEigenvalue_iff_isRoot_charpoly A μ).2 (isRoot_of_mem_roots m)), fun c hc => ?_⟩
  rw [← sp.eq_prod_roots_of_monic A.charpoly_monic]
  obtain ⟨c', e1, e2⟩ := aeval_induced_operator_mk on A.charpoly ⟨c, hc⟩
  rw [LinearMap.aeval_self_charpoly, LinearMap.zero_apply, eq_comm] at e2
  rw [← e1]
  exact (Submodule.Quotient.mk_eq_zero ((TwistedCoboundaries θ).submoduleOf (ContinuousTwistedCocycles θ))).1 e2
end ProPGrothendieck.SO.A
