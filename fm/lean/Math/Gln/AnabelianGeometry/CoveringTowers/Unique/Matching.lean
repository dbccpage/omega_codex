import Gln.AnabelianGeometry.CoveringTowers.Unique.Commutators

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.Tower.Unique

open scoped commutatorElement

variable {Y Y' E R Λ M : Type*} [Group Y] [Group Y'] [Group E] [CommRing R] [CommRing Λ]
  [AddCommGroup M] [Module Λ M] [Algebra R Λ] [Module R M] [IsScalarTower R Λ M]

structure IsFullKernelMap (π : Y →* E) (N : Subgroup E) (d : E → Λ) (q : Y → M) : Prop
    extends IsKernelMap π N d q where
  proj_surjective : Function.Surjective π
  surjective : ∀ m, ∃ a, π a = 1 ∧ q a = m
  generate : ∀ W : Submodule Λ M, (∀ x y, π x ∈ N → π y ∈ N → q ⁅x, y⁆ ∈ W) → ∀ m, m ∈ W

theorem IsFullKernelMap.equiv {M' : Type*} [AddCommGroup M'] [Module Λ M'] {π : Y →* E}
    {N : Subgroup E} {d : E → Λ} {q : Y → M} (h : IsFullKernelMap π N d q) (f : M ≃ₗ[Λ] M') :
    IsFullKernelMap π N d fun y => f (q y) where
  toIsKernelMap := h.map f.toLinearMap
  proj_surjective := h.proj_surjective
  surjective m := (h.surjective (f.symm m)).imp fun _ ha => ⟨ha.1, by simp [ha.2]⟩
  generate W hW m := by simpa using h.generate (W.comap f.toLinearMap) hW (f.symm m)

variable (R) in
structure HasCyclicCohomology (S : Set Λ) (a b : Λ) (J : Submodule Λ M) : Prop where
  regular : IsRegularPair M a b
  cyclic : ∃ ε : M, ∀ c : M, (∀ s ∈ S, ∃ u v, s • c = a • u - b • v) →
    ∃ (l : R) (u v : M), c = l • ε + a • u + b • v
  smul_mem : ∀ s ∈ S, ∀ m, s • m ∈ J
  faithful : ∀ μ : R, (∀ m, μ • m ∈ J) → μ = 0
  isUnit : ∀ μ : R, (∀ m, ∃ n, m - μ • n ∈ J) → IsUnit μ

def fibreProduct (π : Y →* E) (π' : Y' →* E) : Subgroup (Y × Y') :=
  (π.comp (.fst Y Y')).eqLocus (π'.comp (.snd Y Y'))

variable {π : Y →* E} {π' : Y' →* E} {N : Subgroup E} {d : E → Λ} {q : Y → M} {q' : Y' → M}

theorem IsFullKernelMap.isUnit {S : Set Λ} {a b : Λ} {J : Submodule Λ M} (h : IsFullKernelMap π N d q)
    (H : HasCyclicCohomology R S a b J) {μ : R}
    (hμ : ∀ x y, π x ∈ N → π y ∈ N → ∃ n, (1 : R) • q ⁅x, y⁆ - μ • n ∈ J) : IsUnit μ :=
  H.isUnit μ fun m => by
    have := h.generate (J ⊔ LinearMap.range (μ • LinearMap.id)) (fun x y hx hy =>
      (hμ x y hx hy).elim fun n hn => Submodule.mem_sup.2 ⟨_, hn, _, ⟨n, rfl⟩, by simp⟩) m
    obtain ⟨j, hj, _, ⟨n, rfl⟩, rfl⟩ := Submodule.mem_sup.1 this
    exact ⟨n, by simpa⟩

theorem IsKernelMap.difference (h : IsKernelMap π N d q) (h' : IsKernelMap π' N d q') (μ μ' : R) :
    IsKernelMap (π.comp ((MonoidHom.fst Y Y').comp (fibreProduct π π').subtype)) N d
      fun w => μ • q w.1.1 - μ' • q' w.1.2 := by
  refine ((h.comp ((MonoidHom.fst Y Y').comp (fibreProduct π π').subtype)).map
    (μ • LinearMap.id : M →ₗ[Λ] M)).sub ?_
  rw [show π.comp ((MonoidHom.fst Y Y').comp (fibreProduct π π').subtype) =
    π'.comp ((MonoidHom.snd Y Y').comp (fibreProduct π π').subtype) from MonoidHom.ext fun w => w.2]
  exact (h'.comp ((MonoidHom.snd Y Y').comp (fibreProduct π π').subtype)).map
    (μ' • LinearMap.id : M →ₗ[Λ] M)

theorem exists_approximate_hom [PreValuationRing R] [hN : N.Normal] {s₁ s₂ : E} {J : Submodule Λ M}
    (h : IsFullKernelMap π N d q) (h' : IsFullKernelMap π' N d q') (h₁ : s₁ ∈ N) (h₂ : s₂ ∈ N)
    (H : HasCyclicCohomology R (d '' N) (d s₁) (d s₂) J)
    (act : ∀ y y', π y = π' y' → ∃ (A : M →ₗ[R] M) (ψ : R), (∀ m ∈ J, A m ∈ J) ∧
      (∀ a, π a = 1 → q (y * a * y⁻¹) = ψ • A (q a)) ∧ ∀ a, π' a = 1 → q' (y' * a * y'⁻¹) = A (q' a)) :
    ∃ φ : Y → Y', (∀ y, π' (φ y) = π y) ∧ (∀ y z, q' (φ y * φ z * (φ (y * z))⁻¹) = 0) ∧
      ∃ c : Rˣ, ∀ a, π a = 1 → q' (φ a) = c • q a := by
  obtain ⟨x₁, rfl⟩ := h.proj_surjective s₁
  obtain ⟨x₂, rfl⟩ := h.proj_surjective s₂
  choose t ht using fun y => h'.proj_surjective (π y)
  choose t' ht' using fun y => h.proj_surjective (π' y)
  let w (y : Y) : fibreProduct π π' := ⟨(y, t y), (ht y).symm⟩
  obtain ⟨ε, hε⟩ := H.cyclic
  obtain ⟨l, u, v, e⟩ := hε (q ⁅x₁, x₂⁆) <| by
    rintro _ ⟨s, hs, rfl⟩
    obtain ⟨z, rfl⟩ := h.proj_surjective s
    exact ⟨_, _, h.jacobi hs h₁ h₂⟩
  obtain ⟨l', u', v', e'⟩ := hε (q' ⁅t x₁, t x₂⁆) <| by
    rintro _ ⟨s, hs, rfl⟩
    obtain ⟨z, rfl⟩ := h'.proj_surjective s
    rw [← ht] at h₁ h₂
    rw [← ht, ← ht]
    exact ⟨_, _, h'.jacobi hs h₁ h₂⟩
  have split : ∀ μ μ' : R, μ * l = μ' * l' → μ • q ⁅x₁, x₂⁆ - μ' • q' ⁅t x₁, t x₂⁆ =
      d (π x₁) • (μ • u - μ' • u') + d (π x₂) • (μ • v - μ' • v') := fun μ μ' hμ => by
    simp only [e, e', smul_add, smul_sub, smul_smul, hμ, smul_comm (d _) (_ : R)]
    abel
  have congr : ∀ μ μ' : R, μ * l = μ' * l' → ∀ {x y x' y'}, π x = π' x' → π y = π' y' → π x ∈ N →
      π y ∈ N → μ • q ⁅x, y⁆ - μ' • q' ⁅x', y'⁆ ∈ J := fun μ μ' hμ x y x' y' ex ey hx hy => by
    obtain ⟨m, n, hmn⟩ := (h.difference h'.toIsKernelMap μ μ').exists_commutator_eq (x₁ := w x₁)
      (x₂ := w x₂) (x := ⟨(x, x'), ex⟩) (y := ⟨(y, y'), ey⟩) h₁ h₂ H.regular (split μ μ' hμ) hx hy
    exact Set.mem_of_eq_of_mem (s := (J : Set M)) hmn
      (J.sub_mem (H.smul_mem _ ⟨_, hy, rfl⟩ _) (H.smul_mem _ ⟨_, hx, rfl⟩ _))
  obtain ⟨μ, hμ⟩ : ∃ μ : R, μ * l = 1 * l' := by
    obtain ⟨μ, hμ | hμ⟩ := PreValuationRing.cond l l'
    · exact ⟨μ, by linear_combination hμ⟩
    have : IsUnit μ := h.isUnit H fun x y hx hy =>
      ⟨_, congr 1 μ (by linear_combination -hμ) (ht x).symm (ht y).symm hx hy⟩
    obtain ⟨ν, hν⟩ := this.exists_left_inv
    exact ⟨ν, by linear_combination l' * hν - ν * hμ⟩
  have normal : ∀ y y' a a', π y = π' y' → π a = π' a' → π a = 1 → μ • q a - (1 : R) • q' a' = 0 →
      μ • q (y * a * y⁻¹) - (1 : R) • q' (y' * a' * y'⁻¹) = 0 := fun y y' a a' ey ea ha e => by
    obtain ⟨A, ψ, hA, hq, hq'⟩ := act y y' ey
    have twist : ∀ m, m ∈ J.comap ((ψ - 1 : R) • LinearMap.id : M →ₗ[Λ] M) :=
      h'.generate _ fun x z hx hz => by
        obtain ⟨x, rfl⟩ : ∃ x₀, x = y' * x₀ * y'⁻¹ := ⟨y'⁻¹ * x * y', by group⟩
        obtain ⟨z, rfl⟩ : ∃ z₀, z = y' * z₀ * y'⁻¹ := ⟨y'⁻¹ * z * y', by group⟩
        have conj : ∀ x, π (y * t' x * y⁻¹) = π' (y' * x * y'⁻¹) := by simp [ey, ht']
        have mem : ∀ {x}, π' (y' * x * y'⁻¹) ∈ N → π' x ∈ N := fun hx => by
          simpa [mul_assoc] using hN.conj_mem' _ hx (π' y')
        have hx₀ : π (t' x) ∈ N := ht' x ▸ mem hx
        have hz₀ : π (t' z) ∈ N := ht' z ▸ mem hz
        have := J.sub_mem (congr μ 1 hμ (conj x) (conj z) (conj x ▸ hx) (conj z ▸ hz))
          (J.smul_of_tower_mem ψ (hA _ (congr μ 1 hμ (ht' x) (ht' z) hx₀ hz₀)))
        simp only [← conjugate_commutatorElement, hq _ (h.proj_commutator hx₀ hz₀),
          hq' _ (h'.proj_commutator (mem hx) (mem hz)), Submodule.mem_comap, LinearMap.smul_apply,
          LinearMap.id_apply, map_sub, map_smul] at this ⊢
        convert this using 1
        module
    obtain rfl : ψ = 1 := sub_eq_zero.1 (H.faithful _ twist)
    simpa [hq a ha, hq' a' (ea ▸ ha)] using congrArg A e
  let k (a : Y') (ha : π' a = 1) : fibreProduct π π' := ⟨(1, a), π.map_one.trans ha.symm⟩
  obtain ⟨D, hD, mul⟩ := (h.difference h'.toIsKernelMap μ 1).exists_complement (x₁ := w x₁)
    (x₂ := w x₂) h₁ h₂ H.regular
    (fun m => by
      obtain ⟨a, ha, e⟩ := h'.surjective (-m)
      exact ⟨k a ha, π.map_one, by simp [k, e, h.map_one]⟩)
    (fun y a => normal _ _ _ _ y.2 a.2) (split μ 1 hμ)
  have hk : ∀ a ha y, D (k a ha * y) = D y + q' a := fun a ha y => by
    rw [hD _ _ π.map_one]
    simp [k, h.map_one]
  have : ∀ y, ∃ z : fibreProduct π π', z.1.1 = y ∧ D z = 0 := fun y => by
    obtain ⟨a, ha, e⟩ := h'.surjective (-D (w y))
    exact ⟨k a ha * w y, one_mul y, by rw [hk a ha, e, add_neg_cancel]⟩
  choose φ fst zero using this
  have proj : ∀ y, π' (φ y).1.2 = π y := fun y => (Eq.symm (φ y).2).trans (congrArg π (fst y))
  have unit : IsUnit μ := h'.isUnit H fun x y hx hy =>
    ⟨_, sub_mem_comm_iff.1 (congr μ 1 hμ (ht' x) (ht' y) (ht' x ▸ hx) (ht' y ▸ hy))⟩
  refine ⟨fun y => (φ y).1.2, proj, fun y z => ?_, unit.unit, fun a ha => ?_⟩
  · have := hk ((φ y).1.2 * (φ z).1.2 * (φ (y * z)).1.2⁻¹) (by simp [proj]) (φ (y * z))
    rw [zero, zero_add] at this
    rw [← this, ← mul _ _ (zero y) (zero z)]
    congr 1
    ext <;> simp [k, fst]
  · have := hD (φ a) (φ a) ((congrArg π (fst a)).trans ha)
    rwa [mul _ _ (zero a) (zero a), zero, fst, one_smul, zero_sub, neg_sub, eq_comm, sub_eq_zero] at this

end MainClauses.AnabelianReciprocity.Tower.Unique
