import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part13.Lemmas.Part06

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.M
open Multiplicative
variable {p : ℕ} [hp : Fact p.Prime] {A B : Type}
def restrictedClassesDividedByPow (Λ : Submodule ℤ_[p] (A → ℤ_[p])) (ι : B → A) (j : ℕ) : Submodule ℤ_[p] (B → ℤ_[p]) :=
  (Λ.map (LinearMap.funLeft ℤ_[p] ℤ_[p] ι)).comap (((p : ℤ_[p]) ^ j) • LinearMap.id)
theorem mem_dividedLattice_iff {Λ : Submodule ℤ_[p] (A → ℤ_[p])} {ι : B → A} {j : ℕ} {E' : B → ℤ_[p]} : E' ∈ restrictedClassesDividedByPow Λ ι j ↔ ∃ E ∈ Λ, ∀ x, E (ι x) = (p : ℤ_[p]) ^ j * E' x :=
  ⟨fun ⟨E, m, e⟩ => ⟨E, m, fun x => congrFun e x⟩, fun ⟨E, m, e⟩ => ⟨E, m, funext e⟩⟩
theorem padicInt_prime_pow_ne_zero₂ (j : ℕ) : ((p : ℤ_[p]) ^ j) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 hp.out.ne_zero)
theorem comp_mem_dividedLattice {Λ : Submodule ℤ_[p] (A → ℤ_[p])} {ι : B → A} {j : ℕ} {kA : A → A} {kB : B → B} (e : ∀ x, ι (kB x) = kA (ι x)) (h : ∀ E ∈ Λ, E ∘ kA ∈ Λ) {E' : B → ℤ_[p]} (m : E' ∈ restrictedClassesDividedByPow Λ ι j) : E' ∘ kB ∈ restrictedClassesDividedByPow Λ ι j := by
  obtain ⟨E, a, c⟩ := mem_dividedLattice_iff.1 m
  exact mem_dividedLattice_iff.2 ⟨_, h E a, fun x => by rw [Function.comp, ← e, c]; rfl⟩
theorem continuous_of_mem_dividedLattice [TopologicalSpace A] [TopologicalSpace B] {Λ : Submodule ℤ_[p] (A → ℤ_[p])} {ι : B → A} (cι : Continuous ι) {j : ℕ} (h : ∀ E ∈ Λ, Continuous E) {E' : B → ℤ_[p]} (m : E' ∈ restrictedClassesDividedByPow Λ ι j) : Continuous E' := by
  obtain ⟨E, a, c⟩ := mem_dividedLattice_iff.1 m
  have em : Topology.IsClosedEmbedding fun z : ℤ_[p] => (p : ℤ_[p]) ^ j * z := (continuous_const.mul continuous_id).isClosedEmbedding fun x y e => mul_left_cancel₀ (padicInt_prime_pow_ne_zero₂ j) e
  exact em.isEmbedding.continuous_iff.2 (((h E a).comp cι).congr c)
variable [Group A] [Group B] {Λ : Submodule ℤ_[p] (A → ℤ_[p])} (hom : ∀ E ∈ Λ, ∀ a b, E (a * b) = E a + E b) (ι : B →* A) (j : ℕ)
include hom
theorem map_mul_of_mem_dividedLattice {E' : B → ℤ_[p]} (m : E' ∈ restrictedClassesDividedByPow Λ ι j) (x y : B) : E' (x * y) = E' x + E' y := by
  obtain ⟨E, a, c⟩ := mem_dividedLattice_iff.1 m
  refine mul_left_cancel₀ (padicInt_prime_pow_ne_zero₂ (p := p) j) ?_
  rw [← c, map_mul, hom E a, c, c, mul_add]
variable (r1 : ∀ x, ∀ E ∈ Λ, (p : ℤ_[p]) ^ j ∣ E (ι x)) (r2 : ∀ d, (∀ E ∈ Λ, (p : ℤ_[p]) ^ j ∣ E d) → ∃ x, ι x = d)
include r1
omit hom in
theorem exists_mem_dividedLattice_eq_pow_mul : ∀ E ∈ Λ, ∃ E' ∈ restrictedClassesDividedByPow Λ ι j, ∀ x, E (ι x) = (p : ℤ_[p]) ^ j * E' x := fun E m => by
  choose E' h using fun x => r1 x E m
  exact ⟨E', mem_dividedLattice_iff.2 ⟨E, m, h⟩, h⟩
include r2
theorem finrank_dividedLattice : Module.finrank ℤ_[p] (restrictedClassesDividedByPow Λ ι j) = Module.finrank ℤ_[p] Λ := by
  have i1 : Function.Injective ((((p : ℤ_[p]) ^ j) • LinearMap.id : (B → ℤ_[p]) →ₗ[ℤ_[p]] (B → ℤ_[p]))) := fun u v e => funext fun x => mul_left_cancel₀ (padicInt_prime_pow_ne_zero₂ (p := p) j) (congrFun e x)
  have i2 : Function.Injective ((LinearMap.funLeft ℤ_[p] ℤ_[p] ι).domRestrict Λ) := (injective_iff_map_eq_zero _).2 fun E e => Subtype.ext (funext fun d => by
    obtain ⟨x, hx⟩ := r2 (d ^ p ^ j) fun G m => by rw [additive_apply_pow (hom G m)]; exact ⟨G d, by push_cast; ring⟩
    have t : E.1 (ι x) = 0 := congrFun e x
    rw [hx, additive_apply_pow (hom _ E.2)] at t
    exact (mul_eq_zero.1 t).resolve_left (by exact_mod_cast pow_ne_zero _ hp.out.ne_zero))
  have le : Λ.map (LinearMap.funLeft ℤ_[p] ℤ_[p] ι) ≤ LinearMap.range (((p : ℤ_[p]) ^ j) • LinearMap.id : (B → ℤ_[p]) →ₗ[ℤ_[p]] (B → ℤ_[p])) := by
    rintro _ ⟨E, m, rfl⟩
    obtain ⟨E', -, h⟩ := exists_mem_dividedLattice_eq_pow_mul ι j r1 E m
    exact ⟨E', (funext h).symm⟩
  rw [restrictedClassesDividedByPow, (Submodule.comap_equiv_self_of_inj_of_le i1 le).finrank_eq, ← LinearMap.range_domRestrict, ← (LinearEquiv.ofInjective _ i2).finrank_eq]
variable {s : ℕ} (b : Module.Basis (Fin s) ℤ_[p] Λ) (J : Subgroup A) (ij : ∀ E ∈ Λ, (∀ d ∈ J, (p : ℤ_[p]) ∣ E d) → ∃ E' ∈ Λ, E = (p : ℤ_[p]) • E')
include b ij
theorem exists_eq_smul_of_dvd_dividedLattice (JB : Set B) (hJ : ∀ x, ι x ∈ J → x ∈ JB) {E' : B → ℤ_[p]} (m : E' ∈ restrictedClassesDividedByPow Λ ι j) (h : ∀ x ∈ JB, (p : ℤ_[p]) ∣ E' x) : ∃ E'' ∈ restrictedClassesDividedByPow Λ ι j, E' = (p : ℤ_[p]) • E'' := by
  obtain ⟨E, a, c⟩ := mem_dividedLattice_iff.1 m
  have dv : ∀ i, (p : ℤ_[p]) ∣ b.repr ⟨E, a⟩ i := fun i => by
    obtain ⟨d, dJ, e⟩ := freeQuotientInertia_key hom b J ij (j + 1) fun k => if k = i then (p : ℤ_[p]) ^ j else 0
    choose z hz using e
    have bd : ∀ k, (b k).1 d = (if k = i then (p : ℤ_[p]) ^ j else 0) + (p : ℤ_[p]) ^ (j + 1) * z k := fun k => by
      have t := hz k
      beta_reduce at t
      linear_combination t
    obtain ⟨x, rfl⟩ := r2 d (forall_dvd_apply_of_dvd_basis b fun k => by
      rw [bd]
      exact dvd_add (by by_cases t : k = i <;> simp [t]) (Dvd.intro _ (by rw [pow_succ]; ring : (p : ℤ_[p]) ^ j * (p * z k) = _)))
    obtain ⟨y, hy⟩ := h x (hJ x dJ)
    have e1 := congrArg (fun l : Λ => l.1 (ι x)) (b.sum_repr ⟨E, a⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, bd, mul_add, Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true] at e1
    rw [c, hy] at e1
    refine ⟨y - ∑ k, b.repr ⟨E, a⟩ k * z k, mul_left_cancel₀ (padicInt_prime_pow_ne_zero₂ (p := p) j) ?_⟩
    have e3 : ∑ k, b.repr ⟨E, a⟩ k * ((p : ℤ_[p]) ^ (j + 1) * z k) = (p : ℤ_[p]) ^ (j + 1) * ∑ k, b.repr ⟨E, a⟩ k * z k := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
    rw [e3] at e1
    linear_combination e1
  choose c' hc' using dv
  obtain ⟨E'', m'', h''⟩ := exists_mem_dividedLattice_eq_pow_mul ι j r1 _ (∑ i, c' i • b i : Λ).2
  refine ⟨E'', m'', funext fun x => mul_left_cancel₀ (padicInt_prime_pow_ne_zero₂ (p := p) j) ?_⟩
  have e1 := congrArg (fun l : Λ => l.1 (ι x)) (b.sum_repr ⟨E, a⟩)
  have e2 := h'' x
  simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hc'] at e1 e2
  rw [← c, ← e1, Pi.smul_apply, smul_eq_mul, mul_left_comm, ← e2, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by ring
end ProPGrothendieck.MotivicMarkedExtensions.T1.M
