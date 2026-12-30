import Gln.ForMathlib.Compatibility02.Lemmas

section Family

open SetLike

variable {K A B M : Type*} [CommSemiring K] [CommSemiring A] [Algebra K A] [AddCommMonoid M]
  {𝒜 : M → Submodule K A}

theorem SetLike.GradedMonoid.map [CommSemiring B] [Algebra K B] (_ : GradedMonoid 𝒜)
    (f : A →ₐ[K] B) : GradedMonoid fun c ↦ (𝒜 c).map f.toLinearMap where
  one_mem := ⟨1, one_mem_graded 𝒜, map_one f⟩
  mul_mem := by
    rintro _ _ _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨a * b, mul_mem_graded ha hb, map_mul f a b⟩

variable (𝒜) [GradedMonoid 𝒜]

theorem Submodule.graded_pow_le (c : M) (m : ℕ) : 𝒜 c ^ m ≤ 𝒜 (m • c) := by
  induction m with
  | zero => simpa using one_mem_graded 𝒜
  | succ m ih =>
    rw [succ_nsmul]
    exact mul_le.mpr fun _ hx _ hy => mul_mem_graded (ih hx) hy

noncomputable def SetLike.reesRing : Subalgebra K (AddMonoidAlgebra A M) where
  carrier := {f | ∀ c, f.coeff c ∈ 𝒜 c}
  add_mem' hf hg c := add_mem (hf c) (hg c)
  mul_mem' hf hg c := by
    classical
    rw [AddMonoidAlgebra.coeff_mul]
    refine sum_mem fun a _ => sum_mem fun b _ => ite_mem.mpr ⟨?_, fun _ => zero_mem _⟩
    rintro rfl
    exact mul_mem_graded (hf a) (hg b)
  algebraMap_mem' a c := by
    obtain rfl | hc := eq_or_ne c 0 <;> simp [algebraMap_mem_graded, *]

theorem SetLike.single_mem_reesRing {c : M} {a : A} : .single c a ∈ reesRing 𝒜 ↔ a ∈ 𝒜 c := by
  refine ⟨fun h => by simpa using h c, fun h c' => ?_⟩
  obtain rfl | hc := eq_or_ne c' c <;> simp [*]

end Family

namespace MvPolynomial

variable {σ M R : Type*} [CommSemiring R] [AddCommMonoid M] {w : σ → M} {c c' : M}
  {f g : MvPolynomial σ R}

instance instGradedMonoidSubmoduleWeightedHomogeneousSubmodule : SetLike.GradedMonoid (weightedHomogeneousSubmodule R w) :=
  WeightedHomogeneousSubmodule.gradedMonoid

theorem _root_.Finsupp.weight_mapDomain {τ : Type*} (w : τ → M) (e : σ → τ) (a : σ →₀ ℕ) :
    Finsupp.weight w (a.mapDomain e) = Finsupp.weight (fun v => w (e v)) a :=
  Finsupp.linearCombination_mapDomain ℕ e a

section Filtration

variable (R) [PartialOrder M]

noncomputable def weightLE (w : σ → M) (c : M) : Submodule R (MvPolynomial σ R) :=
  restrictSupport R {a | Finsupp.weight w a ≤ c}

noncomputable def weightGE (w : σ → M) (c : M) : Submodule R (MvPolynomial σ R) :=
  restrictSupport R {a | c ≤ Finsupp.weight w a}

variable {R}

theorem mem_weightLE : f ∈ weightLE R w c ↔ ∀ a ∈ f.support, Finsupp.weight w a ≤ c :=
  mem_restrictSupport_iff R

theorem mem_weightGE : f ∈ weightGE R w c ↔ ∀ a ∈ f.support, c ≤ Finsupp.weight w a :=
  mem_restrictSupport_iff R

theorem mem_weightLE_one_iff_totalDegree_le {d : ℕ} :
    f ∈ weightLE R (1 : σ → ℕ) d ↔ f.totalDegree ≤ d := by
  simp [mem_weightLE, totalDegree, Finsupp.weight_apply]

theorem monomial_mem_weightLE (a : σ →₀ ℕ) (r : R) :
    monomial a r ∈ weightLE R w (Finsupp.weight w a) := by
  simp [weightLE]

theorem monomial_mem_weightGE (a : σ →₀ ℕ) (r : R) :
    monomial a r ∈ weightGE R w (Finsupp.weight w a) :=
  monomial_mem_weightLE (M := Mᵒᵈ) a r

theorem X_mem_weightLE (v : σ) : X v ∈ weightLE R w (w v) := by
  simp [X, weightLE, Finsupp.weight_single]

theorem X_mem_weightGE (v : σ) : X v ∈ weightGE R w (w v) :=
  X_mem_weightLE (M := Mᵒᵈ) v

theorem weightLE_mono (h : c ≤ c') : weightLE R w c ≤ weightLE R w c' :=
  restrictSupport_mono R fun _ ha => le_trans ha h

theorem weightGE_anti (h : c ≤ c') : weightGE R w c' ≤ weightGE R w c :=
  restrictSupport_mono R fun _ ha => le_trans h ha

theorem exists_mem_weightLE [IsDirectedOrder M] (w : σ → M) (f : MvPolynomial σ R) :
    ∃ c, f ∈ weightLE R w c :=
  (f.support.finite_toSet.image (Finsupp.weight w)).bddAbove.imp fun _ hc ↦
    mem_weightLE.2 fun a ha ↦ hc ⟨a, ha, rfl⟩

variable [IsOrderedAddMonoid M]

theorem weightLE_le_weightLE_map {N : Type*} [AddCommMonoid N] [PartialOrder N] {w' : σ → N} {d : N}
    (φ : N →+ M) (mono : Monotone φ) (le : ∀ v, w v ≤ φ (w' v)) :
    weightLE R w' d ≤ weightLE R w (φ d) :=
  restrictSupport_mono R fun a ha ↦ calc
    a.weight w ≤ φ (a.weight w') := by
      simp only [Finsupp.weight_apply, Finsupp.sum, map_sum, map_nsmul]
      grw [le]
    _ ≤ φ d := mono ha

theorem mem_weightLE_of_totalDegree_le {d : ℕ} (hc : 0 ≤ c) (hf : f.totalDegree ≤ d)
    (hw : ∀ v, w v ≤ c := by simp) : f ∈ weightLE R w (d • c) :=
  weightLE_le_weightLE_map (multiplesHom M c) (nsmul_left_monotone hc) (by simpa)
    (mem_weightLE_one_iff_totalDegree_le.2 hf)

theorem eq_C_of_mem_weightLE_zero (hw : ∀ v, 0 < w v) (hf : f ∈ weightLE R w 0) :
    f = C (f.coeff 0) := by
  rw [← totalDegree_eq_zero_iff_eq_C, totalDegree_eq_zero_iff]
  intro a ha v
  by_contra hv
  exact (hw v).not_ge
    ((Finsupp.le_weight_of_ne_zero (fun v => (hw v).le) hv).trans (mem_weightLE.1 hf a ha))

theorem mul_mem_weightLE (hf : f ∈ weightLE R w c) (hg : g ∈ weightLE R w c') :
    f * g ∈ weightLE R w (c + c') := by
  classical
  rw [mem_weightLE] at *
  intro _ occurs
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.1 (support_mul f g occurs)
  grw [map_add, hf a ha, hg b hb]

theorem mul_mem_weightGE (hf : f ∈ weightGE R w c) (hg : g ∈ weightGE R w c') :
    f * g ∈ weightGE R w (c + c') :=
  mul_mem_weightLE (M := Mᵒᵈ) hf hg

theorem gradedMonoid_weightLE (w : σ → M) : SetLike.GradedMonoid (weightLE R w) where
  one_mem := monomial_mem_weightLE 0 1
  mul_mem _ _ _ _ := mul_mem_weightLE

theorem gradedMonoid_weightGE (w : σ → M) : SetLike.GradedMonoid (weightGE R w) :=
  gradedMonoid_weightLE (M := Mᵒᵈ) w

theorem weightLE_pow_le (w : σ → M) (c : M) (m : ℕ) :
    weightLE R w c ^ m ≤ weightLE R w (m • c) :=
  have := gradedMonoid_weightLE (R := R) w
  Submodule.graded_pow_le _ c m

end Filtration

section Substitution

variable {K A : Type*} [Semiring K] [CommSemiring A] [Module K A] (𝒜 : M → Submodule K A)
  [SetLike.GradedMonoid 𝒜] {φ : R →+* A} {x : σ → A}

theorem IsWeightedHomogeneous.eval₂_mem (hf : f.IsWeightedHomogeneous w c) (hφ : ∀ r, φ r ∈ 𝒜 0)
    (hx : ∀ v, x v ∈ 𝒜 (w v)) : eval₂ φ x f ∈ 𝒜 c := by
  rw [eval₂_eq]
  refine sum_mem fun a ha => ?_
  rw [← hf (mem_support_iff.mp ha), ← zero_add (Finsupp.weight w a), Finsupp.weight_apply]
  exact SetLike.mul_mem_graded (hφ _) (SetLike.prod_pow_mem_graded 𝒜 w x a fun v _ => hx v)

theorem eval₂_mem_of_mem_weightLE [PartialOrder M] (mono : Monotone 𝒜) (hφ : ∀ r, φ r ∈ 𝒜 0)
    (hx : ∀ v, x v ∈ 𝒜 (w v)) (hf : f ∈ weightLE R w c) : eval₂ φ x f ∈ 𝒜 c := by
  rw [f.as_sum, eval₂_sum]
  exact sum_mem fun a ha => mono (mem_weightLE.mp hf a ha)
    ((isWeightedHomogeneous_monomial w a _ rfl).eval₂_mem 𝒜 hφ hx)

variable [Algebra R A] (ℬ : M → Submodule R A) [SetLike.GradedMonoid ℬ]

theorem IsWeightedHomogeneous.aeval_mem (hf : f.IsWeightedHomogeneous w c)
    (hx : ∀ v, x v ∈ ℬ (w v)) : aeval x f ∈ ℬ c :=
  hf.eval₂_mem ℬ (SetLike.algebraMap_mem_graded ℬ) hx

theorem aeval_mem_of_mem_weightLE [PartialOrder M] (mono : Monotone ℬ) (hx : ∀ v, x v ∈ ℬ (w v))
    (hf : f ∈ weightLE R w c) : aeval x f ∈ ℬ c :=
  eval₂_mem_of_mem_weightLE ℬ mono (SetLike.algebraMap_mem_graded ℬ) hx hf

end Substitution

theorem exists_ne_zero_forall_eq_zero_of_card_lt {σ K C : Type*} [Field K] {S : Set (σ →₀ ℕ)}
    (f : C → Module.Dual K (MvPolynomial σ K)) (fewer : ENat.card C < S.encard) :
    ∃ P ∈ restrictSupport K S, P ≠ 0 ∧ ∀ c, f c P = 0 := by
  have : Finite C := ENat.card_lt_top.1 fewer.lt_top
  cases nonempty_fintype C
  let Φ := LinearMap.pi f ∘ₗ (restrictSupport K S).subtype
  obtain ⟨P, solves, ne_zero⟩ := Φ.ker.ne_bot_iff.1 fun injective ↦ fewer.not_ge <| by
    have independent := (basisRestrictSupport K S).linearIndependent.map' Φ injective
    simpa [rank_fun'] using Cardinal.toENat.monotone' independent.cardinal_lift_le_rank
  exact ⟨P, P.2, by simpa, congrFun solves⟩

end MvPolynomial
