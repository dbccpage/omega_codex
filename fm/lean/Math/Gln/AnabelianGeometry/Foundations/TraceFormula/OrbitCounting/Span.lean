import Gln.AnabelianGeometry.Foundations.Statements.BaseChange.OrbitSums
noncomputable section
open Classical
namespace PadicSections.G.FunctionFieldLanglands.OrbitSumCombinatorics

theorem mem_span_range_of_forall_sum_mul_eq_zero {X I Om : Type} [Fintype X] [Field Om] (a : I → X → Om) (w : X → Om)
    (h : ∀ la : X → Om, (∀ i, ∑ x, la x * a i x = 0) → ∑ x, la x * w x = 0) :
    w ∈ Submodule.span Om (Set.range a) := by
  by_contra hw
  obtain ⟨ℓ, hℓ, hmap⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hw inferInstance
  have hv : ∀ v : X → Om, ℓ v = ∑ x, ℓ (fun j => if x = j then 1 else 0) * v x := by
    intro v
    rw [LinearMap.pi_apply_eq_sum_univ]
    simp [smul_eq_mul, mul_comm]
  apply hℓ
  rw [hv]
  refine h _ fun i => ?_
  rw [← hv]
  have : ℓ (a i) ∈ (Submodule.span Om (Set.range a)).map ℓ :=
    Submodule.mem_map_of_mem (Submodule.subset_span ⟨i, rfl⟩)
  rwa [hmap, Submodule.mem_bot] at this

theorem mem_span_of_annihilator_statement : RelationKillingKernelSpan := by
  intro X Y I Om _ _ _ _ a b D h1 h2
  set p := Submodule.span Om (Set.range a)
  have hcol : ∀ y, (fun x => D x y) ∈ p := fun y => mem_span_range_of_forall_sum_mul_eq_zero a _ fun la hla => h1 la y hla
  have hrow : ∀ x, (fun y => D x y) ∈ Submodule.span Om (Set.range b) :=
    fun x => mem_span_range_of_forall_sum_mul_eq_zero b _ fun la hla => h2 la x hla
  obtain ⟨q, hq⟩ := Submodule.exists_isCompl p
  let π : (X → Om) →ₗ[Om] (X → Om) := p.subtype ∘ₗ Submodule.linearProjOfIsCompl p q hq
  have hπ : ∀ v ∈ p, π v = v := fun v hv =>
    congrArg Subtype.val (Submodule.linearProjOfIsCompl_apply_left hq ⟨v, hv⟩)
  have hP : ∀ x' : X, ∃ P : I → Om, ∑ i, P i • a i = π (fun j => if x' = j then 1 else 0) :=
    fun x' => (Submodule.mem_span_range_iff_exists_fun Om).1 (Submodule.coe_mem _)
  choose P hP using hP
  have hβ : ∀ i, ∃ c : I → Om, ∑ i', c i' • b i' = fun y => ∑ x', P x' i * D x' y := by
    intro i
    refine (Submodule.mem_span_range_iff_exists_fun Om).1 ?_
    have : (fun y => ∑ x', P x' i * D x' y) = ∑ x', P x' i • fun y => D x' y := by
      funext y
      simp [Finset.sum_apply]
    rw [this]
    exact Submodule.sum_mem _ fun x' _ => Submodule.smul_mem _ _ (hrow x')
  choose c hc using hβ
  refine ⟨c, fun x y => ?_⟩
  have e1 : D x y = (π fun x => D x y) x := by rw [hπ _ (hcol y)]
  rw [e1, LinearMap.pi_apply_eq_sum_univ]
  simp only [← hP, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have e2 : ∀ i, ∑ i', c i i' * a i x * b i' y = a i x * ∑ x', P x' i * D x' y := by
    intro i
    have := congrFun (hc i) y
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
    rw [← this, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i' _ => by ring
  simp only [e2, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun x' _ => Finset.sum_congr rfl fun i _ => by ring
