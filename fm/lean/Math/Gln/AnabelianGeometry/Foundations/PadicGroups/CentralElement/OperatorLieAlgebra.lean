import Mathlib
noncomputable section
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
namespace PadicSections.G.FunctionFieldLanglands
variable {k B : Type} [Field k] [Ring B] [Algebra k B] [FiniteDimensional k B]

def CommutatorLieAction (M : Type) [AddCommGroup M] [Module k M] [Module B M] [IsScalarTower k B M]
    (S : Submodule k B) (h : ∀ x ∈ S, ∀ y ∈ S, x * y - y * x ∈ S) :
    LieSubalgebra k (Module.End k M) :=
  { S.map (Algebra.lsmul k k M : B →ₐ[k] Module.End k M).toLinearMap with
    lie_mem' := by
      rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
      exact ⟨_, h x hx y hy, by simp [Ring.lie_def]⟩ }

def LeftMulTrace (k B : Type) [Field k] [Ring B] [Algebra k B] : B →ₗ[k] k :=
  LinearMap.trace k B ∘ₗ (Algebra.lsmul k k B : B →ₐ[k] Module.End k B).toLinearMap

omit [FiniteDimensional k B] in
theorem leftMulTrace_comm (x y : B) : LeftMulTrace k B (x * y) = LeftMulTrace k B (y * x) := by
  simp only [LeftMulTrace, LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_mul]
  exact LinearMap.trace_mul_comm _ _ _

omit [FiniteDimensional k B] in
theorem lsmul_self_injective : Function.Injective (Algebra.lsmul k k B : B →ₐ[k] Module.End k B) := by
  intro x y h
  simpa using LinearMap.congr_fun h 1

theorem engel_eq_zero_of_isNilpotent {G : Type} [Group G] (π : G →* B) (hP : ∀ b, (∀ g, b * π g * b = 0) → b = 0)
    (S : Submodule k B) (h : ∀ x ∈ S, ∀ y ∈ S, x * y - y * x ∈ S)
    (hs : ∀ g, ∀ x ∈ S, π g * x * π g⁻¹ ∈ S) (hn : ∀ x ∈ S, IsNilpotent x) : ∀ x ∈ S, x = 0 := by
  let M : Submodule B B :=
    { carrier := {a | ∀ b, (∀ s ∈ S, s * b = 0) → a * b = 0}
      add_mem' := fun ha hb b h => by rw [add_mul, ha b h, hb b h, add_zero]
      zero_mem' := fun b _ => zero_mul b
      smul_mem' := fun c a ha b h => by rw [smul_eq_mul, mul_assoc, ha b h, mul_zero] }
  intro x hx
  by_contra h0
  have hxM : x ∈ M := fun b hb => hb x hx
  have : Nontrivial M := ⟨⟨⟨x, hxM⟩, 0, fun e => h0 (congrArg Subtype.val e)⟩⟩
  have : FiniteDimensional k M :=
    FiniteDimensional.of_injective (M.subtype.restrictScalars k) Subtype.val_injective
  have : LieModule.IsNilpotent (CommutatorLieAction M S h) M := by
    rw [LieModule.isNilpotent_iff_forall' (R := k)]
    rintro ⟨_, y, hy, rfl⟩
    exact (hn y hy).map (Algebra.lsmul k k M : B →ₐ[k] Module.End k M)
  have := LieModule.nontrivial_max_triv_of_isNilpotent k (CommutatorLieAction M S h) M
  obtain ⟨⟨b, hb⟩, hb0⟩ := exists_ne (0 : LieModule.maxTrivSubmodule k (CommutatorLieAction M S h) M)
  have hb1 : ∀ s ∈ S, s * b.1 = 0 := fun s hs' =>
    congrArg Subtype.val ((LieModule.mem_maxTrivSubmodule _ _ _ _).1 hb ⟨_, s, hs', rfl⟩)
  apply hb0
  ext
  refine hP b.1 fun g => ?_
  rw [mul_assoc]
  refine b.2 _ fun s hs' => ?_
  have := hb1 _ (hs g⁻¹ s hs')
  calc s * (π g * b.1) = π g * (π g⁻¹ * s * π g⁻¹⁻¹ * b.1) := by
        simp only [← mul_assoc, ← map_mul, mul_inv_cancel, map_one, one_mul, inv_inv]
    _ = 0 := by rw [this, mul_zero]

theorem cartan_isNilpotent_of_trace_eq_zero [CharZero k] (S : Submodule k B)
    (h : ∀ x ∈ S, ∀ y ∈ S, x * y - y * x ∈ S)
    (ht : ∀ x ∈ S, ∀ y ∈ S, LeftMulTrace k B (x * y) = 0) :
    ∀ z ∈ Submodule.span k {z | ∃ x ∈ S, ∃ y ∈ S, z = x * y - y * x}, IsNilpotent z := by
  have h1 : LieModule.traceForm k (CommutatorLieAction B S h) B = 0 := by
    ext ⟨_, x, hx, rfl⟩ ⟨_, y, hy, rfl⟩
    have := ht x hx y hy
    simp only [LeftMulTrace, LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_mul] at this
    exact this
  have h2 := LieModule.isNilpotent_derivedSeries_of_traceForm_eq_zero h1
  rw [LieModule.isNilpotent_iff_forall' (R := k)] at h2
  intro z hz
  have : ∃ w : LieAlgebra.derivedSeries k (CommutatorLieAction B S h) 1,
      w.1.1 = (Algebra.lsmul k k B : B →ₐ[k] Module.End k B) z := by
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨x, hx, y, hy, rfl⟩ := hz
      refine ⟨⟨⁅(⟨_, x, hx, rfl⟩ : CommutatorLieAction B S h), (⟨_, y, hy, rfl⟩ : CommutatorLieAction B S h)⁆, ?_⟩, ?_⟩
      · exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top _) (LieSubmodule.mem_top _)
      · rw [map_sub, map_mul, map_mul]; rfl
    | zero => exact ⟨0, by simp⟩
    | add a b _ _ ha hb =>
      obtain ⟨u, hu⟩ := ha
      obtain ⟨w, hw⟩ := hb
      exact ⟨u + w, by rw [map_add, ← hu, ← hw]; rfl⟩
    | smul c a _ ha =>
      obtain ⟨u, hu⟩ := ha
      exact ⟨c • u, by rw [map_smul, ← hu]; rfl⟩
  obtain ⟨w, hw⟩ := this
  have h3 : IsNilpotent w.1.1 := h2 w
  rw [hw] at h3
  exact (IsNilpotent.map_iff lsmul_self_injective).1 h3

theorem isNilpotent_of_leftMulTrace_eq_zero [CharZero k] (u : B)
    (h : ∀ y ∈ Algebra.adjoin k {u}, LeftMulTrace k B (u * y) = 0) : IsNilpotent u := by
  let C := Algebra.adjoin k {u}
  have : IsArtinianRing C := IsArtinianRing.of_finite k C
  let a : C := ⟨u, Algebra.self_mem_adjoin_singleton k u⟩
  obtain ⟨n, y, hy⟩ := IsArtinian.exists_pow_succ_smul_dvd a (1 : C)
  simp only [smul_eq_mul, mul_one, Nat.succ_eq_add_one] at hy
  have h1 : ∀ m, a ^ n * (a * y) ^ m = a ^ n := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ, ← mul_assoc, ih, ← mul_assoc, ← pow_succ, hy]
  have h2 : IsIdempotentElem ((a * y) ^ (n + 1)) := by
    have := h1 (n + 1)
    unfold IsIdempotentElem
    linear_combination (a * y ^ (n + 1)) * this
  have h3 := (h2.map C.val).map (Algebra.lsmul k k B : B →ₐ[k] Module.End k B)
  have h4 : LeftMulTrace k B (C.val ((a * y) ^ (n + 1))) = 0 := by
    have : (a * y) ^ (n + 1) = a * (y * (a * y) ^ n) := by ring
    rw [this]
    exact h _ (y * (a * y) ^ n).2
  have h5 := LinearMap.IsIdempotentElem.eq_zero_of_trace_eq_zero h3 h4
  have h6 : C.val ((a * y) ^ (n + 1)) = 0 := lsmul_self_injective (k := k) (h5.trans (map_zero _).symm)
  have h7 := congrArg C.val (h1 (n + 1))
  rw [map_mul, h6, mul_zero, map_pow] at h7
  exact ⟨n, h7.symm⟩

theorem jacobson_isNilpotent_commutator (k : Type) [Field k] [Algebra k B] [FiniteDimensional k B] [CharZero k] (x y : B)
    (h : Commute y (x * y - y * x)) : IsNilpotent (x * y - y * x) := by
  refine isNilpotent_of_leftMulTrace_eq_zero (k := k) _ fun w hw => ?_
  have : Commute y w := Algebra.commute_of_mem_adjoin_singleton_of_commute hw h
  rw [sub_mul, map_sub, mul_assoc y, leftMulTrace_comm y, mul_assoc, mul_assoc, this.eq, sub_self]
end PadicSections.G.FunctionFieldLanglands
