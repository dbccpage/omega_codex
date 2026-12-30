import Gln.AnabelianGeometry.CoveringTowers.Exact.Irreducible.Nakayama

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.Tower.Exact.Irreducibility

open Matrix Module

variable {p n : ℕ} [Fact p.Prime]

theorem exists_idempotent_sub_mem {A : Type} [Ring A] [Algebra ℤ_[p] A] [Module.Finite ℤ_[p] A]
    [Module.Free ℤ_[p] A] (N : Submodule ℤ_[p] A) (x : A)
    (h : ∀ a, a - x ∈ N → ∀ b, b - x ∈ N → a * b - x ∈ N) : ∃ e, e - x ∈ N ∧ e * e = e := by
  let := moduleTopology ℤ_[p] A
  have := IsModuleTopology.isTopologicalRing ℤ_[p] A
  let e := (Free.chooseBasis ℤ_[p] A).equivFun
  have : T2Space A :=
    .of_injective_continuous e.injective (IsModuleTopology.continuous_of_linearMap e.toLinearMap)
  exact exists_idempotent_in_compact_subsemigroup (fun _ => by fun_prop) {a | a - x ∈ N} ⟨x, by simp⟩
    ((Homeomorph.subRight x).isCompact_preimage.2 (N.isCompact_of_fg (IsNoetherian.noetherian N))) h

theorem eq_top_of_forall_mulVec_mem {K : Type} [Field K] {S : Set (Matrix (Fin n) (Fin n) K)}
    (hS : Submodule.span K S = ⊤) {U : Submodule K (Fin n → K)} (hU : U ≠ ⊥)
    (h : ∀ A ∈ S, ∀ v ∈ U, A *ᵥ v ∈ U) : U = ⊤ := by
  obtain ⟨v, hv, h₀⟩ := U.ne_bot_iff.1 hU
  have key : ∀ A ∈ Submodule.span K S, A *ᵥ v ∈ U := fun A hA => by
    induction hA using Submodule.span_induction with
    | mem A hA => exact h A hA v hv
    | zero => simp
    | add _ _ _ _ h h' => rw [add_mulVec]; exact add_mem h h'
    | smul c _ _ h => rw [smul_mulVec]; exact U.smul_mem c h
  obtain ⟨φ, hφ⟩ := Projective.exists_dual_eq_one K h₀
  exact eq_top_iff.2 fun w _ => by
    simpa [hφ] using key (LinearMap.toMatrix' (φ.smulRight w)) (hS ▸ Submodule.mem_top)

theorem exists_sum_rankOne {K V : Type} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {Y₀ Y₁ : Submodule K V} {b : ℕ} (h₀ : finrank K Y₀ ≤ b) (h₁ : finrank K V ≤ finrank K Y₁ + b) :
    ∃ (Y : Submodule K V) (k : ℕ) (φ : Fin k → Dual K V) (y : Fin k → V), finrank K Y ≤ 2 * b ∧
      (∀ i, ∀ v ∈ Y₀, φ i v = 0) ∧ (∀ i, y i ∈ Y₁) ∧ ∀ v, ∑ i, φ i v • y i = 0 → v ∈ Y := by
  obtain ⟨C, hC⟩ := Y₀.exists_isCompl
  obtain ⟨Y, hle, hY⟩ := (hC.disjoint.inf_right Y₁).exists_isCompl
  let f := (C ⊓ Y₁).projectionOnto Y hY.symm
  have hf : ∀ v, f v = 0 ↔ v ∈ Y := fun _ => Submodule.projectionOnto_apply_eq_zero_iff _
  let e := finBasis K ↥(C ⊓ Y₁)
  refine ⟨Y, _, fun i => e.coord i ∘ₗ f, fun i => e i, ?_, fun i v hv => by simp [(hf v).2 (hle hv)],
    fun i => (e i).2.2, fun v hv => ?_⟩
  · have := Submodule.finrank_add_eq_of_isCompl hC
    have := Submodule.finrank_add_eq_of_isCompl hY
    have := C.finrank_sup_add_finrank_inf_eq Y₁
    have := (C ⊔ Y₁).finrank_le
    omega
  · rwa [← hf, ← e.sum_repr (f v), ← Submodule.coe_eq_zero, Submodule.coe_sum]

namespace DualLattice

variable {P : Type} [Group P] {π : P →* Matrix (Fin n) (Fin n) (PadicAlgCl p)}
  {X D : Type} [AddCommGroup X] [Module (PadicAlgCl p) X] [AddCommGroup D] [Module ℤ_[p] D]
  (M : DualLattice π X D) {Z : Submodule (PadicAlgCl p) X}

theorem toHom_asAlgebraHom (x : MonoidAlgebra ℤ_[p] P) (d : D) (z : X) :
    M.toHom (M.act.asAlgebraHom x d) z = MonoidAlgebra.lift ℤ_[p] _ P π x *ᵥ M.toHom d z := by
  induction x using MonoidAlgebra.induction_on <;> simp [M.toHom_act, add_mulVec, smul_mulVec, *]

theorem functional_asAlgebraHom (ℓ : M.functionals) (x : MonoidAlgebra ℤ_[p] P) (d : D) :
    ℓ.1 (M.act.asAlgebraHom x d) = residualAugmentation x * ℓ.1 d := by
  induction x using MonoidAlgebra.induction_on with
  | of a => rw [Representation.asAlgebraHom_of, ℓ.2, residualAugmentation_of, one_mul]
  | add _ _ h h' => simp [h, h', add_mul]
  | smul _ _ h => simp [functional_smul, residualAugmentation_smul, h, mul_assoc]

def annihilator (S : Set X) : Submodule ℤ_[p] D where
  carrier := {d | ∀ z ∈ S, M.toHom d z = 0}
  zero_mem' := by simp
  add_mem' h h' z hz := by simp [h z hz, h' z hz]
  smul_mem' _ _ h z hz := by simp [h z hz]

theorem act_mem_annihilator (S : Set X) (a : P) (d : D) (hd : d ∈ M.annihilator S) :
    M.act a d ∈ M.annihilator S := fun z hz => by rw [M.toHom_act, hd z hz, mulVec_zero]

theorem exists_deformation [Finite P] (hP : IsPGroup p P) {ε : End ℤ_[p] D} (hε : ε ∈ M.operators Z) {m : D}
    (hm : ∀ d, ∃ x, M.act.asAlgebraHom x m = ε d) {y : M.functionals} (hy : y.1 m = 1)
    (hU : ¬ ∀ a, ∀ v ∈ Z.map (M.toHom m), π a *ᵥ v ∈ Z.map (M.toHom m)) :
    ∃ s : P → ZMod p, s ≠ 0 ∧ (∀ a a', s (a * a') = s a + s a') ∧
      (∀ a (k : PadicAlgCl p), π a = k • 1 → s a = 0) ∧ ∃ y' : D →+ ZMod p,
        (∀ a d, y' (M.act a d) = y' d + s a * y.1 (ε d)) ∧ ∀ T ∈ M.operators Z, y' (T m) = 0 := by
  let U := Z.map (M.toHom m)
  let B : Subalgebra ℤ_[p] (MonoidAlgebra ℤ_[p] P) :=
    { carrier := {x | ∀ v ∈ U, MonoidAlgebra.lift ℤ_[p] _ P π x *ᵥ v ∈ U}
      mul_mem' h h' v hv := by rw [map_mul, ← mulVec_mulVec]; exact h _ (h' v hv)
      add_mem' h h' v hv := by rw [map_add, add_mulVec]; exact add_mem (h v hv) (h' v hv)
      algebraMap_mem' c v hv := by
        rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec]
        exact U.smul_of_tower_mem c hv }
  obtain ⟨δ, ⟨a, ha⟩, hB, hδ⟩ := exists_tangent hP (B := B) fun h => hU fun a v hv => by
    simpa only [MonoidAlgebra.lift_of] using Algebra.eq_top_iff.1 h (.of _ _ a) v hv
  have key : ∀ x, ∀ T ∈ M.operators Z, M.act.asAlgebraHom x m = T m → δ x = 0 := by
    refine fun x T ⟨T', hT', e⟩ h => hB x ?_
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨T' z, hT' z hz, by rw [← e, ← h, toHom_asAlgebraHom]⟩
  choose f hf using hm
  have hδf : ∀ x d, M.act.asAlgebraHom x m = ε d → δ (f d) = δ x := fun x d h => by
    rw [← sub_eq_zero, ← map_sub]
    exact key _ 0 (zero_mem _) (by simp [h, hf])
  refine ⟨fun a => δ (.of _ _ a), fun h => ha (congrFun h a), fun a a' => ?_,
    fun a k h => hB _ fun v hv => ?_,
    .mk' (fun d => δ (f d)) fun d d' => (hδf _ _ (by simp [hf])).trans (map_add ..), fun a d => ?_,
    fun T hT => key _ _ (mul_mem hε hT) (hf _)⟩
  · simp only [map_mul, hδ, residualAugmentation_of, mul_one, add_comm]
  · rw [MonoidAlgebra.lift_of, h, smul_mulVec, one_mulVec]
    exact U.smul_mem k hv
  · rw [← hf, functional_asAlgebraHom, hy, mul_one]
    refine (hδf _ _ ?_).trans (hδ a (f d))
    rw [map_mul, End.mul_apply, hf, Representation.asAlgebraHom_of, M.apply_act hε]

variable [Module.Finite ℤ_[p] D]

theorem exists_finset_detects (Y : Submodule (ZMod p) M.functionals) :
    ∃ F : Finset D, F.card ≤ finrank (ZMod p) Y ∧ ∀ ℓ ∈ Y, (∀ d ∈ F, ℓ.1 d = 0) → ℓ.1 = 0 := by
  classical
  induction Y using WellFoundedLT.induction with | _ Y ih => ?_
  by_cases! h : ∀ ℓ ∈ Y, ∀ d, ℓ.1 d = 0
  · exact ⟨∅, Nat.zero_le _, fun ℓ hℓ _ => AddMonoidHom.ext (h ℓ hℓ)⟩
  obtain ⟨y, hy, d, hd⟩ := h
  let φ : Dual (ZMod p) M.functionals := ⟨⟨fun ℓ => ℓ.1 d, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  have hlt : Y ⊓ LinearMap.ker φ < Y := inf_lt_left.2 fun h => hd (h hy)
  obtain ⟨F, hF, h⟩ := ih _ hlt
  exact ⟨insert d F, (F.card_insert_le d).trans (hF.trans_lt (Submodule.finrank_lt_finrank_of_lt hlt)),
    fun ℓ hℓ h₀ => h ℓ ⟨hℓ, h₀ d (by simp)⟩ fun d hd => h₀ d (by simp [hd])⟩

theorem exists_generators [Finite P] (hP : IsPGroup p P) {Y : Submodule (ZMod p) M.functionals} {b : ℕ}
    (hY : finrank (ZMod p) Y ≤ b) (h : ∀ ℓ : M.functionals, (∀ d ∈ M.annihilator Z, ℓ.1 d = 0) → ℓ ∈ Y) :
    ∃ F : Finset D, F.card ≤ b * Nat.card P ∧
      ∀ d, ∃ d' ∈ Submodule.span ℤ_[p] (F : Set D), ∀ z ∈ Z, M.toHom d z = M.toHom d' z := by
  classical
  have := Fintype.ofFinite P
  obtain ⟨F, hF, hdet⟩ := M.exists_finset_detects Y
  let F' := F.image₂ (fun d a => M.act a d) .univ
  have hmem : ∀ d ∈ F, ∀ a, M.act a d ∈ Submodule.span ℤ_[p] (F' : Set D) ⊔ M.annihilator Z := fun d hd a =>
    Submodule.mem_sup_left (Submodule.subset_span (Finset.mem_image₂_of_mem hd (Finset.mem_univ a)))
  have htop : Submodule.span ℤ_[p] (F' : Set D) ⊔ M.annihilator Z = ⊤ := by
    refine eq_top_of_forall_functional hP M.act (fun a => ?_) fun ℓ hℓ h₀ =>
      hdet ⟨ℓ, hℓ⟩ (h _ fun d hd => h₀ d (Submodule.mem_sup_right hd))
        fun d hd => (hℓ 1 d).symm.trans (h₀ _ (hmem d hd 1))
    refine sup_le (c := (Submodule.span ℤ_[p] (F' : Set D) ⊔ M.annihilator Z).comap (M.act a))
      (Submodule.span_le.2 fun d hd => ?_) fun d hd => Submodule.mem_sup_right (M.act_mem_annihilator _ a d hd)
    obtain ⟨u, hu, a', -, rfl⟩ := Finset.mem_image₂.1 hd
    simpa using hmem u hu (a * a')
  refine ⟨F', (Finset.card_image₂_le ..).trans (Nat.mul_le_mul (hF.trans hY) (by simp)), fun d => ?_⟩
  obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.1 (htop.ge (Submodule.mem_top (x := d)))
  exact ⟨u, hu, fun z hz => by simp [hv z hz]⟩

theorem finrank_le (hP : IsPGroup p P) {Y : Submodule (ZMod p) M.functionals}
    (h : ∀ ℓ : M.functionals, (∀ d ∈ M.annihilator Z, ℓ.1 d = 0) → ℓ ∈ Y) :
    finrank (PadicAlgCl p) Z ≤ finrank (ZMod p) Y * n := by
  obtain ⟨F, hF, hdet⟩ := M.exists_finset_detects Y
  refine (LinearMap.finrank_le_finrank_of_injective
    (f := LinearMap.pi fun d : F => M.toHom d ∘ₗ Z.subtype) ?_).trans
    (by simpa [finrank_pi_fintype] using Nat.mul_le_mul_right n hF)
  refine (injective_iff_map_eq_zero _).2 fun z hz => Subtype.ext (M.separates _ fun d => ?_)
  have htop : M.annihilator {z.1} = ⊤ :=
    eq_top_of_forall_functional hP M.act (M.act_mem_annihilator _) fun ℓ hℓ h₀ =>
      hdet ⟨ℓ, hℓ⟩ (h _ fun d hd => h₀ d (by rintro _ rfl; exact hd z z.2))
        fun d hd => h₀ d (by rintro _ rfl; exact congrFun hz ⟨d, hd⟩)
  exact htop.ge (Submodule.mem_top (x := d)) _ rfl

theorem finrank_le_add [FiniteDimensional (PadicAlgCl p) X] (hP : IsPGroup p P)
    {Y₀ Y₁ : Submodule (ZMod p) M.functionals} {b : ℕ} (h₀ : finrank (ZMod p) Y₀ ≤ b)
    (h₁ : finrank (ZMod p) M.functionals ≤ finrank (ZMod p) Y₁ + b)
    (h : ∀ φ : Dual (ZMod p) M.functionals, (∀ ℓ ∈ Y₀, φ ℓ = 0) → ∀ y ∈ Y₁,
      ∃ (T : D → D) (T' : End (PadicAlgCl p) X), (∀ z, T' z ∈ Z) ∧
        (∀ d z, M.toHom (T d) z = M.toHom d (T' z)) ∧ ∀ (ℓ : M.functionals) d, ℓ.1 (T d) = φ ℓ * y.1 d) :
    finrank (PadicAlgCl p) X ≤ finrank (PadicAlgCl p) Z + 2 * b * n := by
  obtain ⟨Y, k, φ, y, hb, hφ, hy, hY⟩ := exists_sum_rankOne h₀ h₁
  choose T T' hZ hT hℓ using fun i => h _ (hφ i) _ (hy i)
  rw [← (∑ i, T' i).finrank_range_add_finrank_ker]
  refine add_le_add (Submodule.finrank_mono ?_)
    ((M.finrank_le hP fun ℓ h => hY ℓ ?_).trans (Nat.mul_le_mul_right n hb))
  · rintro _ ⟨z, rfl⟩
    rw [LinearMap.sum_apply]
    exact sum_mem fun i _ => hZ i z
  · ext d
    simpa [hℓ] using h (∑ i, T i d) fun z hz => by
      simpa [hT] using congrArg (M.toHom d) (LinearMap.mem_ker.1 hz)

theorem exists_idempotent {φ : Dual (ZMod p) M.functionals} {y : M.functionals} (hy : φ y = 1)
    {T : End ℤ_[p] D} (hT : T ∈ M.operators Z) (h : ∀ (ℓ : M.functionals) d, ℓ.1 (T d) = φ ℓ * y.1 d) :
    ∃ ε ∈ M.operators Z, ε * ε = ε ∧ ∀ (ℓ : M.functionals) d, ℓ.1 (ε d) = φ ℓ * y.1 d := by
  have : IsTorsionFree ℤ_[p] (PadicAlgCl p) := .trans_faithfulSMul ℤ_[p] ℚ_[p] _
  have : IsTorsionFree ℤ_[p] D := M.injective.moduleIsTorsionFree _ (map_smul _)
  let N : Submodule ℤ_[p] (End ℤ_[p] D) :=
    { carrier := {S | S ∈ M.operators Z ∧ ∀ (ℓ : M.functionals) d, ℓ.1 (S d) = 0}
      zero_mem' := ⟨zero_mem _, by simp⟩
      add_mem' h h' := ⟨add_mem h.1 h'.1, fun ℓ d => by simp [h.2, h'.2]⟩
      smul_mem' c _ h := ⟨Subalgebra.smul_mem _ h.1 c, fun ℓ d => by simp [functional_smul, h.2]⟩ }
  have hN : ∀ S, S - T ∈ N ↔ S ∈ M.operators Z ∧ ∀ (ℓ : M.functionals) d, ℓ.1 (S d) = φ ℓ * y.1 d :=
    fun S => and_congr ((M.operators Z).toSubmodule.sub_mem_iff_left hT)
      (by simp only [LinearMap.sub_apply, map_sub, h, sub_eq_zero])
  obtain ⟨ε, hε, h⟩ := exists_idempotent_sub_mem N T fun S hS S' hS' => by
    rw [hN] at *
    exact ⟨mul_mem hS.1 hS'.1, fun ℓ d => by rw [End.mul_apply, hS.2, hS'.2, hy, one_mul]⟩
  exact ⟨ε, ((hN ε).1 hε).1, h, ((hN ε).1 hε).2⟩

theorem exists_generator (hP : IsPGroup p P) {φ : Dual (ZMod p) M.functionals} {y : M.functionals}
    (hy : φ y = 1) {ε : End ℤ_[p] D} (hε : ε ∈ M.operators Z) (hi : ε * ε = ε)
    (h : ∀ (ℓ : M.functionals) d, ℓ.1 (ε d) = φ ℓ * y.1 d) :
    ∃ m, y.1 m = 1 ∧ ∀ d, ∃ x, M.act.asAlgebraHom x m = ε d := by
  obtain ⟨u, hu⟩ : ∃ u, y.1 u = 1 := by
    obtain ⟨u, hu⟩ := DFunLike.ne_iff.1 fun h : y.1 = 0 => by simp [show y = 0 from Subtype.ext h] at hy
    exact ⟨(y.1 u)⁻¹.val • u, by simpa using inv_mul_cancel₀ hu⟩
  have hi' : ∀ d, ε (ε d) = ε d := LinearMap.congr_fun hi
  let N := (LinearMap.range (LinearMap.applyₗ (ε u) ∘ₗ M.act.asAlgebraHom.toLinearMap)).comap ε
  have hN : ∀ d, d ∈ N ↔ ∃ x, M.act.asAlgebraHom x (ε u) = ε d := fun _ => .rfl
  refine ⟨ε u, by rw [h, hy, hu, one_mul], fun d => (hN d).1 (Submodule.eq_top_iff'.1 ?_ d)⟩
  refine eq_top_of_forall_functional hP M.act (fun a d hd => ?_) fun ℓ hℓ h₀ => AddMonoidHom.ext fun d => ?_
  · obtain ⟨x, hx⟩ := (hN d).1 hd
    exact (hN _).2 ⟨.of _ _ a * x, by
      rw [map_mul, End.mul_apply, hx, Representation.asAlgebraHom_of, M.apply_act hε]⟩
  · have h₁ := h₀ (ε u) ((hN _).2 ⟨1, by simp [hi']⟩)
    have h₂ := h₀ (d - ε d) ((hN _).2 ⟨0, by simp [hi']⟩)
    rw [h ⟨ℓ, hℓ⟩, hu, mul_one] at h₁
    rwa [map_sub, h ⟨ℓ, hℓ⟩, h₁, zero_mul, sub_zero] at h₂

theorem trichotomy [Finite P] [FiniteDimensional (PadicAlgCl p) X]
    (hP : IsPGroup p P) (hπ : Submodule.span (PadicAlgCl p) (Set.range π) = ⊤)
    (Z : Submodule (PadicAlgCl p) X) {Y₀ Y₁ : Submodule (ZMod p) M.functionals} {b : ℕ}
    (h₀ : finrank (ZMod p) Y₀ ≤ b) (h₁ : finrank (ZMod p) M.functionals ≤ finrank (ZMod p) Y₁ + b)
    (h : ∀ φ : Dual (ZMod p) M.functionals, (∀ ℓ ∈ Y₀, φ ℓ = 0) → ∀ y ∈ Y₁, ∃ T ∈ M.operators Z,
      ∀ (ℓ : M.functionals) d, ℓ.1 (T d) = φ ℓ * y.1 d) :
    (∃ F : Finset D, F.card ≤ 2 * b * Nat.card P ∧
      ∀ d, ∃ d' ∈ Submodule.span ℤ_[p] (F : Set D), ∀ z ∈ Z, M.toHom d z = M.toHom d' z) ∨
    finrank (PadicAlgCl p) X ≤ finrank (PadicAlgCl p) Z + 2 * b * n ∨
    Y₁ ≠ ⊥ ∧ ∃ s : P → ZMod p, s ≠ 0 ∧ (∀ a a', s (a * a') = s a + s a') ∧
      (∀ a (k : PadicAlgCl p), π a = k • 1 → s a = 0) ∧
      ∀ y ∈ Y₁, ∃ y' : D →+ ZMod p, (∀ a d, y' (M.act a d) = y' d + s a * y.1 d) ∧
        ∀ T ∈ M.operators Z, ∀ ℓ : M.functionals, (∀ d, ℓ.1 d = y' (T d)) → ℓ ∈ Y₀ := by
  by_cases hle : Y₁ ≤ Y₀
  · have := Submodule.finrank_mono hle
    exact .inl (M.exists_generators hP (Y := ⊤) (by rw [finrank_top]; omega) fun _ _ => trivial)
  have hdual : ∀ y ∉ Y₀, ∃ φ : Dual (ZMod p) M.functionals, (∀ ℓ ∈ Y₀, φ ℓ = 0) ∧ φ y = 1 := fun y hy => by
    obtain ⟨φ, hφ, h⟩ := LinearMap.exists_extend_of_notMem (0 : Dual (ZMod p) Y₀) hy 1
    exact ⟨φ, fun ℓ hℓ => LinearMap.congr_fun hφ ⟨ℓ, hℓ⟩, h⟩
  obtain ⟨y₀, hy₁, hy₀⟩ := Set.not_subset.1 hle
  obtain ⟨φ, hφ, hφy⟩ := hdual y₀ hy₀
  obtain ⟨T₀, hT₀, e₀⟩ := h φ hφ y₀ hy₁
  obtain ⟨ε, hε, hi, eε⟩ := M.exists_idempotent hφy hT₀ e₀
  obtain ⟨m, hym, hm⟩ := M.exists_generator hP hφy hε hi eε
  have hY₀ : ∀ ℓ : M.functionals, (∀ T ∈ M.operators Z, ℓ.1 (T m) = 0) → ℓ ∈ Y₀ := fun ℓ hℓ => by
    by_contra hn
    obtain ⟨φ', hφ', e'⟩ := hdual ℓ hn
    obtain ⟨T, hT, e⟩ := h φ' hφ' y₀ hy₁
    simpa [e, e', hym] using hℓ T hT
  by_cases hbot : Z.map (M.toHom m) = ⊥
  · exact .inl (M.exists_generators hP (Y := Y₀) (by omega) fun ℓ hℓ => hY₀ ℓ fun T ⟨T', hT', e⟩ =>
      hℓ _ fun z hz => (e m z).trans (hbot.le (Submodule.mem_map_of_mem (hT' z hz))))
  by_cases htop : Z.map (M.toHom m) = ⊤
  · obtain ⟨ε', hε', e⟩ := hε
    have hrange : ∀ z, ε' z ∈ Z := fun z => by
      obtain ⟨z', hz', ez⟩ := htop.ge (Submodule.mem_top (x := M.toHom m z))
      convert hε' z' hz' using 1
      refine sub_eq_zero.1 (M.separates _ fun d => ?_)
      obtain ⟨x, hx⟩ := hm d
      simp only [map_sub, ← e, ← hx, toHom_asAlgebraHom, ez, sub_self]
    refine .inr (.inl (M.finrank_le_add hP h₀ h₁ fun φ' hφ' y hy => ?_))
    obtain ⟨S, ⟨S', -, eS⟩, hS⟩ := h φ' hφ' y₀ hy₁
    obtain ⟨T, ⟨T', hT', eT⟩, hT⟩ := h φ hφ y hy
    exact ⟨fun d => S (ε (T d)), T' * ε' * S', fun z => hT' _ (hrange _), fun d z => by simp [eS, e, eT],
      fun ℓ d => by simp only [hS, eε, hT, hφy, one_mul]⟩
  obtain ⟨s, hs₀, hs, hk, y', hy', hker⟩ := M.exists_deformation hP hε hm hym
    fun h => htop (eq_top_of_forall_mulVec_mem hπ hbot (Set.forall_mem_range.2 h))
  refine .inr (.inr ⟨fun h => hle (h ▸ bot_le), s, hs₀, hs, hk, fun y hy => ?_⟩)
  obtain ⟨S, hS, eS⟩ := h φ hφ y hy
  exact ⟨y'.comp S.toAddMonoidHom, fun a d => by simp [M.apply_act hS, hy', eε, eS, hφy],
    fun T hT ℓ hℓ => hY₀ ℓ fun T' hT' => (hℓ _).trans (hker _ (mul_mem hS (mul_mem hT hT')))⟩

end DualLattice

end MainClauses.AnabelianReciprocity.Tower.Exact.Irreducibility
