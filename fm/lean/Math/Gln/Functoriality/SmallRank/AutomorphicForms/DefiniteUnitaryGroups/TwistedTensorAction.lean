import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.FixedVectorsLocalComponents
section

open scoped Classical Matrix
open WeilDeligneTheory (Mat)
set_option linter.unusedSectionVars false

namespace TameTaylorWilesSystems.GlobalTypeForms
noncomputable section
variable {Γ V : Type} [Group Γ] [AddCommGroup V] [Module ℂ V]

section tw
variable {T : Type} [Fintype T] [DecidableEq T]

def tw (ρ : Representation ℂ Γ V) (τ : Γ →* Matrix T T ℂ) : Representation ℂ Γ ((T → ℂ) →ₗ[ℂ] V) where
  toFun g :=
    { toFun := fun φ => (ρ g) ∘ₗ φ ∘ₗ (τ g⁻¹).mulVecLin
      map_add' := fun a b => LinearMap.ext fun y => by simp
      map_smul' := fun c a => LinearMap.ext fun y => by simp }
  map_one' := LinearMap.ext fun φ => LinearMap.ext fun y => by simp
  map_mul' g h := LinearMap.ext fun φ => LinearMap.ext fun y => by
    simp [mul_inv_rev, Matrix.mulVec_mulVec]

variable {ρ : Representation ℂ Γ V} {τ : Γ →* Matrix T T ℂ}

theorem tw_apply (g : Γ) (φ : (T → ℂ) →ₗ[ℂ] V) (y : T → ℂ) : tw ρ τ g φ y = ρ g (φ (τ g⁻¹ *ᵥ y)) := rfl

theorem tw_fix {g : Γ} {φ : (T → ℂ) →ₗ[ℂ] V} : tw ρ τ g φ = φ ↔ ∀ y, φ (τ g *ᵥ y) = ρ g (φ y) := by
  constructor
  · intro h y
    conv_lhs => rw [← h]
    rw [tw_apply, Matrix.mulVec_mulVec, ← map_mul]; simp
  · intro h
    refine LinearMap.ext fun y => ?_
    rw [tw_apply, ← h, Matrix.mulVec_mulVec, ← map_mul]; simp

theorem eq_sum (φ : (T → ℂ) →ₗ[ℂ] V) (y : T → ℂ) :
    φ y = ∑ a, y a • φ (fun b => if a = b then 1 else 0) := LinearMap.pi_apply_eq_sum_univ φ y

variable [TopologicalSpace Γ] [IsTopologicalGroup Γ]
theorem fixOpen (J : Subgroup Γ) (U : Set J) (hU : IsOpen U) (h1 : (1 : J) ∈ U)
    (hτ : ∀ k ∈ U, τ (k : Γ) = 1) (φ : (T → ℂ) →ₗ[ℂ] V)
    (sm : ∀ y, IsOpen {g | ρ g (φ y) = φ y}) : IsOpen {k : J | tw ρ τ (k : Γ) φ = φ} := by
  let H : Subgroup J :=
    { carrier := {k : J | tw ρ τ (k : Γ) φ = φ}
      one_mem' := by simp
      mul_mem' := fun {a b} ha hb => by
        simp only [Set.mem_ofPred_eq] at *
        rw [Subgroup.coe_mul, map_mul, Module.End.mul_apply, hb, ha]
      inv_mem' := fun {a} ha => by
        simp only [Set.mem_ofPred_eq] at *
        conv_lhs => rw [← ha]
        rw [← Module.End.mul_apply, ← map_mul]; simp }
  refine H.isOpen_of_mem_nhds (g := 1) ?_
  have o2 : IsOpen (⋂ a : T, {k : J | ρ (k : Γ) (φ (fun b => if a = b then 1 else 0)) =
      φ (fun b => if a = b then 1 else 0)}) :=
    isOpen_iInter_of_finite fun a => (sm _).preimage continuous_subtype_val
  refine Filter.mem_of_superset ((hU.inter o2).mem_nhds ⟨h1, by simp⟩) fun k hk => ?_
  show tw ρ τ (k : Γ) φ = φ
  refine tw_fix.2 fun y => ?_
  rw [hτ k hk.1, Matrix.one_mulVec, eq_sum φ y, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_smul, Set.mem_iInter.1 hk.2 a]
end tw

theorem span_ab {ρ : Representation ℂ Γ V} {π : Submodule ℂ V} (h : DefiniteUnitaryGroup.Irr ρ π) (A A' : Subgroup Γ)
    (dec : ∀ g, ∃ a ∈ A, ∃ a' ∈ A', g = a' * a) {x : V} (hx : x ∈ π) (x0 : x ≠ 0) :
    π = Submodule.span ℂ {u | ∃ a' ∈ A', ∃ a ∈ A, u = ρ a' (ρ a x)} := by
  refine h.span ?_ ⟨x, ⟨1, one_mem _, 1, one_mem _, by simp⟩, x0⟩ ?_
  · rintro _ ⟨a', -, a, -, rfl⟩
    exact h.2.1 _ _ (h.2.1 _ _ hx)
  · rintro g _ ⟨a', -, a, -, rfl⟩
    obtain ⟨b, hb, b', hb', e⟩ := dec (g * a' * a)
    refine Submodule.subset_span ⟨b', hb', b, hb, ?_⟩
    simp only [← Module.End.mul_apply, ← map_mul, ← e, mul_assoc]

section slots
variable {ι : Type} [Fintype ι] [DecidableEq ι] {d : ι → ℕ}

abbrev TensorIndex₂ (d : ι → ℕ) : Type := ∀ i, Fin (d i)

def TensorSlotOperator (i : ι) (X : Mat (d i) ℂ) : (TensorIndex₂ d → ℂ) →ₗ[ℂ] (TensorIndex₂ d → ℂ) where
  toFun y a := ∑ c, X (a i) c * y (Function.update a i c)
  map_add' y y' := by ext a; simp [mul_add, Finset.sum_add_distrib]
  map_smul' s y := by ext a; simp [Finset.mul_sum, mul_left_comm]

theorem Sl_apply (i : ι) (X : Mat (d i) ℂ) (y : TensorIndex₂ d → ℂ) (a : TensorIndex₂ d) :
    TensorSlotOperator i X y a = ∑ c, X (a i) c * y (Function.update a i c) := rfl

theorem piHom_sl {Γ : Type} [Group Γ] (τ : ∀ i, Γ →* Mat (d i) ℂ) (g : Γ) (i : ι)
    (h : ∀ i', i' ≠ i → τ i' g = 1) (y : TensorIndex₂ d → ℂ) : DefiniteUnitaryGroup.piHom τ g *ᵥ y = TensorSlotOperator i (τ i g) y := by
  ext a
  rw [Sl_apply]
  show ∑ b, (∏ j, τ j g (a j) (b j)) * y b = _
  have inj : Function.Injective (fun c : Fin (d i) => Function.update a i c) :=
    Function.update_injective a i
  have e : ∀ c : Fin (d i), τ i g (a i) c * y (Function.update a i c) =
      (∏ j, τ j g (a j) (Function.update a i c j)) * y (Function.update a i c) := fun c => by
    rw [Fintype.prod_eq_single i fun j hj => by
      rw [h j hj, Function.update_of_ne hj, Matrix.one_apply_eq]]
    simp
  simp only [e]
  rw [← Finset.sum_image (s := Finset.univ) (g := fun c : Fin (d i) => Function.update a i c)
    (f := fun b => (∏ j, τ j g (a j) (b j)) * y b) fun _ _ _ _ h' => inj h']
  refine (Finset.sum_subset (Finset.subset_univ _) fun b _ hb => ?_).symm
  have : ∃ j, j ≠ i ∧ b j ≠ a j := by
    by_contra! hc
    exact hb (Finset.mem_image.2 ⟨b i, Finset.mem_univ _, funext fun j => by
      by_cases hj : j = i
      · subst hj; simp
      · rw [Function.update_of_ne hj, hc j hj]⟩)
  obtain ⟨j, hj, hb'⟩ := this
  rw [Finset.prod_eq_zero (Finset.mem_univ j) (by rw [h j hj]; exact Matrix.one_apply_ne (Ne.symm hb')), zero_mul]

theorem piHom_one' {Γ : Type} [Group Γ] (τ : ∀ i, Γ →* Mat (d i) ℂ) {g : Γ} (h : ∀ i, τ i g = 1) :
    DefiniteUnitaryGroup.piHom τ g = 1 := by
  rw [← map_one (DefiniteUnitaryGroup.piHom τ)]
  ext a b
  show ∏ j, τ j g (a j) (b j) = ∏ j, τ j 1 (a j) (b j)
  simp [h]

theorem Sl_comm {i i' : ι} (hi : i ≠ i') (X : Mat (d i) ℂ) (Y : Mat (d i') ℂ) (y : TensorIndex₂ d → ℂ) :
    TensorSlotOperator i X (TensorSlotOperator i' Y y) = TensorSlotOperator i' Y (TensorSlotOperator i X y) := by
  ext a
  simp only [Sl_apply, Finset.mul_sum, Function.update_of_ne hi.symm, Function.update_of_ne hi]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c' _ => Finset.sum_congr rfl fun c _ => ?_
  rw [Function.update_comm hi, mul_left_comm]

def SlotProjection (i : ι) (t : TensorIndex₂ d) : (TensorIndex₂ d → ℂ) →ₗ[ℂ] (TensorIndex₂ d → ℂ) where
  toFun y a := if ∀ j, j ≠ i → a j = t j then y a else 0
  map_add' y y' := by
    ext a
    simp only [Pi.add_apply]
    split_ifs <;> simp
  map_smul' s y := by
    ext a
    simp only [Pi.smul_apply, RingHom.id_apply]
    split_ifs <;> simp

theorem Pr_apply_eq_ite (i : ι) (t : TensorIndex₂ d) (y : TensorIndex₂ d → ℂ) (a : TensorIndex₂ d) :
    SlotProjection i t y a = if ∀ j, j ≠ i → a j = t j then y a else 0 := rfl

theorem Pr_Sl_comm (i : ι) (t : TensorIndex₂ d) (X : Mat (d i) ℂ) (y : TensorIndex₂ d → ℂ) :
    SlotProjection i t (TensorSlotOperator i X y) = TensorSlotOperator i X (SlotProjection i t y) := by
  ext a
  have e : ∀ c : Fin (d i), (∀ j, j ≠ i → Function.update a i c j = t j) ↔ ∀ j, j ≠ i → a j = t j :=
    fun c => forall₂_congr fun j hj => by rw [Function.update_of_ne hj]
  simp only [Pr_apply_eq_ite, Sl_apply, e]
  by_cases h : ∀ j, j ≠ i → a j = t j <;> simp [h]

theorem slotOperator_single_slotProjection (i : ι) (t : TensorIndex₂ d) (c : Fin (d i)) (y : TensorIndex₂ d → ℂ) :
    TensorSlotOperator i (Matrix.single (t i) c 1) (SlotProjection i t y) =
      y (Function.update t i c) • (fun b => if t = b then (1 : ℂ) else 0) := by
  ext a
  rw [Sl_apply]
  simp only [Matrix.single_apply, Pr_apply_eq_ite, Pi.smul_apply, smul_eq_mul]
  by_cases h : t = a
  · subst h
    rw [Finset.sum_eq_single c]
    · simp [Function.update_of_ne]
      intro j hj; simp [Function.update_of_ne hj]
    · intro b _ hb; simp [Ne.symm hb]
    · simp
  · rw [if_neg h, mul_zero]
    refine Finset.sum_eq_zero fun b _ => ?_
    by_cases hb : t i = a i ∧ c = b
    · have : ¬ ∀ j, j ≠ i → Function.update a i b j = t j := fun hc => h (funext fun j => by
        by_cases hj : j = i
        · subst hj; exact hb.1
        · rw [← hc j hj, Function.update_of_ne hj])
      simp [this]
    · simp [hb]

def SlotRestriction (i : ι) (t : TensorIndex₂ d) : (TensorIndex₂ d → ℂ) →ₗ[ℂ] (Fin (d i) → ℂ) where
  toFun y c := y (Function.update t i c)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem Rs_Sl_eq_mulVec (i : ι) (t : TensorIndex₂ d) (X : Mat (d i) ℂ) (y : TensorIndex₂ d → ℂ) : SlotRestriction i t (TensorSlotOperator i X y) = X *ᵥ SlotRestriction i t y := by
  ext c
  show TensorSlotOperator i X y (Function.update t i c) = ∑ c', X c c' * y (Function.update t i c')
  rw [Sl_apply]
  simp [Function.update_idem]

theorem Rs_surjective (i : ι) (t : TensorIndex₂ d) : Function.Surjective (SlotRestriction (d := d) i t) := fun z =>
  ⟨fun b => z (b i), by ext c; simp [SlotRestriction]⟩
end slots
end
end TameTaylorWilesSystems.GlobalTypeForms
end
section

open scoped Classical Matrix
open WeilDeligneTheory (Mat)
set_option linter.unusedSectionVars false

namespace TameTaylorWilesSystems.GlobalTypeForms
noncomputable section
variable {Γ V : Type} [Group Γ] [AddCommGroup V] [Module ℂ V] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
  {ρ : Representation ℂ Γ V} {π : Submodule ℂ V}
  {ι : Type} [Fintype ι] [DecidableEq ι] {d : ι → ℕ}

def TwistedFixedMaps (ρ : Representation ℂ Γ V) (π : Submodule ℂ V) (τ : ∀ i, Γ →* Mat (d i) ℂ) (H : Set Γ) :
    Submodule ℂ ((TensorIndex₂ d → ℂ) →ₗ[ℂ] V) where
  carrier := {φ | (∀ y, φ y ∈ π) ∧ ∀ g ∈ H, tw ρ (DefiniteUnitaryGroup.piHom τ) g φ = φ}
  add_mem' {a b} ha hb := ⟨fun y => add_mem (ha.1 y) (hb.1 y), fun g hg => by
    rw [map_add, ha.2 g hg, hb.2 g hg]⟩
  zero_mem' := ⟨fun y => zero_mem _, fun g _ => map_zero _⟩
  smul_mem' c a ha := ⟨fun y => π.smul_mem c (ha.1 y), fun g hg => by rw [map_smul, ha.2 g hg]⟩

theorem comp_mem_Qs_of_commute (hirr : DefiniteUnitaryGroup.Irr ρ π) {τ : ∀ i, Γ →* Mat (d i) ℂ} {H : Set Γ}
    {j : (TensorIndex₂ d → ℂ) →ₗ[ℂ] V} (hj : j ∈ TwistedFixedMaps ρ π τ H) (b : Γ) (hb : ∀ g ∈ H, b * g = g * b)
    (M : (TensorIndex₂ d → ℂ) →ₗ[ℂ] (TensorIndex₂ d → ℂ)) (hM : ∀ g ∈ H, ∀ y, DefiniteUnitaryGroup.piHom τ g⁻¹ *ᵥ M y = M (DefiniteUnitaryGroup.piHom τ g⁻¹ *ᵥ y)) :
    (ρ b) ∘ₗ j ∘ₗ M ∈ TwistedFixedMaps ρ π τ H := by
  refine ⟨fun y => hirr.2.1 _ _ (hj.1 _), fun g hg => LinearMap.ext fun y => ?_⟩
  have e := LinearMap.congr_fun (hj.2 g hg) (M y)
  rw [tw_apply, hM g hg] at e
  rw [tw_apply]
  simp only [LinearMap.comp_apply]
  rw [← hM g hg, ← Module.End.mul_apply, ← map_mul, ← hb g hg, map_mul, Module.End.mul_apply]
  rw [hM g hg, e]

theorem iso1 {ρ' : Representation ℂ Γ V} {J : Subgroup Γ} {v : V} :
    v ∈ DefiniteUnitaryGroup.Iso' ρ' J 1 ↔ ∀ k ∈ J, ρ' k v = v := by
  simp [DefiniteUnitaryGroup.Iso']

theorem exists_ne {T : Type} [Fintype T] [DecidableEq T] {j : (T → ℂ) →ₗ[ℂ] V} (h : j ≠ 0) :
    ∃ t, j (fun b => if t = b then 1 else 0) ≠ 0 := by
  by_contra! hc
  exact h (LinearMap.ext fun y => by
    rw [eq_sum j y]; simp [hc])

theorem step (hirr : DefiniteUnitaryGroup.Irr ρ π) (sm : ∀ f ∈ π, IsOpen {g | ρ g f = f}) (A A' : Subgroup Γ)
    (dec : ∀ g, ∃ a ∈ A, ∃ a' ∈ A', g = a' * a) (cm : ∀ a ∈ A, ∀ a' ∈ A', a * a' = a' * a)
    (i : ι) (J : Subgroup Γ) (hJA : J ≤ A) (hJ : IsCompact (J : Set Γ)) (τ : ∀ i, Γ →* Mat (d i) ℂ)
    (hτ : ∀ i', i' ≠ i → ∀ k ∈ J, τ i' k = 1) (ho : IsOpen {k : J | τ i k = 1})
    (H : Set Γ) (hHA : H ⊆ A')
    (hH : ∀ g ∈ H, ∀ (X : Mat (d i) ℂ) y, DefiniteUnitaryGroup.piHom τ g⁻¹ *ᵥ TensorSlotOperator i X y = TensorSlotOperator i X (DefiniteUnitaryGroup.piHom τ g⁻¹ *ᵥ y))
    (j : (TensorIndex₂ d → ℂ) →ₗ[ℂ] V) (j0 : j ≠ 0) (hj : j ∈ TwistedFixedMaps ρ π τ H)
    (ji : (Fin (d i) → ℂ) →ₗ[ℂ] V) (ji0 : ji ≠ 0) (hiπ : ∀ y, ji y ∈ π)
    (hiJ : ∀ k ∈ J, ∀ y, ji (τ i k *ᵥ y) = ρ k (ji y)) :
    ∃ j' : (TensorIndex₂ d → ℂ) →ₗ[ℂ] V, j' ≠ 0 ∧ j' ∈ TwistedFixedMaps ρ π τ H ∧ ∀ k ∈ J, tw ρ (DefiniteUnitaryGroup.piHom τ) k j' = j' := by
  have hsl : ∀ k ∈ J, ∀ y, DefiniteUnitaryGroup.piHom τ k *ᵥ y = TensorSlotOperator i (τ i k) y := fun k hk y =>
    piHom_sl τ k i (fun i' h => hτ i' h k hk) y
  obtain ⟨t, ht⟩ := exists_ne j0
  set v := j (fun b => if t = b then (1 : ℂ) else 0) with hv
  let R := tw ρ (DefiniteUnitaryGroup.piHom τ)
  let ψ : (TensorIndex₂ d → ℂ) →ₗ[ℂ] V := ji ∘ₗ SlotRestriction i t
  have ψ0 : ψ ≠ 0 := fun e => ji0 (LinearMap.ext fun z => by
    obtain ⟨y, rfl⟩ := Rs_surjective i t z
    exact LinearMap.congr_fun e y)
  have ψJ : ψ ∈ DefiniteUnitaryGroup.Iso' R J 1 := iso1.2 fun k hk => tw_fix.2 fun y => by
    simp only [ψ, LinearMap.comp_apply]
    rw [hsl k hk, Rs_Sl_eq_mulVec, hiJ k hk]
  let E : Fin (d i) → (TensorIndex₂ d → ℂ) →ₗ[ℂ] (TensorIndex₂ d → ℂ) := fun c => TensorSlotOperator i (Matrix.single (t i) c 1)
  let L : Γ → ((TensorIndex₂ d → ℂ) →ₗ[ℂ] V) →ₗ[ℂ] ((TensorIndex₂ d → ℂ) →ₗ[ℂ] V) := fun a' =>
    { toFun := fun φ => (ρ a') ∘ₗ φ ∘ₗ SlotProjection i t
      map_add' := fun a b => LinearMap.ext fun y => by simp
      map_smul' := fun c a => LinearMap.ext fun y => by simp }
  let Nn : Γ → Fin (d i) → (TensorIndex₂ d → ℂ) →ₗ[ℂ] V := fun a c => (ρ a) ∘ₗ j ∘ₗ E c
  let Z : Set ((((TensorIndex₂ d → ℂ) →ₗ[ℂ] V) →ₗ[ℂ] ((TensorIndex₂ d → ℂ) →ₗ[ℂ] V)) × ((TensorIndex₂ d → ℂ) →ₗ[ℂ] V)) :=
    {z | ∃ a' ∈ A', ∃ a ∈ A, ∃ c, z = (L a', Nn a c)}
  let lam : Fin (d i) → V →ₗ[ℂ] ((TensorIndex₂ d → ℂ) →ₗ[ℂ] V) := fun c =>
    { toFun := fun u => (LinearMap.proj (φ := fun _ : TensorIndex₂ d => ℂ) (Function.update t i c)).smulRight u
      map_add' := fun a b => LinearMap.ext fun y => by simp
      map_smul' := fun s a => LinearMap.ext fun y => by
        show y (Function.update t i c) • s • a = s • y (Function.update t i c) • a
        exact smul_comm _ _ _ }
  have hLN : ∀ a' a c, L a' (Nn a c) = lam c (ρ a' (ρ a v)) := fun a' a c => LinearMap.ext fun y => by
    show ρ a' (ρ a (j (TensorSlotOperator i (Matrix.single (t i) c 1) (SlotProjection i t y)))) = y (Function.update t i c) • ρ a' (ρ a v)
    rw [slotOperator_single_slotProjection, map_smul, map_smul, map_smul]
  have hspan : ψ ∈ Submodule.span ℂ ((fun z => z.1 z.2) '' Z) := by
    have e : ψ = ∑ c, lam c (ji (fun b => if c = b then 1 else 0)) := LinearMap.ext fun y => by
      simp only [ψ, LinearMap.comp_apply, LinearMap.sum_apply]
      rw [eq_sum ji]
      exact Finset.sum_congr rfl fun c _ => rfl
    rw [e]
    refine Submodule.sum_mem _ fun c _ => ?_
    have hmem := hiπ (fun b => if c = b then 1 else 0)
    rw [span_ab hirr A A' dec (hj.1 _) ht] at hmem
    refine (Submodule.map_span_le (lam c) _ _).2 ?_ (Submodule.mem_map_of_mem hmem)
    rintro _ ⟨a', ha', a, ha, rfl⟩
    exact Submodule.subset_span ⟨(L a', Nn a c), ⟨a', ha', a, ha, c, rfl⟩, hLN a' a c⟩
  have hLc : ∀ z ∈ Z, ∀ (k : J) φ, z.1 (R k φ) = R k (z.1 φ) := by
    rintro _ ⟨a', ha', a, ha, c, rfl⟩ k φ
    refine LinearMap.ext fun y => ?_
    show ρ a' (ρ k (φ (DefiniteUnitaryGroup.piHom τ (k : Γ)⁻¹ *ᵥ SlotProjection i t y))) = ρ k (ρ a' (φ (SlotProjection i t (DefiniteUnitaryGroup.piHom τ (k : Γ)⁻¹ *ᵥ y))))
    rw [hsl _ (J.inv_mem k.2), hsl _ (J.inv_mem k.2), Pr_Sl_comm, ← Module.End.mul_apply, ← map_mul,
      ← cm _ (hJA k.2) _ ha', map_mul, Module.End.mul_apply]
  have hNπ : ∀ a c y, Nn a c y ∈ π := fun a c y => hirr.2.1 _ _ (hj.1 _)
  have hs : ∀ z ∈ Z, IsOpen {k : J | R k z.2 = z.2} := by
    rintro _ ⟨a', ha', a, ha, c, rfl⟩
    refine fixOpen J {k : J | τ i k = 1} ho (by simp) (fun k hk => ?_) _ fun y => sm _ (hNπ a c y)
    refine piHom_one' τ fun i' => ?_
    by_cases h : i' = i
    · subst h; exact hk
    · exact hτ i' h k k.2
  obtain ⟨u, ⟨z, hz, y, hyJ, hyS, rfl⟩, u0⟩ := DefiniteUnitaryGroup.ex_ne ψ0 (DefiniteUnitaryGroup.iso_span (ρ := R) R J hJ 1 (by simp) Z hLc hs ψJ hspan)
  have hyQ : y ∈ TwistedFixedMaps ρ π τ H := by
    obtain ⟨a', ha', a, ha, c, rfl⟩ := hz
    refine Submodule.span_le.2 ?_ hyS
    rintro _ ⟨k, rfl⟩
    have e : R k (Nn a c) = (ρ ((k : Γ) * a)) ∘ₗ j ∘ₗ (E c ∘ₗ TensorSlotOperator i (τ i (k : Γ)⁻¹)) :=
      LinearMap.ext fun y => by
        show ρ k (ρ a (j (E c (DefiniteUnitaryGroup.piHom τ (k : Γ)⁻¹ *ᵥ y)))) = _
        rw [hsl _ (J.inv_mem k.2), map_mul]; rfl
    show R k (Nn a c) ∈ TwistedFixedMaps ρ π τ H
    rw [e]
    refine comp_mem_Qs_of_commute hirr hj _ (fun g hg => ?_) _ fun g hg y => ?_
    · rw [mul_assoc, cm a ha g (hHA hg), ← mul_assoc, cm k (hJA k.2) g (hHA hg), mul_assoc]
    · simp only [LinearMap.comp_apply, E]
      rw [hH g hg, hH g hg]
  refine ⟨y, fun e => u0 ?_, hyQ, iso1.1 hyJ⟩
  rw [e, map_zero]

theorem tens (hirr : DefiniteUnitaryGroup.Irr ρ π) (sm : ∀ f ∈ π, IsOpen {g | ρ g f = f}) (A A' : ι → Subgroup Γ)
    (dec : ∀ i g, ∃ a ∈ A i, ∃ a' ∈ A' i, g = a' * a) (cm : ∀ i, ∀ a ∈ A i, ∀ a' ∈ A' i, a * a' = a' * a)
    (J : ι → Subgroup Γ) (hJA : ∀ i, J i ≤ A i) (hJ : ∀ i, IsCompact (J i : Set Γ))
    (τ : ∀ i, Γ →* Mat (d i) ℂ) (hτ : ∀ i i', i' ≠ i → ∀ k ∈ J i, τ i' k = 1)
    (ho : ∀ i, IsOpen {k : J i | τ i k = 1}) (hJA' : ∀ i i', i' ≠ i → J i' ≤ A' i)
    (R : Subgroup Γ) (hRA : ∀ i, R ≤ A' i) (hRτ : ∀ i, ∀ r ∈ R, τ i r = 1) {x : V} (hx : x ∈ π)
    (x0 : x ≠ 0) (hxR : ∀ r ∈ R, ρ r x = x)
    (ji : ∀ i, (Fin (d i) → ℂ) →ₗ[ℂ] V) (ji0 : ∀ i, ji i ≠ 0) (hiπ : ∀ i y, ji i y ∈ π)
    (hiJ : ∀ i, ∀ k ∈ J i, ∀ y, ji i (τ i k *ᵥ y) = ρ k (ji i y)) :
    ∃ j : (TensorIndex₂ d → ℂ) →ₗ[ℂ] V, j ≠ 0 ∧ (∀ y, j y ∈ π) ∧ (∀ r ∈ R, tw ρ (DefiniteUnitaryGroup.piHom τ) r j = j) ∧
      ∀ i, ∀ k ∈ J i, tw ρ (DefiniteUnitaryGroup.piHom τ) k j = j := by
  have hpos : ∀ i, Nonempty (Fin (d i)) := fun i => by
    by_contra hc
    have : IsEmpty (Fin (d i)) := not_nonempty_iff.1 hc
    exact ji0 i (LinearMap.ext fun y => by rw [Subsingleton.elim y 0]; simp)
  obtain ⟨t⟩ : Nonempty (TensorIndex₂ d) := ⟨fun i => (hpos i).some⟩
  have hone : ∀ r ∈ R, DefiniteUnitaryGroup.piHom τ r = 1 := fun r hr => piHom_one' τ fun i => hRτ i r hr
  have key : ∀ s : Finset ι, ∃ j : (TensorIndex₂ d → ℂ) →ₗ[ℂ] V, j ≠ 0 ∧
      j ∈ TwistedFixedMaps ρ π τ ((R : Set Γ) ∪ ⋃ i ∈ s, (J i : Set Γ)) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨(LinearMap.proj t).smulRight x, fun e => x0 ?_, fun y => π.smul_mem _ hx, fun g hg => ?_⟩
      · have := LinearMap.congr_fun e (fun _ => 1)
        simpa using this
      · have hg' : g ∈ R := by simpa using hg
        refine tw_fix.2 fun y => ?_
        rw [hone g hg']
        simp [hxR g hg']
    | insert i s hi ih =>
      obtain ⟨j, j0, hj⟩ := ih
      have hHA : ((R : Set Γ) ∪ ⋃ i' ∈ s, (J i' : Set Γ)) ⊆ A' i := by
        rintro g (hg | hg)
        · exact hRA i hg
        · obtain ⟨i', hi', hg⟩ := Set.mem_iUnion₂.1 hg
          exact hJA' i i' (fun e => hi (e ▸ hi')) hg
      obtain ⟨j', j0', hQ, hk⟩ := step hirr sm (A i) (A' i) (dec i) (cm i) i (J i) (hJA i) (hJ i) τ
        (hτ i) (ho i) _ hHA (fun g hg X y => by
          rcases hg with hg | hg
          · rw [hone _ (R.inv_mem hg)]; simp
          · obtain ⟨i', hi', hg⟩ := Set.mem_iUnion₂.1 hg
            have hne : i ≠ i' := fun e => hi (e ▸ hi')
            rw [piHom_sl τ _ i' (fun i'' h => hτ i' i'' h _ ((J i').inv_mem hg)),
              piHom_sl τ _ i' (fun i'' h => hτ i' i'' h _ ((J i').inv_mem hg)), Sl_comm hne]) j j0 hj
        (ji i) (ji0 i) (hiπ i) (hiJ i)
      refine ⟨j', j0', hQ.1, fun g hg => ?_⟩
      rcases hg with hg | hg
      · exact hQ.2 g (.inl hg)
      · obtain ⟨i', hi', hg2⟩ := Set.mem_iUnion₂.1 hg
        rcases Finset.mem_insert.1 hi' with rfl | hi'
        · exact hk g hg2
        · exact hQ.2 g (.inr (Set.mem_iUnion₂.2 ⟨i', hi', hg2⟩))
  obtain ⟨j, j0, hj⟩ := key Finset.univ
  exact ⟨j, j0, hj.1, fun r hr => hj.2 r (.inl hr), fun i k hk =>
    hj.2 k (.inr (Set.mem_iUnion₂.2 ⟨i, Finset.mem_univ i, hk⟩))⟩
end
end TameTaylorWilesSystems.GlobalTypeForms
end
section

open scoped Classical Matrix
open WeilDeligneTheory (Mat)
set_option linter.unusedSectionVars false

namespace TameTaylorWilesSystems.GlobalTypeForms
noncomputable section
variable {Γ V : Type} [Group Γ] [AddCommGroup V] [Module ℂ V] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
  {ρ : Representation ℂ Γ V} {π : Submodule ℂ V}
  {ι : Type} [Fintype ι] [DecidableEq ι] {d : ι → ℕ}

def ms (J : ι → Subgroup Γ) (i : ι) : J i →* ∀ i, J i := MonoidHom.mulSingle (fun i => J i) i

theorem subgroupMulSingle_same (J : ι → Subgroup Γ) (i : ι) (k : J i) : ms J i k i = k :=
  @Pi.mulSingle_eq_same ι (fun i => J i) _ _ i k

theorem subgroupMulSingle_of_ne (J : ι → Subgroup Γ) {i i' : ι} (h : i' ≠ i) (k : J i) : ms J i k i' = 1 :=
  @Pi.mulSingle_eq_of_ne ι (fun i => J i) _ _ i i' h k

theorem continuous_subgroupMulSingle (J : ι → Subgroup Γ) (i : ι) : Continuous (ms J i) := by
  refine continuous_pi fun i' => ?_
  by_cases h : i' = i
  · subst h
    have : (fun k => ms J i' k i') = id := funext (subgroupMulSingle_same J i')
    rw [this]; exact continuous_id
  · have : (fun k => ms J i k i') = fun _ => 1 := funext (subgroupMulSingle_of_ne J h)
    rw [this]; exact continuous_const

theorem exists_tensor_intertwiner_and_subgroup (hirr : DefiniteUnitaryGroup.Irr ρ π) (sm : ∀ f ∈ π, IsOpen {g | ρ g f = f}) (A A' : ι → Subgroup Γ)
    (dec : ∀ i g, ∃ a ∈ A i, ∃ a' ∈ A' i, g = a' * a) (cm : ∀ i, ∀ a ∈ A i, ∀ a' ∈ A' i, a * a' = a' * a)
    (J : ι → Subgroup Γ) (hJA : ∀ i, J i ≤ A i) (hJ : ∀ i, IsCompact (J i : Set Γ))
    (τ : ∀ i, J i →* Mat (d i) ℂ) (ho : ∀ i, IsOpen {k : J i | τ i k = 1})
    (hJA' : ∀ i i', i' ≠ i → J i' ≤ A' i)
    (R : Subgroup Γ) (hRA : ∀ i, R ≤ A' i) {x : V} (hx : x ∈ π)
    (x0 : x ≠ 0) (hxR : ∀ r ∈ R, ρ r x = x)
    (ji : ∀ i, (Fin (d i) → ℂ) →ₗ[ℂ] V) (ji0 : ∀ i, ji i ≠ 0) (hiπ : ∀ i y, ji i y ∈ π)
    (hiJ : ∀ i, ∀ k : J i, ∀ y, ji i (τ i k *ᵥ y) = ρ k (ji i y)) :
    ∃ j : (TensorIndex₂ d → ℂ) →ₗ[ℂ] V, j ≠ 0 ∧ (∀ y, j y ∈ π) ∧ ∃ S : Subgroup (Γ × ∀ i, J i),
      (∀ r ∈ R, (r, 1) ∈ S) ∧ (∀ i (k : J i), ((k : Γ), ms J i k) ∈ S) ∧
      ∀ u p, (u, p) ∈ S → ∀ y, j ((Matrix.of fun a b => ∏ i, τ i (p i) (a i) (b i)) *ᵥ y) = ρ u (j y) := by
  let ρ₂ : Representation ℂ (Γ × ∀ i, J i) V := ρ.comp (MonoidHom.fst _ _)
  let τ₂ : ∀ i, (Γ × ∀ i, J i) →* Mat (d i) ℂ := fun i =>
    ((τ i).comp (Pi.evalMonoidHom (fun i => J i) i)).comp (MonoidHom.snd _ _)
  let e : ∀ i, J i →* (Γ × ∀ i, J i) := fun i =>
    (J i).subtype.prod (ms J i)
  have e2 : ∀ i (k : J i), τ₂ i (e i k) = τ i k := fun i k => by
    show τ i (ms J i k i) = τ i k
    rw [subgroupMulSingle_same]
  have e3 : ∀ i i', i' ≠ i → ∀ k : J i, τ₂ i' (e i k) = 1 := fun i i' h k => by
    show τ i' (ms J i k i') = 1
    rw [subgroupMulSingle_of_ne J h, map_one]
  obtain ⟨j, j0, hjπ, hR, hJ'⟩ := tens (d := d) (ρ := ρ₂) (π := π)
    ⟨hirr.1, fun g => hirr.2.1 g.1, fun π' le st => hirr.2.2 π' le fun g => st (g, 1)⟩
    (fun f hf => (sm f hf).preimage continuous_fst)
    (fun i => (A i).prod (ms J i).range)
    (fun i => (A' i).prod (Pi.evalMonoidHom (fun i => J i) i).ker)
    (fun i g => by
      obtain ⟨a, ha, a', ha', e⟩ := dec i g.1
      refine ⟨(a, ms J i (g.2 i)), ⟨ha, ⟨_, rfl⟩⟩,
        (a', g.2 * (ms J i (g.2 i))⁻¹), ⟨ha', ?_⟩, Prod.ext e (by simp)⟩
      show (g.2 * (ms J i (g.2 i))⁻¹) i = 1
      simp [subgroupMulSingle_same])
    (fun i a ha a' ha' => by
      obtain ⟨k, hk⟩ := ha.2
      refine Prod.ext (cm i _ ha.1 _ ha'.1) (funext fun i' => ?_)
      have h1 : a'.2 i = 1 := ha'.2
      by_cases h : i' = i
      · subst h
        simp [h1]
      · have : a.2 i' = 1 := by rw [← hk]; exact subgroupMulSingle_of_ne J h k
        simp [this])
    (fun i => (e i).range)
    (fun i => by
      rintro _ ⟨k, rfl⟩
      exact ⟨hJA i k.2, ⟨k, rfl⟩⟩)
    (fun i => by
      have : CompactSpace (J i) := isCompact_iff_compactSpace.1 (hJ i)
      rw [MonoidHom.coe_range]
      exact isCompact_range (continuous_subtype_val.prodMk (continuous_subgroupMulSingle J i)))
    τ₂
    (fun i i' h k₂ hk₂ => by
      obtain ⟨k, rfl⟩ := hk₂
      exact e3 i i' h k)
    (fun i => by
      have hc : Continuous fun k₂ : (e i).range => (k₂ : Γ × ∀ i, J i).2 i :=
        (continuous_apply i).comp (continuous_snd.comp continuous_subtype_val)
      exact (ho i).preimage hc)
    (fun i i' h k₂ hk₂ => by
      obtain ⟨k, rfl⟩ := hk₂
      refine ⟨hJA' i i' h k.2, ?_⟩
      show ms J i' k i = 1
      exact subgroupMulSingle_of_ne J h.symm k)
    (R.prod ⊥)
    (fun i r hr => ⟨hRA i hr.1, by
      have h1 : r.2 = 1 := hr.2
      rw [h1]; exact one_mem _⟩)
    (fun i r hr => by
      have h1 : r.2 = 1 := hr.2
      show τ i (r.2 i) = 1
      rw [h1]; simp)
    hx x0 (fun r hr => hxR r.1 hr.1) ji ji0 hiπ
    (fun i k₂ hk₂ y => by
      obtain ⟨k, rfl⟩ := hk₂
      rw [e2]
      exact hiJ i k y)
  let S : Subgroup (Γ × ∀ i, J i) :=
    { carrier := {g | tw ρ₂ (DefiniteUnitaryGroup.piHom τ₂) g j = j}
      one_mem' := by simp
      mul_mem' := fun {a b} ha hb => by
        simp only [Set.mem_ofPred_eq] at *; rw [map_mul, Module.End.mul_apply, hb, ha]
      inv_mem' := fun {a} ha => by
        simp only [Set.mem_ofPred_eq] at *
        conv_lhs => rw [← ha]
        rw [← Module.End.mul_apply, ← map_mul]; simp }
  refine ⟨j, j0, hjπ, S, fun r hr => hR _ ⟨hr, by simp⟩, fun i k => hJ' i _ ⟨k, rfl⟩, fun u p h y => ?_⟩
  exact tw_fix.1 h y
end
end TameTaylorWilesSystems.GlobalTypeForms
end
section

open scoped Matrix Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace TameTaylorWilesSystems
noncomputable section
namespace UnitaryDatumConstruction₂
section
variable {Γ I V : Type} [Group Γ] [Fintype I] [DecidableEq I] [AddCommGroup V] [Module ℂ V]

def TwistedTupleRepresentation (ρ : Γ →* Matrix I I ℂ) (A : Representation ℂ Γ V) : Representation ℂ Γ (I → V) where
  toFun g :=
    { toFun := fun F i => ∑ i', ρ g⁻¹ i' i • A g (F i')
      map_add' := fun F F' => by
        funext i; simp [Finset.sum_add_distrib, smul_add]
      map_smul' := fun c F => by
        funext i; simp [Finset.smul_sum, smul_comm c] }
  map_one' := by
    ext F i
    simp [Matrix.one_apply]
  map_mul' g h := by
    refine LinearMap.ext fun F => funext fun i => ?_
    simp only [LinearMap.coe_mk, AddHom.coe_mk, Module.End.mul_apply, map_sum, map_smul, mul_inv_rev,
      map_mul, Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i' _ => by rw [mul_comm]

theorem twistedTupleRepresentation_apply (ρ : Γ →* Matrix I I ℂ) (A : Representation ℂ Γ V) (g : Γ) (F : I → V) (i : I) :
    TwistedTupleRepresentation ρ A g F i = ∑ i', ρ g⁻¹ i' i • A g (F i') := rfl

def tup (I : Type) (π : Submodule ℂ V) : Submodule ℂ (I → V) := Submodule.pi Set.univ fun _ => π

theorem mem_tupleSubmodule_iff {π : Submodule ℂ V} {F : I → V} : F ∈ tup I π ↔ ∀ i, F i ∈ π := by
  simp [tup, Submodule.mem_pi]

theorem mem_sSup_tup_image {P : Set (Submodule ℂ V)} {F : I → V} (h : ∀ i, F i ∈ sSup P) :
    F ∈ sSup (tup I '' P) := by
  have key : ∀ i, sSup P ≤ (sSup (tup I '' P)).comap (LinearMap.single ℂ (fun _ : I => V) i) := fun i =>
    sSup_le fun π hπ v hv => by
      refine (le_sSup (Set.mem_image_of_mem _ hπ) : tup I π ≤ _) (mem_tupleSubmodule_iff.2 fun i' => ?_)
      by_cases e : i' = i
      · subst e; simpa using hv
      · simp [e]
  have e : F = ∑ i, LinearMap.single ℂ (fun _ : I => V) i (F i) := by
    funext i; simp [Finset.sum_apply, Pi.single_apply]
  rw [e]
  exact Submodule.sum_mem _ fun i _ => key i (h i)

theorem Rt_mem_tup_of_invariant (ρ : Γ →* Matrix I I ℂ) (A : Representation ℂ Γ V) {π : Submodule ℂ V}
    (h : ∀ g, ∀ f ∈ π, A g f ∈ π) (g : Γ) {F : I → V} (hF : F ∈ tup I π) : TwistedTupleRepresentation ρ A g F ∈ tup I π :=
  mem_tupleSubmodule_iff.2 fun i => Submodule.sum_mem _ fun i' _ => π.smul_mem _ (h g _ (mem_tupleSubmodule_iff.1 hF i'))

theorem apply_eq_sum_of_Rt_fixed {ρ : Γ →* Matrix I I ℂ} {A : Representation ℂ Γ V} {g : Γ} {F : I → V}
    (h : TwistedTupleRepresentation ρ A g F = F) (i : I) : A g (F i) = ∑ i', ρ g i' i • F i' := by
  have h1 : TwistedTupleRepresentation ρ A g⁻¹ F = F := by
    conv_lhs => rw [← h]
    rw [← Module.End.mul_apply, ← map_mul]; simp
  have h2 := congrFun h1 i
  rw [twistedTupleRepresentation_apply] at h2
  conv_lhs => rw [← h2]
  simp only [map_sum, map_smul, inv_inv, ← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one,
    Module.End.one_apply]

section top
variable [TopologicalSpace Γ] [IsTopologicalGroup Γ]

theorem stab_open {W : Type} [AddCommGroup W] [Module ℂ W] (R : Representation ℂ Γ W) (y : W)
    (h : {g | R g y = y} ∈ nhds (1 : Γ)) : IsOpen {g | R g y = y} :=
  Subgroup.isOpen_of_mem_nhds (g := 1)
    { carrier := {g | R g y = y}
      one_mem' := by simp
      mul_mem' := fun {a b} ha hb => by
        simp only [Set.mem_ofPred_eq] at *; rw [map_mul, Module.End.mul_apply, hb, ha]
      inv_mem' := fun {a} ha => by
        simp only [Set.mem_ofPred_eq] at *
        conv_lhs => rw [← ha]
        rw [← Module.End.mul_apply, ← map_mul]; simp } h

theorem isOpen_stabilizer_Rt {ρ : Γ →* Matrix I I ℂ} (hρ : IsOpen (ρ.ker : Set Γ)) (A : Representation ℂ Γ V) (F : I → V)
    (hF : ∀ i, IsOpen {g | A g (F i) = F i}) : IsOpen {g | TwistedTupleRepresentation ρ A g F = F} := by
  refine stab_open _ _ (Filter.mem_of_superset
    ((hρ.inter (isOpen_iInter_of_finite hF)).mem_nhds ⟨one_mem _, by simp⟩) fun g hg => ?_)
  obtain ⟨h1, h2⟩ := hg
  have h3 : ρ g⁻¹ = 1 := MonoidHom.mem_ker.1 (ρ.ker.inv_mem h1)
  simp only [Set.mem_iInter, Set.mem_ofPred_eq] at h2
  show TwistedTupleRepresentation ρ A g F = F
  funext i
  simp [twistedTupleRepresentation_apply, h3, Matrix.one_apply, h2]
end top

section slice
variable {τT : Type} [Fintype τT] [DecidableEq τT] {dd : τT → ℕ}

theorem slice_eq (t : τT) (τ : ∀ s, Matrix (Fin (dd s)) (Fin (dd s)) ℂ) (h1 : ∀ s, s ≠ t → τ s = 1)
    (u : (∀ s, Fin (dd s)) → V) (i0 : ∀ s, Fin (dd s)) (a : Fin (dd t)) :
    ∑ i', (∏ j, τ j (i' j) (Function.update i0 t a j)) • u i' =
      ∑ a', τ t a' a • u (Function.update i0 t a') := by
  symm
  refine Fintype.sum_of_injective (fun a' => Function.update i0 t a') (Function.update_injective i0 t) _ _
    (fun i' hi => ?_) fun a' => ?_
  · obtain ⟨s, hs, hne⟩ : ∃ s, s ≠ t ∧ i' s ≠ i0 s := by
      by_contra! hc
      exact hi ⟨i' t, funext fun s => by
        by_cases e : s = t
        · subst e; simp
        · simp [e, hc s e]⟩
    rw [Finset.prod_eq_zero (Finset.mem_univ s), zero_smul]
    rw [h1 s hs, Function.update_of_ne hs, Matrix.one_apply_ne hne]
  · congr 1
    rw [Finset.prod_eq_single t]
    · simp
    · intro s _ hs; rw [h1 s hs, Function.update_of_ne hs, Function.update_of_ne hs, Matrix.one_apply_eq]
    · simp

def tupleSlice (u : (∀ s, Fin (dd s)) → V) (i0 : ∀ s, Fin (dd s)) (t : τT) : (Fin (dd t) → ℂ) →ₗ[ℂ] V :=
  Fintype.linearCombination ℂ fun a => u (Function.update i0 t a)

theorem tupleSlice_apply (u : (∀ s, Fin (dd s)) → V) (i0 : ∀ s, Fin (dd s)) (t : τT) (y : Fin (dd t) → ℂ) :
    tupleSlice u i0 t y = ∑ a, y a • u (Function.update i0 t a) := by
  simp [tupleSlice, Fintype.linearCombination_apply]

theorem tupleSlice_mem {π : Submodule ℂ V} {u : (∀ s, Fin (dd s)) → V} (h : ∀ i, u i ∈ π) (i0) (t : τT) (y) :
    tupleSlice u i0 t y ∈ π := by
  rw [tupleSlice_apply]; exact Submodule.sum_mem _ fun a _ => π.smul_mem _ (h _)

theorem tupleSlice_ne_zero {u : (∀ s, Fin (dd s)) → V} {i0 : ∀ s, Fin (dd s)} (h : u i0 ≠ 0) (t : τT) : tupleSlice u i0 t ≠ 0 := by
  intro e
  have := LinearMap.congr_fun e (Pi.single (i0 t) 1)
  rw [tupleSlice_apply] at this
  simp [Pi.single_apply] at this
  exact h this

theorem tupleSlice_mulVec (A : Γ → V →ₗ[ℂ] V) (g : Γ) (t : τT) (τ : ∀ s, Matrix (Fin (dd s)) (Fin (dd s)) ℂ)
    (h1 : ∀ s, s ≠ t → τ s = 1) (u : (∀ s, Fin (dd s)) → V) (i0 : ∀ s, Fin (dd s))
    (h : ∀ i, A g (u i) = ∑ i', (∏ j, τ j (i' j) (i j)) • u i') (y : Fin (dd t) → ℂ) :
    tupleSlice u i0 t (τ t *ᵥ y) = A g (tupleSlice u i0 t y) := by
  simp only [tupleSlice_apply, map_sum, map_smul, h, slice_eq t τ h1, Matrix.mulVec, dotProduct, Finset.smul_sum,
    Finset.sum_smul, smul_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by rw [mul_comm]
end slice
end
end UnitaryDatumConstruction₂
end
end TameTaylorWilesSystems
end
