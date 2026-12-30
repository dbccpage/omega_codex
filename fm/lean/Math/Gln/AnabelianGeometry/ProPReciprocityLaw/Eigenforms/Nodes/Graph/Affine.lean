import Mathlib

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.ProP.Eigenforms.Nodes.Graph

@[ext] structure Affine (M Γ : Type) where
  vector : M
  linear : Γ

namespace Affine
variable {M Γ : Type}

instance instFinite [Finite M] [Finite Γ] : Finite (Affine M Γ) :=
  .of_surjective (fun x : M × Γ => ⟨x.1, x.2⟩) fun x => ⟨(x.1, x.2), rfl⟩

variable [AddCommGroup M] [Group Γ]

instance instOne : One (Affine M Γ) := ⟨⟨0, 1⟩⟩

@[simp] theorem one_vector : (1 : Affine M Γ).vector = 0 := rfl
@[simp] theorem one_linear : (1 : Affine M Γ).linear = 1 := rfl

@[simps] def translation (m : M) : Affine M Γ := ⟨m, 1⟩

variable [DistribMulAction Γ M]

instance instMul : Mul (Affine M Γ) := ⟨fun a b => ⟨a.vector + a.linear • b.vector, a.linear * b.linear⟩⟩
instance instInv : Inv (Affine M Γ) := ⟨fun a => ⟨-(a.linear⁻¹ • a.vector), a.linear⁻¹⟩⟩

@[simp] theorem mul_vector (a b : Affine M Γ) : (a * b).vector = a.vector + a.linear • b.vector := rfl
@[simp] theorem mul_linear (a b : Affine M Γ) : (a * b).linear = a.linear * b.linear := rfl
@[simp] theorem inv_vector (a : Affine M Γ) : a⁻¹.vector = -(a.linear⁻¹ • a.vector) := rfl
@[simp] theorem inv_linear (a : Affine M Γ) : a⁻¹.linear = a.linear⁻¹ := rfl

instance instGroup : Group (Affine M Γ) :=
  .ofLeftAxioms (fun _ _ _ => by ext <;> simp [mul_smul, add_assoc, mul_assoc]) (fun _ => by ext <;> simp)
    fun _ => by ext <;> simp

def linearHom : Affine M Γ →* Γ := .mk' linear fun _ _ => rfl

@[simp] theorem linearHom_apply (a : Affine M Γ) : linearHom a = a.linear := rfl

@[simp] theorem pow_linear (a : Affine M Γ) (n : ℕ) : (a ^ n).linear = a.linear ^ n := map_pow linearHom a n

theorem isPGroup {p : ℕ} (hM : IsPGroup p (Multiplicative M)) (hΓ : IsPGroup p Γ) : IsPGroup p (Affine M Γ) := by
  intro a
  let j : Multiplicative M →* Affine M Γ := .mk' (translation ·.toAdd) fun _ _ => by ext <;> simp
  obtain ⟨m, hm⟩ := hΓ a.linear
  obtain ⟨n, hn⟩ := hM (.ofAdd (a ^ p ^ m).vector)
  have : a ^ p ^ m = j (.ofAdd (a ^ p ^ m).vector) := Affine.ext rfl ((pow_linear _ _).trans hm)
  exact ⟨m + n, by rw [pow_add, pow_mul, this, ← map_pow, hn, map_one]⟩

variable (Γ) in
def trivialModulo (J : AddSubgroup M) : Subgroup Γ where
  carrier := {γ | ∀ m, m - γ • m ∈ J}
  one_mem' := by simp
  mul_mem' {γ δ} hγ hδ m := by simpa [mul_smul] using add_mem (hδ m) (hγ (δ • m))
  inv_mem' {γ} hγ m := by simpa using neg_mem (hγ (γ⁻¹ • m))

theorem trivialModulo_mono {J J' : AddSubgroup M} (le : J ≤ J') : trivialModulo Γ J ≤ trivialModulo Γ J' :=
  fun _ h m => le (h m)

variable (M) in
def moved (γ : Γ) : AddSubgroup M :=
  (AddMonoidHom.mk' (fun m : M => m - γ • m) fun _ _ => by rw [smul_add]; abel).range

theorem mem_moved {γ : Γ} {m : M} : m ∈ moved M γ ↔ ∃ n, n - γ • n = m := Iff.rfl

theorem mem_trivialModulo_moved (γ : Γ) : γ ∈ trivialModulo Γ (moved M γ) := fun m => ⟨m, rfl⟩

theorem exists_mul_eq {J J' : AddSubgroup M} {a : Affine M Γ} (ha : a.linear ∈ trivialModulo Γ J) (b : Affine M Γ)
    {m : M} (hm : m ∈ J ⊔ J') :
    ∃ μ ∈ J, ∃ ν ∈ J', translation μ * a * (translation ν * b) = translation m * (a * b) := by
  obtain ⟨μ, hμ, ν, hν, rfl⟩ := AddSubgroup.mem_sup.1 hm
  refine ⟨_, add_mem hμ (ha ν), ν, hν, Affine.ext ?_ (by simp)⟩
  simp only [mul_vector, mul_linear, translation_vector, translation_linear, one_smul, one_mul, smul_add]
  abel

theorem exists_prod_eq {n : ℕ} {J : Fin n → AddSubgroup M} {a : Fin n → Affine M Γ}
    (ha : ∀ i, (a i).linear ∈ trivialModulo Γ (J i)) {m : M} (hm : m ∈ ⨆ i, J i) :
    ∃ μ : Fin n → M, (∀ i, μ i ∈ J i) ∧
      (List.ofFn fun i => translation (μ i) * a i).prod = translation m * (List.ofFn a).prod := by
  induction n generalizing m with
  | zero =>
    obtain rfl : m = 0 := by simpa [iSup_of_empty] using hm
    exact ⟨0, (·.elim0), by ext <;> simp⟩
  | succ n step =>
    have le : ⨆ i, J i ≤ J 0 ⊔ ⨆ i : Fin n, J i.succ :=
      iSup_le (Fin.cases le_sup_left fun i => le_sup_of_le_right (le_iSup (fun i : Fin n => J i.succ) i))
    obtain ⟨μ, hμ, ν, hν, eq⟩ := exists_mul_eq (ha 0) (List.ofFn fun i : Fin n => a i.succ).prod (le hm)
    obtain ⟨μ', hμ', eq'⟩ := step (fun i => ha i.succ) hν
    exact ⟨Fin.cons μ μ', Fin.cases hμ hμ', by simp [List.ofFn_succ, eq', eq]⟩

theorem exists_commutator_eq (a b : Affine M Γ) : ∃ J : AddSubgroup M, a.linear ∈ trivialModulo Γ J ∧
    b.linear ∈ trivialModulo Γ J ∧ ∀ m ∈ J, ∃ a' b' : Affine M Γ, a'.linear = a.linear ∧ b'.linear = b.linear ∧
      a' * b' * a'⁻¹ * b'⁻¹ = translation m * (a * b * a⁻¹ * b⁻¹) := by
  let x := a.linear * b.linear * a.linear⁻¹
  let y := x * a.linear⁻¹ * x⁻¹
  have hx : x ∈ trivialModulo Γ (moved M x ⊔ moved M y) := trivialModulo_mono le_sup_left (mem_trivialModulo_moved x)
  have hy : y ∈ trivialModulo Γ (moved M x ⊔ moved M y) := trivialModulo_mono le_sup_right (mem_trivialModulo_moved y)
  have ha := inv_mem_iff.1 ((mul_mem_cancel_left hx).1 ((mul_mem_cancel_right (inv_mem hx)).1 hy))
  refine ⟨_, ha, (mul_mem_cancel_left ha).1 ((mul_mem_cancel_right (inv_mem ha)).1 hx), fun m hm => ?_⟩
  obtain ⟨_, hμ, _, hν, rfl⟩ := AddSubgroup.mem_sup.1 hm
  obtain ⟨μ, rfl⟩ := mem_moved.1 hμ
  obtain ⟨ν, rfl⟩ := mem_moved.1 hν
  refine ⟨⟨μ + a.vector, a.linear⟩, ⟨a.linear⁻¹ • ν + b.vector, b.linear⟩, rfl, rfl, Affine.ext ?_ (by simp)⟩
  simp only [x, y, mul_vector, mul_linear, inv_vector, inv_linear, translation_vector, translation_linear, one_smul,
    smul_add, smul_neg, mul_smul, mul_inv_rev, inv_inv, inv_smul_smul, smul_inv_smul]
  abel

theorem exists_surfaceWord_eq {g n : ℕ} (a b : Fin g → Affine M Γ) (ξ : Fin n → Affine M Γ) :
    ∃ J : AddSubgroup M, (∀ i, (a i).linear ∈ trivialModulo Γ J) ∧ (∀ i, (b i).linear ∈ trivialModulo Γ J) ∧
      (∀ j, (ξ j).linear ∈ trivialModulo Γ J) ∧ ∀ m ∈ J, ∃ (a' b' : Fin g → Affine M Γ) (κ : Fin n → M),
        (∀ i, (a' i).linear = (a i).linear) ∧ (∀ i, (b' i).linear = (b i).linear) ∧
        (List.ofFn fun i => a' i * b' i * (a' i)⁻¹ * (b' i)⁻¹).prod *
            (List.ofFn fun j => translation (κ j) * ξ j * (translation (κ j))⁻¹).prod =
          translation m * ((List.ofFn fun i => a i * b i * (a i)⁻¹ * (b i)⁻¹).prod * (List.ofFn ξ).prod) := by
  choose J ha hb handle using fun i => exists_commutator_eq (a i) (b i)
  have hc (i) : (a i * b i * (a i)⁻¹ * (b i)⁻¹).linear ∈ trivialModulo Γ (J i) :=
    mul_mem (mul_mem (mul_mem (ha i) (hb i)) (inv_mem (ha i))) (inv_mem (hb i))
  refine ⟨(⨆ i, J i) ⊔ ⨆ j, moved M (ξ j).linear,
    fun i => trivialModulo_mono (le_sup_of_le_left (le_iSup J i)) (ha i),
    fun i => trivialModulo_mono (le_sup_of_le_left (le_iSup J i)) (hb i),
    fun j => trivialModulo_mono (le_sup_of_le_right (le_iSup_of_le j le_rfl)) (mem_trivialModulo_moved _),
    fun m hm => ?_⟩
  have product : (List.ofFn fun i => a i * b i * (a i)⁻¹ * (b i)⁻¹).prod ∈
      (trivialModulo Γ (⨆ i, J i)).comap linearHom :=
    list_prod_mem (List.forall_mem_ofFn_iff.2 fun i => trivialModulo_mono (le_iSup J i) (hc i))
  obtain ⟨m₁, h₁, m₂, h₂, eq⟩ := exists_mul_eq product (List.ofFn ξ).prod hm
  obtain ⟨μ, hμ, eq₁⟩ := exists_prod_eq hc h₁
  obtain ⟨ν, hν, eq₂⟩ := exists_prod_eq (a := ξ) (fun j => mem_trivialModulo_moved _) h₂
  choose a' b' ha' hb' commutator using fun i => handle i _ (hμ i)
  choose κ hκ using fun j => mem_moved.1 (hν j)
  have cusp (j) : translation (κ j) * ξ j * (translation (κ j))⁻¹ = translation (ν j) * ξ j :=
    Affine.ext (by simp [← hκ, sub_eq_add_neg, add_right_comm]) (by simp)
  exact ⟨a', b', κ, ha', hb', by simp only [commutator, cusp, eq₁, eq₂, eq]⟩

end Affine
end MainClauses.AnabelianReciprocity.ProP.Eigenforms.Nodes.Graph
