import Mathlib
section

open scoped Classical
noncomputable section
namespace PolarisedDeformation.GreenbergWilesCohomology
abbrev IntegralGroupRing₂ (Γ : Type) [Group Γ] : Type := MonoidAlgebra ℤ Γ
def o {Γ : Type} [Group Γ] : Γ →* IntegralGroupRing₂ Γ := MonoidAlgebra.of ℤ Γ

section
variable {Γ : Type} [Group Γ] [Fintype Γ]
def GroupRingNormElement₂ (P : Subgroup Γ) : IntegralGroupRing₂ Γ := ∑ g ∈ Finset.univ.filter (· ∈ P), o g
def TateCohomologyVanishes₂ (P : Subgroup Γ) (A : Type) [AddCommGroup A] [Module (IntegralGroupRing₂ Γ) A] : Prop :=
  (∀ a : A, (∀ g ∈ P, o g • a = a) → ∃ b, a = GroupRingNormElement₂ P • b) ∧
  ∀ a : A, GroupRingNormElement₂ P • a = 0 → a ∈ AddSubgroup.closure {x | ∃ g ∈ P, ∃ b : A, x = o g • b - b}
def SatisfiesHigmanCriterion (Γ : Type) [Group Γ] [Fintype Γ] (Y : Type) [AddCommGroup Y] [Module (IntegralGroupRing₂ Γ) Y] : Prop :=
  ∃ θ : Y →+ Y, ∀ y, ∑ g : Γ, o g • θ (o g⁻¹ • y) = y
def lS (Γ : Type) [Group Γ] (l : ℕ) (A : Type) [AddCommGroup A] [Module (IntegralGroupRing₂ Γ) A] :
    Submodule (IntegralGroupRing₂ Γ) A := LinearMap.range (l • (LinearMap.id : A →ₗ[IntegralGroupRing₂ Γ] A))
variable {P₀ A : Type} [AddCommGroup P₀] [Module (IntegralGroupRing₂ Γ) P₀] [AddCommGroup A] [Module (IntegralGroupRing₂ Γ) A]
def S1 (l : ℕ) (π : P₀ →ₗ[IntegralGroupRing₂ Γ] A) : Submodule (IntegralGroupRing₂ Γ) (P₀ × A) :=
  LinearMap.ker (π ∘ₗ LinearMap.fst _ P₀ A - l • LinearMap.snd _ P₀ A)
abbrev P1 (l : ℕ) (π : P₀ →ₗ[IntegralGroupRing₂ Γ] A) : Type :=
  S1 l π ⧸ (LinearMap.range ((l • (LinearMap.id : P₀ →ₗ[IntegralGroupRing₂ Γ] P₀)).prod π)).comap (S1 l π).subtype
def IsPerfectModEll (Γ : Type) [Group Γ] [Fintype Γ] (l : ℕ) (A : Type) [AddCommGroup A] [Module (IntegralGroupRing₂ Γ) A] : Prop :=
  ∀ (n : ℕ) (π : (Fin n → IntegralGroupRing₂ Γ) →ₗ[IntegralGroupRing₂ Γ] A), (∀ a, ∃ p b, a = π p + l • b) → SatisfiesHigmanCriterion Γ (P1 l π)
def eg (g : Γ) (Y M : Type) [AddCommGroup Y] [Module (IntegralGroupRing₂ Γ) Y] [AddCommGroup M] [Module (IntegralGroupRing₂ Γ) M] : ℕ :=
  Nat.card {f : Y →+ M // ∀ y, f (o g • y) = o g • f y}
def Add (h : ModuleCat.{0} (IntegralGroupRing₂ Γ) → ℤ) : Prop :=
  (∀ (X Y Z : ModuleCat.{0} (IntegralGroupRing₂ Γ)) (f : X →ₗ[IntegralGroupRing₂ Γ] Y) (g : Y →ₗ[IntegralGroupRing₂ Γ] Z), Module.Finite (IntegralGroupRing₂ Γ) Y →
    Function.Injective f → Function.Exact f g → Function.Surjective g → h Y = h X + h Z) ∧
  ∀ X : ModuleCat.{0} (IntegralGroupRing₂ Γ), Finite X → h X = 0
end

structure Tate (l : ℕ) (Γ : Type) [Group Γ] [Fintype Γ] {𝔅 Cb Kx : Type} [AddCommGroup 𝔅]
    [Module (IntegralGroupRing₂ Γ) 𝔅] [AddCommGroup Cb] [Module (IntegralGroupRing₂ Γ) Cb] [AddCommGroup Kx] [Module (IntegralGroupRing₂ Γ) Kx]
    (C : Submodule (IntegralGroupRing₂ Γ) Cb) (d : Cb →ₗ[IntegralGroupRing₂ Γ] 𝔅) (ι : Kx →ₗ[IntegralGroupRing₂ Γ] Cb) : Prop where
  prime : l.Prime
  nb : ∃ P : Sylow l Γ, TateCohomologyVanishes₂ (P : Subgroup Γ) 𝔅 ∧ TateCohomologyVanishes₂ (P : Subgroup Γ) C
  tfB : ∀ b, l • b ∈ LinearMap.range d → b ∈ LinearMap.range d
  tfC : ∀ c, l • c ∈ C → c ∈ C
  fg : Module.Finite (IntegralGroupRing₂ Γ) (𝔅 ⧸ C.map d)
  inj : Function.Injective ι
  ker : ∀ a, d (ι a) = 0
  div : ∀ c, d c = 0 → ∃ a c', d c' = 0 ∧ c = ι a + l • c'
  tf : ∀ c a, d c = 0 → l • c = ι a → c ∈ LinearMap.range ι
  divE : ∀ c ∈ C, d c = 0 → ∃ a, ∃ c' ∈ C, d c' = 0 ∧ c = ι a + l • c'
  fgE : Module.Finite (IntegralGroupRing₂ Γ) (C.comap ι)
  euler : ∀ h, Add (Γ := Γ) h → h (ModuleCat.of _ (𝔅 ⧸ C.map d)) =
    h (ModuleCat.of _ (C.comap ι)) + h (ModuleCat.of _ (IntegralGroupRing₂ Γ))

namespace T
def NakayamaRimKernel : Prop := ∀ (l : ℕ) (Γ : Type) [Group Γ] [Fintype Γ] (P : Sylow l Γ) (X Y : Type)
  [AddCommGroup X] [Module (IntegralGroupRing₂ Γ) X] [AddCommGroup Y] [Module (IntegralGroupRing₂ Γ) Y] (f : X →ₗ[IntegralGroupRing₂ Γ] Y),
  l.Prime → Function.Surjective f → TateCohomologyVanishes₂ (P : Subgroup Γ) X → TateCohomologyVanishes₂ (P : Subgroup Γ) Y →
  IsPerfectModEll Γ l (LinearMap.ker f)
def Cartan : Prop := ∀ (l : ℕ) (Γ : Type) [Group Γ] [Fintype Γ] (X X' M : Type)
  [AddCommGroup X] [Module (IntegralGroupRing₂ Γ) X] [AddCommGroup X'] [Module (IntegralGroupRing₂ Γ) X'] [AddCommGroup M]
  [Module (IntegralGroupRing₂ Γ) M] [Finite X] [Finite X'] [Finite M], l.Prime → (∀ x : X, l • x = 0) →
  (∀ x : X', l • x = 0) → (∀ x : M, l • x = 0) → SatisfiesHigmanCriterion Γ X → SatisfiesHigmanCriterion Γ X' →
  (∀ g : Γ, ¬ l ∣ orderOf g → eg g X M = eg g X' M) →
  Nat.card (X →ₗ[IntegralGroupRing₂ Γ] M) = Nat.card (X' →ₗ[IntegralGroupRing₂ Γ] M)
def Euler : Prop := ∀ (l : ℕ) (Γ : Type) [Group Γ] [Fintype Γ] (A E M : Type) [AddCommGroup A]
  [Module (IntegralGroupRing₂ Γ) A] [AddCommGroup E] [Module (IntegralGroupRing₂ Γ) E] [AddCommGroup M] [Module (IntegralGroupRing₂ Γ) M] [Finite M]
  (m n : ℕ) (φ : A →ₗ[IntegralGroupRing₂ Γ] (Fin m → IntegralGroupRing₂ Γ)) (j : E →ₗ[IntegralGroupRing₂ Γ] A) (π : (Fin n → IntegralGroupRing₂ Γ) →ₗ[IntegralGroupRing₂ Γ] A),
  l.Prime → (∀ x : M, l • x = 0) → Module.Finite (IntegralGroupRing₂ Γ) E → Function.Injective j →
  (∀ e, φ (j e) = 0) → (∀ a, φ a = 0 → ∃ e a', φ a' = 0 ∧ a = j e + l • a') →
  (∀ a e, l • a = j e → a ∈ LinearMap.range j) → (∀ a, ∃ p b, a = π p + l • b) →
  (∀ h, Add (Γ := Γ) h → h (ModuleCat.of _ ((Fin m → IntegralGroupRing₂ Γ) ⧸ LinearMap.range φ)) =
    h (ModuleCat.of _ E) + h (ModuleCat.of _ (IntegralGroupRing₂ Γ))) →
  Finite (P1 l π) ∧ ∀ g : Γ, ¬ l ∣ orderOf g →
    eg g (Fin m → IntegralGroupRing₂ Γ) M * eg g (P1 l π) M = eg g (Fin n → IntegralGroupRing₂ Γ) M * eg g (IntegralGroupRing₂ Γ) M
def NBGluingOverComponents : Prop := ∀ (Γ : Type) [Group Γ] [Fintype Γ] (P : Subgroup Γ) (A Y : Type)
  [AddCommGroup A] [Module (IntegralGroupRing₂ Γ) A] [MulAction Γ Y] (pr : Y → A →+ A),
  (∀ (g : Γ) y a, o g • pr y a = pr (g • y) (o g • a)) → (∀ y a, pr y (pr y a) = pr y a) →
  (∀ a, (∀ y, pr y a = 0) → a = 0) →
  (∀ f : Y → A, (∀ y, pr y (f y) = f y) → ∃ a, ∀ y, pr y a = f y) →
  (∀ y, (∀ a, pr y a = a → (∀ g ∈ P ⊓ MulAction.stabilizer Γ y, o g • a = a) →
      ∃ b, pr y b = b ∧ a = GroupRingNormElement₂ (P ⊓ MulAction.stabilizer Γ y) • b) ∧
    ∀ a, pr y a = a → GroupRingNormElement₂ (P ⊓ MulAction.stabilizer Γ y) • a = 0 → a ∈ AddSubgroup.closure
      {x | ∃ g ∈ P ⊓ MulAction.stabilizer Γ y, ∃ b : A, pr y b = b ∧ x = o g • b - b}) → TateCohomologyVanishes₂ P A
def AlgebraicObstructionBound : Prop := ∀ (l : ℕ) (Γ : Type) [Group Γ] [Fintype Γ] (𝔅 Cb Kx : Type) [AddCommGroup 𝔅]
  [Module (IntegralGroupRing₂ Γ) 𝔅] [AddCommGroup Cb] [Module (IntegralGroupRing₂ Γ) Cb] [AddCommGroup Kx] [Module (IntegralGroupRing₂ Γ) Kx]
  (C : Submodule (IntegralGroupRing₂ Γ) Cb) (d : Cb →ₗ[IntegralGroupRing₂ Γ] 𝔅) (ι : Kx →ₗ[IntegralGroupRing₂ Γ] Cb) (k M W 𝒲 : Type) [Field k]
  [AddCommGroup M] [Module (IntegralGroupRing₂ Γ) M] [Module k M] [SMulCommClass (IntegralGroupRing₂ Γ) k M] [Finite M] [Finite k]
  [AddCommGroup W] [Module (IntegralGroupRing₂ Γ) W] [AddCommGroup 𝒲] [Module (IntegralGroupRing₂ Γ) 𝒲] (r : ℕ)
  (ϖ : 𝔅 →ₗ[IntegralGroupRing₂ Γ] W) (ϖ' : 𝒲 →ₗ[IntegralGroupRing₂ Γ] W) (j : (Fin r → M) →ₗ[IntegralGroupRing₂ Γ] 𝒲) (τ : C →ₗ[IntegralGroupRing₂ Γ] 𝒲),
  Tate l Γ C d ι → (l : k) = 0 → Function.Surjective ϖ' → Function.Injective j →
  Function.Exact j ϖ' → (∀ c : C, ϖ' (τ c) = ϖ (d c)) →
  Nat.card ((𝔅 ⧸ C.map d) →ₗ[IntegralGroupRing₂ Γ] M) * Nat.card (M →ₗ[IntegralGroupRing₂ Γ] Kx) < Nat.card k ^ r * Nat.card M →
  ∃ u : Fin r → k, u ≠ 0 ∧ ∃ V : Submodule (IntegralGroupRing₂ Γ) (Fin r → M), (∀ v, v ∈ V ↔ ∑ i, u i • v i = 0) ∧
    ∃ x : 𝔅 →ₗ[IntegralGroupRing₂ Γ] 𝒲 ⧸ V.map j, (∀ c : C, x (d c) = Submodule.Quotient.mk (τ c)) ∧
      ∀ b, ∃ w, x b = Submodule.Quotient.mk w ∧ ϖ' w = ϖ b
def AlgebraicGreenbergWilesBound : Prop := ∀ (l : ℕ) (Γ : Type) [Group Γ] [Fintype Γ] (𝔅 Cb Kx : Type) [AddCommGroup 𝔅]
  [Module (IntegralGroupRing₂ Γ) 𝔅] [AddCommGroup Cb] [Module (IntegralGroupRing₂ Γ) Cb] [AddCommGroup Kx] [Module (IntegralGroupRing₂ Γ) Kx]
  (C : Submodule (IntegralGroupRing₂ Γ) Cb) (d : Cb →ₗ[IntegralGroupRing₂ Γ] 𝔅) (ι : Kx →ₗ[IntegralGroupRing₂ Γ] Cb) (M : Type) [AddCommGroup M]
  [Module (IntegralGroupRing₂ Γ) M] [Finite M] (H Ω I : Type) [Group H] [AddCommGroup Ω] [DistribMulAction H Ω]
  [Fintype I] (p : H →* Γ) (κ : Kx →+ Ω) (ψ : I → C →+ ZMod l) (L : I → AddSubgroup M),
  Tate l Γ C d ι → (∀ m : M, l • m = 0) → Function.Surjective p → Function.Injective κ →
  (∀ g a, κ (o (p g) • a) = g • κ a) → (∀ ω : Ω, (∀ g, p g = 1 → g • ω = ω) → ω ∈ κ.range) →
  (∀ a, ∃ ω : Ω, l • ω = κ a) → Nat.card {ω : Ω // l • ω = 0} = l →
  (∀ ω : Ω, l • ω = 0 → ω ∈ κ.range) →
  let Sel := {x : 𝔅 →ₗ[IntegralGroupRing₂ Γ] M | ∃ m : I → M, (∀ i, m i ∈ L i) ∧
    ∀ c : C, x (d c) = ∑ i, ∑ γ : Γ, (ψ i (o γ⁻¹ • c)).val • o γ • m i}
  Sel.Finite ∧ ∃ S : Finset (H → M →+ Ω),
    (∀ φ ∈ S, (∀ g h m, φ (g * h) m = φ g m + g • φ h (o (p g)⁻¹ • m)) ∧ (∀ g m, l • φ g m = 0) ∧
      ∀ m, ∃ (α : Ω) (a : Kx) (c : C) (y : Cb), l • α = κ a ∧ ι a = c - l • y ∧
        (∀ g, p g = 1 → φ g m = g • α - α) ∧ ∀ i, m ∈ L i → ψ i c = 0) ∧
    Sel.ncard ≤ (∏ i, Nat.card (L i)) * S.card
end T
end PolarisedDeformation.GreenbergWilesCohomology
end
end
section

open scoped Classical
noncomputable section
set_option linter.style.haveILetI false
namespace PolarisedDeformation.GreenbergWilesCohomology.TateCohomologyHigman
variable {Γ : Type} [Group Γ] [Fintype Γ]

def HigmanCriterion (S : Subgroup Γ) (Y : Type) [AddCommGroup Y] [Module (IntegralGroupRing₂ Γ) Y] : Prop :=
  ∃ θ : Y →+ Y, ∀ y, ∑ g : S, o (g : Γ) • θ (o (g : Γ)⁻¹ • y) = y
def H0 (S : Subgroup Γ) (Y : Type) [AddCommGroup Y] [Module (IntegralGroupRing₂ Γ) Y] : Prop :=
  ∀ a : Y, (∀ g ∈ S, o g • a = a) → ∃ b, a = GroupRingNormElement₂ S • b
def TateMinusOneVanishes₂ (S : Subgroup Γ) (Y : Type) [AddCommGroup Y] [Module (IntegralGroupRing₂ Γ) Y] : Prop :=
  ∀ a : Y, GroupRingNormElement₂ S • a = 0 → a ∈ AddSubgroup.closure {x | ∃ g ∈ S, ∃ b : Y, x = o g • b - b}

variable {Y U V W : Type} [AddCommGroup Y] [Module (IntegralGroupRing₂ Γ) Y] [AddCommGroup U] [Module (IntegralGroupRing₂ Γ) U]
  [AddCommGroup V] [Module (IntegralGroupRing₂ Γ) V] [AddCommGroup W] [Module (IntegralGroupRing₂ Γ) W]

omit [Fintype Γ] in
theorem oo (g h : Γ) (y : Y) : o g • o h • y = o (g * h) • y := by rw [map_mul, mul_smul]
omit [Fintype Γ] in
theorem o1 (y : Y) : o (1 : Γ) • y = y := by rw [map_one, one_smul]
omit [Fintype Γ] in
theorem sn (r : IntegralGroupRing₂ Γ) (n : ℕ) (y : Y) : r • n • y = n • r • y := smul_comm _ _ _

theorem nm_smul (S : Subgroup Γ) (y : Y) : GroupRingNormElement₂ S • y = ∑ g : S, o (g : Γ) • y := by
  rw [GroupRingNormElement₂, Finset.sum_smul]
  exact Finset.sum_subtype _ (by simp) (fun g => o g • y)

theorem normElement_smul_eq_sum_inv₂ (S : Subgroup Γ) (y : Y) : GroupRingNormElement₂ S • y = ∑ g : S, o (g : Γ)⁻¹ • y := by
  rw [nm_smul]
  exact (Equiv.sum_comp (Equiv.inv S) (fun g : S => o (g : Γ) • y)).symm

theorem of_smul_normElement_smul₂ {S : Subgroup Γ} {g : Γ} (hg : g ∈ S) (y : Y) : o g • GroupRingNormElement₂ S • y = GroupRingNormElement₂ S • y := by
  rw [nm_smul, Finset.smul_sum]
  simp_rw [oo]
  exact Equiv.sum_comp (Equiv.mulLeft (⟨g, hg⟩ : S)) (fun g : S => o (g : Γ) • y)

theorem normElement_smul_of_smul₂ {S : Subgroup Γ} {g : Γ} (hg : g ∈ S) (y : Y) : GroupRingNormElement₂ S • o g • y = GroupRingNormElement₂ S • y := by
  rw [nm_smul, nm_smul]
  simp_rw [oo]
  exact Equiv.sum_comp (Equiv.mulRight (⟨g, hg⟩ : S)) (fun g : S => o (g : Γ) • y)

theorem normElement_smul_of_fixed₂ {S : Subgroup Γ} {y : Y} (h : ∀ g ∈ S, o g • y = y) :
    GroupRingNormElement₂ S • y = Nat.card S • y := by
  rw [nm_smul, Finset.sum_congr rfl (fun (g : S) _ => h g g.2)]
  simp

theorem HigmanCriterion.h0 {S : Subgroup Γ} (h : HigmanCriterion S Y) : H0 S Y := by
  obtain ⟨θ, hθ⟩ := h
  intro a ha
  refine ⟨θ a, ?_⟩
  rw [nm_smul]
  conv_lhs => rw [← hθ a]
  exact Finset.sum_congr rfl fun g _ => by rw [ha _ (S.inv_mem g.2)]

theorem HigmanCriterion.hm {S : Subgroup Γ} (h : HigmanCriterion S Y) : TateMinusOneVanishes₂ S Y := by
  obtain ⟨θ, hθ⟩ := h
  intro a ha
  have : a = ∑ g : S, (o (g : Γ) • θ (o (g : Γ)⁻¹ • a) - θ (o (g : Γ)⁻¹ • a)) := by
    rw [Finset.sum_sub_distrib, hθ, ← map_sum, ← normElement_smul_eq_sum_inv₂, ha, map_zero, sub_zero]
  rw [this]
  exact AddSubgroup.sum_mem _ fun g _ => AddSubgroup.subset_closure ⟨g, g.2, _, rfl⟩

theorem sum_coset (S : Subgroup Γ) {B : Type} [AddCommMonoid B] (F : Γ → B) :
    ∑ g, F g = ∑ q : Γ ⧸ S, ∑ s : S, F (q.out * s) := by
  rw [← Fintype.sum_prod_type']
  symm
  refine Fintype.sum_bijective (fun x : (Γ ⧸ S) × S => x.1.out * x.2) ⟨?_, ?_⟩ _ _ fun _ => rfl
  · rintro ⟨q, s⟩ ⟨q', s'⟩ h
    have h1 : q = q' := by
      have := congrArg (QuotientGroup.mk (s := S)) h
      simpa using this
    subst h1
    simpa using h
  · intro g
    obtain ⟨s, hs⟩ := QuotientGroup.mk_out_eq_mul S g
    exact ⟨⟨(g : Γ ⧸ S), s⁻¹⟩, by simp [hs]⟩

theorem higmanCriterion_of_satisfiesHigman (h : SatisfiesHigmanCriterion Γ Y) (S : Subgroup Γ) : HigmanCriterion S Y := by
  obtain ⟨θ, hθ⟩ := h
  refine ⟨∑ q : Γ ⧸ S, (DistribSMul.toAddMonoidHom Y (o q.out⁻¹)).comp
    (θ.comp (DistribSMul.toAddMonoidHom Y (o q.out))), fun y => ?_⟩
  conv_rhs => rw [← hθ y, ← Equiv.sum_comp (Equiv.inv Γ), sum_coset S, Finset.sum_comm,
    ← Equiv.sum_comp (Equiv.inv S)]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp [Finset.smul_sum, oo]

theorem exists_inv {l n : ℕ} (hl : l.Prime) (hn : ¬ l ∣ n) (hY : ∀ y : Y, l • y = 0) :
    ∃ m : ℕ, ∀ y : Y, m • n • y = y := by
  obtain ⟨m, -, hm⟩ := Nat.exists_mul_mod_eq_one_of_coprime
    ((Nat.Prime.coprime_iff_not_dvd hl).2 hn).symm hl.one_lt
  refine ⟨m, fun y => ?_⟩
  rw [← mul_smul, mul_comm, ← Nat.div_add_mod (n * m) l, hm, add_smul, mul_smul, hY, one_smul,
    zero_add]

theorem satisfiesHigman_of_not_dvd_index {l : ℕ} (hl : l.Prime) {S : Subgroup Γ} (hS : ¬ l ∣ S.index)
    (hY : ∀ y : Y, l • y = 0) (h : HigmanCriterion S Y) : SatisfiesHigmanCriterion Γ Y := by
  obtain ⟨θ, hθ⟩ := h
  obtain ⟨m, hm⟩ := exists_inv hl hS hY
  refine ⟨m • θ, fun y => ?_⟩
  rw [sum_coset S]
  have : ∀ q : Γ ⧸ S, ∑ s : S, o (q.out * s) • (m • θ) (o (q.out * s)⁻¹ • y) = m • y := by
    intro q
    have := congrArg (fun z => m • o q.out • z) (hθ (o q.out⁻¹ • y))
    simp only [Finset.smul_sum, oo, mul_inv_cancel, o1] at this
    rw [← this]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [AddMonoidHom.smul_apply, sn, mul_inv_rev]
  simp_rw [this]
  rw [Finset.sum_const, Finset.card_univ, smul_comm, ← Nat.card_eq_fintype_card]
  exact hm y

theorem higmanCriterion_of_not_dvd_card₂ {l : ℕ} (hl : l.Prime) {S : Subgroup Γ} (hS : ¬ l ∣ Nat.card S)
    (hY : ∀ y : Y, l • y = 0) : HigmanCriterion S Y := by
  obtain ⟨m, hm⟩ := exists_inv hl hS hY
  refine ⟨m • AddMonoidHom.id Y, fun y => ?_⟩
  simp only [AddMonoidHom.smul_apply, AddMonoidHom.id_apply, sn, oo, mul_inv_cancel, o1]
  rw [Finset.sum_const, Finset.card_univ, smul_comm, ← Nat.card_eq_fintype_card]
  exact hm y

omit [Fintype Γ] in
theorem mem_lS_iff_exists_smul {l : ℕ} {y : Y} : y ∈ lS Γ l Y ↔ ∃ z, l • z = y := by
  simp [lS]

omit [Fintype Γ] in
theorem lq (l : ℕ) (y : Y ⧸ lS Γ l Y) : l • y = 0 := by
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  rw [← Submodule.mkQ_apply, ← map_nsmul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  exact mem_lS_iff_exists_smul.2 ⟨y, rfl⟩

theorem HigmanCriterion.h0l {S : Subgroup Γ} (h : HigmanCriterion S Y) (l : ℕ) (a : Y)
    (ha : ∀ g ∈ S, ∃ z, o g • a = a + l • z) : ∃ b z, a = GroupRingNormElement₂ S • b + l • z := by
  obtain ⟨θ, hθ⟩ := h
  choose z hz using ha
  refine ⟨θ a, ∑ g : S, o (g : Γ) • θ (z _ (S.inv_mem g.2)), ?_⟩
  rw [nm_smul, Finset.smul_sum, ← Finset.sum_add_distrib]
  conv_lhs => rw [← hθ a]
  exact Finset.sum_congr rfl fun g _ => by
    rw [hz _ (S.inv_mem g.2), map_add, smul_add, map_nsmul, sn]

theorem h0_quot {S : Subgroup Γ} (l : ℕ) (h : ∀ a : Y, (∀ g ∈ S, ∃ z, o g • a = a + l • z) →
    ∃ b z, a = GroupRingNormElement₂ S • b + l • z) : H0 S (Y ⧸ lS Γ l Y) := by
  intro a ha
  obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ a
  obtain ⟨b, z, e⟩ := h a fun g hg => by
    have := ha g hg
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.eq, mem_lS_iff_exists_smul] at this
    obtain ⟨z, hz⟩ := this
    exact ⟨z, by rw [hz]; abel⟩
  refine ⟨Submodule.Quotient.mk b, ?_⟩
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.eq, mem_lS_iff_exists_smul]
  exact ⟨z, by rw [e]; abel⟩

theorem h0_ker {S : Subgroup Γ} (j : V →ₗ[IntegralGroupRing₂ Γ] W) (hj : Function.Surjective j) (hV : H0 S V)
    (hW : TateMinusOneVanishes₂ S W) (v : V) (h0 : j v = 0) (hv : ∀ g ∈ S, o g • v = v) :
    ∃ u, j u = 0 ∧ v = GroupRingNormElement₂ S • u := by
  obtain ⟨b, rfl⟩ := hV v hv
  have key : ∀ w ∈ AddSubgroup.closure {x | ∃ g ∈ S, ∃ b : W, x = o g • b - b},
      ∃ c, j c = w ∧ GroupRingNormElement₂ S • c = 0 := by
    intro w hw
    induction hw using AddSubgroup.closure_induction with
    | mem x hx =>
      obtain ⟨g, hg, b, rfl⟩ := hx
      obtain ⟨c, rfl⟩ := hj b
      exact ⟨o g • c - c, by simp, by rw [smul_sub, normElement_smul_of_smul₂ hg, sub_self]⟩
    | zero => exact ⟨0, by simp, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨c, h1, h2⟩ := hx
      obtain ⟨d, h3, h4⟩ := hy
      exact ⟨c + d, by simp [h1, h3], by simp [h2, h4]⟩
    | neg x _ hx =>
      obtain ⟨c, h1, h2⟩ := hx
      exact ⟨-c, by simp [h1], by simp [h2]⟩
  obtain ⟨c, h1, h2⟩ := key _ (hW (j b) (by rw [← map_smul, h0]))
  exact ⟨b - c, by simp [h1], by rw [smul_sub, h2, sub_zero]⟩

theorem retr {l : ℕ} (hl : l.Prime) {A B : Type} [AddCommGroup A] [AddCommGroup B]
    (hB : ∀ b : B, l • b = 0) (i : A →+ B) (hi : Function.Injective i) :
    ∃ r : B →+ A, ∀ a, r (i a) = a := by
  haveI := Fact.mk hl
  haveI : NeZero l := ⟨hl.ne_zero⟩
  letI := AddCommGroup.zmodModule hB
  letI := AddCommGroup.zmodModule (G := A) (n := l) fun a => hi (by rw [map_nsmul, hB, map_zero])
  obtain ⟨r, hr⟩ := (i.toZModLinearMap l).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 hi)
  exact ⟨r.toAddMonoidHom, fun a => LinearMap.congr_fun hr a⟩

theorem sect {l : ℕ} (hl : l.Prime) {A B : Type} [AddCommGroup A] [AddCommGroup B]
    (hA : ∀ a : A, l • a = 0) (p : A →+ B) (hp : Function.Surjective p) :
    ∃ s : B →+ A, ∀ b, p (s b) = b := by
  haveI := Fact.mk hl
  haveI : NeZero l := ⟨hl.ne_zero⟩
  letI := AddCommGroup.zmodModule hA
  letI := AddCommGroup.zmodModule (G := B) (n := l) fun b => by
    obtain ⟨a, rfl⟩ := hp b
    rw [← map_nsmul, hA, map_zero]
  obtain ⟨r, hr⟩ := Module.projective_lifting_property (p.toZModLinearMap l) LinearMap.id hp
    (h := @Module.Projective.of_free _ _ _ _ _ (Module.Free.of_divisionRing (ZMod l) B))
  exact ⟨r.toAddMonoidHom, fun a => LinearMap.congr_fun hr a⟩

end PolarisedDeformation.GreenbergWilesCohomology.TateCohomologyHigman
end
end
section

open scoped Classical
noncomputable section
set_option linter.style.haveILetI false
namespace PolarisedDeformation.GreenbergWilesCohomology.TateCohomologyHigman

section
variable {l : ℕ} {P V : Type} [Group P] [Fintype P] [AddCommGroup V]

omit [Fintype P] in
theorem aa (a : P →* AddMonoid.End V) (g h : P) (v : V) : a g (a h v) = a (g * h) v := by
  rw [map_mul]; rfl
omit [Fintype P] in
theorem a1 (a : P →* AddMonoid.End V) (v : V) : a 1 v = v := by
  rw [map_one]; rfl

theorem fp (hl : l.Prime) (hP : IsPGroup l P) (a : P →* AddMonoid.End V) (S : AddSubgroup V)
    (hV : ∀ v : V, l • v = 0) (hS : ∀ g, ∀ v ∈ S, a g v ∈ S)
    (h0 : ∀ v ∈ S, (∀ g, a g v = v) → v = 0) (v : V) (hv : v ∈ S) : v = 0 := by
  by_contra hne
  haveI := Fact.mk hl
  let T : AddSubgroup V := AddSubgroup.closure (Set.range fun g => a g v)
  have hTS : T ≤ S := (AddSubgroup.closure_le _).2 (by rintro _ ⟨g, rfl⟩; exact hS g v hv)
  have hT : ∀ g, ∀ x ∈ T, a g x ∈ T := by
    intro g x hx
    have : T ≤ T.comap (a g : V →+ V) := (AddSubgroup.closure_le _).2 (by
      rintro _ ⟨h, rfl⟩
      exact AddSubgroup.subset_closure ⟨g * h, (aa a g h v).symm⟩)
    exact this hx
  haveI : Finite T := AddCommGroup.finite_of_fg_isAddTorsion T fun x =>
    isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨l, hl.pos, Subtype.ext (hV x)⟩
  letI : MulAction P T :=
    { smul := fun g x => ⟨a g x, hT g x x.2⟩
      one_smul := fun x => Subtype.ext (a1 a x)
      mul_smul := fun g h x => Subtype.ext (aa a g h x).symm }
  have hvT : v ∈ T := AddSubgroup.subset_closure ⟨1, a1 a v⟩
  have hd : l ∣ Nat.card T := by
    have h1 : addOrderOf (⟨v, hvT⟩ : T) = l :=
      addOrderOf_eq_prime (Subtype.ext (hV v)) fun h => hne (congrArg Subtype.val h)
    exact h1 ▸ addOrderOf_dvd_natCard _
  obtain ⟨b, hb, hb0⟩ := hP.exists_fixed_point_of_prime_dvd_card_of_fixed_point T hd
    (a := 0) fun g => Subtype.ext (map_zero (a g))
  exact hb0 (Subtype.ext (h0 b (hTS b.2) fun g => congrArg Subtype.val (hb g)).symm)

def FixedAddSubgroup₃ (a : P →* AddMonoid.End V) : AddSubgroup V where
  carrier := {v | ∀ g, a g v = v}
  add_mem' := fun hx hy g => by rw [map_add, hx g, hy g]
  zero_mem' := fun g => map_zero _
  neg_mem' := fun hx g => by rw [map_neg, hx g]

def shift (P W : Type) [Group P] [AddCommGroup W] : P →* AddMonoid.End (P → W) where
  toFun h := { toFun := fun c g => c (h⁻¹ * g), map_zero' := rfl, map_add' := fun _ _ => rfl }
  map_one' := by ext c g; show c (1⁻¹ * g) = c g; simp
  map_mul' := fun h k => by
    ext c g; show c ((h * k)⁻¹ * g) = c (k⁻¹ * (h⁻¹ * g)); rw [mul_inv_rev, mul_assoc]

theorem keyK (hl : l.Prime) (hP : IsPGroup l P) (a : P →* AddMonoid.End V)
    (hV : ∀ v : V, l • v = 0) (h0 : ∀ v, (∀ g, a g v = v) → ∃ b, v = ∑ g, a g b) :
    (∃ θ : V →+ V, ∀ y, ∑ g, a g (θ (a g⁻¹ y)) = y) ∧
      Nat.card V = Nat.card (FixedAddSubgroup₃ a) ^ Nat.card P := by
  let N : V →+ FixedAddSubgroup₃ a :=
    { toFun := fun v => ⟨∑ g, a g v, fun h => by
        rw [map_sum]
        exact (Finset.sum_congr rfl fun g _ => aa a h g v).trans
          (Equiv.sum_comp (Equiv.mulLeft h) fun g => a g v)⟩
      map_zero' := Subtype.ext (by simp)
      map_add' := fun c d => Subtype.ext (by simp [Finset.sum_add_distrib]) }
  have hN : ∀ v, (N v : V) = ∑ g, a g v := fun v => rfl
  obtain ⟨σ, hσ⟩ := sect hl hV N fun w => by
    obtain ⟨b, hb⟩ := h0 w w.2
    exact ⟨b, Subtype.ext (by rw [hN, ← hb])⟩
  let Φ : (P → FixedAddSubgroup₃ a) →+ V :=
    { toFun := fun c => ∑ g, a g (σ (c g))
      map_zero' := by simp
      map_add' := fun c d => by simp [Finset.sum_add_distrib] }
  have hΦ : ∀ c, Φ c = ∑ g, a g (σ (c g)) := fun _ => rfl
  have hΦe : ∀ h c, Φ (shift P _ h c) = a h (Φ c) := by
    intro h c
    rw [hΦ, hΦ, map_sum, ← Equiv.sum_comp (Equiv.mulLeft h)]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [aa]
    show a (h * g) (σ (c (h⁻¹ * (h * g)))) = _
    rw [inv_mul_cancel_left]
  have hΦc : ∀ w : FixedAddSubgroup₃ a, Φ (fun _ => w) = w := fun w => by rw [hΦ, ← hN, hσ]
  have hinj : Function.Injective Φ := by
    rw [injective_iff_map_eq_zero]
    intro c hc
    refine fp hl hP (shift P _) Φ.ker (fun c => funext fun g => Subtype.ext (hV _))
      (fun g c hc => by rw [AddMonoidHom.mem_ker] at hc ⊢; rw [hΦe, hc, map_zero])
      (fun c hc hfix => ?_) c hc
    have h1 : c = fun _ => c 1 := funext fun g => by
      have := congrFun (hfix g) g
      rw [← this]
      show c (g⁻¹ * g) = _
      rw [inv_mul_cancel]
    rw [AddMonoidHom.mem_ker, h1, hΦc] at hc
    rw [h1, show c 1 = 0 from Subtype.ext hc]; rfl
  obtain ⟨r, hr⟩ := retr hl hV Φ hinj
  let Ψ : V →+ (P → FixedAddSubgroup₃ a) :=
    { toFun := fun y g => r (a g⁻¹ y) 1
      map_zero' := by ext; simp
      map_add' := fun c d => by ext; simp }
  have hΨ : ∀ y g, Ψ y g = r (a g⁻¹ y) 1 := fun _ _ => rfl
  have hΨΦ : ∀ c, Ψ (Φ c) = c := fun c => funext fun g => by
    rw [hΨ, ← hΦe, hr]
    show c (g⁻¹⁻¹ * 1) = _
    simp
  have hinj' : Function.Injective Ψ := by
    rw [injective_iff_map_eq_zero]
    intro c hc
    refine fp hl hP a Ψ.ker hV (fun h y hy => ?_) (fun y hy hfix => ?_) c hc
    · rw [AddMonoidHom.mem_ker] at hy ⊢
      funext g
      have := congrFun hy (h⁻¹ * g)
      rw [hΨ, mul_inv_rev, inv_inv] at this
      rw [hΨ, aa, this]; rfl
    · have h1 := hΦc ⟨y, hfix⟩
      have h2 := hΨΦ fun _ => ⟨y, hfix⟩
      rw [h1, show Ψ y = 0 from hy] at h2
      exact (congrArg Subtype.val (congrFun h2 1)).symm
  have hΦΨ : ∀ y, Φ (Ψ y) = y := fun y => hinj' (hΨΦ _)
  refine ⟨⟨σ.comp ((Pi.evalAddMonoidHom _ 1).comp r), hΦΨ⟩, ?_⟩
  rw [← Nat.card_fun]
  exact (Nat.card_eq_of_bijective Φ ⟨hinj, fun y => ⟨_, hΦΨ y⟩⟩).symm
end

variable {Γ : Type} [Group Γ] [Fintype Γ] {Y : Type} [AddCommGroup Y] [Module (IntegralGroupRing₂ Γ) Y]

def act (S : Subgroup Γ) (Y : Type) [AddCommGroup Y] [Module (IntegralGroupRing₂ Γ) Y] : S →* AddMonoid.End Y where
  toFun g := DistribSMul.toAddMonoidHom Y (o (g : Γ))
  map_one' := by ext y; exact o1 y
  map_mul' := fun g h => by ext y; exact (oo _ _ y).symm

theorem H0.higmanCriterion_of_isPGroup₂ {l : ℕ} (hl : l.Prime) {S : Subgroup Γ} (hS : IsPGroup l S)
    (hY : ∀ y : Y, l • y = 0) (h : H0 S Y) : HigmanCriterion S Y :=
  (keyK hl hS (act S Y) hY fun v hv => by
    obtain ⟨b, hb⟩ := h v fun g hg => hv ⟨g, hg⟩
    exact ⟨b, by rw [hb, nm_smul]; rfl⟩).1

end PolarisedDeformation.GreenbergWilesCohomology.TateCohomologyHigman
end
end
section

open scoped Classical
noncomputable section
set_option linter.style.haveILetI false
namespace PolarisedDeformation.GreenbergWilesCohomology
namespace TateCohomologyHigman
variable {Γ : Type} [Group Γ] [Fintype Γ]

theorem satisfiesHigman_groupRing : SatisfiesHigmanCriterion Γ (IntegralGroupRing₂ Γ) := by
  refine ⟨{ toFun := fun x => MonoidAlgebra.single 1 (x.coeff 1)
            map_zero' := by simp
            map_add' := fun x y => by simp [MonoidAlgebra.single_add] }, fun y => ?_⟩
  ext h
  simp [o, MonoidAlgebra.single_mul_single, Finsupp.single_apply]

theorem satisfiesHigman_pi_groupRing (I : Type) : SatisfiesHigmanCriterion Γ (I → IntegralGroupRing₂ Γ) := by
  obtain ⟨θ, hθ⟩ := satisfiesHigman_groupRing (Γ := Γ)
  refine ⟨θ.compLeft I, fun y => funext fun i => ?_⟩
  rw [Finset.sum_apply]
  exact hθ (y i)

theorem satisfiesHigman_finsupp_groupRing (I : Type) : SatisfiesHigmanCriterion Γ (I →₀ IntegralGroupRing₂ Γ) := by
  obtain ⟨θ, hθ⟩ := satisfiesHigman_groupRing (Γ := Γ)
  refine ⟨Finsupp.mapRange.addMonoidHom θ, fun y => Finsupp.ext fun i => ?_⟩
  rw [Finsupp.finsetSum_apply]
  exact hθ (y i)

omit [Fintype Γ] in
theorem groupRing_eq_zero_of_nsmul_eq_zero {l : ℕ} (hl : l ≠ 0) (x : IntegralGroupRing₂ Γ) (h : l • x = 0) : x = 0 := by
  ext g
  have : (l • x).coeff g = 0 := by rw [h]; rfl
  rw [MonoidAlgebra.coeff_smul] at this
  simpa [hl] using this

variable {F X Y A B R P₀ : Type} [AddCommGroup F] [Module (IntegralGroupRing₂ Γ) F] [AddCommGroup X]
  [Module (IntegralGroupRing₂ Γ) X] [AddCommGroup Y] [Module (IntegralGroupRing₂ Γ) Y] [AddCommGroup A] [Module (IntegralGroupRing₂ Γ) A]
  [AddCommGroup B] [Module (IntegralGroupRing₂ Γ) B] [AddCommGroup R] [Module (IntegralGroupRing₂ Γ) R]
  [AddCommGroup P₀] [Module (IntegralGroupRing₂ Γ) P₀]

theorem h0_ker_quotient_lS {S : Subgroup Γ} {l : ℕ} (hF : HigmanCriterion S F) (tf : ∀ x : F, l • x = 0 → x = 0)
    (q : F →ₗ[IntegralGroupRing₂ Γ] X) (hq : Function.Surjective q) (hX : TateCohomologyVanishes₂ S X) :
    H0 S (LinearMap.ker q ⧸ lS Γ l (LinearMap.ker q)) := by
  refine h0_quot l fun r hr => ?_
  obtain ⟨b, φ, e⟩ := hF.h0l l (r : F) fun g hg => by
    obtain ⟨z, hz⟩ := hr g hg
    exact ⟨z, congrArg Subtype.val hz⟩
  obtain ⟨x, hx⟩ := hX.1 (q φ) fun g hg => by
    obtain ⟨z, hz⟩ := hr g hg
    have h1 : o g • (r : F) = r + l • (z : F) := congrArg Subtype.val hz
    rw [e, smul_add, of_smul_normElement_smul₂ hg, sn, add_assoc, add_right_inj, ← smul_add] at h1
    have h2 := tf (o g • φ - (φ + z)) (by rw [smul_sub, h1, sub_self])
    rw [← map_smul, sub_eq_zero.1 h2, map_add, show q z = 0 from z.2, add_zero]
  obtain ⟨φ', rfl⟩ := hq x
  have h3 : q (φ - GroupRingNormElement₂ S • φ') = 0 := by rw [map_sub, map_smul, hx, sub_self]
  have h4 : (r : F) - l • (φ - GroupRingNormElement₂ S • φ') = GroupRingNormElement₂ S • (b + l • φ') := by
    rw [e, smul_add, sn, smul_sub]; abel
  obtain ⟨u, hu, hu'⟩ := h0_ker q hq hF.h0 hX.2 (GroupRingNormElement₂ S • (b + l • φ'))
    (by rw [← h4, map_sub, map_nsmul, h3, show q r = 0 from r.2]; simp) fun g hg => of_smul_normElement_smul₂ hg _
  refine ⟨⟨u, hu⟩, ⟨_, h3⟩, Subtype.ext ?_⟩
  show (r : F) = GroupRingNormElement₂ S • u + l • (φ - GroupRingNormElement₂ S • φ')
  rw [← hu', ← h4]; abel

def mq (l : ℕ) (f : X →ₗ[IntegralGroupRing₂ Γ] Y) : (X ⧸ lS Γ l X) →ₗ[IntegralGroupRing₂ Γ] (Y ⧸ lS Γ l Y) :=
  (lS Γ l X).mapQ (lS Γ l Y) f fun x hx => by
    obtain ⟨z, rfl⟩ := mem_lS_iff_exists_smul.1 hx
    exact mem_lS_iff_exists_smul.2 ⟨f z, (map_nsmul _ _ _).symm⟩

omit [Fintype Γ] in
theorem modEllMap_mk (l : ℕ) (f : X →ₗ[IntegralGroupRing₂ Γ] Y) (x : X) :
    mq l f (Submodule.Quotient.mk x) = Submodule.Quotient.mk (f x) := rfl

omit [Fintype Γ] in
theorem mk_eq_mk_iff_exists_smul_eq_sub {l : ℕ} {x y : X} : (Submodule.Quotient.mk x : X ⧸ lS Γ l X) = Submodule.Quotient.mk y ↔
    ∃ z, l • z = x - y := by rw [Submodule.Quotient.eq, mem_lS_iff_exists_smul]

omit [Fintype Γ] in
theorem mem_S1 {l : ℕ} {π : P₀ →ₗ[IntegralGroupRing₂ Γ] A} {x : P₀ × A} : x ∈ S1 l π ↔ π x.1 = l • x.2 := by
  simp [S1, sub_eq_zero]

omit [Fintype Γ] in
theorem quotient_mk_eq_iff_exists_smul {l : ℕ} {π : P₀ →ₗ[IntegralGroupRing₂ Γ] A} {x y : S1 l π} :
    (Submodule.Quotient.mk x : P1 l π) = Submodule.Quotient.mk y ↔
    ∃ p, l • p = x.1.1 - y.1.1 ∧ π p = x.1.2 - y.1.2 := by
  rw [Submodule.Quotient.eq]
  simp [Prod.ext_iff]

omit [Fintype Γ] in
theorem p1l {l : ℕ} {π : P₀ →ₗ[IntegralGroupRing₂ Γ] A} (x : P1 l π) : l • x = 0 := by
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rw [← Submodule.mkQ_apply, ← map_nsmul, Submodule.mkQ_apply, ← Submodule.Quotient.mk_zero, quotient_mk_eq_iff_exists_smul]
  exact ⟨x.1.1, by simp, by simp [mem_S1.1 x.2]⟩

theorem h0_prod {S : Subgroup Γ} (h : H0 S X) (h' : H0 S Y) : H0 S (X × Y) := by
  intro a ha
  obtain ⟨b, hb⟩ := h a.1 fun g hg => congrArg Prod.fst (ha g hg)
  obtain ⟨c, hc⟩ := h' a.2 fun g hg => congrArg Prod.snd (ha g hg)
  exact ⟨(b, c), Prod.ext hb hc⟩

theorem h0_p1 {S : Subgroup Γ} {l : ℕ} (i : R →ₗ[IntegralGroupRing₂ Γ] B) (q : B →ₗ[IntegralGroupRing₂ Γ] A)
    (hi : Function.Injective i) (hq : Function.Surjective q) (ex : Function.Exact i q)
    (tf : ∀ x : B, l • x = 0 → x = 0) (hR : H0 S (R ⧸ lS Γ l R)) (hB : TateMinusOneVanishes₂ S (B ⧸ lS Γ l B))
    (hP : HigmanCriterion S P₀) (ι : P₀ →ₗ[IntegralGroupRing₂ Γ] B) (π : P₀ →ₗ[IntegralGroupRing₂ Γ] A) (hπ : ∀ p, q (ι p) = π p)
    (hs : ∀ a, ∃ p b, a = π p + l • b) : H0 S (P1 l π) := by
  let j := (mq l ι).coprod (-mq l i)
  have hj : ∀ p r, j (Submodule.Quotient.mk p, Submodule.Quotient.mk r) =
      Submodule.Quotient.mk (ι p - i r) := fun p r => by
    rw [Submodule.Quotient.mk_sub, sub_eq_add_neg]; rfl
  have hqi : ∀ r, q (i r) = 0 := ex.apply_apply_eq_zero
  have js : Function.Surjective j := by
    intro b
    obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ b
    obtain ⟨p, a, e⟩ := hs (q b)
    obtain ⟨b', rfl⟩ := hq a
    obtain ⟨r, hr⟩ := (ex (ι p + l • b' - b)).1 (by simp [hπ, e])
    exact ⟨(Submodule.Quotient.mk p, Submodule.Quotient.mk r), by
      rw [hj, mk_eq_mk_iff_exists_smul_eq_sub]; exact ⟨-b', by rw [hr, smul_neg]; abel⟩⟩
  intro x hx
  obtain ⟨⟨⟨p, a⟩, hpa⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  obtain ⟨b, rfl⟩ := hq a
  have hpa' : π p = l • q b := mem_S1.1 hpa
  obtain ⟨r, hr⟩ := (ex (ι p - l • b)).1 (by simp [hπ, hpa'])
  obtain ⟨⟨p', r'⟩, hu, hu'⟩ := h0_ker j js (h0_prod (h0_quot l (hP.h0l l)) hR) hB
    (Submodule.Quotient.mk p, Submodule.Quotient.mk r)
    (by rw [hj, ← Submodule.Quotient.mk_zero, mk_eq_mk_iff_exists_smul_eq_sub]; exact ⟨b, by rw [hr]; abel⟩) fun g hg => by
      have := hx g hg
      rw [← Submodule.Quotient.mk_smul, quotient_mk_eq_iff_exists_smul] at this
      obtain ⟨p0, h1, h2⟩ := this
      have h1 : l • p0 = o g • p - p := h1
      have h2 : π p0 = o g • q b - q b := h2
      obtain ⟨r0, h0⟩ := (ex (ι p0 - (o g • b - b))).1 (by simp [hπ, h2])
      refine Prod.ext (mk_eq_mk_iff_exists_smul_eq_sub.2 ⟨p0, h1⟩) (mk_eq_mk_iff_exists_smul_eq_sub.2 ⟨r0, hi ?_⟩)
      rw [map_nsmul, h0, map_sub, map_smul, hr, smul_sub, ← map_nsmul, h1, map_sub, map_smul,
        smul_sub, smul_sub, sn]
      abel
  obtain ⟨p', rfl⟩ := Submodule.Quotient.mk_surjective _ p'
  obtain ⟨r', rfl⟩ := Submodule.Quotient.mk_surjective _ r'
  rw [hj, ← Submodule.Quotient.mk_zero, mk_eq_mk_iff_exists_smul_eq_sub, sub_zero] at hu
  obtain ⟨b1, hb1⟩ := hu
  obtain ⟨p2, hp2⟩ := (mk_eq_mk_iff_exists_smul_eq_sub (x := p) (y := GroupRingNormElement₂ S • p')).1 (congrArg Prod.fst hu')
  obtain ⟨r2, hr2⟩ := (mk_eq_mk_iff_exists_smul_eq_sub (x := r) (y := GroupRingNormElement₂ S • r')).1 (congrArg Prod.snd hu')
  refine ⟨Submodule.Quotient.mk ⟨(p', q b1), mem_S1.2 ?_⟩, ?_⟩
  · show π p' = l • q b1
    rw [← map_nsmul, hb1, map_sub, hqi, hπ, sub_zero]
  rw [← Submodule.Quotient.mk_smul, quotient_mk_eq_iff_exists_smul]
  refine ⟨p2, hp2, ?_⟩
  show π p2 = q b - GroupRingNormElement₂ S • q b1
  have := tf ((b - GroupRingNormElement₂ S • b1) - (ι p2 - i r2)) (by
    rw [smul_sub, smul_sub, smul_sub, ← sn, hb1, ← map_nsmul, ← map_nsmul, hp2, hr2, map_sub,
      map_sub, hr, map_smul, map_smul, smul_sub]
    abel)
  rw [← map_smul, ← map_sub, sub_eq_zero.1 this, map_sub, hqi, hπ, sub_zero]

end TateCohomologyHigman
open TateCohomologyHigman

theorem pDker : T.NakayamaRimKernel := by
  intro l Γ _ _ P X Y _ _ _ _ f hl hf hX hY n π hπ
  haveI := Fact.mk hl
  let q : (X →₀ IntegralGroupRing₂ Γ) →ₗ[IntegralGroupRing₂ Γ] X := Finsupp.linearCombination (IntegralGroupRing₂ Γ) id
  have hq : Function.Surjective q := Finsupp.linearCombination_surjective _ Function.surjective_id
  have hF := higmanCriterion_of_satisfiesHigman (satisfiesHigman_finsupp_groupRing (Γ := Γ) X) P
  have tf : ∀ x : X →₀ IntegralGroupRing₂ Γ, l • x = 0 → x = 0 := fun x hx =>
    Finsupp.ext fun i => groupRing_eq_zero_of_nsmul_eq_zero hl.ne_zero _ (congrArg (fun z : X →₀ IntegralGroupRing₂ Γ => z i) hx)
  have hR := h0_ker_quotient_lS hF tf q hq hX
  have hB := (h0_ker_quotient_lS hF tf (f ∘ₗ q) (hf.comp hq) hY).higmanCriterion_of_isPGroup₂ hl P.isPGroup' (lq l)
  let i : LinearMap.ker q →ₗ[IntegralGroupRing₂ Γ] LinearMap.ker (f ∘ₗ q) :=
    Submodule.inclusion (LinearMap.ker_le_ker_comp q f)
  let q' : LinearMap.ker (f ∘ₗ q) →ₗ[IntegralGroupRing₂ Γ] LinearMap.ker f :=
    q.restrict fun x hx => hx
  have hq' : Function.Surjective q' := fun a => by
    obtain ⟨x, hx⟩ := hq a
    exact ⟨⟨x, by show f (q x) = 0; rw [hx]; exact a.2⟩, Subtype.ext hx⟩
  obtain ⟨ι, hι⟩ := Module.projective_lifting_property q' π hq'
  refine satisfiesHigman_of_not_dvd_index hl (S := P) P.not_dvd_index p1l (H0.higmanCriterion_of_isPGroup₂ hl P.isPGroup' p1l ?_)
  refine h0_p1 i q' (Submodule.inclusion_injective _) hq' (fun b => ⟨fun hb => ?_, ?_⟩)
    (fun x hx => Subtype.ext (tf _ (congrArg Subtype.val hx))) hR hB.hm
    (higmanCriterion_of_satisfiesHigman (satisfiesHigman_pi_groupRing _) _) ι π (LinearMap.congr_fun hι) hπ
  · exact ⟨⟨b, congrArg Subtype.val hb⟩, rfl⟩
  · rintro ⟨r, rfl⟩
    exact Subtype.ext r.2

end PolarisedDeformation.GreenbergWilesCohomology
end
end
section

open scoped Classical
open Function
noncomputable section
set_option linter.style.haveILetI false
namespace PolarisedDeformation.GreenbergWilesCohomology.TateCohomologyHigman

theorem card_mid {V W : Type} [AddCommGroup V] [AddCommGroup W] (g : V →+ W) :
    Nat.card V = Nat.card g.range * Nat.card g.ker := by
  rw [AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup g.ker,
    Nat.card_congr (QuotientAddGroup.quotientKerEquivRange g).toEquiv]

theorem fin_mid {U V W : Type} [AddCommGroup U] [AddCommGroup V] [AddCommGroup W] (f : U →+ V)
    (g : V →+ W) (h : Exact f g) [Finite U] [Finite W] : Finite V := by
  haveI : Finite g.ker := Finite.of_surjective
    (fun u => (⟨f u, h.apply_apply_eq_zero u⟩ : g.ker)) fun x => by
      obtain ⟨u, hu⟩ := (h x).1 x.2
      exact ⟨u, Subtype.ext hu⟩
  apply Nat.finite_of_card_ne_zero
  rw [card_mid g]
  exact mul_ne_zero Nat.card_pos.ne' Nat.card_pos.ne'

theorem card_eq_mul_of_shortExact₃ {U V W : Type} [AddCommGroup U] [AddCommGroup V] [AddCommGroup W] (f : U →+ V)
    (g : V →+ W) (hf : Injective f) (h : Exact f g) (hg : Surjective g) :
    Nat.card V = Nat.card U * Nat.card W := by
  rw [card_mid g, AddMonoidHom.range_eq_top.2 hg, AddSubgroup.card_top, h.addMonoidHom_ker_eq,
    mul_comm, ← Nat.card_congr (AddMonoidHom.ofInjective hf).toEquiv]

variable {Γ : Type} [Group Γ]

abbrev ModuleIntegerInvariant (Γ : Type) [Group Γ] : Type 1 := ∀ (Y : Type) [AddCommGroup Y] [Module (IntegralGroupRing₂ Γ) Y], ℤ

def IsAdditiveOnExact (l : ℕ) (d : ModuleIntegerInvariant Γ) : Prop :=
  ∀ (X Y Z : Type) [AddCommGroup X] [Module (IntegralGroupRing₂ Γ) X] [AddCommGroup Y] [Module (IntegralGroupRing₂ Γ) Y]
    [AddCommGroup Z] [Module (IntegralGroupRing₂ Γ) Z] (f : X →ₗ[IntegralGroupRing₂ Γ] Y) (g : Y →ₗ[IntegralGroupRing₂ Γ] Z), Finite Y →
    (∀ y : Y, l • y = 0) → Injective f → Exact f g → Surjective g → d Y = d X + d Z

def tS (Γ : Type) [Group Γ] (l : ℕ) (A : Type) [AddCommGroup A] [Module (IntegralGroupRing₂ Γ) A] :
    Submodule (IntegralGroupRing₂ Γ) A := LinearMap.ker (l • (LinearMap.id : A →ₗ[IntegralGroupRing₂ Γ] A))

variable {l : ℕ} {d : ModuleIntegerInvariant Γ} {X Y Z : Type} [AddCommGroup X] [Module (IntegralGroupRing₂ Γ) X] [AddCommGroup Y]
  [Module (IntegralGroupRing₂ Γ) Y] [AddCommGroup Z] [Module (IntegralGroupRing₂ Γ) Z]

theorem mem_tS_iff_smul_eq_zero {y : Y} : y ∈ tS Γ l Y ↔ l • y = 0 := by simp [tS]
theorem lt (y : tS Γ l Y) : l • y = 0 := Subtype.ext (mem_tS_iff_smul_eq_zero.1 y.2)

theorem IsAdditiveOnExact.sub (h : IsAdditiveOnExact l d) (Y : Type) [AddCommGroup Y] [Module (IntegralGroupRing₂ Γ) Y] [Subsingleton Y] :
    d Y = 0 := by
  have := h Y Y Y LinearMap.id LinearMap.id inferInstance (fun _ => Subsingleton.elim _ _)
    injective_id (fun y => ⟨fun _ => ⟨y, rfl⟩, fun _ => Subsingleton.elim _ _⟩) surjective_id
  omega

theorem IsAdditiveOnExact.iso (h : IsAdditiveOnExact l d) (f : X →ₗ[IntegralGroupRing₂ Γ] Y) (hf : Bijective f) [Finite Y]
    (hY : ∀ y : Y, l • y = 0) : d X = d Y := by
  have := h X Y PUnit f 0 inferInstance hY hf.1 (fun y => ⟨fun _ => hf.2 y, fun _ => rfl⟩)
    fun _ => ⟨0, rfl⟩
  rw [this, h.sub PUnit, add_zero]

theorem IsAdditiveOnExact.mid (h : IsAdditiveOnExact l d) (f : X →ₗ[IntegralGroupRing₂ Γ] Y) (g : Y →ₗ[IntegralGroupRing₂ Γ] Z) (e : Exact f g) [Finite Y]
    (hY : ∀ y : Y, l • y = 0) : d Y = d (LinearMap.range f) + d (LinearMap.range g) :=
  h _ _ _ (LinearMap.range f).subtype g.rangeRestrict inferInstance hY Subtype.val_injective
    (fun y => ⟨fun hy => ⟨⟨y, (e y).1 (congrArg Subtype.val hy)⟩, rfl⟩,
      by rintro ⟨⟨_, x, rfl⟩, rfl⟩; exact Subtype.ext (e.apply_apply_eq_zero x)⟩)
    g.surjective_rangeRestrict

theorem IsAdditiveOnExact.additive_range_of_injective (h : IsAdditiveOnExact l d) (f : X →ₗ[IntegralGroupRing₂ Γ] Y) (hf : Injective f) [Finite Y]
    (hY : ∀ y : Y, l • y = 0) : d (LinearMap.range f) = d X :=
  (h.iso f.rangeRestrict ⟨fun _ _ e => hf (congrArg Subtype.val e), f.surjective_rangeRestrict⟩
    fun y => Subtype.ext (hY y)).symm

theorem IsAdditiveOnExact.additive_range_of_surjective (h : IsAdditiveOnExact l d) (f : X →ₗ[IntegralGroupRing₂ Γ] Y) (hf : Surjective f) [Finite Y]
    (hY : ∀ y : Y, l • y = 0) : d (LinearMap.range f) = d Y :=
  h.iso (LinearMap.range f).subtype ⟨Subtype.val_injective, fun y => ⟨⟨y, hf y⟩, rfl⟩⟩ hY

def mt' (l : ℕ) (f : X →ₗ[IntegralGroupRing₂ Γ] Y) : tS Γ l X →ₗ[IntegralGroupRing₂ Γ] tS Γ l Y :=
  f.restrict fun x hx => mem_tS_iff_smul_eq_zero.2 (by rw [← map_nsmul, mem_tS_iff_smul_eq_zero.1 hx, map_zero])

theorem factor (p : X →ₗ[IntegralGroupRing₂ Γ] Y) (m : X →ₗ[IntegralGroupRing₂ Γ] Z) (hp : Surjective p)
    (h : ∀ x, p x = 0 → m x = 0) : ∃ δ : Y →ₗ[IntegralGroupRing₂ Γ] Z, ∀ x, δ (p x) = m x :=
  ⟨(LinearMap.ker p).liftQ m h ∘ₗ (p.quotKerEquivOfSurjective hp).symm.toLinearMap, fun x => by
    simp; rfl⟩

theorem snake (l : ℕ) (f : X →ₗ[IntegralGroupRing₂ Γ] Y) (g : Y →ₗ[IntegralGroupRing₂ Γ] Z) (hf : Injective f) (e : Exact f g)
    (hg : Surjective g) : ∃ δ : tS Γ l Z →ₗ[IntegralGroupRing₂ Γ] X ⧸ lS Γ l X,
      Injective (mt' l f) ∧ Exact (mt' l f) (mt' l g) ∧ Exact (mt' l g) δ ∧ Exact δ (mq l f) ∧
      Exact (mq l f) (mq l g) ∧ Surjective (mq l g) := by
  let W : Submodule (IntegralGroupRing₂ Γ) (Y × X) :=
    LinearMap.ker (l • LinearMap.fst _ Y X - f ∘ₗ LinearMap.snd _ Y X)
  have hW : ∀ w : Y × X, w ∈ W ↔ l • w.1 = f w.2 := fun w => by simp [W, sub_eq_zero]
  have gf := e.apply_apply_eq_zero
  let p : W →ₗ[IntegralGroupRing₂ Γ] tS Γ l Z := (g ∘ₗ LinearMap.fst _ Y X ∘ₗ W.subtype).codRestrict _ fun w =>
    mem_tS_iff_smul_eq_zero.2 (by
      show l • g w.1.1 = 0
      rw [← map_nsmul, (hW _).1 w.2, gf])
  have hp : Surjective p := by
    rintro ⟨z, hz⟩
    obtain ⟨y, rfl⟩ := hg z
    obtain ⟨x, hx⟩ := (e (l • y)).1 (by rw [map_nsmul, mem_tS_iff_smul_eq_zero.1 hz])
    exact ⟨⟨(y, x), (hW _).2 hx.symm⟩, rfl⟩
  obtain ⟨δ, hδ⟩ := factor p ((lS Γ l X).mkQ ∘ₗ LinearMap.snd _ Y X ∘ₗ W.subtype) hp (by
    rintro ⟨⟨y, x⟩, hw⟩ h
    obtain ⟨x', rfl⟩ := (e y).1 (congrArg Subtype.val h)
    exact (Submodule.Quotient.mk_eq_zero _).2 (mem_lS_iff_exists_smul.2 ⟨x', hf (by
      rw [map_nsmul]; exact (hW _).1 hw)⟩))
  have hδ' : ∀ w : W, δ (p w) = Submodule.Quotient.mk w.1.2 := hδ
  refine ⟨δ, fun a b h => Subtype.ext (hf (congrArg Subtype.val h)), fun y => ⟨fun h => ?_, ?_⟩,
    fun z => ⟨fun h => ?_, ?_⟩, fun x => ⟨fun h => ?_, ?_⟩, fun y => ⟨fun h => ?_, ?_⟩, fun z => ?_⟩
  · obtain ⟨x, hx⟩ := (e y).1 (congrArg Subtype.val h)
    exact ⟨⟨x, mem_tS_iff_smul_eq_zero.2 (hf (by rw [map_nsmul, hx, mem_tS_iff_smul_eq_zero.1 y.2, map_zero]))⟩, Subtype.ext hx⟩
  · rintro ⟨x, rfl⟩
    exact Subtype.ext (gf x)
  · obtain ⟨⟨⟨y, x⟩, hw⟩, rfl⟩ := hp z
    rw [hδ', Submodule.Quotient.mk_eq_zero, mem_lS_iff_exists_smul] at h
    obtain ⟨x', hx'⟩ := h
    have hx' : l • x' = x := hx'
    have hw' : l • y = f x := (hW _).1 hw
    refine ⟨⟨y - f x', mem_tS_iff_smul_eq_zero.2 (by rw [smul_sub, ← map_nsmul, hx', hw', sub_self])⟩,
      Subtype.ext ?_⟩
    show g (y - f x') = g y
    rw [map_sub, gf, sub_zero]
  · rintro ⟨y, rfl⟩
    exact hδ' ⟨(y, 0), (hW _).2 (by simpa using mem_tS_iff_smul_eq_zero.1 y.2)⟩
  · obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    rw [modEllMap_mk, Submodule.Quotient.mk_eq_zero, mem_lS_iff_exists_smul] at h
    obtain ⟨y, hy⟩ := h
    exact ⟨_, hδ' ⟨(y, x), (hW _).2 hy⟩⟩
  · rintro ⟨z, rfl⟩
    obtain ⟨w, rfl⟩ := hp z
    rw [hδ', modEllMap_mk, Submodule.Quotient.mk_eq_zero, mem_lS_iff_exists_smul]
    exact ⟨_, (hW _).1 w.2⟩
  · obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    rw [modEllMap_mk, Submodule.Quotient.mk_eq_zero, mem_lS_iff_exists_smul] at h
    obtain ⟨z, hz⟩ := h
    obtain ⟨y', rfl⟩ := hg z
    obtain ⟨x, hx⟩ := (e (y - l • y')).1 (by rw [map_sub, map_nsmul, hz, sub_self])
    exact ⟨Submodule.Quotient.mk x, by rw [modEllMap_mk, mk_eq_mk_iff_exists_smul_eq_sub, hx]; exact ⟨-y', by rw [smul_neg]; abel⟩⟩
  · rintro ⟨x, rfl⟩
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    rw [modEllMap_mk, modEllMap_mk, gf]; rfl
  · obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ z
    obtain ⟨y, rfl⟩ := hg z
    exact ⟨Submodule.Quotient.mk y, rfl⟩

def HasFiniteEllQuotientAndTorsion (Γ : Type) [Group Γ] (l : ℕ) (A : Type) [AddCommGroup A] [Module (IntegralGroupRing₂ Γ) A] : Prop :=
  Finite (A ⧸ lS Γ l A) ∧ Finite (tS Γ l A)
def hh (l : ℕ) (d : ModuleIntegerInvariant Γ) : ModuleIntegerInvariant Γ := fun A _ _ => d (A ⧸ lS Γ l A) - d (tS Γ l A)

theorem HasFiniteEllQuotientAndTorsion.mid (f : X →ₗ[IntegralGroupRing₂ Γ] Y) (g : Y →ₗ[IntegralGroupRing₂ Γ] Z) (hf : Injective f)
    (e : Exact f g) (hg : Surjective g) (hX : HasFiniteEllQuotientAndTorsion Γ l X) (hZ : HasFiniteEllQuotientAndTorsion Γ l Z) : HasFiniteEllQuotientAndTorsion Γ l Y := by
  obtain ⟨δ, -, h2, -, -, h5, -⟩ := snake l f g hf e hg
  obtain ⟨_, _⟩ := hX
  obtain ⟨_, _⟩ := hZ
  exact ⟨fin_mid (mq l f).toAddMonoidHom (mq l g).toAddMonoidHom h5,
    fin_mid (mt' l f).toAddMonoidHom (mt' l g).toAddMonoidHom h2⟩

theorem IsAdditiveOnExact.add (h : IsAdditiveOnExact l d) (f : X →ₗ[IntegralGroupRing₂ Γ] Y) (g : Y →ₗ[IntegralGroupRing₂ Γ] Z) (hf : Injective f)
    (e : Exact f g) (hg : Surjective g) (hX : HasFiniteEllQuotientAndTorsion Γ l X) (hZ : HasFiniteEllQuotientAndTorsion Γ l Z) :
    hh l d Y = hh l d X + hh l d Z := by
  obtain ⟨_, _⟩ := hX.mid f g hf e hg hZ
  obtain ⟨δ, h1, h2, h3, h4, h5, h6⟩ := snake l f g hf e hg
  obtain ⟨_, _⟩ := hX
  obtain ⟨_, _⟩ := hZ
  have a1 := h.additive_range_of_injective _ h1 lt
  have a2 := h.mid _ _ h2 lt
  have a3 := h.mid _ _ h3 lt
  have a4 := h.mid _ _ h4 (lq l)
  have a5 := h.mid _ _ h5 (lq l)
  have a6 := h.additive_range_of_surjective _ h6 (lq l)
  unfold hh
  omega

theorem hasFiniteEllQuotientAndTorsion_of_finite [Finite X] : HasFiniteEllQuotientAndTorsion Γ l X :=
  ⟨Finite.of_surjective _ (Submodule.Quotient.mk_surjective _), inferInstance⟩

theorem IsAdditiveOnExact.hsub (h : IsAdditiveOnExact l d) (h1 : ∀ x : X, ∃ y, l • y = x) (h2 : ∀ x : X, l • x = 0 → x = 0) :
    HasFiniteEllQuotientAndTorsion Γ l X ∧ hh l d X = 0 := by
  haveI : Subsingleton (X ⧸ lS Γ l X) :=
    Submodule.Quotient.subsingleton_iff.2 (eq_top_iff.2 fun x _ => mem_lS_iff_exists_smul.2 (h1 x))
  haveI : Subsingleton (tS Γ l X) := ⟨fun a b => Subtype.ext
    ((h2 _ (mem_tS_iff_smul_eq_zero.1 a.2)).trans (h2 _ (mem_tS_iff_smul_eq_zero.1 b.2)).symm)⟩
  exact ⟨⟨inferInstance, inferInstance⟩, by unfold hh; rw [h.sub, h.sub, sub_zero]⟩

theorem IsAdditiveOnExact.hkill (h : IsAdditiveOnExact l d) [Finite X] (h1 : ∀ x : X, l • x = 0) : hh l d X = 0 := by
  haveI := (hasFiniteEllQuotientAndTorsion_of_finite (Γ := Γ) (l := l) (X := X)).1
  have a := h.iso (lS Γ l X).mkQ ⟨(injective_iff_map_eq_zero _).2 fun x hx => by
    obtain ⟨y, rfl⟩ := mem_lS_iff_exists_smul.1 ((Submodule.Quotient.mk_eq_zero _).1 hx)
    exact h1 y, Submodule.mkQ_surjective _⟩ (lq l)
  have b := h.iso (tS Γ l X).subtype ⟨Subtype.val_injective, fun x => ⟨⟨x, mem_tS_iff_smul_eq_zero.2 (h1 x)⟩, rfl⟩⟩ h1
  unfold hh
  omega

theorem IsAdditiveOnExact.hfin (h : IsAdditiveOnExact l d) (n : ℕ) : ∀ (X : Type) [AddCommGroup X] [Module (IntegralGroupRing₂ Γ) X] [Finite X],
    Nat.card X = n → hh l d X = 0 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro X _ _ _ hn
  by_cases ht : lS Γ l X = ⊤
  · have h1 : Surjective fun x : X => l • x := fun x => mem_lS_iff_exists_smul.1 (ht ▸ Submodule.mem_top)
    exact (h.hsub h1 fun x hx => (Finite.injective_iff_surjective.2 h1)
      (hx.trans (nsmul_zero l).symm)).2
  · haveI := (hasFiniteEllQuotientAndTorsion_of_finite (Γ := Γ) (l := l) (X := X)).1
    rw [h.add (lS Γ l X).subtype (lS Γ l X).mkQ Subtype.val_injective
      (LinearMap.exact_subtype_mkQ _) (Submodule.mkQ_surjective _) hasFiniteEllQuotientAndTorsion_of_finite hasFiniteEllQuotientAndTorsion_of_finite,
      h.hkill (X := X ⧸ lS Γ l X) (lq l), ih _ ?_ _ rfl, add_zero]
    rw [← hn]
    exact Finite.card_subtype_lt (by
      by_contra hc
      exact ht (eq_top_iff.2 fun x _ => by_contra fun hx => hc ⟨x, hx⟩) : ∃ x, x ∉ lS Γ l X).choose_spec

end PolarisedDeformation.GreenbergWilesCohomology.TateCohomologyHigman
end
end
section

open scoped Classical
noncomputable section
namespace PolarisedDeformation.GreenbergWilesCohomology.AbstractTraceModEll

theorem val_smul_add {l : ℕ} [Fact l.Prime] {M : Type} [AddCommGroup M] {m : M} (hm : l • m = 0)
    (a b : ZMod l) : (a + b).val • m = a.val • m + b.val • m := by
  rw [ZMod.val_add, ← add_smul]
  conv_rhs => rw [← Nat.mod_add_div (a.val + b.val) l]
  rw [add_smul ((a.val + b.val) % l), mul_comm, mul_smul, hm, smul_zero, add_zero]

def rk {l : ℕ} [Fact l.Prime] {X M : Type} [AddCommGroup X] [AddCommGroup M]
    (hM : ∀ m : M, l • m = 0) (ξ : X →+ ZMod l) (m : M) : X →+ M :=
  AddMonoidHom.mk' (fun x => (ξ x).val • m) fun a b => by rw [map_add, val_smul_add (hM m)]

structure IsAbstractTrace {l : ℕ} {M : Type} [AddCommGroup M] (T : (M →+ M) →+ ZMod l) : Prop where
  cyc : ∀ u v : M →+ M, T (u.comp v) = T (v.comp u)
  one : ∀ (u : M →+ M) (ξ : M →+ ZMod l) (m : M), (∀ x, u x = (ξ x).val • m) → T u = ξ m

theorem exT {l : ℕ} [Fact l.Prime] (M : Type) [AddCommGroup M] [Finite M]
    (hM : ∀ m : M, l • m = 0) : ∃ T : (M →+ M) →+ ZMod l, IsAbstractTrace T := by
  obtain ⟨_⟩ : Nonempty (Module (ZMod l) M) := ⟨AddCommGroup.zmodModule hM⟩
  have : Module.Finite (ZMod l) M := Module.Finite.of_finite
  refine ⟨(LinearMap.trace (ZMod l) M).toAddMonoidHom.comp
    (AddMonoidHom.toZModLinearMapEquiv l).toAddMonoidHom, fun u v => ?_, fun u ξ m h => ?_⟩
  · exact LinearMap.trace_mul_comm (ZMod l) (u.toZModLinearMap l) (v.toZModLinearMap l)
  · have : u.toZModLinearMap l = (ξ.toZModLinearMap l).smulRight m := by
      ext x
      change u x = ξ x • m
      rw [h, ← Nat.cast_smul_eq_nsmul (ZMod l), ZMod.natCast_zmod_val]
    change LinearMap.trace (ZMod l) M (u.toZModLinearMap l) = _
    rw [this, LinearMap.trace_smulRight]; rfl

theorem sep {l : ℕ} [Fact l.Prime] {X : Type} [AddCommGroup X] (hX : ∀ m : X, l • m = 0) (x : X)
    (h : ∀ ξ : X →+ ZMod l, ξ x = 0) : x = 0 := by
  obtain ⟨_⟩ : Nonempty (Module (ZMod l) X) := ⟨AddCommGroup.zmodModule hX⟩
  exact (Module.forall_dual_apply_eq_zero_iff (ZMod l) x).1 fun φ => h φ.toAddMonoidHom

theorem finHom {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Finite X] [Finite Y] :
    Finite (X →+ Y) := Finite.of_injective _ DFunLike.coe_injective

theorem card_dual {l : ℕ} [Fact l.Prime] {X : Type} [AddCommGroup X] [Finite X]
    (hX : ∀ m : X, l • m = 0) : Nat.card (X →+ ZMod l) = Nat.card X := by
  obtain ⟨_⟩ : Nonempty (Module (ZMod l) X) := ⟨AddCommGroup.zmodModule hX⟩
  have : Module.Finite (ZMod l) X := Module.Finite.of_finite
  rw [Nat.card_congr (AddMonoidHom.toZModLinearMapEquiv l).toEquiv,
    Module.natCard_eq_pow_finrank (K := ZMod l), Module.natCard_eq_pow_finrank (K := ZMod l) (V := X)]
  exact congrArg _ Subspace.dual_finrank_eq

theorem card_eq_card_ker_mul_card_range₂ {X Y : Type} [AddCommGroup X] [AddCommGroup Y] (f : X →+ Y) :
    Nat.card X = Nat.card f.ker * Nat.card f.range := by
  rw [AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup f.ker, mul_comm,
    Nat.card_congr (QuotientAddGroup.quotientKerEquivRange f).toEquiv]

theorem perp {l : ℕ} [Fact l.Prime] {W U : Type} [AddCommGroup W] [AddCommGroup U] [Finite U]
    (hU : ∀ m : U, l • m = 0) (β : W →+ U →+ ZMod l) :
    Nat.card W ≤ Nat.card β.ker * Nat.card U := by
  have : Finite (U →+ ZMod l) := finHom
  rw [card_eq_card_ker_mul_card_range₂ β, ← card_dual hU]
  exact Nat.mul_le_mul_left _ (Nat.card_le_card_of_injective _ Subtype.val_injective)

section
variable {R : Type} [Ring R] {X Y Z : Type} [AddCommGroup X] [Module R X] [AddCommGroup Y]
  [Module R Y] [AddCommGroup Z] [Module R Z]

theorem lift [Module.Projective R Z] (s : X →ₗ[R] Y) (g : Z →ₗ[R] Y) (h : ∀ z, ∃ x, s x = g z) :
    ∃ t : Z →ₗ[R] X, ∀ z, s (t z) = g z := by
  obtain ⟨t, ht⟩ := Module.projective_lifting_property s.rangeRestrict
    (g.codRestrict (LinearMap.range s) h) s.surjective_rangeRestrict
  exact ⟨t, fun z => congrArg Subtype.val (LinearMap.congr_fun ht z)⟩

theorem fac (s : X →ₗ[R] Y) (hs : Function.Injective s) (g : Z →ₗ[R] Y)
    (h : ∀ z, ∃ x, s x = g z) : ∃ t : Z →ₗ[R] X, ∀ z, s (t z) = g z := by
  choose t ht using h
  exact ⟨⟨⟨t, fun a b => hs (by simp [ht])⟩, fun a b => hs (by simp [ht])⟩, ht⟩

theorem desc (s : X →ₗ[R] Y) (hs : Function.Surjective s) (g : X →ₗ[R] Z)
    (h : ∀ x, s x = 0 → g x = 0) : ∃ t : Y →ₗ[R] Z, ∀ x, t (s x) = g x :=
  ⟨((LinearMap.ker s).liftQ g h) ∘ₗ (s.quotKerEquivOfSurjective hs).symm.toLinearMap, fun x => by
    have : (s.quotKerEquivOfSurjective hs).symm (s x) = Submodule.Quotient.mk x := by
      rw [LinearEquiv.symm_apply_eq]; rfl
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, this]; rfl⟩
end

theorem exists_addMonoidHom_factor_of_surjective {X Y Z : Type} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z] (s : X →+ Y)
    (hs : Function.Surjective s) (g : X →+ Z) (h : ∀ x, s x = 0 → g x = 0) :
    ∃ t : Y →+ Z, ∀ x, t (s x) = g x := by
  obtain ⟨t, ht⟩ := desc s.toIntLinearMap hs g.toIntLinearMap h
  exact ⟨t.toAddMonoidHom, ht⟩

theorem extA {l : ℕ} [Fact l.Prime] {G M Ω : Type} [AddCommGroup G] [AddCommGroup M]
    [AddCommGroup Ω] (hM : ∀ m : M, l • m = 0) (ε : G →+ M) (hε : Function.Surjective ε)
    (β : ε.ker →+ Ω) (hβ : ∀ n, ∃ ω, l • ω = β n) : ∃ lam : G →+ Ω, ∀ n : ε.ker, lam n = β n := by
  obtain ⟨_⟩ : Nonempty (Module (ZMod l) M) := ⟨AddCommGroup.zmodModule hM⟩
  let b := Module.Basis.ofVectorSpace (ZMod l) M
  choose g hg using fun i => hε (b i)
  have hl : ∀ x : G, l • x ∈ ε.ker := fun x => by rw [AddMonoidHom.mem_ker, map_nsmul, hM]
  choose ω hω using fun i => hβ ⟨l • g i, hl _⟩
  let σ := (Finsupp.linearCombination ℤ g).toAddMonoidHom
  let τ := (Finsupp.linearCombination ℤ ω).toAddMonoidHom
  have e1 : ∀ v, ε (σ v) = Finsupp.linearCombination (ZMod l) b
      (Finsupp.mapRange (fun z : ℤ => (z : ZMod l)) (by simp) v) := fun v => by
    induction v using Finsupp.induction_linear with
    | zero => simp
    | add a c ha hc => rw [map_add, map_add, ha, hc, Finsupp.mapRange_add (by simp), map_add]
    | single i z => simp [σ, hg, Int.cast_smul_eq_zsmul]
  have e2 : ∀ v, l • τ v = β ⟨l • σ v, hl _⟩ := fun v => by
    induction v using Finsupp.induction_linear with
    | zero => simp [show (⟨0, zero_mem _⟩ : ε.ker) = 0 from rfl]
    | add a c ha hc => rw [map_add, smul_add, ha, hc, ← map_add]; congr 1; ext; simp
    | single i z =>
      have : (⟨l • σ (Finsupp.single i z), hl _⟩ : ε.ker) = z • ⟨l • g i, hl _⟩ := by
        ext; simp [σ, smul_comm l z]
      rw [this, map_zsmul, ← hω]; simp [τ, smul_comm l z]
  obtain ⟨t, ht⟩ := exists_addMonoidHom_factor_of_surjective (ε.ker.subtype.coprod σ) (fun x => by
      obtain ⟨v, hv⟩ := Finsupp.mapRange_surjective (α := _) (fun z : ℤ => (z : ZMod l)) (by simp)
        ZMod.intCast_surjective (b.repr (ε x))
      refine ⟨(⟨x - σ v, ?_⟩, v), by simp⟩
      rw [AddMonoidHom.mem_ker, map_sub, e1, hv, b.linearCombination_repr, sub_self])
    (β.coprod τ) (by
      rintro ⟨n, v⟩ h
      simp only [AddMonoidHom.coprod_apply, AddSubgroup.subtype_apply] at h ⊢
      have h1 : ε (σ v) = 0 := by
        have := congrArg ε h
        rwa [map_add, n.2, zero_add, map_zero] at this
      rw [e1] at h1
      have h2 := b.linearIndependent (h1.trans (map_zero _).symm)
      have h3 : ∀ i, (l : ℤ) ∣ v i := fun i =>
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 (by simpa using DFunLike.congr_fun h2 i)
      obtain ⟨w, rfl⟩ : ∃ w, v = l • w := ⟨v.mapRange (· / l) (by simp), by
        ext i; simp [Int.mul_ediv_cancel' (h3 i)]⟩
      rw [map_nsmul, e2, ← map_add, ← map_zero β]; congr 1; ext; simpa using h)
  exact ⟨t, fun n => by simpa using ht (n, 0)⟩
end PolarisedDeformation.GreenbergWilesCohomology.AbstractTraceModEll
end
end
section

open scoped Classical
noncomputable section
namespace PolarisedDeformation.GreenbergWilesCohomology.AbstractTraceModEll
variable {Γ : Type} [Group Γ] {X Y M : Type} [AddCommGroup X] [Module (IntegralGroupRing₂ Γ) X]
  [AddCommGroup Y] [Module (IntegralGroupRing₂ Γ) Y] [AddCommGroup M] [Module (IntegralGroupRing₂ Γ) M]

theorem oo (g h : Γ) (x : X) : o g • o h • x = o (g * h) • x := by rw [map_mul, mul_smul]
theorem o1 (x : X) : o (1 : Γ) • x = x := by rw [map_one, one_smul]
theorem oi (g : Γ) (x : X) : o g • o g⁻¹ • x = x := by rw [oo, mul_inv_cancel, o1]
theorem io (g : Γ) (x : X) : o g⁻¹ • o g • x = x := by rw [oo, inv_mul_cancel, o1]

def mkLin (f : X →+ Y) (h : ∀ (g : Γ) x, f (o g • x) = o g • f x) : X →ₗ[IntegralGroupRing₂ Γ] Y where
  toFun := f
  map_add' := f.map_add
  map_smul' r x := by
    induction r using MonoidAlgebra.induction_on with
    | of g => exact h g x
    | add a b ha hb => simp only [add_smul, map_add, RingHom.id_apply] at *; rw [ha, hb]
    | smul z a ha => simp only [smul_assoc, map_zsmul, RingHom.id_apply] at *; rw [ha]

def act (X : Type) [AddCommGroup X] [Module (IntegralGroupRing₂ Γ) X] (g : Γ) : X →+ X :=
  AddMonoidHom.mk' (fun x => o g • x) fun _ _ => smul_add _ _ _
@[simp] theorem act_apply (g : Γ) (x : X) : act X g x = o g • x := rfl

variable [Fintype Γ]
def Nr (Γ : Type) [Group Γ] [Fintype Γ] {X Y : Type} [AddCommGroup X] [Module (IntegralGroupRing₂ Γ) X]
    [AddCommGroup Y] [Module (IntegralGroupRing₂ Γ) Y] (f : X →+ Y) : X →ₗ[IntegralGroupRing₂ Γ] Y :=
  mkLin (AddMonoidHom.mk' (fun x => ∑ g : Γ, o g • f (o g⁻¹ • x)) fun a b => by
    simp [Finset.sum_add_distrib]) fun h x => by
    simp only [AddMonoidHom.mk'_apply, Finset.smul_sum]
    rw [← Equiv.sum_comp (Equiv.mulLeft h)]
    refine Finset.sum_congr rfl fun g _ => ?_
    simp only [Equiv.coe_mulLeft, oo]
    congr 3; group
theorem Nr_apply (f : X →+ Y) (x : X) : Nr Γ f x = ∑ g : Γ, o g • f (o g⁻¹ • x) := rfl

theorem higman_sum_inv_smul₂ {θ : X →+ X} (hθ : ∀ y, ∑ g : Γ, o g • θ (o g⁻¹ • y) = y) (y : X) :
    ∑ g : Γ, o g⁻¹ • θ (o g • y) = y := by
  conv_rhs => rw [← hθ y, ← Equiv.sum_comp (Equiv.inv Γ)]
  simp

structure IsHigmanPairing {l : ℕ} (T : (M →+ M) →+ ZMod l)
    (B : (X →ₗ[IntegralGroupRing₂ Γ] M) →+ (M →ₗ[IntegralGroupRing₂ Γ] X) →+ ZMod l) : Prop where
  r : ∀ f z₀, B f (Nr Γ z₀) = T (f.toAddMonoidHom.comp z₀)
  l : ∀ f₀ z, B (Nr Γ f₀) z = T (f₀.comp z.toAddMonoidHom)
  s : ∃ θ : X →+ X, ∀ z : M →ₗ[IntegralGroupRing₂ Γ] X, z = Nr Γ (θ.comp z.toAddMonoidHom)

theorem exP {l : ℕ} {T : (M →+ M) →+ ZMod l} (hT : IsAbstractTrace T) (hX : SatisfiesHigmanCriterion Γ X) :
    ∃ B : (X →ₗ[IntegralGroupRing₂ Γ] M) →+ (M →ₗ[IntegralGroupRing₂ Γ] X) →+ ZMod l, IsHigmanPairing T B := by
  obtain ⟨θ, hθ⟩ := hX
  refine ⟨AddMonoidHom.mk' (fun f => AddMonoidHom.mk'
    (fun z => T (f.toAddMonoidHom.comp (θ.comp z.toAddMonoidHom))) fun a b => ?_) fun a b => ?_,
    fun f z₀ => ?_, fun f₀ z => ?_, θ, fun z => ?_⟩
  · rw [← map_add]; congr 1; ext; simp
  · ext z; simp only [AddMonoidHom.mk'_apply, AddMonoidHom.add_apply]
    rw [← map_add]; congr 1
  · simp only [AddMonoidHom.mk'_apply]
    have : f.toAddMonoidHom.comp (θ.comp (Nr Γ z₀).toAddMonoidHom) = ∑ g : Γ,
        (f.toAddMonoidHom.comp (θ.comp ((act X g).comp z₀))).comp (act M g⁻¹) := by
      ext x; simp [Nr_apply]
    rw [this, map_sum, Finset.sum_congr rfl fun g _ => hT.cyc _ _, ← map_sum]
    congr 1; ext x
    conv_rhs => rw [AddMonoidHom.comp_apply, ← higman_sum_inv_smul₂ hθ (z₀ x)]
    simp
  · simp only [AddMonoidHom.mk'_apply]
    have : (Nr Γ f₀).toAddMonoidHom.comp (θ.comp z.toAddMonoidHom) = ∑ g : Γ,
        (act M g).comp (f₀.comp ((act X g⁻¹).comp (θ.comp z.toAddMonoidHom))) := by
      ext x; simp [Nr_apply]
    rw [this, map_sum, Finset.sum_congr rfl fun g _ => hT.cyc _ _, ← map_sum]
    congr 1; ext x
    conv_rhs => rw [AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe, ← higman_sum_inv_smul₂ hθ (z x)]
    simp
  · ext x; rw [Nr_apply]
    conv_lhs => rw [← hθ (z x)]
    simp

variable {l : ℕ} {T : (M →+ M) →+ ZMod l} {B : (X →ₗ[IntegralGroupRing₂ Γ] M) →+ (M →ₗ[IntegralGroupRing₂ Γ] X) →+ ZMod l}

theorem IsHigmanPairing.adj {B' : (Y →ₗ[IntegralGroupRing₂ Γ] M) →+ (M →ₗ[IntegralGroupRing₂ Γ] Y) →+ ZMod l} (h : IsHigmanPairing T B) (h' : IsHigmanPairing T B')
    (a : X →ₗ[IntegralGroupRing₂ Γ] Y) (f : Y →ₗ[IntegralGroupRing₂ Γ] M) (z : M →ₗ[IntegralGroupRing₂ Γ] X) :
    B (f ∘ₗ a) z = B' f (a ∘ₗ z) := by
  obtain ⟨θ, hθ⟩ := h.s
  have : a ∘ₗ z = Nr Γ (a.toAddMonoidHom.comp (θ.comp z.toAddMonoidHom)) := by
    ext x; rw [LinearMap.comp_apply, hθ z, Nr_apply, Nr_apply, ← hθ z]; simp
  rw [this, h'.r]
  conv_lhs => rw [hθ z, h.r]
  rfl

variable [Fact l.Prime]

theorem IsHigmanPairing.one (hT : IsAbstractTrace T) (h : IsHigmanPairing T B) (hM : ∀ m : M, l • m = 0) (ξ : X →+ ZMod l) (m : M)
    (z : M →ₗ[IntegralGroupRing₂ Γ] X) : B (Nr Γ (rk hM ξ m)) z = ξ (z m) := by
  rw [h.l]; exact hT.one _ (ξ.comp z.toAddMonoidHom) m fun _ => rfl

theorem IsHigmanPairing.higmanPairing_nondegenerate_right (hT : IsAbstractTrace T) (h : IsHigmanPairing T B) (hM : ∀ m : M, l • m = 0) (hX : ∀ m : X, l • m = 0)
    (z : M →ₗ[IntegralGroupRing₂ Γ] X) (hz : ∀ f, B f z = 0) : z = 0 :=
  LinearMap.ext fun m => sep hX _ fun ξ => by rw [← h.one hT hM, hz]

theorem IsHigmanPairing.higmanPairing_nondegenerate_left (hT : IsAbstractTrace T) (h : IsHigmanPairing T B) (hM : ∀ m : M, l • m = 0) (hX : ∀ m : X, l • m = 0)
    (f : X →ₗ[IntegralGroupRing₂ Γ] M) (hf : ∀ z, B f z = 0) : f = 0 :=
  LinearMap.ext fun x => sep hM _ fun ξ => by
    rw [← hf (Nr Γ (rk hX ξ x)), h.r]
    exact (hT.one _ ξ (f x) fun _ => by simp [rk]).symm

omit [Fintype Γ] in
theorem finite_groupRing_linearMap [Finite X] [Finite Y] : Finite (X →ₗ[IntegralGroupRing₂ Γ] Y) :=
  Finite.of_injective _ DFunLike.coe_injective

theorem card_flip [Finite X] [Finite M] (hM : ∀ m : M, l • m = 0) (hX : ∀ m : X, l • m = 0)
    (hH : SatisfiesHigmanCriterion Γ X) : Nat.card (X →ₗ[IntegralGroupRing₂ Γ] M) = Nat.card (M →ₗ[IntegralGroupRing₂ Γ] X) := by
  obtain ⟨T, hT⟩ := exT M hM
  obtain ⟨B, h⟩ := exP hT hH
  have : Finite (X →ₗ[IntegralGroupRing₂ Γ] M) := finite_groupRing_linearMap
  have : Finite (M →ₗ[IntegralGroupRing₂ Γ] X) := finite_groupRing_linearMap
  have : Finite ((X →ₗ[IntegralGroupRing₂ Γ] M) →+ ZMod l) := finHom
  have : Finite ((M →ₗ[IntegralGroupRing₂ Γ] X) →+ ZMod l) := finHom
  apply le_antisymm
  · rw [← card_dual (l := l) (X := M →ₗ[IntegralGroupRing₂ Γ] X) fun z => by ext; simp [hX]]
    exact Nat.card_le_card_of_injective B ((injective_iff_map_eq_zero B).2 fun f hf =>
      h.higmanPairing_nondegenerate_left hT hM hX f fun z => by rw [hf]; rfl)
  · rw [← card_dual (l := l) (X := X →ₗ[IntegralGroupRing₂ Γ] M) fun z => by ext; simp [hM]]
    exact Nat.card_le_card_of_injective B.flip ((injective_iff_map_eq_zero B.flip).2 fun z hz =>
      h.higmanPairing_nondegenerate_right hT hM hX z fun f => DFunLike.congr_fun hz f)
end PolarisedDeformation.GreenbergWilesCohomology.AbstractTraceModEll
end
end
section

open scoped Classical
noncomputable section
namespace PolarisedDeformation.GreenbergWilesCohomology.AbstractTraceModEll
variable {Γ : Type} [Group Γ] [Fintype Γ] {X Y M : Type} [AddCommGroup X] [Module (IntegralGroupRing₂ Γ) X]
  [AddCommGroup Y] [Module (IntegralGroupRing₂ Γ) Y] [AddCommGroup M] [Module (IntegralGroupRing₂ Γ) M]

theorem exists_higman_sum_subgroup (P : Subgroup Γ) (h : SatisfiesHigmanCriterion Γ X) : ∃ θ : X →+ X,
    ∀ y, ∑ g ∈ Finset.univ.filter (· ∈ P), o g • θ (o g⁻¹ • y) = y := by
  obtain ⟨θ, hθ⟩ := h
  obtain ⟨S, hS, -⟩ := P.exists_isComplement_right 1
  refine ⟨∑ t : S, (act X (t : Γ)).comp (θ.comp (act X (t : Γ)⁻¹)), fun y => ?_⟩
  conv_rhs => rw [← hθ y, ← Function.Bijective.sum_comp hS, Fintype.sum_prod_type]
  rw [Finset.sum_subtype (p := (· ∈ (P : Set Γ))) _ (by simp)]
  refine Finset.sum_congr (by congr) fun g _ => ?_
  simp [Finset.smul_sum, oo, -map_mul]

theorem nb_of_satisfiesHigman (P : Subgroup Γ) (h : SatisfiesHigmanCriterion Γ X) : TateCohomologyVanishes₂ P X := by
  obtain ⟨θ, hθ⟩ := exists_higman_sum_subgroup P h
  refine ⟨fun a ha => ⟨θ a, ?_⟩, fun a ha => ?_⟩
  · conv_lhs => rw [← hθ a]
    rw [GroupRingNormElement₂, Finset.sum_smul]
    exact Finset.sum_congr rfl fun g hg => by rw [ha _ (P.inv_mem (by simpa using hg))]
  · have e : ∑ g ∈ Finset.univ.filter (· ∈ P), θ (o g⁻¹ • a) = 0 := by
      rw [← map_sum, ← map_zero θ, ← ha, GroupRingNormElement₂, Finset.sum_smul]
      congr 1
      exact Finset.sum_bijective (·⁻¹) inv_involutive.bijective (by simp) (by simp)
    rw [← hθ a, ← sub_zero (Finset.sum _ _), ← e, ← Finset.sum_sub_distrib]
    exact sum_mem fun g hg => AddSubgroup.subset_closure ⟨g, by simpa using hg, _, rfl⟩

theorem tateCohomologyVanishes_prod₂ {P : Subgroup Γ} (h : TateCohomologyVanishes₂ P X) (h' : TateCohomologyVanishes₂ P Y) : TateCohomologyVanishes₂ P (X × Y) := by
  refine ⟨fun a ha => ?_, fun a ha => ?_⟩
  · obtain ⟨b, hb⟩ := h.1 a.1 fun g hg => congrArg Prod.fst (ha g hg)
    obtain ⟨c, hc⟩ := h'.1 a.2 fun g hg => congrArg Prod.snd (ha g hg)
    exact ⟨(b, c), Prod.ext hb hc⟩
  · have h1 := h.2 a.1 (congrArg Prod.fst ha)
    have h2 := h'.2 a.2 (congrArg Prod.snd ha)
    have : a = AddMonoidHom.inl X Y a.1 + AddMonoidHom.inr X Y a.2 := by simp
    rw [this]
    refine add_mem ?_ ?_
    · rw [← AddSubgroup.mem_comap]
      refine (AddSubgroup.closure_le _).2 ?_ h1
      rintro _ ⟨g, hg, b, rfl⟩
      exact AddSubgroup.subset_closure ⟨g, hg, (b, 0), by simp⟩
    · rw [← AddSubgroup.mem_comap]
      refine (AddSubgroup.closure_le _).2 ?_ h2
      rintro _ ⟨g, hg, b, rfl⟩
      exact AddSubgroup.subset_closure ⟨g, hg, (0, b), by simp⟩

theorem satisfiesHigman_integralGroupRing : SatisfiesHigmanCriterion Γ (IntegralGroupRing₂ Γ) := by
  refine ⟨AddMonoidHom.mk' (fun x => x.coeff 1 • (1 : IntegralGroupRing₂ Γ)) fun a b => by simp [add_smul],
    fun y => ?_⟩
  simp only [AddMonoidHom.mk'_apply]
  conv_rhs => rw [← y.sum_coeff_single, Finsupp.sum_fintype _ _ (by simp)]
  refine Finset.sum_congr rfl fun g _ => ?_
  have : (o g⁻¹ • y).coeff 1 = y.coeff g := by simp [o]
  rw [this, smul_comm]
  simp [o, MonoidAlgebra.smul_single]

theorem satisfiesHigman_fin_pi_groupRing (m : ℕ) : SatisfiesHigmanCriterion Γ (Fin m → IntegralGroupRing₂ Γ) := by
  obtain ⟨θ, hθ⟩ := satisfiesHigman_integralGroupRing (Γ := Γ)
  exact ⟨AddMonoidHom.mk' (fun x i => θ (x i)) fun a b => by ext1; simp,
    fun y => funext fun i => by simpa using hθ (y i)⟩

theorem satisfiesHigman_prod (h : SatisfiesHigmanCriterion Γ X) (h' : SatisfiesHigmanCriterion Γ Y) : SatisfiesHigmanCriterion Γ (X × Y) := by
  obtain ⟨θ, hθ⟩ := h
  obtain ⟨θ', hθ'⟩ := h'
  exact ⟨θ.prodMap θ', fun y => Prod.ext (by simpa [Prod.fst_sum] using hθ y.1)
    (by simpa [Prod.snd_sum] using hθ' y.2)⟩

abbrev Q (Γ : Type) [Group Γ] (l : ℕ) (X : Type) [AddCommGroup X] [Module (IntegralGroupRing₂ Γ) X] : Type :=
  X ⧸ lS Γ l X
abbrev mq (Γ : Type) [Group Γ] (l : ℕ) (X : Type) [AddCommGroup X] [Module (IntegralGroupRing₂ Γ) X] :
    X →ₗ[IntegralGroupRing₂ Γ] Q Γ l X := (lS Γ l X).mkQ

variable {l : ℕ}
omit [Fintype Γ] in
theorem mq_eq_zero_iff {x : X} : mq Γ l X x = 0 ↔ ∃ y, l • y = x := by
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]; rfl
omit [Fintype Γ] in
theorem mq_surjective : Function.Surjective (mq Γ l X) := Submodule.mkQ_surjective _
omit [Fintype Γ] in
theorem Q_kill (x : Q Γ l X) : l • x = 0 := by
  obtain ⟨x, rfl⟩ := mq_surjective x
  rw [← map_nsmul, mq_eq_zero_iff]; exact ⟨x, rfl⟩

omit [Fintype Γ] in
theorem descQ {Z : Type} [AddCommGroup Z] (hZ : ∀ z : Z, l • z = 0) (f : X →+ Z) :
    ∃ t : Q Γ l X →+ Z, ∀ x, t (mq Γ l X x) = f x :=
  exists_addMonoidHom_factor_of_surjective (mq Γ l X).toAddMonoidHom mq_surjective f fun x hx => by
    obtain ⟨y, rfl⟩ := mq_eq_zero_iff.1 hx
    rw [map_nsmul, hZ]
omit [Fintype Γ] in
theorem descQL (hZ : ∀ z : M, l • z = 0) (f : X →ₗ[IntegralGroupRing₂ Γ] M) :
    ∃ t : Q Γ l X →ₗ[IntegralGroupRing₂ Γ] M, ∀ x, t (mq Γ l X x) = f x :=
  desc (mq Γ l X) mq_surjective f fun x hx => by
    obtain ⟨y, rfl⟩ := mq_eq_zero_iff.1 hx
    rw [map_nsmul, hZ]

theorem satisfiesHigman_quotient_ell (h : SatisfiesHigmanCriterion Γ X) : SatisfiesHigmanCriterion Γ (Q Γ l X) := by
  obtain ⟨θ, hθ⟩ := h
  obtain ⟨t, ht⟩ := descQ (Γ := Γ) (l := l) Q_kill ((mq Γ l X).toAddMonoidHom.comp θ)
  refine ⟨t, fun y => ?_⟩
  obtain ⟨y, rfl⟩ := mq_surjective y
  conv_rhs => rw [← hθ y, map_sum]
  exact Finset.sum_congr rfl fun g _ => by rw [← (mq Γ l X).map_smul, ht, (mq Γ l X).map_smul]; rfl

theorem fin_Q (hl : l ≠ 0) [Module.Finite (IntegralGroupRing₂ Γ) X] : Finite (Q Γ l X) := by
  have : Module.Finite ℤ (Q Γ l X) := Module.Finite.trans (IntegralGroupRing₂ Γ) _
  exact Module.finite_of_fg_torsion _ fun x =>
    ⟨⟨(l : ℤ), mem_nonZeroDivisors_of_ne_zero (by exact_mod_cast hl)⟩, by
      simpa [Submonoid.smul_def] using Q_kill x⟩

omit [Fintype Γ] in
theorem pi_groupRing_nsmul_cancel {m : ℕ} (hl : l ≠ 0) {x y : Fin m → IntegralGroupRing₂ Γ} (h : l • x = l • y) : x = y := by
  ext i g
  have := congrArg (fun z : Fin m → IntegralGroupRing₂ Γ => (z i).coeff g) h
  simp only [Pi.smul_apply, MonoidAlgebra.coeff_smul, Finsupp.smul_apply] at this
  simpa [hl] using this

omit [Fintype Γ] in
theorem eg_quotient_ell (hM : ∀ z : M, l • z = 0) (g : Γ) : eg g (Q Γ l X) M = eg g X M := by
  refine Nat.card_eq_of_bijective
    (fun f => ⟨f.1.comp (mq Γ l X).toAddMonoidHom, fun y => by simp [f.2]⟩) ⟨fun a b h => ?_, ?_⟩
  · ext y
    obtain ⟨y, rfl⟩ := mq_surjective y
    exact DFunLike.congr_fun (congrArg Subtype.val h) y
  · rintro ⟨f, hf⟩
    obtain ⟨t, ht⟩ := descQ (Γ := Γ) hM f
    refine ⟨⟨t, fun y => ?_⟩, Subtype.ext (AddMonoidHom.ext ht)⟩
    obtain ⟨y, rfl⟩ := mq_surjective y
    rw [← map_smul, ht, ht, hf]

omit [Fintype Γ] in
theorem card_Q (hM : ∀ z : M, l • z = 0) :
    Nat.card (Q Γ l X →ₗ[IntegralGroupRing₂ Γ] M) = Nat.card (X →ₗ[IntegralGroupRing₂ Γ] M) := by
  refine Nat.card_eq_of_bijective (fun f => f ∘ₗ mq Γ l X) ⟨fun a b h => ?_, fun f => ?_⟩
  · exact (LinearMap.cancel_right mq_surjective).1 h
  · obtain ⟨t, ht⟩ := descQL hM f
    exact ⟨t, LinearMap.ext ht⟩

omit [Fintype Γ] in
theorem invariant_prod_eq_mul (g : Γ) : eg g (X × Y) M = eg g X M * eg g Y M := by
  unfold eg
  rw [← Nat.card_prod]
  refine (Nat.card_eq_of_bijective
    (fun f => ⟨f.1.1.coprod f.2.1, fun y => by simp [f.1.2, f.2.2]⟩) ⟨fun a b h => ?_, ?_⟩).symm
  · have h := congrArg Subtype.val h
    ext y
    · simpa using DFunLike.congr_fun h (y, 0)
    · simpa using DFunLike.congr_fun h (0, y)
  · rintro ⟨f, hf⟩
    exact ⟨⟨⟨f.comp (.inl _ _), fun y => by simpa using hf (y, 0)⟩,
      ⟨f.comp (.inr _ _), fun y => by simpa using hf (0, y)⟩⟩, Subtype.ext (by simp)⟩

omit [Fintype Γ] in
theorem card_prodL : Nat.card (X × Y →ₗ[IntegralGroupRing₂ Γ] M) =
    Nat.card (X →ₗ[IntegralGroupRing₂ Γ] M) * Nat.card (Y →ₗ[IntegralGroupRing₂ Γ] M) := by
  rw [← Nat.card_prod]; exact (Nat.card_congr (LinearMap.coprodEquiv ℕ).toEquiv).symm
end PolarisedDeformation.GreenbergWilesCohomology.AbstractTraceModEll
end
end
section

open scoped Classical
noncomputable section
namespace PolarisedDeformation.GreenbergWilesCohomology.AbstractTraceModEll
variable {Γ : Type} [Group Γ] [Fintype Γ] {𝔅 Cb Kx : Type} [AddCommGroup 𝔅]
  [Module (IntegralGroupRing₂ Γ) 𝔅] [AddCommGroup Cb] [Module (IntegralGroupRing₂ Γ) Cb] [AddCommGroup Kx] [Module (IntegralGroupRing₂ Γ) Kx]

structure Res (l : ℕ) (C : Submodule (IntegralGroupRing₂ Γ) Cb) (d : Cb →ₗ[IntegralGroupRing₂ Γ] 𝔅) {m n : ℕ} {A : Type}
    [AddCommGroup A] [Module (IntegralGroupRing₂ Γ) A] (φ₀ : (Fin m → IntegralGroupRing₂ Γ) →ₗ[IntegralGroupRing₂ Γ] 𝔅) (c : A →ₗ[IntegralGroupRing₂ Γ] C)
    (φ : A →ₗ[IntegralGroupRing₂ Γ] (Fin m → IntegralGroupRing₂ Γ)) (π : (Fin n → IntegralGroupRing₂ Γ) →ₗ[IntegralGroupRing₂ Γ] A) : Prop where
  sq : ∀ a, d (c a) = φ₀ (φ a)
  inj : ∀ a, c a = 0 → φ a = 0 → a = 0
  ex : ∀ (x : C) f, d x = φ₀ f → ∃ a, c a = x ∧ φ a = f
  onto : ∀ b, ∃ (x : C) (f : Fin m → IntegralGroupRing₂ Γ), d x - φ₀ f = b
  existsEqAddSmul₂ : ∀ a, ∃ p b, a = π p + l • b
  hig : SatisfiesHigmanCriterion Γ (P1 l π)
  fin : Finite (P1 l π)

omit [Fintype Γ] in
theorem P1_kill {P₀ A : Type} [AddCommGroup P₀] [Module (IntegralGroupRing₂ Γ) P₀] [AddCommGroup A]
    [Module (IntegralGroupRing₂ Γ) A] {l : ℕ} {π : P₀ →ₗ[IntegralGroupRing₂ Γ] A} (x : P1 l π) : l • x = 0 := by
  obtain ⟨⟨⟨p, a⟩, h⟩, rfl⟩ := Submodule.mkQ_surjective _ x
  rw [← map_nsmul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  have h' : π p = l • a := by simpa [S1, sub_eq_zero] using h
  exact ⟨p, by simp [h']⟩

omit [Fintype Γ] in
theorem add_iso {h : ModuleCat.{0} (IntegralGroupRing₂ Γ) → ℤ} (hh : Add h) {X Y : Type} [AddCommGroup X]
    [Module (IntegralGroupRing₂ Γ) X] [AddCommGroup Y] [Module (IntegralGroupRing₂ Γ) Y] [Module.Finite (IntegralGroupRing₂ Γ) Y]
    (e : X ≃ₗ[IntegralGroupRing₂ Γ] Y) : h (ModuleCat.of _ X) = h (ModuleCat.of _ Y) := by
  have := hh.1 (ModuleCat.of _ X) (ModuleCat.of _ Y) (ModuleCat.of _ PUnit) e.toLinearMap 0
    inferInstance e.injective (fun y => by simpa using e.surjective y)
    (fun y => ⟨0, Subsingleton.elim _ _⟩)
  rw [this, hh.2 (ModuleCat.of _ PUnit) inferInstance, add_zero]

theorem count (h2 : T.Cartan) {l m n : ℕ} (hl : l.Prime) {X M : Type} [AddCommGroup X]
    [Module (IntegralGroupRing₂ Γ) X] [AddCommGroup M] [Module (IntegralGroupRing₂ Γ) M] [Finite M] [Finite X]
    (hM : ∀ x : M, l • x = 0) (hX : ∀ x : X, l • x = 0) (hH : SatisfiesHigmanCriterion Γ X)
    (h : ∀ g : Γ, ¬ l ∣ orderOf g →
      eg g (Fin m → IntegralGroupRing₂ Γ) M * eg g X M = eg g (Fin n → IntegralGroupRing₂ Γ) M * eg g (IntegralGroupRing₂ Γ) M) :
    Nat.card (Q Γ l (Fin m → IntegralGroupRing₂ Γ) →ₗ[IntegralGroupRing₂ Γ] M) * Nat.card (X →ₗ[IntegralGroupRing₂ Γ] M) =
      Nat.card (Q Γ l (Fin n → IntegralGroupRing₂ Γ) →ₗ[IntegralGroupRing₂ Γ] M) * Nat.card M := by
  have := fin_Q (Γ := Γ) (X := Fin m → IntegralGroupRing₂ Γ) hl.ne_zero
  have := fin_Q (Γ := Γ) (X := Fin n → IntegralGroupRing₂ Γ) hl.ne_zero
  have := fin_Q (Γ := Γ) (X := IntegralGroupRing₂ Γ) hl.ne_zero
  have e := h2 l Γ (Q Γ l (Fin m → IntegralGroupRing₂ Γ) × X) (Q Γ l (Fin n → IntegralGroupRing₂ Γ) × Q Γ l (IntegralGroupRing₂ Γ)) M hl
    (fun x => Prod.ext (Q_kill _) (hX _)) (fun x => Prod.ext (Q_kill _) (Q_kill _)) hM
    (satisfiesHigman_prod (satisfiesHigman_quotient_ell (satisfiesHigman_fin_pi_groupRing m)) hH) (satisfiesHigman_prod (satisfiesHigman_quotient_ell (satisfiesHigman_fin_pi_groupRing n)) (satisfiesHigman_quotient_ell satisfiesHigman_integralGroupRing))
    fun g hg => by rw [invariant_prod_eq_mul, invariant_prod_eq_mul, eg_quotient_ell hM, eg_quotient_ell hM, eg_quotient_ell hM, h g hg]
  rw [card_prodL, card_prodL, card_Q (X := IntegralGroupRing₂ Γ) hM,
    Nat.card_congr (LinearMap.ringLmapEquivSelf (IntegralGroupRing₂ Γ) ℕ M).toEquiv] at e
  exact e

theorem setup (h1 : T.NakayamaRimKernel) (h2 : T.Cartan) (h3 : T.Euler) {l : ℕ} {C : Submodule (IntegralGroupRing₂ Γ) Cb}
    {d : Cb →ₗ[IntegralGroupRing₂ Γ] 𝔅} {ι : Kx →ₗ[IntegralGroupRing₂ Γ] Cb} (hT : Tate l Γ C d ι) (M : Type) [AddCommGroup M]
    [Module (IntegralGroupRing₂ Γ) M] [Finite M] (hM : ∀ x : M, l • x = 0) :
    ∃ (m n : ℕ) (A : Type) (_ : AddCommGroup A) (_ : Module (IntegralGroupRing₂ Γ) A)
      (φ₀ : (Fin m → IntegralGroupRing₂ Γ) →ₗ[IntegralGroupRing₂ Γ] 𝔅) (c : A →ₗ[IntegralGroupRing₂ Γ] C) (φ : A →ₗ[IntegralGroupRing₂ Γ] (Fin m → IntegralGroupRing₂ Γ))
      (π : (Fin n → IntegralGroupRing₂ Γ) →ₗ[IntegralGroupRing₂ Γ] A), Res l C d φ₀ c φ π ∧
      Nat.card (Q Γ l (Fin m → IntegralGroupRing₂ Γ) →ₗ[IntegralGroupRing₂ Γ] M) * Nat.card (P1 l π →ₗ[IntegralGroupRing₂ Γ] M) =
        Nat.card (Q Γ l (Fin n → IntegralGroupRing₂ Γ) →ₗ[IntegralGroupRing₂ Γ] M) * Nat.card M := by
  have := hT.fg
  have := hT.fgE
  have hl := hT.prime
  obtain ⟨m, σ, hσ⟩ := Module.Finite.exists_fin' (IntegralGroupRing₂ Γ) (𝔅 ⧸ C.map d)
  obtain ⟨φ₀, hφ₀⟩ := lift (C.map d).mkQ σ fun z => Submodule.mkQ_surjective _ _
  let dd : (C × (Fin m → IntegralGroupRing₂ Γ)) →ₗ[IntegralGroupRing₂ Γ] 𝔅 := (d ∘ₗ C.subtype).coprod (-φ₀)
  have hdd : ∀ x, dd x = d x.1 - φ₀ x.2 := fun x => by simp [dd, sub_eq_add_neg]
  have sdd : Function.Surjective dd := fun b => by
    obtain ⟨f, hf⟩ := hσ ((C.map d).mkQ (-b))
    rw [← hφ₀, Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq] at hf
    obtain ⟨x, hx, e⟩ := hf
    exact ⟨(⟨x, hx⟩, f), by rw [hdd]; simp [e]⟩
  obtain ⟨P, nB, nC⟩ := hT.nb
  obtain ⟨A, _, _, c, φ, sq, inj, ex, pd⟩ : ∃ (A : Type) (_ : AddCommGroup A) (_ : Module (IntegralGroupRing₂ Γ) A)
      (c : A →ₗ[IntegralGroupRing₂ Γ] C) (φ : A →ₗ[IntegralGroupRing₂ Γ] (Fin m → IntegralGroupRing₂ Γ)), (∀ a, d (c a) = φ₀ (φ a)) ∧
      (∀ a b, c a = c b → φ a = φ b → a = b) ∧
      (∀ (x : C) f, d x = φ₀ f → ∃ a, c a = x ∧ φ a = f) ∧ IsPerfectModEll Γ l A :=
    ⟨LinearMap.ker dd, inferInstance, inferInstance,
      LinearMap.fst _ _ _ ∘ₗ (LinearMap.ker dd).subtype,
      LinearMap.snd _ _ _ ∘ₗ (LinearMap.ker dd).subtype,
      fun a => sub_eq_zero.1 ((hdd _).symm.trans a.2), fun a b h h' => Subtype.ext (Prod.ext h h'),
      fun x f h => ⟨⟨(x, f), (hdd _).trans (sub_eq_zero.2 h)⟩, rfl, rfl⟩,
      h1 l Γ P _ _ dd hl sdd (tateCohomologyVanishes_prod₂ nC (nb_of_satisfiesHigman _ (satisfiesHigman_fin_pi_groupRing m))) nB⟩
  obtain ⟨j, hj⟩ := fac (c.prod φ)
    (fun a b e => inj _ _ (congrArg Prod.fst e) (congrArg Prod.snd e))
    (((ι ∘ₗ (C.comap ι).subtype).codRestrict C fun e => e.2).prod 0) fun e => by
      obtain ⟨a, h, h'⟩ := ex ⟨ι e, e.2⟩ 0 ((hT.ker e).trans (map_zero _).symm)
      exact ⟨a, Prod.ext h h'⟩
  have cj : ∀ e, (c (j e) : Cb) = ι e := fun e => congrArg (fun x => (x.1 : Cb)) (hj e)
  have φj : ∀ e, φ (j e) = 0 := fun e => congrArg Prod.snd (hj e)
  have dv : ∀ a, φ a = 0 → ∃ e a', φ a' = 0 ∧ a = j e + l • a' := fun a ha => by
    obtain ⟨k, c', hc', h0, e⟩ := hT.divE (c a) (c a).2 (by rw [sq, ha, map_zero])
    obtain ⟨a', h1, h2⟩ := ex ⟨c', hc'⟩ 0 (by simpa using h0)
    refine ⟨⟨k, ?_⟩, a', h2, inj _ _ (Subtype.ext ?_) (by simp [ha, h2, φj])⟩
    · have : ι k = c a - l • c' := by rw [e]; abel
      rw [Submodule.mem_comap, this]
      exact sub_mem (c a).2 (nsmul_mem hc' _)
    · refine e.trans ?_
      rw [map_add, map_nsmul, h1, Submodule.coe_add, cj]; rfl
  have : IsNoetherian (IntegralGroupRing₂ Γ) (Fin m → IntegralGroupRing₂ Γ) := isNoetherian_of_tower ℤ inferInstance
  obtain ⟨n₁, σ₁, hσ₁⟩ := Module.Finite.exists_fin' (IntegralGroupRing₂ Γ) (LinearMap.range φ)
  obtain ⟨τ, hτ⟩ := lift (X := A) φ ((LinearMap.range φ).subtype ∘ₗ σ₁) fun z => (σ₁ z).2
  obtain ⟨n, ρ, hρ⟩ := Module.Finite.exists_fin' (IntegralGroupRing₂ Γ) ((Fin n₁ → IntegralGroupRing₂ Γ) × C.comap ι)
  let π := τ.coprod j ∘ₗ ρ
  have modl : ∀ a, ∃ p b, a = π p + l • b := fun a => by
    obtain ⟨z, hz⟩ := hσ₁ ⟨φ a, a, rfl⟩
    obtain ⟨e, a', -, h⟩ := dv (a - τ z) (by rw [map_sub, hτ]; simp [hz])
    obtain ⟨p, hp⟩ := hρ (z, e)
    exact ⟨p, a', by simp only [π, LinearMap.comp_apply, hp, LinearMap.coprod_apply]
                     rw [add_assoc, ← h]; abel⟩
  have hig := pd n π modl
  obtain ⟨fin, eu⟩ := h3 l Γ A (C.comap ι) M m n φ j π hl hM hT.fgE
    (fun a b h => Subtype.ext (hT.inj (by rw [← cj, ← cj, h]))) φj dv
    (fun a e h => by
      have h0 : φ a = 0 := pi_groupRing_nsmul_cancel hl.ne_zero (by rw [← map_nsmul, h, φj, smul_zero])
      obtain ⟨k, hk⟩ := hT.tf (c a) e (by rw [sq, h0, map_zero]) (by rw [← cj, ← h, map_nsmul]; rfl)
      exact ⟨⟨k, by rw [Submodule.mem_comap, hk]; exact (c a).2⟩,
        inj _ _ (Subtype.ext ((cj _).trans hk)) (by rw [φj, h0])⟩) modl
    (fun h hh => by
      rw [← hT.euler h hh]
      refine add_iso hh ((Submodule.quotEquivOfEq _ _ ?_).trans (σ.quotKerEquivOfSurjective hσ))
      ext f
      rw [LinearMap.mem_ker, ← hφ₀, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      constructor
      · rintro ⟨a, rfl⟩; exact ⟨c a, (c a).2, sq a⟩
      · rintro ⟨x, hx, e⟩
        obtain ⟨a, -, h⟩ := ex ⟨x, hx⟩ f e
        exact ⟨a, h⟩)
  exact ⟨m, n, A, inferInstance, inferInstance, φ₀, c, φ, π,
    ⟨sq, fun a h h' => inj _ _ (by simp [h]) (by simp [h']), ex, fun b => by
      obtain ⟨x, hx⟩ := sdd b
      exact ⟨x.1, x.2, (hdd x).symm.trans hx⟩, modl, hig, fin⟩,
    count h2 hl hM P1_kill hig eu⟩
end PolarisedDeformation.GreenbergWilesCohomology.AbstractTraceModEll
end
end
section

open scoped Classical
noncomputable section
namespace PolarisedDeformation.GreenbergWilesCohomology.AbstractTraceModEll
variable {Γ : Type} [Group Γ]
section
variable {P₀ A : Type} [AddCommGroup P₀] [Module (IntegralGroupRing₂ Γ) P₀] [AddCommGroup A] [Module (IntegralGroupRing₂ Γ) A]
  {l : ℕ} {π : P₀ →ₗ[IntegralGroupRing₂ Γ] A}

theorem mem_S1 {x : P₀ × A} : x ∈ S1 l π ↔ π x.1 = l • x.2 := by simp [S1, sub_eq_zero]

abbrev m1 (l : ℕ) (π : P₀ →ₗ[IntegralGroupRing₂ Γ] A) : S1 l π →ₗ[IntegralGroupRing₂ Γ] P1 l π := Submodule.mkQ _
theorem m1_surj : Function.Surjective (m1 l π) := Submodule.mkQ_surjective _
theorem m1_zero {x : S1 l π} : m1 l π x = 0 ↔ ∃ p, l • p = x.1.1 ∧ π p = x.1.2 := by
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  simp [Prod.ext_iff]

def q1 (l : ℕ) (π : P₀ →ₗ[IntegralGroupRing₂ Γ] A) : P1 l π →ₗ[IntegralGroupRing₂ Γ] Q Γ l P₀ :=
  Submodule.liftQ _ (mq Γ l P₀ ∘ₗ LinearMap.fst _ _ _ ∘ₗ (S1 l π).subtype) fun x hx => by
    obtain ⟨p, hp⟩ := hx
    exact mq_eq_zero_iff.2 ⟨p, congrArg Prod.fst hp⟩
theorem q1_mk (x : S1 l π) : q1 l π (m1 l π x) = mq Γ l P₀ x.1.1 := rfl

def qm (l : ℕ) (f : P₀ →ₗ[IntegralGroupRing₂ Γ] A) : Q Γ l P₀ →ₗ[IntegralGroupRing₂ Γ] Q Γ l A :=
  Submodule.liftQ _ (mq Γ l A ∘ₗ f) fun x hx => by
    obtain ⟨p, rfl⟩ := hx
    exact mq_eq_zero_iff.2 ⟨f p, by simp⟩
theorem quotientMapModEll_mk (f : P₀ →ₗ[IntegralGroupRing₂ Γ] A) (x : P₀) : qm l f (mq Γ l P₀ x) = mq Γ l A (f x) := rfl
end

def post (M : Type) [AddCommGroup M] [Module (IntegralGroupRing₂ Γ) M] {X Y : Type} [AddCommGroup X]
    [Module (IntegralGroupRing₂ Γ) X] [AddCommGroup Y] [Module (IntegralGroupRing₂ Γ) Y] (a : X →ₗ[IntegralGroupRing₂ Γ] Y) :
    (M →ₗ[IntegralGroupRing₂ Γ] X) →+ (M →ₗ[IntegralGroupRing₂ Γ] Y) :=
  AddMonoidHom.mk' (fun z => a ∘ₗ z) fun _ _ => LinearMap.comp_add _ _ _
def pre (M : Type) [AddCommGroup M] [Module (IntegralGroupRing₂ Γ) M] {X Y : Type} [AddCommGroup X]
    [Module (IntegralGroupRing₂ Γ) X] [AddCommGroup Y] [Module (IntegralGroupRing₂ Γ) Y] (a : X →ₗ[IntegralGroupRing₂ Γ] Y) :
    (Y →ₗ[IntegralGroupRing₂ Γ] M) →+ (X →ₗ[IntegralGroupRing₂ Γ] M) :=
  AddMonoidHom.mk' (fun z => z ∘ₗ a) fun _ _ => LinearMap.add_comp _ _ _

variable [Fintype Γ] {𝔅 Cb Kx : Type} [AddCommGroup 𝔅]
  [Module (IntegralGroupRing₂ Γ) 𝔅] [AddCommGroup Cb] [Module (IntegralGroupRing₂ Γ) Cb] [AddCommGroup Kx] [Module (IntegralGroupRing₂ Γ) Kx]
  {l : ℕ} {C : Submodule (IntegralGroupRing₂ Γ) Cb} {d : Cb →ₗ[IntegralGroupRing₂ Γ] 𝔅} {ι : Kx →ₗ[IntegralGroupRing₂ Γ] Cb} {m n : ℕ} {A : Type}
  [AddCommGroup A] [Module (IntegralGroupRing₂ Γ) A] {φ₀ : (Fin m → IntegralGroupRing₂ Γ) →ₗ[IntegralGroupRing₂ Γ] 𝔅} {c : A →ₗ[IntegralGroupRing₂ Γ] C}
  {φ : A →ₗ[IntegralGroupRing₂ Γ] (Fin m → IntegralGroupRing₂ Γ)} {π : (Fin n → IntegralGroupRing₂ Γ) →ₗ[IntegralGroupRing₂ Γ] A}
  {M : Type} [AddCommGroup M] [Module (IntegralGroupRing₂ Γ) M]

theorem Res.ext (h : Res l C d φ₀ c φ π) {a b : A} (h1 : (c a : Cb) = c b) (h2 : φ a = φ b) :
    a = b := sub_eq_zero.1 (h.inj _ (by rw [map_sub, sub_eq_zero]; exact Subtype.ext h1)
      (by rw [map_sub, h2, sub_self]))

theorem Res.exists_lift_of_compatible_pair (h : Res l C d φ₀ c φ π) {Z : Type} [AddCommGroup Z] [Module (IntegralGroupRing₂ Γ) Z]
    (u : Z →ₗ[IntegralGroupRing₂ Γ] Cb) (v : Z →ₗ[IntegralGroupRing₂ Γ] (Fin m → IntegralGroupRing₂ Γ)) (hu : ∀ z, u z ∈ C)
    (e : ∀ z, d (u z) = φ₀ (v z)) : ∃ w : Z →ₗ[IntegralGroupRing₂ Γ] A, ∀ z, (c (w z) : Cb) = u z ∧ φ (w z) = v z := by
  obtain ⟨w, hw⟩ := fac ((C.subtype ∘ₗ c).prod φ)
    (fun a b e => h.ext (congrArg Prod.fst e) (congrArg Prod.snd e)) (u.prod v) fun z => by
      obtain ⟨a, h1, h2⟩ := h.ex ⟨u z, hu z⟩ (v z) (e z)
      exact ⟨a, Prod.ext (congrArg Subtype.val h1) h2⟩
  exact ⟨w, fun z => ⟨congrArg Prod.fst (hw z), congrArg Prod.snd (hw z)⟩⟩

theorem card_ker_post_eq_card_hom (hT : Tate l Γ C d ι) (h : Res l C d φ₀ c φ π) (hM : ∀ x : M, l • x = 0) :
    Nat.card (post M (q1 l π)).ker = Nat.card (M →ₗ[IntegralGroupRing₂ Γ] Kx) ∧
      (Finite M → Finite (M →ₗ[IntegralGroupRing₂ Γ] Kx)) := by
  have hl := hT.prime.ne_zero
  let K := LinearMap.ker (l • (LinearMap.id : Kx →ₗ[IntegralGroupRing₂ Γ] Kx))
  have hK : ∀ k : K, l • (k : Kx) = 0 := fun k => k.2
  obtain ⟨w, hw⟩ := h.exists_lift_of_compatible_pair (ι ∘ₗ K.subtype) 0
    (fun k => hT.tfC _ (by simp [← map_nsmul, hK])) (fun k => by simp [hT.ker])
  let e : K →ₗ[IntegralGroupRing₂ Γ] P1 l π := m1 l π ∘ₗ LinearMap.codRestrict (S1 l π)
    ((0 : K →ₗ[IntegralGroupRing₂ Γ] _).prod w) fun k => mem_S1.2 (by
      have : l • k = 0 := Subtype.ext (hK k)
      simp [← map_nsmul, this])
  have ei : Function.Injective e := (injective_iff_map_eq_zero e).2 fun k hk => by
    obtain ⟨p, h1, h2⟩ := m1_zero.1 hk
    obtain rfl : p = 0 := pi_groupRing_nsmul_cancel hl (h1.trans (smul_zero _).symm)
    have h3 : w k = 0 := h2.symm.trans (map_zero _)
    have := (hw k).1
    rw [h3] at this
    exact Subtype.ext (hT.inj (by simpa using this.symm))
  have es : ∀ x, q1 l π x = 0 → ∃ k, e k = x := fun x hx => by
    obtain ⟨x, rfl⟩ := m1_surj x
    obtain ⟨p, hp⟩ : ∃ p, l • p = x.1.1 := mq_eq_zero_iff.1 hx
    have h0 : l • (x.1.2 - π p) = 0 := by rw [smul_sub, ← mem_S1.1 x.2, ← hp, map_nsmul, sub_self]
    have h1 : φ (x.1.2 - π p) = 0 := pi_groupRing_nsmul_cancel hl (by rw [← map_nsmul, h0, map_zero, smul_zero])
    have h2 : l • (c (x.1.2 - π p) : Cb) = ι 0 := by
      rw [map_zero, ← Submodule.coe_smul_of_tower, ← map_nsmul, h0, map_zero]; rfl
    obtain ⟨k, hk⟩ := hT.tf _ 0 (by rw [h.sq, h1, map_zero]) h2
    have h3 : k ∈ K := hT.inj (by simpa [hk] using h2)
    refine ⟨⟨k, h3⟩, ?_⟩
    symm; rw [← sub_eq_zero]
    refine (map_sub _ _ _).symm.trans (m1_zero.2 ⟨p, by simpa using hp, ?_⟩)
    have : w ⟨k, h3⟩ = x.1.2 - π p := h.ext ((hw _).1.trans hk) ((hw _).2.trans h1.symm)
    simp [this]
  let F : (M →ₗ[IntegralGroupRing₂ Γ] Kx) → (post M (q1 l π)).ker := fun x =>
    ⟨e ∘ₗ x.codRestrict K fun y => by simp [K, ← map_nsmul, hM],
      LinearMap.ext fun y => mq_eq_zero_iff.2 ⟨0, smul_zero _⟩⟩
  have Fi : Function.Injective F := fun a b hab => LinearMap.ext fun y =>
    congrArg Subtype.val (ei (LinearMap.congr_fun (congrArg Subtype.val hab) y))
  refine ⟨(Nat.card_eq_of_bijective F ⟨Fi, fun z => ?_⟩).symm, fun _ => ?_⟩
  · obtain ⟨t, ht⟩ := fac e ei z.1 fun y => es _ (LinearMap.congr_fun z.2 y)
    exact ⟨K.subtype ∘ₗ t, Subtype.ext (LinearMap.ext ht)⟩
  · have := h.fin
    have : Finite (M →ₗ[IntegralGroupRing₂ Γ] P1 l π) := finite_groupRing_linearMap
    exact Finite.of_injective F Fi

theorem h2bound (hT : Tate l Γ C d ι) (h : Res l C d φ₀ c φ π) [Finite M] (hM : ∀ x : M, l • x = 0)
    (hc : Nat.card (Q Γ l (Fin m → IntegralGroupRing₂ Γ) →ₗ[IntegralGroupRing₂ Γ] M) * Nat.card (P1 l π →ₗ[IntegralGroupRing₂ Γ] M) =
        Nat.card (Q Γ l (Fin n → IntegralGroupRing₂ Γ) →ₗ[IntegralGroupRing₂ Γ] M) * Nat.card M) :
    Finite ((A →ₗ[IntegralGroupRing₂ Γ] M) ⧸ (pre M φ).range) ∧
    Nat.card ((A →ₗ[IntegralGroupRing₂ Γ] M) ⧸ (pre M φ).range) * Nat.card M ≤
      Nat.card ((𝔅 ⧸ C.map d) →ₗ[IntegralGroupRing₂ Γ] M) * Nat.card (M →ₗ[IntegralGroupRing₂ Γ] Kx) := by
  have := Fact.mk hT.prime
  have hl := hT.prime.ne_zero
  have := h.fin
  have := hT.fg
  have := fin_Q (Γ := Γ) (X := Fin m → IntegralGroupRing₂ Γ) hl
  have := fin_Q (Γ := Γ) (X := Fin n → IntegralGroupRing₂ Γ) hl
  have := fin_Q (Γ := Γ) (X := 𝔅 ⧸ C.map d) hl
  have : Finite (M →ₗ[IntegralGroupRing₂ Γ] P1 l π) := finite_groupRing_linearMap
  have : Finite (P1 l π →ₗ[IntegralGroupRing₂ Γ] M) := finite_groupRing_linearMap
  have : Finite (Q Γ l (Fin n → IntegralGroupRing₂ Γ) →ₗ[IntegralGroupRing₂ Γ] M) := finite_groupRing_linearMap
  have : Finite (Q Γ l (Fin m → IntegralGroupRing₂ Γ) →ₗ[IntegralGroupRing₂ Γ] M) := finite_groupRing_linearMap
  have : Finite (Q Γ l (𝔅 ⧸ C.map d) →ₗ[IntegralGroupRing₂ Γ] M) := finite_groupRing_linearMap
  have : Finite ((𝔅 ⧸ C.map d) →ₗ[IntegralGroupRing₂ Γ] M) :=
    Nat.finite_of_card_ne_zero (by rw [← card_Q hM]; exact Nat.card_pos.ne')
  choose t ht using fun f : A →ₗ[IntegralGroupRing₂ Γ] M => descQL hM (f ∘ₗ π)
  let G : (A →ₗ[IntegralGroupRing₂ Γ] M) → (pre M (q1 l π)).ker := fun f => ⟨t f, LinearMap.ext fun x => by
    obtain ⟨x, rfl⟩ := m1_surj x
    change t f (q1 l π (m1 l π x)) = 0
    rw [q1_mk, ht, LinearMap.comp_apply, mem_S1.1 x.2, map_nsmul, hM]⟩
  have Gi : Function.Injective G := fun f g e => LinearMap.ext fun a => by
    obtain ⟨p, b, rfl⟩ := h.existsEqAddSmul₂ a
    have e' : t f = t g := congrArg Subtype.val e
    have : f (π p) = g (π p) := (ht f p).symm.trans (e' ▸ ht g p)
    simp [this, hM]
  have : Finite (A →ₗ[IntegralGroupRing₂ Γ] M) := Finite.of_injective G Gi
  have a1 := Nat.card_le_card_of_injective G Gi
  have a2 := card_eq_card_ker_mul_card_range₂ (pre M (q1 l π))
  have a3 := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup (pre M φ).range
  have a4 := card_eq_card_ker_mul_card_range₂ (pre M φ)
  have a5 : Nat.card (pre M φ).ker ≤ Nat.card ((𝔅 ⧸ C.map d) →ₗ[IntegralGroupRing₂ Γ] M) := by
    choose s hs using fun f : (pre M φ).ker => desc ((C.map d).mkQ ∘ₗ φ₀) (fun b => by
      obtain ⟨b, rfl⟩ := Submodule.mkQ_surjective _ b
      obtain ⟨x, f, rfl⟩ := h.onto (b := b)
      refine ⟨-f, (Submodule.Quotient.eq _).2 ⟨-x, neg_mem x.2, ?_⟩⟩
      simp; abel) f.1 fun x hx => by
        obtain ⟨y, hy, e⟩ := (Submodule.Quotient.mk_eq_zero _).1 hx
        obtain ⟨a, -, rfl⟩ := h.ex ⟨y, hy⟩ x e
        exact LinearMap.congr_fun f.2 a
    exact Nat.card_le_card_of_injective s fun f g e => Subtype.ext (LinearMap.ext fun x => by
      rw [← hs, ← hs, e])
  obtain ⟨T, hT'⟩ := exT M hM
  obtain ⟨B1, hB1⟩ := exP hT' h.hig
  obtain ⟨B0, hB0⟩ := exP hT' (satisfiesHigman_quotient_ell (l := l) (satisfiesHigman_fin_pi_groupRing (Γ := Γ) n))
  have a6 := perp (U := (pre M (q1 l π)).range) (fun u => Subtype.ext (by ext; simp [hM]))
    (B1.comp (pre M (q1 l π)).range.subtype).flip
  have a7 : Nat.card (B1.comp (pre M (q1 l π)).range.subtype).flip.ker ≤
      Nat.card (post M (q1 l π)).ker :=
    AddSubgroup.card_le_of_le fun z hz => hB0.higmanPairing_nondegenerate_right hT' hM Q_kill _ fun f =>
      (hB1.adj hB0 _ f z).symm.trans (DFunLike.congr_fun hz ⟨_, f, rfl⟩)
  rw [(card_ker_post_eq_card_hom hT h hM).1] at a7
  rw [← card_flip hM P1_kill h.hig] at a6
  rw [← card_Q hM] at a4
  refine ⟨inferInstance, Nat.le_of_mul_le_mul_left ?_
    (Nat.card_pos (α := Q Γ l (Fin n → IntegralGroupRing₂ Γ) →ₗ[IntegralGroupRing₂ Γ] M))⟩
  rw [mul_left_comm, ← hc, a4, a2]
  rw [a3] at a1
  calc _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul_right _ a5)
        (a6.trans (Nat.mul_le_mul_right _ a7)))
    _ = (Nat.card ((A →ₗ[IntegralGroupRing₂ Γ] M) ⧸ (pre M φ).range) * Nat.card (pre M φ).range) *
        Nat.card (pre M (q1 l π)).range *
        (Nat.card ((𝔅 ⧸ C.map d) →ₗ[IntegralGroupRing₂ Γ] M) * Nat.card (M →ₗ[IntegralGroupRing₂ Γ] Kx)) := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ a1)
end PolarisedDeformation.GreenbergWilesCohomology.AbstractTraceModEll
end
end
section

open scoped Classical
noncomputable section
namespace PolarisedDeformation.GreenbergWilesCohomology
open AbstractTraceModEll

theorem algOb (h1 : T.NakayamaRimKernel) (h2 : T.Cartan) (h3 : T.Euler) : T.AlgebraicObstructionBound := by
  intro l Γ _ _ 𝔅 Cb Kx _ _ _ _ _ _ C d ι k M W 𝒲 _ _ _ _ _ _ _ _ _ _ _ r ϖ ϖ' j τ hT hk sϖ ij ex
    hτ hlt
  have hM : ∀ x : M, l • x = 0 := fun x => by rw [← Nat.cast_smul_eq_nsmul k, hk, zero_smul]
  obtain ⟨m, n, A, _, _, φ₀, c, φ, π, h, hc⟩ := setup h1 h2 h3 hT M hM
  obtain ⟨fin, hb⟩ := h2bound hT h hM hc
  have hlt' := Nat.lt_of_mul_lt_mul_right (hb.trans_lt hlt)
  obtain ⟨ft, hft⟩ := lift ϖ' (ϖ ∘ₗ φ₀) fun z => sϖ _
  obtain ⟨ob, hob⟩ := fac j ij (τ ∘ₗ c - ft ∘ₗ φ) fun a => (ex _).1 (by
    simp [hτ, hft, h.sq])
  let σ : (Fin r → k) → (Fin r → M) →ₗ[IntegralGroupRing₂ Γ] M := fun u => ∑ i, u i • LinearMap.proj i
  have hσ : ∀ u v, σ u v = ∑ i, u i • v i := fun u v => by simp [σ]
  obtain ⟨u₁, u₂, ne, e⟩ : ∃ u₁ u₂ : Fin r → k, u₁ ≠ u₂ ∧
      (QuotientAddGroup.mk (σ u₁ ∘ₗ ob) : _ ⧸ (pre M φ).range) = QuotientAddGroup.mk (σ u₂ ∘ₗ ob) := by
    by_contra! H
    have := Nat.card_le_card_of_injective
      (fun u => (QuotientAddGroup.mk (σ u ∘ₗ ob) : _ ⧸ (pre M φ).range))
      fun a b e => by_contra fun ne => H a b ne e
    rw [Nat.card_fun, Nat.card_eq_fintype_card (α := Fin r), Fintype.card_fin] at this
    omega
  obtain ⟨η, hη⟩ := QuotientAddGroup.eq.1 e
  have hu : u₂ - u₁ ≠ 0 := sub_ne_zero.2 ne.symm
  have hη' : ∀ a, η (φ a) = σ (u₂ - u₁) (ob a) := fun a => by
    refine (LinearMap.congr_fun hη a).trans ?_
    simp only [LinearMap.add_apply, LinearMap.neg_apply, LinearMap.comp_apply, hσ, Pi.sub_apply,
      sub_smul, Finset.sum_sub_distrib]
    abel
  generalize u₂ - u₁ = u at hu hη'
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hu
  obtain ⟨ηt, hηt⟩ := lift (σ u) η fun z => ⟨Pi.single i ((u i)⁻¹ • η z), by
    rw [hσ, Finset.sum_eq_single i (fun b _ hb => by simp [hb]) (by simp)]
    simp [smul_smul, mul_inv_cancel₀ (show u i ≠ 0 from hi)]⟩
  refine ⟨u, hu, LinearMap.ker (σ u), fun v => by rw [LinearMap.mem_ker, hσ], ?_⟩
  obtain ⟨x, hx⟩ := desc ((d ∘ₗ C.subtype).coprod (-φ₀))
    (fun b => by
      obtain ⟨y, f, e⟩ := h.onto b
      exact ⟨(y, f), by simpa [sub_eq_add_neg] using e⟩)
    (((LinearMap.ker (σ u)).map j).mkQ ∘ₗ τ.coprod (-ft - j ∘ₗ ηt)) (by
      rintro ⟨y, f⟩ e
      obtain ⟨a, rfl, rfl⟩ := h.ex y f (by simpa [add_neg_eq_zero] using e)
      refine (Submodule.Quotient.mk_eq_zero _).2 ⟨ob a - ηt (φ a), ?_, ?_⟩
      · simp [hηt, hη']
      · simp [hob]; abel)
  refine ⟨x, fun y => by simpa using hx (y, 0), fun b => ?_⟩
  obtain ⟨y, f, rfl⟩ := h.onto b
  refine ⟨τ y + (-ft f - j (ηt f)), by simpa [sub_eq_add_neg] using hx (y, f), ?_⟩
  simp [hτ, hft, ex.apply_apply_eq_zero, sub_eq_add_neg]
end PolarisedDeformation.GreenbergWilesCohomology
end
end
