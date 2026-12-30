import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroGluing.Defs

namespace AbsoluteGrothendieck.AdicCharacterTraces
open AbsoluteGrothendieck.GenusZeroProLGluing (A1)
noncomputable section
variable (l : ℕ) [Fact l.Prime]

section Tr
variable {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
def ContinuousLadicHoms (N : Subgroup E) : Submodule ℚ_[l] (N → ℚ_[l]) where
  carrier := {lam | Continuous lam ∧ ∀ u v : N, lam (u * v) = lam u + lam v}
  zero_mem' := ⟨continuous_const, fun _ _ => by simp⟩
  add_mem' := fun {a b} ha hb => ⟨ha.1.add hb.1, fun u v => by
    simp only [Pi.add_apply, ha.2 u v, hb.2 u v]; ring⟩
  smul_mem' := fun c {a} ha => ⟨ha.1.const_smul c, fun u v => by
    simp only [Pi.smul_apply, ha.2 u v, smul_add]⟩
def act (N : Subgroup E) [N.Normal] (e : E) : ContinuousLadicHoms l N →ₗ[ℚ_[l]] ContinuousLadicHoms l N :=
  (LinearMap.funLeft ℚ_[l] ℚ_[l] (MulAut.conjNormal e⁻¹ : N → N)).restrict fun lam h =>
    ⟨h.1.comp (continuous_induced_rng.2 (by
      show Continuous fun u : N => e⁻¹ * (u : E) * e⁻¹⁻¹
      fun_prop)), fun u v => by simp only [LinearMap.funLeft_apply, map_mul, h.2]⟩
def Tr (N : Subgroup E) [N.Normal] (e : E) : ℚ_[l] := LinearMap.trace ℚ_[l] (ContinuousLadicHoms l N) (act l N e)
end Tr

section De
variable {G : Type} [Group G] {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {E' : Type} [Group E'] [TopologicalSpace E'] [IsTopologicalGroup E']
omit [IsTopologicalGroup E] in
def Chr (pr : E →* G) (N : Subgroup E) : Prop := N ≤ pr.ker ∧ IsOpen {f : pr.ker | (f : E) ∈ N} ∧
  ∀ α : MulAut pr.ker, Continuous α → ∀ f : pr.ker, (f : E) ∈ N → (α f : E) ∈ N
def TrEq (pr : E →* G) (N : Subgroup E) [N.Normal] (δ : MulAut pr.ker) : Prop :=
  ∃ W : Subgroup E, IsOpen (W : Set E) ∧ ∀ e ∈ W, ∀ s : pr.ker, Tr l N ((δ s : E) * e) = Tr l N ((s : E) * e)
def PreservesClassesAndTraces (pr : E →* G) {n : ℕ} (x : Fin n → pr.ker) (δ : MulAut pr.ker) : Prop :=
  A1 x δ ∧ ∀ (N : Subgroup E) [N.Normal], Chr pr N → TrEq l pr N δ
def ClassTracePreservingAutsInner (pr : E →* G) {n : ℕ} (x : Fin n → pr.ker) : Prop :=
  ∀ δ : MulAut pr.ker, PreservesClassesAndTraces l pr x δ → ∃ g : pr.ker, ∀ y : pr.ker, δ y = g * y * g⁻¹
omit [IsTopologicalGroup E] [IsTopologicalGroup E'] in
def IsMarkedKernelIso {pr : E →* G} {pr' : E' →* G} {n : ℕ} (x : Fin n → pr.ker) (x' : Fin n → pr'.ker)
    (θ : pr'.ker ≃* pr.ker) : Prop := Continuous θ ∧ ∀ c : Fin n, IsConj (θ (x' c)) (x c)
omit [TopologicalSpace E] [IsTopologicalGroup E] [TopologicalSpace E'] [IsTopologicalGroup E'] in
def Cor {pr : E →* G} {pr' : E' →* G} (θ : pr'.ker ≃* pr.ker) (N : Subgroup E) (N' : Subgroup E') : Prop :=
  N ≤ pr.ker ∧ ∀ s : pr'.ker, (θ s : E) ∈ N ↔ (s : E') ∈ N'
def TrI {pr : E →* G} {pr' : E' →* G} (θ : pr'.ker ≃* pr.ker) (N : Subgroup E) [N.Normal] (N' : Subgroup E')
    [N'.Normal] : Prop := ∃ W : Subgroup (E × E'), IsOpen (W : Set (E × E')) ∧ ∀ w ∈ W, pr w.1 = pr' w.2 →
  ∀ s : pr'.ker, Tr l N ((θ s : E) * w.1) = Tr l N' ((s : E') * w.2)
def Star {pr : E →* G} {pr' : E' →* G} {n : ℕ} (x : Fin n → pr.ker) (x' : Fin n → pr'.ker)
    (θ : pr'.ker ≃* pr.ker) : Prop := IsMarkedKernelIso x x' θ ∧ ∀ (N : Subgroup E) [N.Normal] (N' : Subgroup E') [N'.Normal],
  Chr pr' N' → Cor θ N N' → TrI l θ N N'
omit [TopologicalSpace E] [IsTopologicalGroup E] [TopologicalSpace E'] [IsTopologicalGroup E'] in
def pairConjActionOnIso {pr : E →* G} {pr' : E' →* G} (e : E) (e' : E') (θ : pr'.ker ≃* pr.ker) : pr'.ker ≃* pr.ker :=
  ((MulAut.conjNormal e'⁻¹ : MulAut pr'.ker).trans θ).trans (MulAut.conjNormal e : MulAut pr.ker)
omit [IsTopologicalGroup E] [IsTopologicalGroup E'] in
def Stab {pr : E →* G} {pr' : E' →* G} {n : ℕ} (x : Fin n → pr.ker) (x' : Fin n → pr'.ker) : Prop :=
  ∀ (e : E) (e' : E') (θ : pr'.ker ≃* pr.ker), pr e = pr' e' → IsMarkedKernelIso x x' θ → IsMarkedKernelIso x x' (pairConjActionOnIso e e' θ)
end De

omit [Fact l.Prime] in
def GeneratesDenseSubgroup {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] {n : ℕ} (x : Fin n → F) : Prop :=
  (Subgroup.closure (Set.range x)).topologicalClosure = ⊤

end
end AbsoluteGrothendieck.AdicCharacterTraces
