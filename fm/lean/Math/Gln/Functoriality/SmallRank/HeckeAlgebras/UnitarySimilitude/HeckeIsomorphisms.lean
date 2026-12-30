import Gln.Functoriality.SmallRank.HeckeAlgebras.UnitarySimilitude.FixedVectors
import Gln.Functoriality.SmallRank.Statements.UnitaryShimura.TowerCohomology
section
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitarySimilitudeShimura
namespace HS
open Hk
variable {Γ : Type} [Group Γ] {K : Subgroup Γ} {V : Type} [AddCommGroup V] [Module ℂ V]
  {ρ : Γ →* Module.End ℂ V}

theorem st2 {P P' : Submodule ℂ V} (hP : IsStableSubmodule₁₂ ρ P) (hP' : IsStableSubmodule₁₂ ρ P') : IsStableSubmodule₁₂ (pr2 ρ) (P.prod P') :=
  fun g _ hz => ⟨hP g _ hz.1, hP' g _ hz.2⟩

theorem iso [TopologicalSpace Γ] [IsTopologicalGroup Γ] (hKo : IsOpen (K : Set Γ))
    (hKc : IsCompact (K : Set Γ)) {P P' : Submodule ℂ V} (hP : Irr ρ P) (hP' : Irr ρ P')
    (hne : P ⊓ subgroupFixedVectors K ρ ≠ ⊥) (T : ↥(P ⊓ subgroupFixedVectors K ρ) ≃ₗ[ℂ] ↥(P' ⊓ subgroupFixedVectors K ρ))
    (hT : ∀ φ, HFn K φ → ∀ x y : ↥(P ⊓ subgroupFixedVectors K ρ), (y : V) = hk K ρ φ x →
      (T y : V) = hk K ρ φ (T x)) :
    ∃ Φ : P ≃ₗ[ℂ] P', ∀ g (f f' : P), (f' : V) = ρ g f → (Φ f' : V) = ρ g (Φ f) := by
  let G : ↥(P ⊓ subgroupFixedVectors K ρ) →ₗ[ℂ] V × V :=
    (P ⊓ subgroupFixedVectors K ρ).subtype.prod ((P' ⊓ subgroupFixedVectors K ρ).subtype ∘ₗ T.toLinearMap)
  have hG : ∀ x, G x = ((x : V), (T x : V)) := fun _ => rfl
  have hW : LinearMap.range G ≤ subgroupFixedVectors K (pr2 ρ) := by
    rintro _ ⟨x, rfl⟩
    rw [hG]
    exact mk_mem_fixedVectors_prodRepresentation x.2.2 (T x).2.2
  have hst : ∀ φ, HFn K φ → ∀ z ∈ LinearMap.range G, hk K (pr2 ρ) φ z ∈ LinearMap.range G := by
    rintro φ hφ _ ⟨x, rfl⟩
    have hy : hk K ρ φ (x : V) ∈ P ⊓ subgroupFixedVectors K ρ := ⟨hk_mem hP.2.1 hφ x.2.1, heckeOperator_mem_fixedVectors₃ hφ x.2.2⟩
    refine ⟨⟨_, hy⟩, ?_⟩
    rw [hk2 hφ, hG, hG]
    exact Prod.ext rfl (hT φ hφ x ⟨_, hy⟩ rfl)
  have hkey := key hKo hKc hW hst
  set Q := orb (pr2 ρ) (LinearMap.range G) with hQdef
  have hQ : IsStableSubmodule₁₂ (pr2 ρ) Q := orb_st _
  have hGQ : ∀ x, G x ∈ Q := fun x => le_orb _ ⟨x, rfl⟩
  have hle : Q ≤ P.prod P' := orb_le (st2 hP.2.1 hP'.2.1) (by
    rintro _ ⟨x, rfl⟩
    exact ⟨x.2.1, (T x).2.1⟩)
  obtain ⟨x₀, hx₀, hx₀'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  let x : ↥(P ⊓ subgroupFixedVectors K ρ) := ⟨x₀, hx₀⟩
  have hx : (x : V) ≠ 0 := hx₀'
  have hTx : (T x : V) ≠ 0 := fun h => hx (by
    have : T x = 0 := Subtype.ext h
    simpa using congrArg Subtype.val ((LinearEquiv.map_eq_zero_iff T).1 this))
  have h3 : ∀ f : V, (f, (0 : V)) ∈ Q → f = 0 := by
    intro f hf
    by_contra hf0
    have hc : Q.comap (LinearMap.inl ℂ V V) = P := by
      refine (hP.2.2 _ (fun a ha => (hle ha).1) (fun g a ha => ?_)).resolve_left ?_
      · have := hQ g _ ha
        simpa [prodRepresentation_apply] using this
      · intro hb
        have hm : f ∈ Q.comap (LinearMap.inl ℂ V V) := hf
        rw [hb] at hm
        exact hf0 ((Submodule.mem_bot ℂ).1 hm)
    have hm : (x : V) ∈ Q.comap (LinearMap.inl ℂ V V) := by rw [hc]; exact x.2.1
    obtain ⟨y, hy⟩ := hkey ⟨hm, mk_mem_fixedVectors_prodRepresentation x.2.2 (zero_mem _)⟩
    rw [hG] at hy
    have e1 : (y : V) = x := congrArg Prod.fst hy
    have e2 : (T y : V) = 0 := congrArg Prod.snd hy
    have : y = 0 := (LinearEquiv.map_eq_zero_iff T).1 (Subtype.ext e2)
    exact hx (by rw [← e1, this]; rfl)
  have h4 : ∀ f : V, ((0 : V), f) ∈ Q → f = 0 := by
    intro f hf
    by_contra hf0
    have hc : Q.comap (LinearMap.inr ℂ V V) = P' := by
      refine (hP'.2.2 _ (fun a ha => (hle ha).2) (fun g a ha => ?_)).resolve_left ?_
      · have := hQ g _ ha
        simpa [prodRepresentation_apply] using this
      · intro hb
        have hm : f ∈ Q.comap (LinearMap.inr ℂ V V) := hf
        rw [hb] at hm
        exact hf0 ((Submodule.mem_bot ℂ).1 hm)
    have hm : (T x : V) ∈ Q.comap (LinearMap.inr ℂ V V) := by rw [hc]; exact (T x).2.1
    obtain ⟨y, hy⟩ := hkey ⟨hm, mk_mem_fixedVectors_prodRepresentation (zero_mem _) (T x).2.2⟩
    rw [hG] at hy
    have e1 : (y : V) = 0 := congrArg Prod.fst hy
    have e2 : (T y : V) = T x := congrArg Prod.snd hy
    have : y = 0 := Subtype.ext e1
    rw [this, map_zero] at e2
    exact hTx e2.symm
  exact goursat hP hP' hQ (fun z hz => hle hz) ⟨_, hGQ x, hx⟩ ⟨_, hGQ x, hTx⟩ h3 h4

end HS

theorem D.irr_of {Γ : Type} [Group Γ] [TopologicalSpace Γ] {P : Submodule ℂ (Γ → ℂ)}
    (h : D.IsIrreducibleSmoothSubrep Γ P) : HS.Irr (rt Γ) P := h.2

theorem D.stSimple : D.StSimple := by
  intro Γ _ _ _ K P P' hKo hKc hP hP'
  exact ⟨fun W hW hst => HS.simple hKo hKc (D.irr_of hP) hW hst,
    fun hne T hT => HS.iso hKo hKc (D.irr_of hP) (D.irr_of hP') hne T hT⟩
end UnitarySimilitudeShimura
end
end
section
open scoped NumberField Matrix Classical
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitarySimilitudeShimura
namespace ParahoricTrace₂
variable {E : Type} [Field E] [NumberField E] (w : Pl E) (N : ℕ) [NeZero N]
def KPw : Subgroup (GLw w N) :=
  Subgroup.closure {g | g ∈ IntegralGLSet w N ∧ ∀ i : Fin N, i ≠ 0 → Valued.v (g.val i 0) < 1}
def IsUniW (n : GLw w N) : Prop := ∀ i j : Fin N, i ≠ 0 ∨ j = 0 → n.val i j = if i = j then 1 else 0
def Mw : Subgroup (GLw w N) :=
  Subgroup.closure {g | ∀ i : Fin N, i ≠ 0 → g.val i 0 = 0 ∧ g.val 0 i = 0}
def SlopeW (m : GLw w N) : Prop := (∀ i : Fin N, i ≠ 0 → m.val i 0 = 0) ∧
  ∀ i j : Fin N, i ≠ 0 → j ≠ 0 → Valued.v (m.val i j) < Valued.v (m.val 0 0)
def ctW (φ : GLw w N → ℤ) (m : GLw w N) : ℤ :=
  ∑ᶠ δ : GLw w N ⧸ KOs w N, if ∃ n, IsUniW w N n ∧ ((n * m : GLw w N) : GLw w N ⧸ KOs w N) = δ then φ δ.out else 0
def IsDiagFirstEntryValuation (r : ℕ) (u : GLw w N) : Prop := u ∈ Mw w N ∧ Valued.v (u.val 0 0) = WithZero.exp (r : ℤ) ∧
  ∀ i j : Fin N, i ≠ 0 → j ≠ 0 → u.val i j = if i = j then 1 else 0
structure IsParahoricExtensionOfLeviFunction (f : Mw w N → ℤ) (F : GLw w N → ℤ) : Prop where
  hf : HFn ((KOs w N).subgroupOf (Mw w N)) f
  sl : ∀ m, f m ≠ 0 → SlopeW w N m.1
  hF : HFn (KPw w N) F
  res : ∀ m : Mw w N, SlopeW w N m.1 → F m.1 = f m
  supp : ∀ g, F g ≠ 0 → ∃ a ∈ KPw w N, ∃ b ∈ KPw w N, ∃ m : Mw w N, SlopeW w N m.1 ∧ g = a * m.1 * b
def ParahoricDoubleCosetIndicator : GLw w N → ℤ :=
  {g | ∃ a ∈ KPw w N, ∃ b ∈ KPw w N, ∃ t, IsDiagFirstEntryValuation w N 1 t ∧ g = a * t * b}.indicator 1
def LR (B : GLw w N → ℤ) : Prop := (∀ a ∈ KPw w N, ∀ g, B (a * g) = B g) ∧
  (∀ a ∈ KOs w N, ∀ g, B (g * a) = B g) ∧ {δ : GLw w N ⧸ KOs w N | B δ.out ≠ 0}.Finite
section
variable {V : Type} [AddCommGroup V] [Module ℂ V]
def IsSmoothRepresentation₂ (ρ : GLw w N →* Module.End ℂ V) : Prop := ∀ x, IsOpen {g | ρ g x = x}
def Adm (ρ : GLw w N →* Module.End ℂ V) : Prop := IsSmoothRepresentation₂ w N ρ ∧ ∀ J : Subgroup (GLw w N),
  IsOpen (J : Set (GLw w N)) → IsCompact (J : Set (GLw w N)) → FiniteDimensional ℂ (subgroupFixedVectors J ρ)
def UInvertiblePart (ρ : GLw w N →* Module.End ℂ V) : Submodule ℂ V :=
  ⨅ k : ℕ, (subgroupFixedVectors (KPw w N) ρ).map (hk (KPw w N) ρ (ParahoricDoubleCosetIndicator w N) ^ k)
end
def L1 : Prop := ∀ (E : Type) [Field E] [NumberField E] (w : Pl E) (N : ℕ) [NeZero N] (V : Type) [AddCommGroup V]
  [Module ℂ V] (ρ : GLw w N →* Module.End ℂ V) (T F : GLw w N → ℤ) (r : ℕ) (u : GLw w N),
  IsSmoothRepresentation₂ w N ρ → HFn (KOs w N) T → 0 < r → IsDiagFirstEntryValuation w N r u → IsParahoricExtensionOfLeviFunction w N (fun m => ctW w N T (m.1 * u⁻¹)) F →
  (∀ x ∈ subgroupFixedVectors (KPw w N) ρ, hk (KPw w N) ρ F (hk (KPw w N) ρ (ParahoricDoubleCosetIndicator w N) x) =
    hk (KPw w N) ρ (ParahoricDoubleCosetIndicator w N) (hk (KPw w N) ρ F x)) ∧
  (∀ x ∈ subgroupFixedVectors (KPw w N) ρ, ∀ k : ℕ, (hk (KPw w N) ρ (ParahoricDoubleCosetIndicator w N) ^ k) x = 0 → (hk (KPw w N) ρ F ^ k) x = 0) ∧
  ∀ B, LR w N B → ∀ x ∈ subgroupFixedVectors (KOs w N) ρ, ∃ s : ℕ,
    (hk (KPw w N) ρ (ParahoricDoubleCosetIndicator w N) ^ s) (hk (KPw w N) ρ F (hk (KOs w N) ρ B x)) =
      (hk (KPw w N) ρ (ParahoricDoubleCosetIndicator w N) ^ (s + r)) (hk (KOs w N) ρ B (hk (KOs w N) ρ T x))
def L2 : Prop := ∀ (E : Type) [Field E] [NumberField E] (w : Pl E) (N : ℕ) [NeZero N] (V : Type) [AddCommGroup V]
  [Module ℂ V] (ρ : GLw w N →* Module.End ℂ V) (a : Module.End ℂ V) (y : V) (α : Fin N → ℂ) (r : ℕ),
  Adm w N ρ → (∀ g, a * ρ g = ρ g * a) →
  subgroupFixedVectors (KPw w N) ρ = ⨆ (B : {B // LR w N B}), (subgroupFixedVectors (KOs w N) ρ).map (hk (KOs w N) ρ B.1) →
  (∀ T, HFn (KOs w N) T → ∃ s : ℂ, ∀ x ∈ subgroupFixedVectors (KOs w N) ρ, hk (KOs w N) ρ T x = s • x) →
  y ≠ 0 → EigV w N ρ y α → (∀ i j, α j ≠ (qw w : ℂ) * α i) →
  trOn (UInvertiblePart w N ρ) (a * hk (KPw w N) ρ (ParahoricDoubleCosetIndicator w N) ^ r) =
    (∑ i, ((qw w : ℂ) ^ (N - 1) / α i) ^ r) * trOn (subgroupFixedVectors (KOs w N) ρ) a
def L3 : Prop := ∀ (E : Type) [Field E] [NumberField E] (w : Pl E) (N : ℕ) [NeZero N] (V : Type) [AddCommGroup V]
  [Module ℂ V] (ρ : GLw w N →* Module.End ℂ V) (Ψ D F : GLw w N → ℤ) (r : ℕ) (u : GLw w N),
  Adm w N ρ → subgroupFixedVectors (KOs w N) ρ = ⊥ → IsResultantHeckeFunction w N D → HFn (KOs w N) Ψ → 0 < r → IsDiagFirstEntryValuation w N r u →
  IsParahoricExtensionOfLeviFunction w N (fun m => ctW w N (conv (KOs w N) Ψ D) (m.1 * u⁻¹)) F →
  ∀ x ∈ subgroupFixedVectors (KPw w N) ρ, ∃ k : ℕ, (hk (KPw w N) ρ F ^ k) x = 0
end ParahoricTrace₂
end UnitarySimilitudeShimura
end
end
