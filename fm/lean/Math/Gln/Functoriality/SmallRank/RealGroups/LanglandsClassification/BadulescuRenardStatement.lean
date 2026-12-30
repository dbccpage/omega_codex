import Gln.Functoriality.SmallRank.AutomorphicForms.Definitions.LocalLanglands
open Matrix MeasureTheory
set_option linter.unusedSectionVars false
noncomputable section
namespace AutomorphicRepresentationsGL.BadulescuRenardClassification
variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}
abbrev Md (𝕜 : Type) [RCLike 𝕜] : Type := Σ m : ℕ, Submodule ℂ (GL (Fin m) 𝕜 → ℂ)
def Eqv (x y : Md 𝕜) : Prop := ∃ m P P', x = ⟨m, P⟩ ∧ y = ⟨m, P'⟩ ∧ Maps (MonoidHom.id _) P P'
def nu (g : GL (Fin n) 𝕜) : ℝ := ‖g.val.det‖ ^ Module.finrank ℝ 𝕜
def G1 (𝕜 : Type) [RCLike 𝕜] (n : ℕ) : Subgroup (GL (Fin n) 𝕜) := Subgroup.closure {g | nu g = 1}
def InD (x : Md 𝕜) (e : ℝ) : Prop := 0 < x.1 ∧ IsIrreducibleAdmissibleLieKModule x.2 ∧ ∃ V, IsGK V ∧ Maps (MonoidHom.id _) x.2 V ∧
  ∀ φ ∈ V, (∀ (z : 𝕜ˣ) g, ‖φ (g * GeneralLinearGroup.scalar _ z)‖ =
      nu (GeneralLinearGroup.scalar (Fin x.1) z) ^ e * ‖φ g‖) ∧
    ∃ (_ : MeasurableSpace (G1 𝕜 x.1)) (_ : BorelSpace (G1 𝕜 x.1)) (μ : Measure (G1 𝕜 x.1)),
      μ.IsHaarMeasure ∧ MemLp (fun g : G1 𝕜 x.1 => φ g) 2 μ
def InP (β : SymplecticTransfer.Blocks n) {m : Fin β.r → ℕ} (o : ∀ i, Fin (m i) ≃o β.B i) (l : ∀ i, GL (Fin (m i)) 𝕜)
    (p : GL (Fin n) 𝕜) : Prop :=
  (∀ a b, β.blk b < β.blk a → p.val a b = 0) ∧ ∀ i a b, p.val (o i a).1 (o i b).1 = (l i).val a b
def leviTensor {r : ℕ} (d : Fin r → Md 𝕜) : Submodule ℂ ((∀ i, GL (Fin (d i).1) 𝕜) → ℂ) :=
  Submodule.span ℂ {F | ∃ φ : ∀ i, GL (Fin (d i).1) 𝕜 → ℂ, (∀ i, φ i ∈ (d i).2) ∧ F = fun l => ∏ i, φ i (l i)}
def ind (β : SymplecticTransfer.Blocks n) (d : Fin β.r → Md 𝕜) (o : ∀ i, Fin (d i).1 ≃o β.B i) :
    Submodule ℂ (GL (Fin n) 𝕜 → ℂ) :=
  Submodule.span ℂ {f | SmoothG f ∧ IsRightTranslationFinite (UnitaryMaximalCompact 𝕜 (Fin n)) f ∧ ∀ k ∈ UnitaryMaximalCompact 𝕜 (Fin n), ∃ F ∈ leviTensor d,
    ∀ l p, InP β o l p → f (p * k) = (∏ i, (nu (l i) : ℂ) ^ β.rho i) * F l}
structure SD (𝕜 : Type) [RCLike 𝕜] (n : ℕ) where
  β : SymplecticTransfer.Blocks n
  d : Fin β.r → Md 𝕜
  o : ∀ i, Fin (d i).1 ≃o β.B i
  std : ∃ e, (∀ i, InD (d i) (e i)) ∧ Antitone e
def SD.lam (D : SD 𝕜 n) := ind D.β D.d D.o
def ArchimedeanLanglandsClassification₃ (𝕜 : Type) [RCLike 𝕜] : Prop := ∀ n : ℕ,
  (∀ D : SD 𝕜 n, ∃ M, IsIrreducibleAdmissibleLieKModule M ∧ Maps (MonoidHom.id _) D.lam M) ∧
  (∀ (D D' : SD 𝕜 n) M M', IsIrreducibleAdmissibleLieKModule M → IsIrreducibleAdmissibleLieKModule M' → Maps (MonoidHom.id _) D.lam M →
    Maps (MonoidHom.id _) D'.lam M' →
    (Maps (MonoidHom.id _) M M' ↔ ∃ σ : Fin D.β.r ≃ Fin D'.β.r, ∀ i, Eqv (D.d i) (D'.d (σ i)))) ∧
  ∀ M, IsIrreducibleAdmissibleLieKModule M → ∃ D : SD 𝕜 n, Maps (MonoidHom.id _) D.lam M
def chM (χ : 𝕜 → ℂ) : Md 𝕜 := ⟨1, Submodule.span ℂ (principalSeriesKFinite fun _ => χ)⟩
def ComplexDiscreteSeriesClassification : Prop := ∀ (x : Md ℂ) e, InD x e → ∃ (k : ℤ) (u : ℂ), Eqv x (chM (chC k u))
def rad (P : Submodule ℂ (GL (Fin n) 𝕜 → ℂ)) := sSup {Q | Q < P ∧ IsGK Q}
def eta (ε₁ : ℕ) (α₁ : ℂ) (ε₂ : ℕ) (α₂ : ℂ) : Md ℝ :=
  ⟨2, rad (Submodule.span ℂ (principalSeriesKFinite ![chR ε₁ α₁, chR ε₂ α₂]))⟩
def RealDiscreteSeriesClassification : Prop :=
  (∀ (ε₁ : ℕ) (α₁ : ℂ) (ε₂ : ℕ) (α₂ : ℂ) (p : ℕ), 0 < p → α₁ - α₂ = p → ε₁ % 2 = (ε₂ + p + 1) % 2 →
    ∃ e, InD (eta ε₁ α₁ ε₂ α₂) e) ∧
  ∀ (x : Md ℝ) e, InD x e → (∃ (ε : Bool) (α : ℂ), Eqv x (chM (chR ε.toNat α))) ∨
    ∃ (α₁ α₂ : ℂ) (p : ℕ), 0 < p ∧ α₁ - α₂ = p ∧ Eqv x (eta 0 α₁ (p + 1) α₂)
end AutomorphicRepresentationsGL.BadulescuRenardClassification
def AutomorphicRepresentationsGL.ArchimedeanGLClassification : Prop := BadulescuRenardClassification.ArchimedeanLanglandsClassification₃ ℝ ∧ BadulescuRenardClassification.ArchimedeanLanglandsClassification₃ ℂ ∧ BadulescuRenardClassification.ComplexDiscreteSeriesClassification ∧ BadulescuRenardClassification.RealDiscreteSeriesClassification
