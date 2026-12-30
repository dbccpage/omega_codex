import Gln.Functoriality.Statements.ArchimedeanParameters.Statement
import Gln.Functoriality.SmallRank.Statements.Functoriality.MainTheorems
open NumberField Matrix Complex Filter Representation
open scoped Quaternion Classical
set_option linter.unusedVariables false
noncomputable section
namespace ArchimedeanWeilGroup
open ArchimedeanLanglandsParameter (W W_le tw IsSym IsRealParameterOf IsComplexParameterOf IsOrderedWeightBasis)
open AutomorphicRepresentationsGL (RP CP restrictRealParameterToComplex weilInductionComplexReal realStandardModule realInducingCharacter IsRot)
open SymmetricPowerDeduction (RI)
abbrev ComplexParameter₄ : Type := Multiset (ℤ × ℂ)
abbrev RealParameter₃ : Type := Multiset (RI × ℝ)
def InC (x : ℍˣ) : Prop := x.val.imJ = 0 ∧ x.val.imK = 0
def InJ (x : ℍˣ) : Prop := x.val.re = 0 ∧ x.val.imI = 0
section
variable {Γ : Subgroup ℍˣ} {V : Type} [AddCommMonoid V] [Module ℂ V]
def Diag (ρ : Representation ℂ Γ V) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (b : Module.Basis ι ℂ V) (l : ι → ℤ) (u : ι → ℂ),
    ∀ (x : Γ) (z : ℂ) a, x.1.val = z → ρ x (b a) = ArchimedeanLanglandsParameter.complexQuasiCharacter (l a) (u a) z • b a
def Cls (ρ : Representation ℂ Γ V) (c : ℍˣ → ℂ) : Prop := Diag ρ ∧ ∀ x : Γ, LinearMap.trace ℂ V (ρ x) = c x.1
end
def trC (φ : ComplexParameter₄) (x : ℍˣ) : ℂ := (φ.map fun a => ArchimedeanLanglandsParameter.complexQuasiCharacter a.1 a.2 ⟨x.val.re, x.val.imI⟩).sum
def trR (φ : RealParameter₃) (x : ℍˣ) : ℂ := if InC x then trC (restrictRealParameterToComplex φ) x else
  (φ.map fun a => Sum.elim (fun c : Bool × ℝ => (-1 : ℂ) ^ c.1.toNat * (‖x.val‖ : ℂ) ^ (2 * (a.2 + c.2 * I))) (fun _ => 0) a.1).sum
def cjC (φ : ComplexParameter₄) : ComplexParameter₄ := φ.map fun a => (-a.1, a.2)
def tensorComplexParameter₂ (φ ψ : ComplexParameter₄) : ComplexParameter₄ := φ.bind fun a => ψ.map (a + ·)
abbrev tensorRealParameter₂ (φ ψ : RealParameter₃) : RealParameter₃ := SymmetricPowerDeduction.Loc.tenP (l := WeilDeligneTheory.locR) φ ψ
def dimR (φ : RealParameter₃) : ℕ := (φ.map fun a => a.1.dim).sum
def shR (s : ℝ) (φ : RealParameter₃) : RealParameter₃ := φ.map fun a => (a.1, a.2 + s)
def shC (s : ℝ) (φ : ComplexParameter₄) : ComplexParameter₄ := φ.map fun a => (a.1, a.2 + s)
def artinRealParameter₂ (a b : ℕ) : RealParameter₃ := Multiset.replicate a (.inl (false, 0), 0) + Multiset.replicate b (.inl (true, 0), 0)
def IsSymC (j : ℕ) (φ ψ : ComplexParameter₄) : Prop := ∃ a b, φ = {a, b} ∧
  ψ = (Multiset.range (j + 1)).map fun i : ℕ => (j - i) • a + i • b
def complexParameterDet (φ : ComplexParameter₄) (x : ℍˣ) : ℂ := (φ.map fun a => ArchimedeanLanglandsParameter.complexQuasiCharacter a.1 a.2 ⟨x.val.re, x.val.imI⟩).prod
def realParameterDet (φ : RealParameter₃) (x : ℍˣ) : ℂ := (if InC x then 1 else (-1 : ℂ) ^ (SymmetricPowerDeduction.detSign φ).val) *
  (‖x.val‖ : ℂ) ^ (2 * ((restrictRealParameterToComplex φ).map Prod.snd).sum)
def IsStandardRealParameter {n : ℕ} (R : Set (GL (Fin n) ℝ → ℂ) → Prop) (φ : RealParameter₃) : Prop :=
  ∃ (β : SymplecticTransfer.Blocks n) (a : Fin β.r → RI × ℝ) (ε : Fin β.r → ℕ), (∀ i, Fintype.card (β.B i) = (a i).1.dim) ∧
    (Antitone fun i => (a i).2) ∧ φ = Finset.univ.val.map a ∧ R (realStandardModule β a ε : Set _)
def IsStandardComplexParameter {n : ℕ} (R : Set (GL (Fin n) ℂ → ℂ) → Prop) (φ : ComplexParameter₄) : Prop :=
  ∃ a : Fin n → ℤ × ℂ, (Antitone fun i => (a i).2.re) ∧ φ = Finset.univ.val.map a ∧
    R (Submodule.span ℂ (AutomorphicRepresentationsGL.principalSeriesKFinite fun i => AutomorphicRepresentationsGL.chC (a i).1 (a i).2) : Set _)
def realStandardModuleGenerators {n : ℕ} (β : SymplecticTransfer.Blocks n) (φ : Fin β.r → RI × ℝ) (ε : Fin β.r → ℕ) : Set (GL (Fin n) ℝ → ℂ) :=
  {f | f ∈ AutomorphicRepresentationsGL.principalSeriesKFinite (realInducingCharacter β φ ε) ∧ ∀ a b c x, a < b → β.blk a = β.blk b →
    φ (β.blk a) = (.inr c, x) → ∀ r : ℝ → GL (Fin n) ℝ, (∀ θ, IsRot a b θ (r θ)) →
    ∀ (m : ℤ) g, |m| ≤ (c.1 : ℕ) → ∫ θ in (0 : ℝ)..2 * Real.pi, f (r θ * g) * Complex.exp (-(m * θ * Complex.I)) = 0}
def ForallComplexEmbeddings (P : ∀ (F : Type) [Field F], (F →+* ℂ) → Prop) : Prop := ∀ (F : Type) [Field F] (τ : F →+* ℂ), P F τ
def AllR (P : ∀ (F : Type) [Field F] (τ : F →+* ℂ) (V : Type) [AddCommMonoid V] [Module ℂ V], Representation ℂ (W τ) V → Prop) :
    Prop := ∀ (F : Type) [Field F] (τ : F →+* ℂ) (V : Type) [AddCommMonoid V] [Module ℂ V] (ρ : Representation ℂ (W τ) V), P F τ V ρ
abbrev IsRealEmbedding {F : Type} [Field F] (τ : F →+* ℂ) : Prop := ComplexEmbedding.IsReal τ
def L1 : Prop := (∀ (𝕜 : Type) [RCLike 𝕜] (n : ℕ) (χ : Fin n → 𝕜 → ℂ), ArchimedeanLanglandsParameter.principalSeries χ = AutomorphicRepresentationsGL.principalSeriesKFinite χ ∧
    (Submodule.span ℂ (AutomorphicRepresentationsGL.principalSeriesKFinite χ) : Set _) = AutomorphicRepresentationsGL.principalSeriesKFinite χ ∧
    ∀ χ' : Fin n → 𝕜 → ℂ, (∀ a x, x ≠ 0 → χ a x = χ' a x) → AutomorphicRepresentationsGL.principalSeriesKFinite χ = AutomorphicRepresentationsGL.principalSeriesKFinite χ') ∧
  (∀ (n : ℕ) (β : SymplecticTransfer.Blocks n) a ε, (realStandardModule β a ε : Set _) = realStandardModuleGenerators β a ε) ∧
  ∀ (n : ℕ) (a b : Fin n) (k : ℤ) f, a ≠ b → (ArchimedeanLanglandsParameter.DiscreteSeriesBlockCondition a b k f ↔ ∀ r : ℝ → GL (Fin n) ℝ, (∀ θ, IsRot a b θ (r θ)) →
    ∀ (m : ℤ) g, |m| ≤ k → ∫ θ in (0 : ℝ)..2 * Real.pi, f (r θ * g) * Complex.exp (-(m * θ * Complex.I)) = 0)
def W2 : Prop := AllR fun _ _ τ _ _ _ ρ => ∀ (V' : Type) [AddCommMonoid V'] [Module ℂ V'] (ρ' : Representation ℂ (W τ) V') c,
  Cls ρ c → Cls ρ' c → Nonempty (ρ.Equiv ρ')
def W3a : Prop := AllR fun _ _ τ _ _ _ ρ => IsRealEmbedding τ → ∀ (n : ℕ) (R : Set (GL (Fin n) ℝ → ℂ) → Prop),
  IsRealParameterOf R ρ → ∃ φ, IsStandardRealParameter R φ ∧ Cls ρ (trR φ)
def W3b : Prop := ForallComplexEmbeddings fun _ _ τ => IsRealEmbedding τ → ∀ (n : ℕ) (β : SymplecticTransfer.Blocks n) (a : Fin β.r → RI × ℝ) (ε : Fin β.r → ℕ),
  (∀ i, Fintype.card (β.B i) = (a i).1.dim) → (Antitone fun i => (a i).2) →
  ∃ ρ : Representation ℂ (W τ) (Fin n → ℂ), Cls ρ (trR (Finset.univ.val.map a)) ∧ ∀ R : Set (GL (Fin n) ℝ → ℂ) → Prop, R (realStandardModule β a ε : Set _) → IsRealParameterOf R ρ
def W3 : Prop := AllR fun _ _ τ _ _ _ ρ => ∀ n : ℕ,
  (IsRealEmbedding τ → ∀ R : Set (GL (Fin n) ℝ → ℂ) → Prop, IsRealParameterOf R ρ ↔ ∃ φ, IsStandardRealParameter R φ ∧ Cls ρ (trR φ)) ∧
  (¬ IsRealEmbedding τ → ∀ R : Set (GL (Fin n) ℂ → ℂ) → Prop, IsComplexParameterOf R ρ ↔ ∃ φ, IsStandardComplexParameter R φ ∧ Cls ρ (trC φ))
def W3e : Prop := (∀ φ : RealParameter₃, IsStandardRealParameter (n := dimR φ) (fun _ => True) φ) ∧ (∀ φ : ComplexParameter₄, IsStandardComplexParameter (n := φ.card) (fun _ => True) φ) ∧
  (ForallComplexEmbeddings fun _ _ τ => ∀ n : ℕ, (IsRealEmbedding τ → ∀ φ, dimR φ = n → ∃ ρ : Representation ℂ (W τ) (Fin n → ℂ), Cls ρ (trR φ)) ∧
    (¬ IsRealEmbedding τ → ∀ φ : ComplexParameter₄, φ.card = n → ∃ ρ : Representation ℂ (W τ) (Fin n → ℂ), Cls ρ (trC φ))) ∧
  AllR fun _ _ τ V _ _ ρ => ∀ (n : ℕ) (b : Module.Basis (Fin n) ℂ V) l u, IsOrderedWeightBasis ρ b l u →
    (∀ φ, Cls ρ (trR φ) → restrictRealParameterToComplex φ = Finset.univ.val.map fun a => (l a, u a)) ∧
    ∀ φ, Cls ρ (trC φ) → φ = Finset.univ.val.map fun a => (l a, u a)
def W4a : Prop := AllR fun _ _ τ V _ _ ρ => ∀ c, Cls ρ c → (∀ c', (∀ x ∈ W τ, c x = c' x) → Cls ρ c') ∧
  c 1 = Module.finrank ℂ V ∧ (∀ s : ℝ, Cls (tw s ρ) fun x => ((‖x.val‖ ^ (2 * s) : ℝ) : ℂ) * c x) ∧
  (∀ (K : Type) [Field K] (t : K →+* ℂ) (h : W t ≤ W τ), Cls (ρ.comp (Subgroup.inclusion h)) c) ∧
  (∀ (V' : Type) [AddCommMonoid V'] [Module ℂ V'] (ρ' : Representation ℂ (W τ) V'),
    (Nonempty (ρ.Equiv ρ') → Cls ρ' c) ∧ ∀ c', Cls ρ' c' → Cls (ρ.tprod ρ') (c * c'))
def W4s : Prop := ForallComplexEmbeddings fun _ _ τ => ∀ (ι : Type) [Fintype ι] (V : ι → Type) [∀ i, AddCommMonoid (V i)] [∀ i, Module ℂ (V i)]
  (ρ : ∀ i, Representation ℂ (W τ) (V i)) (c : ι → ℍˣ → ℂ), (∀ i, Cls (ρ i) (c i)) → Cls (directSum ρ) (∑ i, c i)
def W4b : Prop := ForallComplexEmbeddings fun _ _ τ => ∀ (K : Type) [Field K] (t : K →+* ℂ) (h : W t ≤ W τ) n
  (ρ : Representation ℂ (W t) (Fin n → ℂ)), (∀ c, Cls ρ c → IsRealEmbedding t ∨ ¬ IsRealEmbedding τ → Cls (coind (Subgroup.inclusion h) ρ) c) ∧
  ∀ φ, IsRealEmbedding τ → ¬ IsRealEmbedding t → Cls ρ (trC φ) → Cls (coind (Subgroup.inclusion h) ρ) (trR (weilInductionComplexReal φ))
def W4c : Prop := AllR fun _ _ τ _ _ _ ρ => ∀ (U : Type) [AddCommMonoid U] [Module ℂ U] (R : Representation ℂ (W τ) U) (k : ℕ),
  IsSym k ρ R → (IsRealEmbedding τ → ∀ φ ψ, Cls ρ (trR φ) → TotallyRealAndCMFunctoriality.IsSymPowerRealPlace k φ ψ → Cls R (trR ψ)) ∧
    (¬ IsRealEmbedding τ → ∀ φ ψ, Cls ρ (trC φ) → IsSymC k φ ψ → Cls R (trC ψ)) ∧
    ∀ (U' : Type) [AddCommMonoid U'] [Module ℂ U'] (R' : Representation ℂ (W τ) U'), Nonempty (R.Equiv R') → IsSym k ρ R'
def W4d : Prop := ForallComplexEmbeddings fun _ _ τ => ∀ (n : ℕ) (ρ : Representation ℂ (W τ) (Fin n → ℂ)),
  (IsRealEmbedding τ → ∀ φ, Cls ρ (trR φ) → ∀ x, LinearMap.det (ρ x) = realParameterDet φ x.1) ∧
  (¬ IsRealEmbedding τ → ∀ φ, Cls ρ (trC φ) → ∀ x, LinearMap.det (ρ x) = complexParameterDet φ x.1)
def W5 : Prop := (∀ φ ψ x, InC x ∨ InJ x → trR (tensorRealParameter₂ φ ψ) x = trR φ x * trR ψ x) ∧
  (∀ φ ψ x, InC x → trC (tensorComplexParameter₂ φ ψ) x = trC φ x * trC ψ x) ∧
  (∀ φ ψ, (∀ x, InC x → trC φ x = trC ψ x) → φ = ψ) ∧
  (∀ φ ψ, (∀ x, InC x ∨ InJ x → trR φ x = trR ψ x) → φ = ψ) ∧
  (∀ φ ψ, trR (φ + ψ) = trR φ + trR ψ) ∧ (∀ φ ψ, trC (φ + ψ) = trC φ + trC ψ) ∧ trR 0 = 0 ∧ trC 0 = 0 ∧
  (∀ s φ x, trR (shR s φ) x = ((‖x.val‖ ^ (2 * s) : ℝ) : ℂ) * trR φ x) ∧
  (∀ s φ x, InC x → trC (shC s φ) x = ((‖x.val‖ ^ (2 * s) : ℝ) : ℂ) * trC φ x) ∧
  (∀ φ, restrictRealParameterToComplex (weilInductionComplexReal φ) = φ + cjC φ) ∧ (∀ φ, weilInductionComplexReal (cjC φ) = weilInductionComplexReal φ) ∧ (∀ φ, cjC (restrictRealParameterToComplex φ) = restrictRealParameterToComplex φ) ∧
  (∀ φ x, ¬ InC x → trR (weilInductionComplexReal φ) x = 0) ∧ (∀ φ ψ, tensorRealParameter₂ (weilInductionComplexReal φ) ψ = weilInductionComplexReal (tensorComplexParameter₂ φ (restrictRealParameterToComplex ψ))) ∧
  (∀ φ ψ, restrictRealParameterToComplex (tensorRealParameter₂ φ ψ) = tensorComplexParameter₂ (restrictRealParameterToComplex φ) (restrictRealParameterToComplex ψ)) ∧ (∀ φ ψ, cjC (tensorComplexParameter₂ φ ψ) = tensorComplexParameter₂ (cjC φ) (cjC ψ)) ∧
  (∀ φ, trR φ 1 = dimR φ) ∧ (∀ φ, trC φ 1 = φ.card) ∧ (∀ φ, (restrictRealParameterToComplex φ).card = dimR φ) ∧
  ∀ a b x, trR (artinRealParameter₂ a b) x = if InC x then ((a : ℂ) + b) else (a : ℂ) - b
end ArchimedeanWeilGroup
end
