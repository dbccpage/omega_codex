import Gln.Functoriality.SmallRank.AutomorphicForms.PoincareSeries.CellStatement
import Gln.Functoriality.SmallRank.LFunctions.LocalFactors.Statement
open NumberField IsDedekindDomain Matrix MeasureTheory Filter
open scoped RestrictedProduct
set_option linter.unusedSectionVars false
noncomputable section
namespace SymplecticTransfer
open AdelicSymplecticBasics
section gen
variable {A : Type} [CommRing A] {n : ℕ}
instance (priority := high) sp_measurableSpace [TopologicalSpace A] : MeasurableSpace (Sp n A) := borel _
instance (priority := high) glMeas {ι : Type} [Fintype ι] [DecidableEq ι] [TopologicalSpace A] :
    MeasurableSpace (GL ι A) := borel _
def normalizedHaar (H : Type) [Group H] [TopologicalSpace H] [MeasurableSpace H] (B : Set H) : Measure H :=
  Classical.epsilon fun μ : Measure H => μ.IsHaarMeasure ∧ μ B = 1
def normalizedAddHaar (H : Type) [AddGroup H] [TopologicalSpace H] [MeasurableSpace H] (B : Set H) : Measure H :=
  Classical.epsilon fun μ : Measure H => μ.IsAddHaarMeasure ∧ μ B = 1
def mS (a : GL (Fin n) A) : Sp n A := ⟨fromBlocks a.val 0 0 (a⁻¹).valᵀ, by
  rw [SymplecticGroup.mem_iff]
  simp [Matrix.J, fromBlocks_transpose, fromBlocks_multiply, ← Matrix.transpose_mul]⟩
abbrev Sym (n : ℕ) (A : Type) [CommRing A] : AddSubgroup (Matrix (Fin n) (Fin n) A) where
  carrier := {b | b.IsSymm}
  zero_mem' := Matrix.isSymm_zero
  add_mem' := fun ha hb => ha.add hb
  neg_mem' := fun ha => ha.neg
def nS (b : Sym n A) : Sp n A := ⟨fromBlocks 1 b.1 0 1, by
  have h : b.1ᵀ = b.1 := b.2
  rw [SymplecticGroup.mem_iff]
  simp [Matrix.J, fromBlocks_transpose, fromBlocks_multiply, h]⟩
def wSp (n : ℕ) (A : Type) [CommRing A] : Sp n A := ⟨fromBlocks 0 1 (-1) 0, by
  rw [SymplecticGroup.mem_iff]
  simp [Matrix.J, fromBlocks_transpose, fromBlocks_multiply]⟩
def dg (t : Fin n → Aˣ) : GL (Fin n) A :=
  ⟨diagonal fun i => (t i).val, diagonal fun i => ((t i)⁻¹).val, by simp, by simp⟩
def spMap {B : Type} [CommRing B] (f : A →+* B) (g : Sp n A) : Sp n B :=
  ⟨g.val.map f, SymplecticGroup.map_mem g.2 f⟩
def Rad {ι : Type} [DecidableEq ι] (wt : ι → ℤ) (g : Matrix ι ι A) : Prop :=
  ∀ a b, wt a ≤ wt b → g a b = (1 : Matrix ι ι A) a b
def wtB (n : ℕ) : Fin n ⊕ Fin n → ℤ := Sum.elim (fun i => (n : ℤ) - i) (fun i => (i : ℤ) - n)
def maximalParabolicWeight (n j : ℕ) : Fin n ⊕ Fin n → ℤ :=
  Sum.elim (fun i => if (i : ℕ) < j then 1 else 0) (fun i => if (i : ℕ) < j then -1 else 0)
def unipotentRadicalSp (wt : Fin n ⊕ Fin n → ℤ) (A : Type) [CommRing A] : Subgroup (Sp n A) :=
  Subgroup.closure {g | Rad wt g.val}
def unipotentRadicalGL {ι : Type} [Fintype ι] [DecidableEq ι] (wt : ι → ℤ) (A : Type) [CommRing A] :
    Subgroup (GL ι A) := Subgroup.closure {g | Rad wt g.val}
def supA {ι : Type} [Fintype ι] [LinearOrder ι] (u : Matrix ι ι A) : A :=
  open Classical in ∑ i, ∑ j, if i ⋖ j then u i j else 0
def eA (n : ℕ) (A : Type) [CommRing A] : Fin n → A := fun i => if (i : ℕ) + 1 = n then 1 else 0
def genericCharacterArg (h : A) (x : Sp n A) : A :=
  supA x.val.toBlocks₁₁ + (eA n A ᵥ* x.val.toBlocks₁₂) ⬝ᵥ eA n A * h
def UniT {ι : Type} [Fintype ι] [LinearOrder ι] (u : GL ι A) : Prop :=
  ∀ i j, j ≤ i → u.val i j = (1 : Matrix ι ι A) i j
def starGL (a : GL (Fin n) A) : GL (Fin n) A :=
  ⟨(a⁻¹).valᵀ.submatrix Fin.rev Fin.rev, a.valᵀ.submatrix Fin.rev Fin.rev,
    by
      refine (submatrix_mul_equiv _ _ Fin.rev Fin.revPerm Fin.rev).trans ?_
      rw [← Matrix.transpose_mul]; simp [submatrix_one_equiv Fin.revPerm, ← Fin.revPerm_apply]; exact submatrix_one_equiv Fin.revPerm,
    by
      refine (submatrix_mul_equiv _ _ Fin.rev Fin.revPerm Fin.rev).trans ?_
      rw [← Matrix.transpose_mul]; simp [submatrix_one_equiv Fin.revPerm, ← Fin.revPerm_apply]; exact submatrix_one_equiv Fin.revPerm⟩
def dSign (n : ℕ) (A : Type) [CommRing A] : GL (Fin n) A := dg fun i => (-1) ^ ((i : ℕ) + 1)
end gen
section rep
variable {H : Type} [Group H] [TopologicalSpace H] {V : Type} [AddCommGroup V] [Module ℂ V]
def Smooth (π : Representation ℂ H V) : Prop := ∀ ξ, IsOpen {h | π h ξ = ξ}
def Irred (π : Representation ℂ H V) : Prop := Nontrivial V ∧
  ∀ W : Submodule ℂ V, (∀ h, ∀ ξ ∈ W, π h ξ ∈ W) → W = ⊥ ∨ W = ⊤
def Admis (π : Representation ℂ H V) : Prop := Smooth π ∧ ∀ J : Subgroup H, IsOpen (J : Set H) →
  ∃ W : Submodule ℂ V, FiniteDimensional ℂ W ∧ ∀ ξ, (∀ j ∈ J, π j ξ = ξ) → ξ ∈ W
def rt {X : Type} (h : H) (f : H → X) : H → X := fun g => f (g * h)
def IsRightInvariantSpace {X : Type} [AddCommGroup X] [Module ℂ X] (𝒲 : Submodule ℂ (H → X)) : Prop :=
  ∀ h, ∀ f ∈ 𝒲, rt h f ∈ 𝒲
def FSmooth {X : Type} (f : H → X) : Prop := IsOpen {h | rt h f = f}
def IrrAdmFn (𝒲 : Submodule ℂ (H → ℂ)) : Prop := IsRightInvariantSpace 𝒲 ∧ 𝒲 ≠ ⊥ ∧ (∀ f ∈ 𝒲, FSmooth f) ∧
  (∀ 𝒲' ≤ 𝒲, IsRightInvariantSpace 𝒲' → 𝒲' = ⊥ ∨ 𝒲' = 𝒲) ∧ ∀ J : Subgroup H, IsOpen (J : Set H) →
    ∃ W : Submodule ℂ (H → ℂ), FiniteDimensional ℂ W ∧ ∀ f ∈ 𝒲, (∀ j ∈ J, rt j f = f) → f ∈ W
end rep
section aut
variable {H : Type} [Group H] [TopologicalSpace H] [MeasurableSpace H]
def IsQ (Γ U : Subgroup H) (ν : Measure U) (E : Set U) : Prop :=
  ν.IsHaarMeasure ∧ IsFundamentalDomain (Γ.subgroupOf U) E ν ∧ ν E = 1 ∧ ∃ K, IsCompact K ∧ E ⊆ K
def Cuspidal (Γ : Subgroup H) (𝒩 : Set (Subgroup H)) (φ : H → ℂ) : Prop :=
  ∀ U ∈ 𝒩, ∀ ν E, IsQ Γ U ν E → ∀ g, ∫ u in E, φ (u.1 * g) ∂ν = 0
def C2 (Γ : Subgroup H) (𝒩 : Set (Subgroup H)) (μ : Measure H) (D : Set H) : Set (H → ℂ) :=
  {φ | Continuous φ ∧ (∀ γ ∈ Γ, ∀ g, φ (γ * g) = φ g) ∧ MemLp φ 2 (μ.restrict D) ∧ Cuspidal Γ 𝒩 φ}
def ClosedInv (Γ : Subgroup H) (𝒩 : Set (Subgroup H)) (μ : Measure H) (D : Set H)
    (σ : Submodule ℂ (H → ℂ)) : Prop := (σ : Set (H → ℂ)) ⊆ C2 Γ 𝒩 μ D ∧ IsRightInvariantSpace σ ∧
  ∀ φ ∈ C2 Γ 𝒩 μ D, (∀ ε : ENNReal, 0 < ε → ∃ φ' ∈ σ, eLpNorm (φ - φ') 2 (μ.restrict D) < ε) → φ ∈ σ
def CuspRep (Γ : Subgroup H) (𝒩 : Set (Subgroup H)) (μ : Measure H) (D : Set H)
    (σ : Submodule ℂ (H → ℂ)) : Prop := ClosedInv Γ 𝒩 μ D σ ∧ σ ≠ ⊥ ∧
  ∀ σ' ≤ σ, ClosedInv Γ 𝒩 μ D σ' → σ' = ⊥ ∨ σ' = σ
structure URep (H : Type) [Group H] [TopologicalSpace H] where
  E : Type
  [nac : NormedAddCommGroup E]
  [innerProductStructure : InnerProductSpace ℂ E]
  [cpl : CompleteSpace E]
  ρ : H →* (E ≃ₗᵢ[ℂ] E)
  cont : ∀ x, Continuous fun g => ρ g x
  nontriv : Nontrivial E
  irr : ∀ W : Submodule ℂ E, IsClosed (W : Set E) → (∀ g, ∀ x ∈ W, ρ g x ∈ W) → W = ⊥ ∨ W = ⊤
attribute [instance] URep.nac URep.innerProductStructure URep.cpl
def URep.IsKFiniteVector (σ : URep H) (K : Set H) (u : σ.E) : Prop :=
  FiniteDimensional ℂ (Submodule.span ℂ ((fun k => σ.ρ k u) '' K))
def URep.co (σ : URep H) (u u' : σ.E) (g : H) : ℂ := inner ℂ u' (σ.ρ g u)
end aut
section loc
variable {F : Type} [Field F] [NumberField F] (n : ℕ) (v : Pl F)
instance (priority := high) fvMeas : MeasurableSpace (Fv F v) := borel _
def qv : ℝ := Ideal.absNorm v.asIdeal
def unif : (Fv F v)ˣ := Classical.epsilon fun x => ‖x.val‖ = (qv v)⁻¹
def IsIntegralMatrix₃ {ι κ : Type} (g : Matrix ι κ (Fv F v)) : Prop := ∀ i j, ‖g i j‖ ≤ 1
def Kv : Subgroup (Sp n (Fv F v)) := Subgroup.closure {g | IsIntegralMatrix₃ v g.val}
def IntegralGLSubgroup (ι : Type) [Fintype ι] [DecidableEq ι] : Subgroup (GL ι (Fv F v)) :=
  Subgroup.closure {g | IsIntegralMatrix₃ v g.val ∧ IsIntegralMatrix₃ v (g⁻¹).val}
def tμ (μ : Fin n → ℤ) : GL (Fin n) (Fv F v) := dg fun i => unif v ^ μ i
def δinv (μ : Fin n → ℤ) : ℝ := ∏ i : Fin n, qv v ^ (2 * ((n : ℤ) - i) * μ i)
def iwasawaIntegral (f : Sp n (Fv F v) → ℂ) : ℂ :=
  ∑' μ : Fin n → ℤ, (δinv n v μ : ℂ) * ∫ k : Kv n v, f (mS (tμ n v μ) * k.1) ∂normalizedHaar (Kv n v) Set.univ
def iwasawaLOneNorm (f : Sp n (Fv F v) → ℂ) : ENNReal := ∑' μ : Fin n → ℤ, ENNReal.ofReal (δinv n v μ) *
  ∫⁻ k : Kv n v, ‖f (mS (tμ n v μ) * k.1)‖ₑ ∂normalizedHaar (Kv n v) Set.univ
def SchwartzBruhatSpace : Submodule ℂ ((Fin n → Fv F v) → ℂ) where
  carrier := {Φ | IsLocallyConstant Φ ∧ HasCompactSupport Φ}
  zero_mem' := ⟨IsLocallyConstant.const 0, HasCompactSupport.zero⟩
  add_mem' := fun a b => ⟨a.1.add b.1, a.2.add b.2⟩
  smul_mem' := fun c _ a => ⟨a.1.comp (c • ·), a.2.smul_left⟩
def integralVectorHaar : Measure (Fin n → Fv F v) := normalizedAddHaar _ {x | ‖x‖ ≤ 1}
open Classical in
def integralVectorIndicator : (Fin n → Fv F v) → ℂ := fun x => if ‖x‖ ≤ 1 then 1 else 0
def Unram (ψ : AddChar (Fv F v) Circle) : Prop :=
  (∀ x, ‖x‖ ≤ 1 → ψ x = 1) ∧ ∃ x, ‖x‖ ≤ qv v ∧ ψ x ≠ 1
def OddUnram (ψ : AddChar (Fv F v) Circle) : Prop := ‖(2 : Fv F v)‖ = 1 ∧ Unram v ψ
structure Mp (ψ : AddChar (Fv F v) Circle) where
  G : Type
  [grp : Group G]
  pr : G →* Sp n (Fv F v)
  surj : Function.Surjective pr
  zz : G
  ker : ∀ x, pr x = 1 ↔ x = 1 ∨ x = zz
  central : ∀ x, zz * x = x * zz
  mt : GL (Fin n) (Fv F v) → G
  proj_auxMap_eq : ∀ a, pr (mt a) = mS a
  nt : Sym n (Fv F v) → G
  proj_unipotentLift : ∀ b, pr (nt b) = nS b
  wt : G
  proj_weylLift : pr wt = wSp n _
  γψ : Fv F v → ℂ
  γψ_norm : ∀ x, x ≠ 0 → ‖γψ x‖ = 1
  γ0 : ℂ
  γ0_ne : γ0 ≠ 0
  ω : Representation ℂ G (SchwartzBruhatSpace n v)
  weilRep_central_eq_neg : ∀ Φ, ω zz Φ = -Φ
  ω_n : ∀ b Φ x, (ω (nt b) Φ).1 x = (ψ ((x ᵥ* b.1) ⬝ᵥ x / 2) : ℂ) * Φ.1 x
  ω_m : ∀ a Φ x, (ω (mt a) Φ).1 x =
    (γψ a.val.det)⁻¹ * (‖a.val.det‖ ^ (1 / 2 : ℝ) : ℝ) * Φ.1 (x ᵥ* a.val)
  ω_w : ∀ Φ y, (ω wt Φ).1 y = γ0 * ∫ x, Φ.1 x * (ψ (x ⬝ᵥ y) : ℂ) ∂integralVectorHaar n v
  ω_unit : ∀ g Φ, ∫⁻ x, ‖(ω g Φ).1 x‖ₑ ^ 2 ∂integralVectorHaar n v = ∫⁻ x, ‖Φ.1 x‖ₑ ^ 2 ∂integralVectorHaar n v
  K' : Subgroup (Sp n (Fv F v))
  K'_open : IsOpen (K' : Set (Sp n (Fv F v)))
  s : K' →* G
  projSection : ∀ k, pr (s k) = k.1
  ω_smooth : ∀ Φ, IsOpen {k : K' | ω (s k) Φ = Φ}
  good : OddUnram v ψ → K' = Kv n v ∧ γ0 = 1 ∧ (∀ x, ‖x‖ = 1 → γψ x = 1) ∧
    ∀ (k : K') (Φ : SchwartzBruhatSpace n v), Φ.1 = integralVectorIndicator n v → ω (s k) Φ = Φ
attribute [instance] Mp.grp
variable {n v} {ψ : AddChar (Fv F v) Circle}
def Mp.lift (M : Mp n v ψ) (g : Sp n (Fv F v)) : M.G := Function.surjInv M.surj g
def IsSec (M : Mp n v ψ) (P : Submodule ℂ (GL (Fin n) (Fv F v) → ℂ)) (s : ℂ)
    (f : M.G → GL (Fin n) (Fv F v) → ℂ) : Prop := (∀ x, f x ∈ P) ∧ (∀ x, f (M.zz * x) = -f x) ∧
  (∀ a b x, f (M.mt a * M.nt b * x) =
    (M.γψ a.val.det * (‖a.val.det‖ : ℂ) ^ (s + (n + 1) / 2)) • rt a (f x)) ∧
  IsOpen {k : M.K' | ∀ x, f (x * M.s k) = f x}
def wPhi (M : Mp n v ψ) (Φ : SchwartzBruhatSpace n v) (f : M.G → GL (Fin n) (Fv F v) → ℂ) (g : Sp n (Fv F v)) : ℂ :=
  (M.ω (M.lift g) Φ).1 (eA n _) * f (M.lift g) 1
def Zeta (M : Mp n v ψ) (W : Sp n (Fv F v) → ℂ) (Φ : SchwartzBruhatSpace n v)
    (f : M.G → GL (Fin n) (Fv F v) → ℂ) : ℂ := iwasawaIntegral n v fun g => W g * wPhi M Φ f g
def dualWhittaker₂ (W : GL (Fin n) (Fv F v) → ℂ) : GL (Fin n) (Fv F v) → ℂ :=
  fun a => W (dSign n _ * starGL a)
def dualP (P : Submodule ℂ (GL (Fin n) (Fv F v) → ℂ)) : Submodule ℂ (GL (Fin n) (Fv F v) → ℂ) :=
  Submodule.span ℂ (dualWhittaker₂ '' P)
def IsWhittakerModel₂ (ψ : AddChar (Fv F v) Circle) (𝒲 : Submodule ℂ (Sp n (Fv F v) → ℂ)) : Prop :=
  IrrAdmFn 𝒲 ∧ ∀ W ∈ 𝒲, ∀ x ∈ unipotentRadicalSp (wtB n) (Fv F v), ∀ g, W (x * g) = (ψ (genericCharacterArg 2⁻¹ x) : ℂ)⁻¹ * W g
structure SqInt (v : Pl F) (ι : Type) [Fintype ι] [DecidableEq ι] where
  V : Type
  [addCommGroup₂ : AddCommGroup V]
  [mod : Module ℂ V]
  π : Representation ℂ (GL ι (Fv F v)) V
  smooth : Smooth π
  irr : Irred π
  ip : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ
  ip_pos : ∀ x, x ≠ 0 → 0 < (ip x x).re
  ip_symm : ∀ x y, ip y x = starRingEnd ℂ (ip x y)
  ip_inv : ∀ g x y, ip (π g x) (π g y) = ip x y
  sq : ∀ x y, ∫⁻ g in {g : GL ι (Fv F v) | ‖g.val.det‖ = 1}, ‖ip x (π g y)‖ₑ ^ 2
    ∂normalizedHaar _ (IntegralGLSubgroup v ι) < ⊤
attribute [instance] SqInt.addCommGroup₂ SqInt.mod
end loc
structure Blocks (n : ℕ) where
  r : ℕ
  blk : Fin n → Fin r
  mono : Monotone blk
  surj : Function.Surjective blk
abbrev Blocks.B {n : ℕ} (β : Blocks n) (i : Fin β.r) := {a : Fin n // β.blk a = i}
def Blocks.HasLeviComponent {n : ℕ} (β : Blocks n) {A : Type} [CommRing A] (l : ∀ i, GL (β.B i) A)
    (p : GL (Fin n) A) : Prop := (∀ a b, β.blk b < β.blk a → p.val a b = 0) ∧
  ∀ i (a b : β.B i), p.val a.1 b.1 = (l i).val a b
def Blocks.rho {n : ℕ} (β : Blocks n) (i : Fin β.r) : ℂ :=
  (((Finset.univ.filter fun a => i < β.blk a).card : ℂ) - (Finset.univ.filter fun a => β.blk a < i).card) / 2
def Ind {n : ℕ} (β : Blocks n) {A : Type} [CommRing A] [TopologicalSpace A] (ab : A → ℝ) {Y : Type}
    [AddCommGroup Y] [Module ℂ Y] (ρ : (∀ i, GL (β.B i) A) → Module.End ℂ Y) (z : Fin β.r → ℂ) :
    Set (GL (Fin n) A → Y) := {φ | FSmooth φ ∧ ∀ l p g, β.HasLeviComponent l p →
      φ (p * g) = (∏ i, (ab (l i).val.det : ℂ) ^ (z i + β.rho i)) • ρ l (φ g)}
section fam
open scoped TensorProduct
variable {F : Type} [Field F] [NumberField F] {n : ℕ} {v : Pl F}
structure Fam (n : ℕ) (v : Pl F) where
  β : Blocks n
  δ : ∀ i, SqInt v (β.B i)
abbrev Fam.Y (𝔣 : Fam n v) := ⨂[ℂ] i, (𝔣.δ i).V
def Fam.InducedFamilySpace (𝔣 : Fam n v) (z : Fin 𝔣.β.r → ℂ) : Submodule ℂ (GL (Fin n) (Fv F v) → 𝔣.Y) :=
  Submodule.span ℂ (Ind 𝔣.β (fun x => ‖x‖) (fun l => PiTensorProduct.map fun i => (𝔣.δ i).π (l i)) z)
def Fam.IsWhittakerFunctional₂ (𝔣 : Fam n v) (ψ : AddChar (Fv F v) Circle) (z : Fin 𝔣.β.r → ℂ)
    (Λ : (GL (Fin n) (Fv F v) → 𝔣.Y) →ₗ[ℂ] ℂ) : Prop :=
  ∀ u, UniT u → ∀ ξ ∈ 𝔣.InducedFamilySpace z, Λ (rt u ξ) = (ψ (supA u.val) : ℂ) * Λ ξ
def Fam.FamilyWhittakerModel (𝔣 : Fam n v) (ψ : AddChar (Fv F v) Circle) (z : Fin 𝔣.β.r → ℂ) :
    Submodule ℂ (GL (Fin n) (Fv F v) → ℂ) :=
  Submodule.span ℂ {W | ∃ Λ, 𝔣.IsWhittakerFunctional₂ ψ z Λ ∧ ∃ ξ ∈ 𝔣.InducedFamilySpace z, W = fun a => Λ (rt a ξ)}
def Fam.Unr (𝔣 : Fam n v) : Prop := Function.Injective 𝔣.β.blk ∧
  ∀ i, ∀ k ∈ IntegralGLSubgroup v (𝔣.β.B i), (𝔣.δ i).π k = 1
def Fam.Good (𝔣 : Fam n v) (ψ : AddChar (Fv F v) Circle) : Prop := OddUnram v ψ ∧ 𝔣.Unr
def Fam.IsSat (𝔣 : Fam n v) (χ : Fin 𝔣.β.r → ℂ) : Prop := ∀ i (g : GL (𝔣.β.B i) (Fv F v)),
  g.val.det = (unif v).val → (𝔣.δ i).π g = χ i • 1
end fam
end SymplecticTransfer
