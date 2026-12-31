import Mathlib
import Gln.Functoriality.SmallRank.AutomorphicForms.SystemsOfForms.CosetProjectors
import Gln.Functoriality.SmallRank.LocalFields.WeilGroup.ChangeOfField
import Gln.Functoriality.SmallRank.GaloisRepresentations.WeilDeligne.CharacterDecomposition
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.DeligneGammaFactor
section
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace SolubleTowers.N.FormSystemExactLifts
variable {H : Type} [Group H] {n m : ℕ}
abbrev Mx (n : ℕ) : Type := Matrix (Fin n) (Fin n) ℂ
theorem idem_trace (P : Mx n) (hP : P * P = P) :
    ∃ r : ℕ, r ≤ n ∧ P.trace = r ∧ (r = 0 → P = 0) ∧ (r = n → P = 1) := by
  let f := Matrix.toLin' P
  have ff : ∀ x, f (f x) = f x := fun x => by
    have : f (f x) = Matrix.toLin' (P * P) x := by simp [f, Matrix.toLin'_mul]
    rw [this, hP]
  have pr : LinearMap.IsProj (LinearMap.range f) f :=
    ⟨fun x => LinearMap.mem_range_self f x, fun x ⟨y, hy⟩ => by rw [← hy, ff]⟩
  refine ⟨Module.finrank ℂ (LinearMap.range f), ?_, ?_, fun h => ?_, fun h => ?_⟩
  · simpa using Submodule.finrank_le (LinearMap.range f)
  · rw [← pr.trace, ← Matrix.trace_toLin'_eq]
  · have b : LinearMap.range f = ⊥ := Submodule.finrank_eq_zero.1 h
    have z : f = 0 := LinearMap.range_eq_bot.1 b
    exact Matrix.toLin'.injective (by show f = _; rw [z, map_zero])
  · have b : LinearMap.range f = ⊤ := Submodule.eq_top_of_finrank_eq (by simpa using h)
    have z : f = LinearMap.id := LinearMap.ext fun x => by
      have hx : x ∈ LinearMap.range f := b ▸ Submodule.mem_top
      exact pr.map_id x hx
    exact Matrix.toLin'.injective (by rw [show Matrix.toLin' P = f from rfl, z, Matrix.toLin'_one])
section
variable (R : H →* Mx n) (V : Subgroup H) [Fintype (H ⧸ V)]
def aE : Mx n := ∑ x : H ⧸ V, R x.out
variable {R V}
theorem R_eq (hV : ∀ v ∈ V, R v = 1) {x y : H} (h : (x : H ⧸ V) = y) : R x = R y := by
  have m : x⁻¹ * y ∈ V := QuotientGroup.eq.1 h
  have e : y = x * (x⁻¹ * y) := by group
  rw [e, map_mul, hV _ m, mul_one]
theorem mul_cosetMatrixSum (hV : ∀ v ∈ V, R v = 1) (a : H) : R a * aE R V = aE R V := by
  unfold aE
  rw [Finset.mul_sum, ← Equiv.sum_comp (MulAction.toPerm a : Equiv.Perm (H ⧸ V)) (fun y => R y.out)]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← map_mul]
  refine R_eq hV ?_
  have e : ((a * x.out : H) : H ⧸ V) = a • x := by
    conv_rhs => rw [← QuotientGroup.out_eq' x]
    rfl
  rw [e, MulAction.toPerm_apply, QuotientGroup.out_eq']
theorem cosetMatrixSum_mul_self (hV : ∀ v ∈ V, R v = 1) : aE R V * aE R V = (Fintype.card (H ⧸ V) : ℂ) • aE R V := by
  have e : aE R V * aE R V = ∑ x : H ⧸ V, R x.out * aE R V := Finset.sum_mul _ _ _
  rw [e]
  simp only [mul_cosetMatrixSum hV]
  simp [Finset.card_univ, Nat.cast_smul_eq_nsmul]
theorem card_ne : (Fintype.card (H ⧸ V) : ℂ) ≠ 0 := by
  have : Nonempty (H ⧸ V) := ⟨(1 : H)⟩
  exact_mod_cast Fintype.card_ne_zero
theorem exists_rank_trace_cosetMatrixSum (hV : ∀ v ∈ V, R v = 1) : ∃ r : ℕ, r ≤ n ∧ (aE R V).trace = (Fintype.card (H ⧸ V) : ℂ) * r ∧
    (r = 0 → aE R V = 0) ∧ (r = n → ∀ a, R a = 1) := by
  have c0 := card_ne (H := H) (V := V)
  have hsq := cosetMatrixSum_mul_self hV
  set c : ℂ := (Fintype.card (H ⧸ V) : ℂ)
  obtain ⟨r, hr, t, z, o⟩ := idem_trace (c⁻¹ • aE R V) (by
    rw [smul_mul_smul_comm, hsq, smul_smul]
    congr 1
    field_simp)
  refine ⟨r, hr, ?_, fun h => ?_, fun h a => ?_⟩
  · rw [Matrix.trace_smul, smul_eq_mul] at t
    rw [← t]
    field_simp
  · have := z h
    exact (smul_eq_zero.1 this).resolve_left (inv_ne_zero c0)
  · have e : aE R V = c • (1 : Mx n) := by
      have := congrArg (fun A => c • A) (o h)
      simpa [smul_smul, c0] using this
    have := mul_cosetMatrixSum hV a
    rw [e, mul_smul_comm, mul_one] at this
    exact smul_right_injective _ c0 this
end
section
variable {R₁ : H →* Mx n} {R₂ : H →* Mx m} {V : Subgroup H} [Fintype (H ⧸ V)]
theorem two_sum (h₁ : ∀ v ∈ V, R₁ v = 1) (h₂ : ∀ v ∈ V, R₂ v = 1) (h : ∀ a, (R₁ a).trace + (R₂ a).trace = n + m) :
    (∀ a, R₁ a = 1) ∧ ∀ a, R₂ a = 1 := by
  obtain ⟨r, hr, t, -, o⟩ := exists_rank_trace_cosetMatrixSum h₁
  obtain ⟨r', hr', t', -, o'⟩ := exists_rank_trace_cosetMatrixSum h₂
  have c0 := card_ne (H := H) (V := V)
  have e : (aE R₁ V).trace + (aE R₂ V).trace = (Fintype.card (H ⧸ V) : ℂ) * (n + m) := by
    simp only [aE, Matrix.trace_sum]
    rw [← Finset.sum_add_distrib, Finset.sum_congr rfl (fun x _ => h x.out)]
    simp [Finset.card_univ]
    ring
  rw [t, t', ← mul_add] at e
  have e' : (r : ℂ) + r' = n + m := mul_left_cancel₀ c0 e
  have e'' : r + r' = n + m := by exact_mod_cast e'
  exact ⟨o (by omega), o' (by omega)⟩
theorem two_zero (h₁ : ∀ v ∈ V, R₁ v = 1) (h₂ : ∀ v ∈ V, R₂ v = 1)
    (h : ∑ x : H ⧸ V, ((R₁ x.out).trace + (R₂ x.out).trace) = 0) : aE R₁ V = 0 ∧ aE R₂ V = 0 := by
  obtain ⟨r, hr, t, z, -⟩ := exists_rank_trace_cosetMatrixSum h₁
  obtain ⟨r', hr', t', z', -⟩ := exists_rank_trace_cosetMatrixSum h₂
  have c0 := card_ne (H := H) (V := V)
  have e : (aE R₁ V).trace + (aE R₂ V).trace = 0 := by
    simp only [aE, Matrix.trace_sum]
    rw [← Finset.sum_add_distrib, h]
  rw [t, t', ← mul_add] at e
  have e' : (r : ℂ) + r' = 0 := (mul_eq_zero.1 e).resolve_left c0
  have e'' : r + r' = 0 := by exact_mod_cast e'
  exact ⟨z (by omega), z' (by omega)⟩
end
end SolubleTowers.N.FormSystemExactLifts
end
end
section
open NumberField Filter
open scoped Classical Pointwise
set_option linter.unusedVariables false
noncomputable section
namespace SolubleTowers.N
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
def SpanningFamilyReciprocity : Prop := LocalLanglandsCorrespondence.Loc fun x _ 𝓑 => LocalLanglandsCorrespondence.Span 𝓑 → ∀ p, LocalLanglandsCorrespondence.Sp 𝓑 p → p ∈ LocalLanglandsCorrespondence.ReciprocityFamily x
def LocalExtensionGlobalisation : Prop := ∀ (F : Fld) [NumberField F] P hP (y : Pt), (PolarisedDeformation.pt F P hP).IsLocalExtension y →
  ∃ K M : Fld, F ≤ K ∧ K ≤ M ∧ SolStep F M ∧ AutomorphyLiftingStatement.loc K P = y.D
def FamilySpansTotallyComplex : Prop := ∀ (F : Fld) [NumberField F] P hP, IsTowerOverCMField F → LocalLanglandsCorrespondence.Span (LocalLanglandsCorrespondence.Fam F P hP)
structure Kf extends Cfg where
  K : Fld
  K₁ : Fld
  [nK : NumberField K]
  [nK₁ : NumberField K₁]
  h : F ≤ K
  hM : K ≤ M
  e : K₁ = K ⊔ F₁
  t : G
  τ : K₁ ≃+* K₁
  ts : t⁻¹ * s ∈ Gal F₁
  D : CycExt K K₁ p t τ (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm h η)
attribute [instance] Kf.nK Kf.nK₁
namespace Kf
variable (c : Kf)
theorem h₁ : c.F₁ ≤ c.K₁ := c.e ▸ le_sup_right
def IsInductionDescent (S₁ : Isob c.K₁) (y : Isob c.F) : Prop := AutomorphicTensorProduct.Unit y ∧ ∃ Y, AutomorphicTensorProduct.Unit Y ∧ WBC c.C.le y Y ∧ IsWeakAutomorphicInduction c.h₁ S₁ Y
abbrev IsFlatSystemOf (S₁ : Isob c.K₁) (Θ : PrimeIndexedFunctionSystem) : Prop := N.IsFlatSystem c.F c.K c.K₁ S₁ Θ
def IsArtinTwist (ψ : Gal c.K →* ℂˣ) (S₁ S₂ : Isob c.K₁) : Prop := ∃ μ : Hecke c.K, AutomorphicRepresentationsGL.IsArt ψ μ ∧ S₂ = twI (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm c.D.le μ) S₁
def Inv (S₁ : Isob c.K₁) : Prop := AutomorphicTensorProduct.Unit S₁ ∧ cjI c.τ S₁ = S₁
abbrev ηK : Gal c.K →* ℂˣ := c.toCfg.sys.η.comp (inc c.h)
def DeepInductionsCuspidalDistinct : Prop := ∀ (S₁ : Isob c.K₁) (P : Ideal Zb) (N : Fld) (ψ : Gal c.K →* ℂˣ) S₂, c.Inv S₁ → P.IsMaximal → Lvl c.F c.M N → HasFiniteLevel₅ ψ →
  LevAt c.F N (wS S₁) P → Deep c.F N ψ P → c.IsArtinTwist ψ S₁ S₂ → (∃ y, c.IsInductionDescent S₂ y) ∧ (∀ a ∈ S₂, ∀ b ∈ S₂, ∀ A B : Isob c.F₁, AutomorphicTensorProduct.Unit A → AutomorphicTensorProduct.Unit B →
    IsWeakAutomorphicInduction c.h₁ {a} A → IsWeakAutomorphicInduction c.h₁ {b} B → ipI A B = if a = b then 1 else 0) ∧
    (S₁.card = 1 → ∀ y y', c.IsInductionDescent S₂ y → c.IsInductionDescent S₂ y' → y.card = 1 ∧ ∃ j : ℕ, y' = twI (c.η.pow j) y)
def Fin : Prop := (∀ S₁ : Isob c.K₁, {y | c.IsInductionDescent S₁ y}.Finite) ∧ ∀ S₁ : Isob c.K₁, {X : Isob c.K | AutomorphicTensorProduct.Unit X ∧ WBC c.D.le X S₁}.Finite
def FlatSystemDescent : Prop := ∀ (S₁ S₂ : Isob c.K₁) Θ (ψ : Gal c.K →* ℂˣ) (y : Isob c.F), AutomorphicTensorProduct.Unit S₁ → c.IsFlatSystemOf S₁ Θ → HasFiniteLevel₅ ψ → c.IsArtinTwist ψ S₁ S₂ → AutomorphicTensorProduct.Unit y →
  wS y = IndS c.F c.K (Θ * cS c.K ψ) → c.IsInductionDescent S₂ y
def Diag : Prop := ∀ (S S' Sψ S'ψ B : Isob c.K₁) (y y' : Isob c.F) (T : Finset (Ideal Zb)) (N : Fld) (ψ : Gal c.K →* ℂˣ), c.Inv S → c.Inv S' →
  CMBaseChange.IsTemperedAlmostEverywhere₃ S' → T.Nonempty → Lvl c.F c.M N → HasFiniteLevel₅ ψ →
  (∀ P ∈ T, P.IsMaximal ∧ Deep c.F N ψ P ∧ LevAt c.F N (wS S) P ∧ LevAt c.F N (wS S') P) → c.IsArtinTwist ψ S Sψ → c.IsArtinTwist ψ⁻¹ S' S'ψ →
  c.IsInductionDescent Sψ y → c.IsInductionDescent S'ψ y' → IsExactTensor S S' B → ∃ Z, c.IsInductionDescent B Z ∧ ∀ P ∈ T, InvPart N P (wS y P * wS y' P) (wS Z P)
def FiniteOrderCharactersFlat : Prop := ∀ (χ : Hecke c.K), IsOfFinOrder χ.χ → c.IsFlatSystemOf (CMBaseChange.heckeCharIsobaric (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm c.D.le χ)) (LocalLanglandsCorrespondence.hq χ)
def FlatSystemExists : Prop := ∀ S₁ : Isob c.K₁, c.Inv S₁ → S₁.card = 1 → ∃ Θ, c.IsFlatSystemOf S₁ Θ
def FlatSystemUnique : Prop := ∀ (S₁ : Isob c.K₁) Θ Θ', c.Inv S₁ → S₁.card = 1 → c.IsFlatSystemOf S₁ Θ → c.IsFlatSystemOf S₁ Θ' → ∃ j : ℕ, Θ' = Θ * cS c.K (c.ηK ^ j)
def FlatSystemMul : Prop := ∀ (S S' B : Isob c.K₁) Θ Θ', c.Inv S → c.Inv S' → CMBaseChange.IsTemperedAlmostEverywhere₃ S' → c.IsFlatSystemOf S Θ → c.IsFlatSystemOf S' Θ' → IsExactTensor S S' B →
  c.IsFlatSystemOf B (Θ * Θ')
def HasTwistedInduction (a : CF c.K) : Prop := ∀ ψ : Gal c.K →* ℂˣ, HasFiniteLevel₅ ψ → ∃ y : Isob c.F, AutomorphicTensorProduct.Unit y ∧ wS y = IndS c.F c.K (wS {a} * cS c.K ψ)
def AIp : Prop := ∀ φ : Hecke c.K, UH φ → c.HasTwistedInduction (cf (φ.pow c.p).cusp one_pos)
def HeckeCharactersHaveInduction : Prop := ∀ χ : Hecke c.K, G0 c.p χ → c.HasTwistedInduction (cf χ.cusp one_pos)
def WeakCyclicLiftsExact : Prop := ∀ (a : CF c.K) (S₁ : Isob c.K₁), a.f.Unitary → c.HasTwistedInduction a → AutomorphicTensorProduct.Unit S₁ → WBC c.D.le {a} S₁ → c.IsFlatSystemOf S₁ (wS {a})
def FlatSystemsAutomorphic : Prop := ∀ (X₁ : Isob c.K₁) (Θ : PrimeIndexedFunctionSystem), c.Inv X₁ → c.IsFlatSystemOf X₁ Θ → ∃ X : Isob c.K, AutomorphicTensorProduct.Unit X ∧ wS X = Θ
end Kf
def AllK (P : Kf → Prop) : Prop := ∀ n, ExactLiftsUpToDegree n → ∀ c : Kf, c.F.relfinrank c.M ≤ n → P c
def AllDescentProperties : Prop := AllK fun c => c.DeepInductionsCuspidalDistinct ∧ c.Fin ∧ c.FlatSystemDescent
def GDiag : Prop := AllK fun c => c.Diag
def AllFlatSystemBase : Prop := ∀ c : Kf, c.FiniteOrderCharactersFlat
def GUq : Prop := AllK fun c => c.DeepInductionsCuspidalDistinct → c.FlatSystemDescent → c.FlatSystemUnique
def GEx : Prop := AllK fun c => c.DeepInductionsCuspidalDistinct → c.Fin → c.Diag → c.FiniteOrderCharactersFlat → c.FlatSystemDescent → c.FlatSystemExists
def GMul : Prop := AllK fun c => c.Fin → c.Diag → c.FlatSystemDescent → c.FlatSystemMul
def InductionOfFlatSystems : Prop := AllK fun c => c.FlatSystemExists → c.FlatSystemMul → c.AIp
def G0' : Prop := ∀ n, ExactLiftsUpToDegree n → (∀ c : Kf, c.F.relfinrank c.M ≤ n → c.DeepInductionsCuspidalDistinct ∧ c.Fin ∧ c.Diag ∧ c.FiniteOrderCharactersFlat ∧ c.FlatSystemDescent ∧ c.AIp) → ∀ c : Kf, c.F.relfinrank c.M ≤ n → c.HeckeCharactersHaveInduction
def AllWeakCyclicLiftsExact : Prop := AllK fun c => c.WeakCyclicLiftsExact
def ExactInductionOfFlatDescent : Prop := AllK fun c => c.FlatSystemExists → c.FlatSystemMul → c.FlatSystemDescent → c.WeakCyclicLiftsExact → c.HeckeCharactersHaveInduction → AIx c.F c.K
def AllCandidatesFinite : Prop := AllK fun c => c.DeepInductionsCuspidalDistinct → c.Fin → c.FlatSystemDescent → AIx c.F c.K → c.FlatSystemsAutomorphic
def ExactTensorOfInduction : Prop := AllK fun c => c.FlatSystemMul → c.WeakCyclicLiftsExact → c.FlatSystemsAutomorphic → AIx c.F c.K → TPx c.K
def ExactLiftsForFieldPairs : Prop := ∀ n, ExactLiftsUpToDegree n → (∀ c : Kf, c.F.relfinrank c.M ≤ n → c.FlatSystemsAutomorphic ∧ c.WeakCyclicLiftsExact ∧ AIx c.F c.K ∧ TPx c.K) →
  ∀ (c : Cfg) (K K' : Fld) [NumberField K] [NumberField K'], c.F.relfinrank c.M ≤ n → c.F ≤ K → K ≤ K' → K' ≤ c.M →
    AIx K K' ∧ BCx K K' ∧ TPx K
def ExactLiftsAllDegrees : Prop := ∀ n, ExactLiftsUpToDegree n
def HasSolubleGaloisClosure (K K' : Fld) : Prop := K ≤ K' ∧ ∃ L, K' ≤ L ∧ SolStep K L
def ExactTransferSolubleClosure : Prop := ∀ (K K' : Fld) [NumberField K] [NumberField K'], Adm K → HasSolubleGaloisClosure K K' → AIx K K' ∧ BCx K K' ∧ TPx K
def WeakTransferSolubleClosure : Prop := ∀ (K K' : Fld) [NumberField K] [NumberField K'] (h : K ≤ K'), Adm K → HasSolubleGaloisClosure K K' → TPw K ∧
  (∀ B : Isob K', AutomorphicTensorProduct.Unit B → ∃ A : Isob K, AutomorphicTensorProduct.Unit A ∧ IsWeakAutomorphicInduction h B A ∧
    ∀ φ, isobaricInfinitesimalCharacter A φ = ∑ φ' ∈ Finset.univ.filter (fun φ' : K' →+* ℂ => φ'.comp (incl h) = φ), isobaricInfinitesimalCharacter B φ') ∧
  ∀ A : Isob K, AutomorphicTensorProduct.Unit A → ∃ A' : Isob K', AutomorphicTensorProduct.Unit A' ∧ rank A' = rank A ∧ (∀ φ, isobaricInfinitesimalCharacter A' φ = isobaricInfinitesimalCharacter A (φ.comp (incl h))) ∧
    ∀ w, SphI A (und h w) → SphI A' w ∧ satI A' w = (satI A (und h w)).map (· ^ fd h w)
def StrongArtinAdmissible : Prop := ∀ (K : Fld) [NumberField K] (n : ℕ) (ρ : Gal K →* Mat n ℂ), Adm K → HasFiniteLevel₅ ρ → Irred ρ → Sol ρ → ∃ π : CF K, MatchesAlmostEverywhere₂ {π} (WeilDeligneTheory.ch ρ)
end SolubleTowers.N
end
end
section
open NumberField Filter
open scoped Classical Pointwise
set_option linter.unusedVariables false
noncomputable section
namespace SolubleTowers.N
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
def T3n : Prop := ∀ (F : Fld) [NumberField F] (X Z B : Isob F), IsTowerOverCMField F → AutomorphicTensorProduct.Unit X → AutomorphicTensorProduct.Unit Z → IsWeakTensorProduct₂ X Z B → wS B = wS X * wS Z
def BCn : Prop := ∀ (K K' : Fld) [NumberField K] [NumberField K'] (h : K ≤ K'), Adm K → HasSolubleGaloisClosure K K' → ∀ A : Isob K, ∃ A' : Isob K',
  wS A' = CharacterSystemRestriction K' (wS A) ∧ WBC h A A' ∧ ∀ w, SphI A (und h w) → SphI A' w ∧ satI A' w = (satI A (und h w)).map (· ^ fd h w)
def GaloisOrbitFiniteDescents : Prop := ∀ (K M : Fld) [NumberField K] [NumberField M] (h : K ≤ M), Adm K → SolStep K M →
  (∀ (z : CF K) (Y : Isob M), WBC h {z} Y → ∀ y ∈ Y, ∀ y' ∈ Y, ∃ (s : G) (σ : M ≃+* M), s ∈ Gal K ∧ (∀ a : M, (σ a : Qb) = s a) ∧
    ({y} : Isob M) = cjI σ {y'}) ∧ ∀ Y : Isob M, {X : Isob K | WBC h X Y}.Finite
def DeepCharactersUnramifiedAtPlaces : Prop := ForallFieldExtensions fun F K _ _ h => ∀ (N : Fld) (T : Finset (Ideal Zb)) (R : Finset (AutomorphicTensorProduct.Pl F)), Lvl F K N →
  (∀ P ∈ T, ∃ hP : P.IsMaximal, (PolarisedDeformation.pt F P hP).v ∉ R) → ∃ ψ : Gal K →* ℂˣ, HasFiniteLevel₅ ψ ∧ (∀ P ∈ T, Deep F N ψ P) ∧
    ∀ P hP, (PolarisedDeformation.pt F P hP).v ∈ R → ∀ g : Gal K, (g : G) ∈ Ine P → ψ g = 1
def TPn : Prop := ∀ (F k K M : Fld) [NumberField F] [NumberField k] [NumberField K] [NumberField M] (h : F ≤ k) (h' : k ≤ K),
  IsTotallyReal F → IsCMField k → SolStep k M → K ≤ M → HasTensorProducts (h.trans h')
def TPa : Prop := ∀ (F K : Fld) [NumberField F] [NumberField K] (h : F ≤ K), IsTotallyReal F → HasSolubleGaloisClosure F K → HasTensorProducts h
end SolubleTowers.N
end
end
section
open NumberField Filter
open scoped Classical Pointwise
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SolubleTowers.N.FormSystemExactLifts
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct
variable {k : Fld} {P : Ideal Zb} {U U' : Subgroup G} {n m : ℕ} {θ₁ θ₂ : G → ℂ}
def rU (hU : U ≤ WW k P) (ρ : WW k P →* Mat n ℂ) : U →* Mx n := ρ.comp (Subgroup.inclusion hU)
theorem char_mul_eq_trace_mul (hU : U ≤ WW k P) (ρ : WW k P →* Mat n ℂ) (g : WW k P) (u : U) :
    ch ρ ((g : G) * u) = (ρ g * rU hU ρ u).trace := by
  rw [ch, subgroupExtendByZero_of_mem₂ _ (mul_mem g.2 (hU u.2))]
  show (ρ ⟨_, _⟩).trace = (ρ g * ρ ⟨u, hU u.2⟩).trace
  rw [← map_mul]
  rfl
theorem ch_eq_trace_rU (hU : U ≤ WW k P) (ρ : WW k P →* Mat n ℂ) (u : U) : ch ρ u = (rU hU ρ u).trace := by
  rw [ch, subgroupExtendByZero_of_mem₂ _ (hU u.2)]
  rfl
theorem char_one_eq_dim (ρ : WW k P →* Mat n ℂ) : ch ρ 1 = n := by
  rw [ch, subgroupExtendByZero_of_mem₂ _ (one_mem _)]
  show (ρ 1).trace = _
  simp
theorem isChar_apply_one (h : IsCh k P n θ₁) : θ₁ 1 = n := by
  obtain ⟨ρ, -, rfl⟩ := h
  exact char_one_eq_dim ρ
theorem two_triv (hI : U ≤ LocalInertiaGroup k P) (hW : U ≤ WW k P) {ρ₁ : WW k P →* Mat n ℂ} {ρ₂ : WW k P →* Mat m ℂ}
    (s₁ : Smooth ρ₁) (s₂ : Smooth ρ₂) (h : ∀ u ∈ U, ch ρ₁ u + ch ρ₂ u = n + m) :
    (∀ a, rU hW ρ₁ a = 1) ∧ ∀ a, rU hW ρ₂ a = 1 := by
  obtain ⟨N₁, f₁, e₁⟩ := s₁
  obtain ⟨N₂, f₂, e₂⟩ := s₂
  have i₁ := gal_fi f₁
  have i₂ := gal_fi f₂
  have : (Gal N₁ ⊓ Gal N₂).FiniteIndex := inferInstance
  have : ((Gal N₁ ⊓ Gal N₂).subgroupOf U).FiniteIndex := inferInstance
  have : Fintype (U ⧸ (Gal N₁ ⊓ Gal N₂).subgroupOf U) := Fintype.ofFinite _
  refine two_sum (V := (Gal N₁ ⊓ Gal N₂).subgroupOf U) ?_ ?_ fun a => ?_
  · intro v hv
    exact e₁ _ (hI v.2) (Subgroup.mem_subgroupOf.1 hv).1
  · intro v hv
    exact e₂ _ (hI v.2) (Subgroup.mem_subgroupOf.1 hv).2
  · rw [← ch_eq_trace_rU hW ρ₁, ← ch_eq_trace_rU hW ρ₂]
    exact h a a.2
theorem inv_triv (hW : U ≤ WW k P) {ρ : WW k P →* Mat n ℂ} (t : ∀ a, rU hW ρ a = 1) {u : G} (hu : u ∈ U) (g : G) :
    ch ρ (g * u) = ch ρ g := by
  by_cases hg : g ∈ WW k P
  · have e := char_mul_eq_trace_mul hW ρ ⟨g, hg⟩ ⟨u, hu⟩
    rw [t, mul_one] at e
    simp only at e
    rw [e, ch, subgroupExtendByZero_of_mem₂ _ hg]
  · have : g * u ∉ WW k P := fun c => hg (by simpa using mul_mem c (inv_mem (hW hu)))
    rw [ch, subgroupExtendByZero_of_not_mem _ hg, subgroupExtendByZero_of_not_mem _ this]
theorem t1 (hI : U ≤ LocalInertiaGroup k P) (hW : U ≤ WW k P) (h₁ : IsCh k P n θ₁) (h₂ : IsCh k P m θ₂)
    (h : ∀ u ∈ U, θ₁ u + θ₂ u = n + m) : (∀ u ∈ U, ∀ g, θ₁ (g * u) = θ₁ g) ∧ ∀ u ∈ U, ∀ g, θ₂ (g * u) = θ₂ g := by
  obtain ⟨ρ₁, s₁, rfl⟩ := h₁
  obtain ⟨ρ₂, s₂, rfl⟩ := h₂
  obtain ⟨a, b⟩ := two_triv hI hW s₁ s₂ h
  exact ⟨fun u hu g => inv_triv hW a hu g, fun u hu g => inv_triv hW b hu g⟩
theorem t3 (hI : U ≤ LocalInertiaGroup k P) (hW : U ≤ WW k P) (hU : U' ≤ U) (fi : (U'.subgroupOf U).FiniteIndex)
    (h₁ : IsCh k P n θ₁) (h₂ : IsCh k P m θ₂) (h : ∀ u ∈ U', θ₁ u + θ₂ u = n + m)
    (z : ∑ᶠ x : U ⧸ U'.subgroupOf U, (θ₁ (x.out : G) + θ₂ (x.out : G)) = 0) (g : G) :
    ∑ᶠ x : U ⧸ U'.subgroupOf U, θ₁ (g * (x.out : G)) = 0 ∧ ∑ᶠ x : U ⧸ U'.subgroupOf U, θ₂ (g * (x.out : G)) = 0 := by
  obtain ⟨ρ₁, s₁, rfl⟩ := h₁
  obtain ⟨ρ₂, s₂, rfl⟩ := h₂
  have hW' : U' ≤ WW k P := hU.trans hW
  obtain ⟨a, b⟩ := two_triv (hU.trans hI) hW' s₁ s₂ h
  have : Fintype (U ⧸ U'.subgroupOf U) := Fintype.ofFinite _
  have k₁ : ∀ v ∈ U'.subgroupOf U, rU hW ρ₁ v = 1 := fun v hv => a ⟨v, Subgroup.mem_subgroupOf.1 hv⟩
  have k₂ : ∀ v ∈ U'.subgroupOf U, rU hW ρ₂ v = 1 := fun v hv => b ⟨v, Subgroup.mem_subgroupOf.1 hv⟩
  rw [finsum_eq_sum_of_fintype] at z
  simp only [ch_eq_trace_rU hW] at z
  obtain ⟨e₁, e₂⟩ := two_zero k₁ k₂ z
  have fin : ∀ {r : ℕ} (ρ : WW k P →* Mat r ℂ), aE (rU hW ρ) (U'.subgroupOf U) = 0 →
      ∑ᶠ x : U ⧸ U'.subgroupOf U, ch ρ (g * (x.out : G)) = 0 := fun {r} ρ e => by
    rw [finsum_eq_sum_of_fintype]
    by_cases hg : g ∈ WW k P
    · have : ∀ x : U ⧸ U'.subgroupOf U, ch ρ (g * (x.out : G)) = (ρ ⟨g, hg⟩ * rU hW ρ x.out).trace :=
        fun x => char_mul_eq_trace_mul hW ρ ⟨g, hg⟩ x.out
      simp only [this]
      rw [← Matrix.trace_sum, ← Finset.mul_sum]
      have e' : ∑ x : U ⧸ U'.subgroupOf U, rU hW ρ x.out = 0 := e
      rw [e', mul_zero, Matrix.trace_zero]
    · refine Finset.sum_eq_zero fun x _ => ?_
      have : g * (x.out : G) ∉ WW k P := fun c => hg (by simpa using mul_mem c (inv_mem (hW x.out.2)))
      rw [ch, subgroupExtendByZero_of_not_mem _ this]
  exact ⟨fin ρ₁ e₁, fin ρ₂ e₂⟩
end SolubleTowers.N.FormSystemExactLifts
end
end
section
open NumberField Filter
open scoped Classical Pointwise
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SolubleTowers.N.FormSystemExactLifts
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct
variable {k F F₁ N N' : Fld} [NumberField k] [NumberField F] [NumberField F₁] {P : Ideal Zb} [P.IsMaximal] {U V : Subgroup G} {n m : ℕ} {θa θr θB θZ θZ' : G → ℂ}
theorem inertia_inf_gal_le (h : k ≤ N) : Ine P ⊓ Gal N ≤ LocalInertiaGroup k P := inf_le_inf_left _ (Gal_anti h)
theorem U_W (h : k ≤ N) : Ine P ⊓ Gal N ≤ WW k P := (inertia_inf_gal_le h).trans localInertiaGroup_le_weilGroup
theorem U_le (h : N ≤ N') : Ine P ⊓ Gal N' ≤ Ine P ⊓ Gal N := inf_le_inf_left _ (Gal_anti h)
theorem fiU (f : FiniteDimensional ℚ N') : ((Ine P ⊓ Gal N').subgroupOf (Ine P ⊓ Gal N)).FiniteIndex := by
  have := gal_fi f
  refine Subgroup.finiteIndex_of_le (H := (Gal N').subgroupOf (Ine P ⊓ Gal N)) fun x hx => ?_
  exact Subgroup.mem_subgroupOf.2 ⟨x.2.1, Subgroup.mem_subgroupOf.1 hx⟩
theorem sum_c (fi : (V.subgroupOf U).FiniteIndex) (c : ℂ) : ∑ᶠ x : U ⧸ V.subgroupOf U, c = (V.relIndex U : ℂ) * c := by
  have : Fintype (U ⧸ V.subgroupOf U) := Fintype.ofFinite _
  rw [finsum_eq_sum_of_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Subgroup.relIndex, Subgroup.index,
    Nat.card_eq_fintype_card]
theorem rel_ne (fi : (V.subgroupOf U).FiniteIndex) : (V.relIndex U : ℂ) ≠ 0 := by
  have : (V.subgroupOf U).index ≠ 0 := fi.index_ne_zero
  exact_mod_cast this
theorem sum_add (fi : (V.subgroupOf U).FiniteIndex) (a b : U ⧸ V.subgroupOf U → ℂ) :
    ∑ᶠ x, (a x + b x) = ∑ᶠ x, a x + ∑ᶠ x, b x := by
  have : Fintype (U ⧸ V.subgroupOf U) := Fintype.ofFinite _
  simp only [finsum_eq_sum_of_fintype, Finset.sum_add_distrib]
theorem res_mem {H : Subgroup G} {g : G} (θ : G → ℂ) (h : g ∈ H) : restrictConjCharacter H 1 θ g = θ g := by
  simp [restrictConjCharacter, subgroupExtendByZero_of_mem₂ _ h]
theorem res_not {H : Subgroup G} {g : G} (θ : G → ℂ) (h : g ∉ H) : restrictConjCharacter H 1 θ g = 0 := by
  simp [restrictConjCharacter, subgroupExtendByZero_of_not_mem _ h]
theorem loc_a (hI : U ≤ LocalInertiaGroup k P) (hW : U ≤ WW k P) (ha : IsCh k P n θa) (hr : IsCh k P m θr) (e : ∀ g, θB g = θa g + θr g)
    (lev : ∀ u ∈ U, ∀ g, θB (g * u) = θB g) : ∀ u ∈ U, θa u = n := by
  have h : ∀ u ∈ U, θa u + θr u = n + m := fun u hu => by
    have := lev u hu 1
    rw [one_mul, e, e, isChar_apply_one ha, isChar_apply_one hr] at this
    exact this
  intro u hu
  have := (t1 hI hW ha hr h).1 u hu 1
  rw [one_mul] at this
  rw [this, isChar_apply_one ha]
theorem loc_null (hk : k ≤ N) (hN : N ≤ N') (f' : FiniteDimensional ℚ N') (g' : GalOver N N') (ha : IsCh k P n θa)
    (hr : IsCh k P m θr) (inv : InvPart N P (θB + (θa + θr)) θB) (lev : ∀ u ∈ Ine P ⊓ Gal N, ∀ g, θB (g * u) = θB g)
    (lv : ∀ u ∈ Ine P ⊓ Gal N', ∀ g, (θB + (θa + θr)) (g * u) = (θB + (θa + θr)) g)
    (tr : ∀ u ∈ Ine P ⊓ Gal N, θa u = n) : n = 0 := by
  have fi := fiU (P := P) (N := N) f'
  have hB : ∀ u ∈ Ine P ⊓ Gal N, θB u = θB 1 := fun u hu => by simpa using lev u hu 1
  have h : ∀ u ∈ Ine P ⊓ Gal N', θa u + θr u = n + m := fun u hu => by
    have a := lv u hu 1
    simp only [one_mul, Pi.add_apply] at a
    rw [hB u (U_le hN hu), isChar_apply_one ha, isChar_apply_one hr] at a
    exact add_left_cancel a
  have e := inv N' f' g' lv 1
  simp only [one_mul, Pi.add_apply] at e
  rw [sum_add fi, finsum_congr fun x => hB _ x.out.2, sum_c fi] at e
  have z : ∑ᶠ x : (Ine P ⊓ Gal N : Subgroup G) ⧸ (Ine P ⊓ Gal N').subgroupOf (Ine P ⊓ Gal N),
      (θa (x.out : G) + θr (x.out : G)) = 0 := by simpa using e.symm
  have w := (t3 (inertia_inf_gal_le hk) (U_W hk) (U_le hN) fi ha hr h z 1).1
  simp only [one_mul] at w
  rw [finsum_congr fun x => tr _ x.out.2, sum_c fi] at w
  have := (mul_eq_zero.1 w).resolve_left (rel_ne fi)
  exact_mod_cast this
theorem loc_final (hF : F ≤ F₁) (hN : F₁ ≤ N) (hZ : IsCh F P n θZ) (hZ' : IsCh F P m θZ')
    (inv : InvPart N P (restrictConjCharacter (WW F₁ P) 1 θZ + restrictConjCharacter (WW F₁ P) 1 θZ') (restrictConjCharacter (WW F₁ P) 1 θZ))
    (lev : ∀ u ∈ Ine P ⊓ Gal N, ∀ g, restrictConjCharacter (WW F₁ P) 1 θZ (g * u) = restrictConjCharacter (WW F₁ P) 1 θZ g) :
    InvPart N P (θZ + θZ') θZ := by
  intro N' f' g' lv g
  have hFN : F ≤ N := hF.trans hN
  have hNN : N ≤ N' := g'.1
  have fi := fiU (P := P) (N := N) f'
  have iW : ∀ {u}, u ∈ Ine P ⊓ Gal N → u ∈ WW F₁ P := fun h => U_W hN h
  have one : (1 : G) ∈ WW F₁ P := one_mem _
  have tZ : ∀ u ∈ Ine P ⊓ Gal N, θZ u = n := fun u hu => by
    have := lev u hu 1
    rw [one_mul, res_mem _ (iW hu), res_mem _ one, isChar_apply_one hZ] at this
    exact this
  have iZ := (t1 (inertia_inf_gal_le hFN) (U_W hFN) hZ hZ fun u hu => by rw [tZ u hu]).1
  have tZ' : ∀ u ∈ Ine P ⊓ Gal N', θZ' u = m := fun u hu => by
    have a := lv u hu 1
    simp only [one_mul, Pi.add_apply] at a
    rw [tZ u (U_le hNN hu), isChar_apply_one hZ, isChar_apply_one hZ'] at a
    exact add_left_cancel a
  have lv₁ : ∀ u ∈ Ine P ⊓ Gal N', ∀ h, (restrictConjCharacter (WW F₁ P) 1 θZ + restrictConjCharacter (WW F₁ P) 1 θZ') (h * u) =
      (restrictConjCharacter (WW F₁ P) 1 θZ + restrictConjCharacter (WW F₁ P) 1 θZ') h := fun u hu h => by
    by_cases hh : h ∈ WW F₁ P
    · have m₁ : h * u ∈ WW F₁ P := mul_mem hh (iW (U_le hNN hu))
      simp only [Pi.add_apply, res_mem _ hh, res_mem _ m₁]
      exact lv u hu h
    · have m₁ : h * u ∉ WW F₁ P := fun c => hh (by simpa using mul_mem c (inv_mem (iW (U_le hNN hu))))
      simp only [Pi.add_apply, res_not _ hh, res_not _ m₁]
  have e := inv N' f' g' lv₁ 1
  simp only [one_mul, Pi.add_apply, res_mem _ one] at e
  rw [sum_add fi] at e
  rw [finsum_congr fun x => (res_mem θZ (iW x.out.2)).trans (by simpa using (tZ _ x.out.2).trans (isChar_apply_one hZ).symm), sum_c fi] at e
  have z₀ : ∑ᶠ x : (Ine P ⊓ Gal N : Subgroup G) ⧸ (Ine P ⊓ Gal N').subgroupOf (Ine P ⊓ Gal N), θZ' (x.out : G) = 0 := by
    rw [finsum_congr fun x => res_mem θZ' (iW x.out.2)] at e
    simpa using e.symm
  have z : ∑ᶠ x : (Ine P ⊓ Gal N : Subgroup G) ⧸ (Ine P ⊓ Gal N').subgroupOf (Ine P ⊓ Gal N),
      (θZ' (x.out : G) + θZ' (x.out : G)) = 0 := by rw [sum_add fi, z₀, add_zero]
  have w := (t3 (inertia_inf_gal_le hFN) (U_W hFN) (U_le hNN) fi hZ' hZ' (fun u hu => by rw [tZ' u hu]) z g).1
  simp only [Pi.add_apply]
  rw [sum_add fi, w, add_zero, finsum_congr fun x => iZ _ x.out.2 g, sum_c fi]
end SolubleTowers.N.FormSystemExactLifts
end
end
section
open NumberField Filter
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SolubleTowers.GlobalizingLocalExtensions
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions BaseChangeAndInduction SymmetricPowerDeduction.Loc LocalLanglandsCorrespondence LocalLanglandsCorrespondence.continuous_galois_character_reciprocity LocalLanglandsCorrespondence.iso
open AutomorphicComparison (Rp GLv)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
open LocalHarmonicAnalysis.ClassTwistDual (mirrorClass)
variable {x : Pt} {n r : ℕ} {s : ∀ n, Rp (GLv (Fin n) x.v) → (x.W →* WeilDeligneTheory.Mat n ℂ)} {a b : Cl x}
  {ψ : AddChar x.K Circle} {𝓑 : Set (SupportCharacterPair x)} {θ θ₁ θ₂ : G → ℂ}
theorem irreducibleChar_dual (A : GaloisWeilCharacterProperties) (h : IrC x n θ) : IrC x n (dv θ) := ((A x n 0 θ 0).2.1 h).2.2.1
theorem irreducibleChar_twist (A : GaloisWeilCharacterProperties) (h : IrC x n θ) {μ : Chr x} (k : Continuous μ) : IrC x n (θ * chQ x μ) := ((A x n 0 θ 0).2.1 h).2.2.2.1 μ k
theorem isLocalCharacter_apply_one (A : GaloisWeilCharacterProperties) (h : IC x n θ) : θ 1 = n := ((A x n 0 θ 0).1 h).1
theorem m1_zero (A : GaloisWeilCharacterProperties) (i1 : IrC x n θ₁) (i2 : IrC x r θ₂) (hr : r < n) : m1 x (θ₁ * θ₂) = 0 := by
  have i3 := irreducibleChar_dual A i2
  have e := trivialMult_irred_mul_dual_of_properties A i1 i3
  have d : dv (dv θ₂) = θ₂ := by funext g; simp [dv]
  rw [d] at e
  rw [e, if_neg]
  intro c
  have c1 := isLocalCharacter_apply_one A (ic_of_irC_of_galA A i1)
  have c2 := isLocalCharacter_apply_one A (ic_of_irC_of_galA A i3)
  rw [c, c2] at c1
  have : r = n := by exact_mod_cast c1
  omega
theorem parameterLFactorInv_mul_eq_one_of_lt (A : GaloisWeilCharacterProperties) (B : GaloisDeligneFactorProperties) (gp : GoodPsi x ψ) (i1 : IrC x n θ₁) (i2 : IrC x r θ₂) (hr : r < n) (z : ℂ) :
    ParameterLFactorInv (parameterOfCharacter x (θ₁ * θ₂)) z = 1 := by
  obtain ⟨Q, q0, qe⟩ := (B x ψ _ _ gp (isWeilChar_mul_of_properties A (ic_of_irC_of_galA A i1) (ic_of_irC_of_galA A i2))).2.2.2.2.2.2.1
  have hQ : Q = 1 := by
    have Q0 : Q ≠ 0 := by rintro rfl; simp at q0
    have dg : Q.degree = 0 := by
      by_contra dn
      obtain ⟨w, hw⟩ := IsAlgClosed.exists_root Q dn
      have w0 : w ≠ 0 := by
        rintro rfl
        rw [Polynomial.IsRoot.def, q0] at hw
        exact one_ne_zero hw
      have q1 : 1 < SymplecticTransfer.qv x.v := SymplecticTransfer.one_lt_residueCard₇ x.v
      have l0 : Real.log (SymplecticTransfer.qv x.v) ≠ 0 := (Real.log_pos q1).ne'
      have qc : ((SymplecticTransfer.qv x.v : ℝ) : ℂ) ≠ 0 := by
        have : (SymplecticTransfer.qv x.v : ℝ) ≠ 0 := by linarith
        exact_mod_cast this
      obtain ⟨t, ht⟩ : ∃ t : ℂ, ((SymplecticTransfer.qv x.v : ℝ) : ℂ) ^ (-t) = w := by
        refine ⟨-(Complex.log w / (Real.log (SymplecticTransfer.qv x.v) : ℂ)), ?_⟩
        have l1 : ((Real.log (SymplecticTransfer.qv x.v) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast l0
        rw [neg_neg, Complex.cpow_def_of_ne_zero qc, ← Complex.ofReal_log (by linarith),
          mul_div_cancel₀ _ l1, Complex.exp_log w0]
      have m := (qe t).2
      rw [ht] at m
      have p := (Polynomial.rootMultiplicity_pos Q0).2 hw
      have z0 := m1_zero A (n := n) (r := r) i1 (irreducibleChar_twist A i2 (nu_cont t)) hr
      rw [← mul_assoc] at z0
      omega
    have q2 := Polynomial.eq_C_of_degree_eq_zero dg
    rw [q2] at q0
    rw [q2, show Q.coeff 0 = 1 by simpa using q0, Polynomial.C_1]
  rw [← (qe z).1, hQ]
  simp [evq]
theorem gD_mul_eq_epsPsi_of_lt (A : GaloisWeilCharacterProperties) (B : GaloisDeligneFactorProperties) (gp : GoodPsi x ψ) (i1 : IrC x n θ₁) (i2 : IrC x r θ₂) (hr : r < n) (z : ℂ) :
    gD x ψ (θ₁ * θ₂) z = epsPsi x ψ (parameterOfCharacter x (θ₁ * θ₂)) z := by
  have d : dv (θ₁ * θ₂) = dv θ₁ * dv θ₂ := rfl
  rw [gD, d, parameterLFactorInv_mul_eq_one_of_lt A B gp i1 i2 hr, parameterLFactorInv_mul_eq_one_of_lt A B gp (irreducibleChar_dual A i1) (irreducibleChar_dual A i2) hr]
  simp
theorem eq_of_eqOn_codiscrete {f g : ℂ → ℂ} (hf : Differentiable ℂ f) (hg : Differentiable ℂ g) (h : MeromorphicEq f g) : f = g := by
  have d : Dense {z | f z = g z} := by
    have h2 : {z | f z = g z} ∈ codiscrete ℂ := h
    intro z
    have h3 := mem_codiscrete.1 h2 z
    rw [disjoint_principal_right, compl_compl] at h3
    exact mem_closure_iff_clusterPt.2 (NeBot.mono inferInstance (le_inf nhdsWithin_le_nhds (le_principal_iff.2 h3)))
  exact funext fun z => congrFun (Continuous.ext_on d hf.continuous hg.continuous fun _ m => m) z
theorem cl_inj (A : GaloisWeilCharacterProperties) (I : Iso) (P : Pre ψ 𝓑) (h : Sp 𝓑 ({a}, θ)) (h' : Sp 𝓑 ({b}, θ)) (i : IrC x n θ) : a = b := by
  have t := ((I x ψ 𝓑 P _ h).2.2 _ h').2
  rw [trivialMult_irred_mul_dual_of_properties A i i] at t
  by_contra c
  simp [ip, c, Multiset.count_singleton] at t
theorem Sp_singleton_character (A : GaloisWeilCharacterProperties) (P : Pre ψ 𝓑) {μ : Chr x} (k : Continuous μ) : Sp 𝓑 ({BaseChangeAndInduction.ch μ}, chQ x μ) := by
  have := Sp.tw _ μ k (Sp.base _ P.one)
  have e : twP μ (({BaseChangeAndInduction.ch 1}, chQ x 1) : SupportCharacterPair x) = ({BaseChangeAndInduction.ch μ}, chQ x μ) := by
    simp only [twP, Multiset.map_singleton]
    rw [BaseChangeAndInduction.twist_charClass, mul_one μ, mul_comm (chQ x 1), mul_trivialChar_of_properties A (isWeilChar_reciprocityChar A k)]
  rwa [e] at this
theorem tenP_rec_eq_parC_mul (Z : SupercuspidalCorrespondenceExists) (h : IsSch x s) {n m} {ρ : Rp (GLv (Fin n) x.v)} {τ : Rp (GLv (Fin m) x.v)} (c : SC ρ) (c' : SC τ) :
    tenP (AutomorphicRepresentationsGL.rec' x _ ρ) (AutomorphicRepresentationsGL.rec' x _ τ) = parameterOfCharacter x (wc x (cl ρ) * wc x (cl τ)) := by
  rw [wc_cl_eq_ch Z h c, wc_cl_eq_ch Z h c', AutomorphicRepresentationsGL.ZelevinskyClassification.rc_pair (hy h) c c', uniq Z h _ _ c, uniq Z h _ _ c']
end SolubleTowers.GlobalizingLocalExtensions
end
end
section
open NumberField Filter
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SolubleTowers.GlobalizingLocalExtensions
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions BaseChangeAndInduction SymmetricPowerDeduction.Loc LocalLanglandsCorrespondence LocalLanglandsCorrespondence.continuous_galois_character_reciprocity LocalLanglandsCorrespondence.iso
open AutomorphicComparison (Rp GLv)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
open LocalHarmonicAnalysis.ClassTwistDual (mirrorClass)
variable {x : Pt} {s : ∀ n, Rp (GLv (Fin n) x.v) → (x.W →* WeilDeligneTheory.Mat n ℂ)}
  {ψ : AddChar x.K Circle} {𝓑 : Set (SupportCharacterPair x)}
theorem mem_span_of_dim_lt (A : GaloisWeilCharacterProperties) (B : GaloisDeligneFactorProperties) (I : Iso) (E : IrreducibleCharSingleClass) (RS : RecS) (Z : SupercuspidalCorrespondenceExists) (h : IsSch x s) (P : Pre ψ 𝓑) (S : Span 𝓑)
    {r : ℕ} (ih : ∀ a θ, dm a = r → Sp 𝓑 ({a}, θ) → IrC x r θ → wc x a = θ) {b : Cl x} (hb : Cu b) (db : dm b = r) :
    Sp 𝓑 ({b}, wc x b) := by
  have ib : IrC x r (wc x b) := db ▸ irC_wc Z h hb
  obtain ⟨b₁, s1, d1⟩ := (E x ψ 𝓑 P S).1 r _ ib
  have e1 := ih b₁ _ d1 s1 ib
  have hb1 : Cu b₁ := (ok_of_sp A P s1).1 _ (Multiset.mem_singleton_self _)
  have R := recF A B RS Z x ψ P.good
  have m1' : Sp (ReciprocityFamily x) ({b₁}, wc x b) := .base _ ⟨fun c m => by rw [Multiset.mem_singleton.1 m]; exact hb1, by simp [e1]⟩
  have m2 : Sp (ReciprocityFamily x) ({b}, wc x b) := .base _ ⟨fun c m => by rw [Multiset.mem_singleton.1 m]; exact hb, by simp⟩
  have e2 : b₁ = b := cl_inj A I R.1 m1' m2 ib
  exact e2 ▸ s1
theorem key (A : GaloisWeilCharacterProperties) (B : GaloisDeligneFactorProperties) (I : Iso) (E : IrreducibleCharSingleClass) (C : Cst) (RS : RecS) (Z : SupercuspidalCorrespondenceExists) (h : IsSch x s) (P : Pre ψ 𝓑) (S : Span 𝓑) :
    ∀ n a θ, dm a = n → Sp 𝓑 ({a}, θ) → IrC x n θ → wc x a = θ := by
  intro n
  induction n using Nat.strong_induction_on with | h n ih =>
  intro a θ da sp ir
  have ha : Cu a := (ok_of_sp A P sp).1 _ (Multiset.mem_singleton_self _)
  have n0 := dim_pos_of_irred_of_properties A ir
  have gp := P.good
  rcases (Nat.succ_le_of_lt n0).eq_or_lt with rfl | hn
  · obtain ⟨μ, k, rfl⟩ := (A x 1 0 θ 0).2.2.2.2.2.2.1 (ic_of_irC_of_galA A ir)
    rw [cl_inj A I P sp (Sp_singleton_character A P k) ir]
    exact wc_ch_eq_chQ Z h k
  obtain ⟨σ, sm, irr, e0⟩ := id ir
  obtain ⟨ρ', c', e'⟩ := h.surj n σ sm irr
  have w' : wc x (cl ρ') = θ := by rw [wc_cl_eq_ch Z h c', e', e0]
  obtain ⟨m, ρ, c, rfl⟩ := id ha
  have hm : m = n := by rw [← da, LocalHarmonicAnalysis.LinkedSegments.dm_class_eq_card c.2.1, Fintype.card_fin]
  subst hm
  have i1 : IrC x m (wc x (cl ρ)) := by have := irC_wc Z h ha; rwa [da] at this
  have R := rr (x := x) Z
  have := LocalHarmonicAnalysis.henniartLocalConverseTheorem_of_gamma_multiplicativity LocalHarmonicAnalysis.j31 x m ρ ρ' ψ hn c c' gp fun r τ hr sτ P₁ Pd ε P₂ Pd' ε' l l' => by
    have hb : Cu (cl τ) := ⟨_, _, sτ, rfl⟩
    have db : dm (cl τ) = r := by rw [LocalHarmonicAnalysis.LinkedSegments.dm_class_eq_card sτ.2.1, Fintype.card_fin]
    have ib : IrC x r (wc x (cl τ)) := by have := irC_wc Z h hb; rwa [db] at this
    have s2 := mem_span_of_dim_lt A B I E RS Z h P S (ih r hr) hb db
    have g := (C x ψ 𝓑 P _ _ sp).2 _ _ s2
    rw [gam_eq_deligneGamma A Z h gp ha hb, funext (gD_mul_eq_epsPsi_of_lt A B gp i1 ib hr), funext (gD_mul_eq_epsPsi_of_lt A B gp ir ib hr)] at g
    have q := eq_of_eqOn_codiscrete ((B x ψ _ _ gp (isWeilChar_mul_of_properties A (ic_of_irC_of_galA A i1) (ic_of_irC_of_galA A ib))).2.2.2.2.2.2.2)
      ((B x ψ _ _ gp (isWeilChar_mul_of_properties A (ic_of_irC_of_galA A ir) (ic_of_irC_of_galA A ib))).2.2.2.2.2.2.2) g
    funext z
    rw [(R.pair m r ρ τ ψ P₁ Pd ε c.1 sτ.1 c.2.1 sτ.2.1 gp (gen gp c) (gen gp sτ) l z).2.2,
      (R.pair m r ρ' τ ψ P₂ Pd' ε' c'.1 sτ.1 c'.2.1 sτ.2.1 gp (gen gp c') (gen gp sτ) l' z).2.2,
      tenP_rec_eq_parC_mul Z h c sτ, tenP_rec_eq_parC_mul Z h c' sτ, w', q]
  rw [LocalHarmonicAnalysis.LinkedSegments.cl_eq.2 ⟨.refl _, AutomorphicRepresentationsGL.ZelevinskyClassification.tr (AutomorphicRepresentationsGL.ZelevinskyClassification.reidx_perm_iso _ _) this⟩, w']
theorem recSp' (A : GaloisWeilCharacterProperties) (B : GaloisDeligneFactorProperties) (I : Iso) (E : IrreducibleCharSingleClass) (C : Cst) (RS : RecS) (Z : SupercuspidalCorrespondenceExists) : N.SpanningFamilyReciprocity := by
  intro x ψ 𝓑 P S p hp
  obtain ⟨s, h⟩ := Z x
  obtain ⟨f, f1, f2⟩ := (E x ψ 𝓑 P S).2 p hp
  refine ⟨(ok_of_sp A P hp).1, ?_⟩
  rw [← f2]
  exact congrArg _ (Multiset.map_congr rfl fun a m => (key A B I E C RS Z h P S _ a _ rfl (f1 a m).1 (f1 a m).2).symm)
end SolubleTowers.GlobalizingLocalExtensions
end
end
