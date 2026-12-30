import Gln.Functoriality.Statements.Statements.AutomorphicRepresentations.Defs
import Gln.Reciprocity.RegularWeight.PadicGroups.LocalLanglands.Statement
import Gln.Functoriality.Statements.ArchimedeanParameters.Statement
import Gln.Functoriality.SmallRank.Statements.SolubleTransfers.Statement
open NumberField IsDedekindDomain Matrix Complex Filter
open scoped Classical
noncomputable section
namespace AutomorphicRepresentation
open RamanujanSelberg
open LocalCorrespondence (lf)
variable {F : Type} [Field F] [NumberField F] {n : ℕ}
variable (F n) in
structure Fam where
  fin : ∀ v : Pl F, LocalCorrespondence.WD (lf v) n
  inf : ∀ τ : F →+* ℂ, Representation ℂ (ArchimedeanLanglandsParameter.W τ) (Fin n → ℂ)
def Rep.RecAt (π : Rep F n) (τ : F →+* ℂ) (a : Representation ℂ (ArchimedeanLanglandsParameter.W τ) (Fin n → ℂ)) : Prop :=
  (∀ e : (InfinitePlace.mk τ).Completion ≃+* ℝ, ArchimedeanLanglandsParameter.IsRealParameterOf (π.Receives (infinitePlaceEmbedding _ e)) a) ∧
  ∀ e : (InfinitePlace.mk τ).Completion ≃+* ℂ, Continuous e → (∀ y : F, e (algebraMap F _ y) = τ y) →
    ArchimedeanLanglandsParameter.IsComplexParameterOf (π.Receives (infinitePlaceEmbedding _ e)) a
def HasExponentRealPart {τ : F →+* ℂ} (a : Representation ℂ (ArchimedeanLanglandsParameter.W τ) (Fin n → ℂ)) (x : ℝ) : Prop :=
  ∃ b l s, ArchimedeanLanglandsParameter.IsOrderedWeightBasis (n := n) a b l s ∧ ∀ i, (s i).re = x
variable (rec : LocalCorrespondence.Rec)
def Rep.RecFin (π : Rep F n) (φ : Fam F n) : Prop :=
  ∀ v, ∃ σ : LocalCorrespondence.Irr (lf v) n, π.Loc v σ.π ∧ (rec _ _ σ).Iso (φ.fin v)
def Rep.Rec (π : Rep F n) (φ : Fam F n) : Prop := π.RecFin rec φ ∧ ∀ τ, π.RecAt τ (φ.inf τ)
def Rep.RecFiniteAndTempered (π : Rep F n) (φ : Fam F n) : Prop := π.RecFin rec φ ∧ ∀ τ x, HasExponentRealPart (φ.inf τ) x → π.RecAt τ (φ.inf τ)
variable {r : ℕ} {m : Fin r → ℕ}
def Fam.Sum (ψ : Fam F n) (σ : ∀ i, Rep F (m i)) : Prop := ∃ φ : ∀ i, Fam F (m i),
  (∀ i, (σ i).Cuspidal ∧ (σ i).Rec rec (φ i)) ∧ (∀ v, LocalCorrespondence.WD.IsSum (fun i => (φ i).fin v) 0 (ψ.fin v)) ∧
  ∀ τ, Nonempty ((ψ.inf τ).Equiv (Representation.directSum fun i => (φ i).inf τ))
def Fam.IsIsobaricSum (ψ : Fam F n) (σ : ∀ i, Rep F (m i)) (x : Fin r → ℝ) : Prop := ψ.Sum rec σ ∧ ∀ i, (σ i).HasCentralExponent₃ (x i)
def Rep.Quotient (P : Rep F (∑ i, m i)) (σ : ∀ i, Rep F (m i)) : Prop :=
  ∃ V₀ V₁, IrrSub V₀ V₁ ∧ (∀ f, f ∈ V₁ ↔ InInd σ f) ∧ P.IsoTo V₀ V₁
abbrev Match := LocalCorrespondence.Rec → ∀ {F : Type} [Field F] [NumberField F] {n : ℕ}, Rep F n → Fam F n → Prop
abbrev Notion := ∀ {F : Type} [Field F] [NumberField F] {n : ℕ}, Fam F n → Set ℝ → Prop
def Formal : Notion := fun {F} _ _ _ ψ u => ∃ (r : ℕ) (m : Fin r → ℕ) (σ : ∀ i, Rep F (m i)) (x : Fin r → ℝ),
  ψ.IsIsobaricSum rec σ x ∧ ∀ i, x i ∈ u
def Automorphic (M : Match) : Notion := fun {F} _ _ n ψ u => ∃ (r : ℕ) (m : Fin r → ℕ) (σ : ∀ i, Rep F (m i)) (x : Fin r → ℝ)
  (h : n = ∑ i, m i) (P : Rep F (∑ i, m i)), ψ.IsIsobaricSum rec σ x ∧ (∀ i, x i ∈ u) ∧ Antitone x ∧ P.Quotient σ ∧ M rec P (h ▸ ψ)
def Isobaric (M : Match) : Prop := ∀ (F : Type) [Field F] [NumberField F] (r : ℕ) (m : Fin r → ℕ) (σ : ∀ i, Rep F (m i))
  (x : Fin r → ℝ) (ψ : Fam F (∑ i, m i)), ψ.IsIsobaricSum rec σ x → Antitone x → ∃ P : Rep F (∑ i, m i), P.Quotient σ ∧ M rec P ψ
def Rigid (M : Match) : Prop := ∀ (F : Type) [Field F] [NumberField F] (r : ℕ) (m : Fin r → ℕ) (σ : ∀ i, Rep F (m i)) (x : ℝ)
  (ψ : Fam F (∑ i, m i)) (P : Rep F (∑ i, m i)), ψ.IsIsobaricSum rec σ (fun _ => x) → P.Constituent σ → M rec P ψ
section relations
variable {K : Type} [Field K] [NumberField K] [Algebra F K]
def Fam.Res (φ : Fam F n) (ψ : Fam K n) : Prop :=
  (∀ v w (e : LocalCorrespondence.Ext (lf v) (lf w)), e.Over → LocalCorrespondence.WD.IsRes e (φ.fin v) (ψ.fin w)) ∧
  ∀ τ, Nonempty ((ψ.inf τ).Equiv ((φ.inf (τ.comp (algebraMap F K))).comp (Subgroup.inclusion (ArchimedeanLanglandsParameter.W_le rfl))))
def Fam.Ind {l : ℕ} (φ : Fam K n) (ψ : Fam F l) : Prop :=
  (∀ (v : Pl F) [Fintype {w : Pl K // w.under (𝓞 F) = v}] (e : ∀ w : {w : Pl K // w.under (𝓞 F) = v}, LocalCorrespondence.Ext (lf v) (lf w.1)),
    (∀ w, (e w).Over) → LocalCorrespondence.WD.IsInd e (fun w => φ.fin w.1) (ψ.fin v)) ∧
  ∀ (τ : F →+* ℂ) (t : {w : InfinitePlace K // w.comap (algebraMap F K) = .mk τ} → K →+* ℂ)
    (h : ∀ w, (t w).comp (algebraMap F K) = τ), (∀ w, InfinitePlace.mk (t w) = w.1) → Nonempty ((ψ.inf τ).Equiv
      (Representation.directSum fun w => Representation.coind (Subgroup.inclusion (ArchimedeanLanglandsParameter.W_le (h w))) (φ.inf (t w))))
def Fam.IsTensorFamily {n' : ℕ} (φ : Fam F n) (φ' : Fam F n') (ψ : Fam F (n * n')) : Prop :=
  (∀ v, (φ.fin v).IsTensorProductWD (φ'.fin v) (ψ.fin v)) ∧ ∀ τ, Nonempty ((ψ.inf τ).Equiv ((φ.inf τ).tprod (φ'.inf τ)))
def Fam.Sym (k : ℕ) (φ : Fam F 2) (ψ : Fam F (k + 1)) : Prop :=
  (∀ v, (φ.fin v).IsSym k (ψ.fin v)) ∧ ∀ τ, ArchimedeanLanglandsParameter.IsSym k (φ.inf τ) (ψ.inf τ)
def Fam.Gal (ρ : Gal(AlgebraicClosure F/F) →* GL (Fin n) ℂ) (φ : Fam F n) : Prop :=
  (∀ (v : Pl F) (ι : AlgebraicClosure F →+* (lf v).Kb), (∀ a : F, ι (algebraMap F _ a) = algebraMap (lf v).K _ (algebraMap F _ a)) →
    (φ.fin v).N = 0 ∧ ∃ X : GL (Fin n) ℂ, ∀ (w : (lf v).W) g, (∀ z, ι (g z) = w.1.1 (ι z)) →
      (φ.fin v).ρ w * X.val = X.val * (ρ g).val) ∧
  ∀ θ : AlgebraicClosure F →+* ℂ, ∃ X : GL (Fin n) ℂ, ∀ (w : ArchimedeanLanglandsParameter.W (θ.comp (algebraMap F _))) g,
    (∀ y, (θ (g y) : Quaternion ℝ) * w.1.val = w.1.val * θ y) → ∀ z, φ.inf _ w (X.val *ᵥ z) = X.val *ᵥ (ρ g).val *ᵥ z
def Fam.Tempered (φ : Fam F n) : Prop := (∀ v, (φ.fin v).IsTemperedParameter) ∧ ∀ τ, HasExponentRealPart (φ.inf τ) 0
def Rep.IsTwistTemperedAlmostEverywhere (π : Rep F n) (x : ℝ) : Prop := ∀ᶠ v in cofinite, ∃ a, π.HasSatakeParameters v a ∧ ∀ z ∈ a, ‖z‖ = q v ^ (-x)
def Rep.EssSelfDual (π : Rep F n) : Prop := ∃ χ : Rep F 1, χ.Cuspidal ∧ χ.Unitary ∧
  ∀ᶠ v in cofinite, ∃ a c, π.HasSatakeParameters v a ∧ χ.HasSatakeParameters v {c} ∧ a.map (fun z => c * z⁻¹) = a
end relations
section clauses
variable (A : Notion) (F) (K : Type) [Field K] [NumberField K] [Algebra F K]
def Induction : Prop := ∀ n (π : Rep K n) x, π.Cuspidal → π.HasCentralExponent₃ x →
  ∃ (φ : Fam K n) (ψ : Fam F (n * Module.finrank F K)), π.Rec rec φ ∧ φ.Ind ψ ∧ A ψ {x}
def BaseChange : Prop := ∀ n (π : Rep F n) x, π.Cuspidal → π.HasCentralExponent₃ x →
  ∃ (φ : Fam F n) (ψ : Fam K n), π.Rec rec φ ∧ φ.Res ψ ∧ A ψ {x}
def SymPower : Prop := ∀ (π : Rep F 2) x (k : ℕ), π.Cuspidal → π.HasCentralExponent₃ x →
  ∃ (φ : Fam F 2) (ψ : Fam F (k + 1)), π.Rec rec φ ∧ φ.Sym k ψ ∧ A ψ {k * x}
def Tensor : Prop := ∀ n n' (π : Rep F n) (π' : Rep F n') x x', π.Cuspidal → π'.Cuspidal → π.HasCentralExponent₃ x → π'.HasCentralExponent₃ x' →
  ∃ (φ : Fam F n) (φ' : Fam F n') (ψ : Fam F (n * n')), π.Rec rec φ ∧ π'.Rec rec φ' ∧ A ψ Set.univ ∧
    (∀ v, (ψ.fin v).tr = (φ.fin v).tr * (φ'.fin v).tr) ∧
    (∀ v, (φ.fin v).N = 0 → (φ'.fin v).N = 0 → (φ.fin v).IsTensorProductWD (φ'.fin v) (ψ.fin v)) ∧
    (n ≤ 6 ∨ n' ≤ 6 ∨ π.IsTwistTemperedAlmostEverywhere x ∨ π'.IsTwistTemperedAlmostEverywhere x' → φ.IsTensorFamily φ' ψ ∧ A ψ {x + x'})
def Ramanujan : Prop := ∀ n (π : Rep F n) φ, π.Cuspidal → π.Unitary → π.Rec rec φ →
  n ≤ 6 ∨ (n = 7 ∧ π.EssSelfDual) ∨ (∃ v, (φ.fin v).IsTemperedParameter) ∨ (∃ τ, HasExponentRealPart (φ.inf τ) 0) ∨
    (∃ v C, ∀ w i j, ‖(φ.fin v).ρ w i j‖ ≤ C) ∨ (∃ v t, (φ.fin v).IsEssentiallyDiscreteParameter t) ∨
    (∃ τ b l s, ArchimedeanLanglandsParameter.IsOrderedWeightBasis (n := n) (φ.inf τ) b l s ∧ ∀ i j, ∃ d : ℤ, (s i + l i / 2 - (s j + l j / 2)).re = d) →
  π.Tempered ∧ φ.Tempered ∧ ∀ v a, π.HasSatakeParameters v a → ∀ z ∈ a, ‖z‖ = 1
def StrongArtin (H : ∀ N, (Gal(AlgebraicClosure F/F) →* GL (Fin N) ℂ) → Prop) : Prop :=
  ∀ (N : ℕ) (ρ : Gal(AlgebraicClosure F/F) →* GL (Fin N) ℂ), Continuous ρ → 0 < N →
  (∀ W : Submodule ℂ (Fin N → ℂ), (∀ σ, ∀ y ∈ W, (ρ σ).val *ᵥ y ∈ W) → W = ⊥ ∨ W = ⊤) → H N ρ →
  ∃ (π : Rep F N) (φ : Fam F N), π.Cuspidal ∧ π.Unitary ∧ π.Rec rec φ ∧ φ.Gal ρ
def AdmKernel (N : ℕ) (ρ : Gal(AlgebraicClosure F/F) →* GL (Fin N) ℂ) : Prop :=
  ∃ (M : Type) (_ : Field M) (_ : NumberField M) (_ : Algebra F M) (ι : M →ₐ[F] AlgebraicClosure F),
    SolubleTowers.Admissible M ∧ ∀ σ, (∀ x, σ (ι x) = ι x) → ρ σ = 1
def ScalarConj (N : ℕ) (ρ : Gal(AlgebraicClosure F/F) →* GL (Fin N) ℂ) : Prop :=
  ∀ c (ι : AlgebraicClosure F →+* ℂ), (∀ z, ι (c z) = star (ι z)) → ∃ a : ℂ, (ρ c).val = a • 1
end clauses
def Clauses (A : Notion) : Prop := ∀ (F : Type) [Field F] [NumberField F], SolubleTowers.Admissible F →
  Tensor F rec A ∧ SymPower F rec A ∧ Ramanujan F rec ∧ StrongArtin F rec (AdmKernel F) ∧
  ∀ (K : Type) [Field K] [NumberField K] [Algebra F K], SolubleTowers.Admissible K → Induction F rec A K ∧ BaseChange F rec A K
def TotallyRealClauses (A : Notion) : Prop := ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F],
  Tensor F rec A ∧ SymPower F rec A ∧ Ramanujan F rec ∧ StrongArtin F rec (ScalarConj F) ∧
  ∀ (K : Type) [Field K] [NumberField K] [Algebra F K], IsTotallyReal K ∨ IsCMField K →
    Ramanujan K rec ∧ Induction F rec A K ∧ BaseChange F rec A K
def WellDefined : Prop := ∀ (F : Type) [Field F] [NumberField F] n (π : Rep F n), π.Cuspidal → (∃ x, π.HasCentralExponent₃ x) ∧
  (∃ φ, π.Rec rec φ) ∧ ∀ φ φ', π.Rec rec φ → π.Rec rec φ' →
    (∀ v, (φ.fin v).Iso (φ'.fin v)) ∧ ∀ τ, Nonempty ((φ.inf τ).Equiv (φ'.inf τ))
def FunctorialityFormalSums : Prop := LocalCorrespondence.LLC ∧ ∀ a ε rec, LocalCorrespondence.IsLocalLanglandsData a ε rec → WellDefined rec ∧ Clauses rec (Formal rec) ∧ TotallyRealClauses rec (Formal rec)
def FunctorialityForMatch (M : Match) : Prop := LocalCorrespondence.LLC ∧ Langlands ∧ ∀ a ε rec, LocalCorrespondence.IsLocalLanglandsData a ε rec → WellDefined rec ∧ Isobaric rec M ∧
  Clauses rec (Automorphic rec M) ∧ TotallyRealClauses rec (Automorphic rec M)
def FunctorialityAutomorphicConstituents : Prop := FunctorialityFormalSums ∧ Langlands
def FunctorialityFiniteComponents : Prop := FunctorialityForMatch fun rec _ _ _ _ => Rep.RecFin rec
def FunctorialityFiniteAndTempered : Prop := FunctorialityForMatch fun rec _ _ _ _ => Rep.RecFiniteAndTempered rec
def Main : Prop := FunctorialityForMatch fun rec _ _ _ _ => Rep.Rec rec
def RigidityForMatch (M : Match) : Prop := ∀ a ε rec, LocalCorrespondence.IsLocalLanglandsData a ε rec → Rigid rec M
def LocUnique : Prop := ∀ (F : Type) [Field F] [NumberField F] n (π : Rep F n) v (σ σ' : LocalCorrespondence.Irr (lf v) n),
  π.Loc v σ.π → π.Loc v σ'.π → σ.Iso σ'
def FormLink : Prop := ∀ (F : Type) [Field F] [NumberField F],
  (∀ n (π : Rep F n), π.Cuspidal → π.Unitary → (∀ f ∈ π.V, f ≠ 0 → IsCuspForm f) ∧ (∀ᶠ v in cofinite, ∃ a, π.HasSatakeParameters v a) ∧
    ∃ f ∈ π.V, f ≠ 0 ∧ ∀ v a, π.HasSatakeParameters v a → Sat v f a) ∧
  ∀ f : Form F, ∃ π : Rep F f.n, π.Cuspidal ∧ π.Unitary ∧ ∀ v a, Sat v f.φ a → π.HasSatakeParameters v a
def MultOne : Prop := ∀ (F : Type) [Field F] [NumberField F] n (π π' : Rep F n), π.Cuspidal → π'.Cuspidal →
  (∀ᶠ v in cofinite, ∃ a, π.HasSatakeParameters v a ∧ π'.HasSatakeParameters v a) → π.V = π'.V
def Examples : Prop := ∀ (F : Type) [Field F] [NumberField F],
  (∀ n, ∃ π : Rep F n, π.W = ⊥ ∧ π.V = Submodule.span ℂ {1} ∧ (2 ≤ n → ¬ π.Cuspidal)) ∧
  ∀ V : Submodule ℂ (AdelicFunction F 1), (∃ π : Rep F 1, π.Cuspidal ∧ π.V = V) ↔ ∃ χ : G F 1 →* ℂˣ, Continuous χ ∧
    (∀ γ : GL (Fin 1) F, χ (GeneralLinearGroup.map (algebraMap F (Ad F)) γ) = 1) ∧ V = Submodule.span ℂ {fun g => (χ g : ℂ)}
def Checks : Prop := LocUnique ∧ FormLink ∧ MultOne ∧ Examples
end AutomorphicRepresentation
