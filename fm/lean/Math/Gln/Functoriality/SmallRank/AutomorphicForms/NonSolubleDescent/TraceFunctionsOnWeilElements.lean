import Gln.Functoriality.SmallRank.AutomorphicForms.NonSolubleDescent.TraceFunctionFormalism
import Gln.Functoriality.SmallRank.AutomorphicForms.SolubleTransfers.GroupRingCancellation
import Gln.Functoriality.SmallRank.Statements.CMFields.TensorSymmetricPowers
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspidalBasics.FieldIsomorphismTransport
import Gln.Functoriality.SmallRank.TraceFormula.SpectralComparison.Statement
import Gln.Functoriality.SmallRank.ClassFieldTheory.CyclicExtensions.GrunwaldPrimeDegree
import Gln.Functoriality.SmallRank.NumberFields.PlacesInExtensions.Basic
import Gln.Functoriality.SmallRank.ClassFieldTheory.Reciprocity.HerbrandQuotients
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.LocalField
import Gln.Functoriality.SmallRank.Statements.SimpleTraceFormula.Traces
import Gln.Functoriality.SmallRank.TraceFormula.SpectralSeparation.TraceCalculus
section
open NumberField Filter
open scoped Classical Pointwise
set_option linter.unusedVariables false
noncomputable section
namespace NonSolubleDescent
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory hiding Mat
open CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
abbrev Fn : Type := Ideal Zb → G → ℂ
def AgreeAtAlmostAllPrimes (F : Fld) (Θ Θ' : Fn) : Prop :=
  ∃ B : Finset ℕ, ∀ P : Ideal Zb, P.IsMaximal → Off B P → ∀ g ∈ WW F P, Θ P g = Θ' P g
def cjF (s : G) (Θ : Fn) : Fn := fun P g => Θ (s⁻¹ • P) (s⁻¹ * g * s)
def stF (Θ : Fn) : Fn := fun P g => Θ P g⁻¹
def inF (k : Fld) : Fn := fun _ g => if g ∈ Gal k then 1 else 0
def uF : Fn := fun _ g => if g = 1 then 1 else 0
def exF {k : Fld} (f : Gal k → ℂ) : Fn := fun _ => subgroupExtendByZero₃ f
def inducedWeilFunction (k k' : Fld) (Θ : Fn) : Fn := fun P g => ∑ᶠ t : Gal k ⧸ (Gal k').subgroupOf (Gal k), cjF (t.out : Gal k) Θ P g
def multisetTrace (k : Fld) [NumberField k] (t : AutomorphicTensorProduct.Pl k → Multiset ℂ) : Fn := fun P g =>
  if h : P.IsMaximal ∧ g ∈ WW k P then ((t (PolarisedDeformation.pt k P h.1).v).map (· ^ deg k P g)).sum else 0
def tf (k : Fld) [NumberField k] (A : Isob k) : Fn := multisetTrace k (satI A)
def EventuallyNonzeroParameters {k : Fld} [NumberField k] (t : AutomorphicTensorProduct.Pl k → Multiset ℂ) : Prop := ∀ᶠ v in cofinite, 0 ∉ t v
def CjK (s : G) (k k' : Fld) : Prop := ∀ g, g ∈ Gal k' ↔ s⁻¹ * g * s ∈ Gal k
def FsA : Prop := ∀ (F k : Fld) [NumberField F] [NumberField k], F ≤ k →
  Equivalence (AgreeAtAlmostAllPrimes F) ∧ (∀ P : Ideal Zb, P.IsMaximal → WW F P ⊓ Gal k = WW k P) ∧
  (∀ s ∈ Gal F, ∀ Θ Θ', AgreeAtAlmostAllPrimes F Θ Θ' → AgreeAtAlmostAllPrimes F (cjF s Θ) (cjF s Θ')) ∧ (∀ Θ Θ', AgreeAtAlmostAllPrimes F Θ Θ' → AgreeAtAlmostAllPrimes F (stF Θ) (stF Θ')) ∧
  ¬ AgreeAtAlmostAllPrimes F uF 0 ∧ ∀ t t' : AutomorphicTensorProduct.Pl k → Multiset ℂ,
  multisetTrace k (t + t') = multisetTrace k t + multisetTrace k t' ∧ multisetTrace k (fun v => tens (t v) (t' v)) = multisetTrace k t * multisetTrace k t' ∧
  AgreeAtAlmostAllPrimes F (multisetTrace k fun v => (t v).map (·⁻¹)) (stF (multisetTrace k t)) ∧ inF k * multisetTrace k t = multisetTrace k t ∧ AgreeAtAlmostAllPrimes F (multisetTrace k fun _ => {1}) (inF k) ∧
  (∀ s ∈ Gal k, cjF s (multisetTrace k t) = multisetTrace k t) ∧
  (∀ n : ℕ, (∀ᶠ v in cofinite, (t v).card = n) → AgreeAtAlmostAllPrimes F (uF * multisetTrace k t) ((n : ℂ) • uF)) ∧
  ((∀ᶠ v in cofinite, t v = t' v) → AgreeAtAlmostAllPrimes F (multisetTrace k t) (multisetTrace k t')) ∧
  (EventuallyNonzeroParameters t → EventuallyNonzeroParameters t' → AgreeAtAlmostAllPrimes F (multisetTrace k t) (multisetTrace k t') → ∀ᶠ v in cofinite, t v = t' v)
def FsR : Prop := ∀ (F k k' : Fld) [NumberField F] [NumberField k] [NumberField k'], F ≤ k → ∀ t : AutomorphicTensorProduct.Pl k → Multiset ℂ,
  (∀ h : k ≤ k', AgreeAtAlmostAllPrimes F (multisetTrace k' fun w => (t (und h w)).map (· ^ fd h w)) (inF k' * multisetTrace k t)) ∧
  ∀ s ∈ Gal F, CjK s k k' → ∃ σ : k' ≃+* k, (∀ a : k', (σ a : Qb) = s⁻¹ a) ∧
    ∀ t' : AutomorphicTensorProduct.Pl k' → Multiset ℂ, (∀ᶠ v in cofinite, t' (below σ.toRingHom v) = t v) → AgreeAtAlmostAllPrimes F (multisetTrace k' t') (cjF s (multisetTrace k t))
def FsI : Prop := ∀ (F k k' : Fld) [NumberField F] [NumberField k] [NumberField k'] (h : k ≤ k'), F ≤ k →
  ∀ (t : AutomorphicTensorProduct.Pl k → Multiset ℂ) (t' : AutomorphicTensorProduct.Pl k' → Multiset ℂ), EventuallyNonzeroParameters t → EventuallyNonzeroParameters t' →
  (∀ᶠ v in cofinite, eulerPolynomial₂ (t v) = ∏ᶠ w ∈ {w | und h w = v}, Polynomial.expand ℂ (fd h w) (eulerPolynomial₂ (t' w))) →
  AgreeAtAlmostAllPrimes F (multisetTrace k t) (inducedWeilFunction k k' (multisetTrace k' t'))
def o1 {k : Fld} [NumberField k] (χ : Hecke k) : CF k := cf χ.cusp one_pos
def val {k : Type} [Field k] [NumberField k] (χ : Hecke k) (v : AutomorphicTensorProduct.Pl k) : ℂ := χ.χ (localIdeleEmbedding₂ v (SymplecticTransfer.unif v))
def AuA : Prop := ∀ (k : Fld) [NumberField k],
  (∀ A : Isob k, EventuallyNonzeroParameters (satI A) ∧ (∀ᶠ v in cofinite, (satI A v).card = rank A) ∧
    (∀ᶠ v in cofinite, satI (dualI A) v = (satI A v).map (·⁻¹)) ∧
    ∀ χ : Hecke k, ∀ᶠ v in cofinite, satI (twI χ A) v = (satI A v).map (val χ v * ·)) ∧
  (∀ χ : Hecke k, (∀ᶠ v in cofinite, satI {o1 χ} v = {val χ v}) ∧ (UH χ ↔ (o1 χ).f.Unitary) ∧
    ∀ χ' : Hecke k, (∀ᶠ v in cofinite, val χ v = val χ' v) → χ = χ') ∧
  (∀ π : CF k, π.rk = 1 → ∃ χ, π = o1 χ) ∧
  (∀ π : CF k, π.f.Unitary → π.f.dual.Unitary ∧ π.f.dual.dual = π.f ∧ (∀ χ, UH χ → (π.f.tw χ).Unitary) ∧
    ∃ ω : Hecke k, UH ω ∧ ∀ᶠ v in cofinite, val ω v = (satI {π} v).prod) ∧
  (∀ (k' : Fld) [NumberField k'] (σ : k' ≃+* k) (π : CF k), π.f.Unitary → ∃ π' : CF k', π'.f.Unitary ∧ π'.rk = π.rk ∧
    ∀ᶠ v in cofinite, satI {π'} (below σ.toRingHom v) = satI {π} v) ∧
  ∀ (σ : k ≃+* k) (π : CF k), (π.f.Unitary → (π.f.cj σ).Unitary) ∧
    ∀ᶠ v in cofinite, satI (cjI σ {π}) (below σ.toRingHom v) = satI {π} v
def AuG : Prop := ∀ (F k : Fld) [NumberField F] [NumberField k], F ≤ k →
  (∀ ψ : Gal k →* ℂˣ, SolubleTowers.HasFiniteLevel₅ ψ → ∃ η : Hecke k, UH η ∧ AgreeAtAlmostAllPrimes F (tf k {o1 η}) (exF fun g => (ψ g : ℂ))) ∧
  (∀ η : Hecke k, IsOfFinOrder η.χ → ∃ ψ : Gal k →* ℂˣ, SolubleTowers.HasFiniteLevel₅ ψ ∧ AgreeAtAlmostAllPrimes F (tf k {o1 η}) (exF fun g => (ψ g : ℂ))) ∧
  ∀ (M : Fld) (f : Gal F → ℂ), FiniteDimensional ℚ M → GalOver F M →
    (∀ g h : Gal F, (h : G) ∈ Gal M → f (g * h) = f g) → AgreeAtAlmostAllPrimes F (exF f) 0 → f = 0
structure Quo (F M : Fld) (Γ : Type) [Group Γ] where
  q : Gal F →* Γ
  le : F ≤ M
  surj : Function.Surjective q
  ker : ∀ g, q g = 1 ↔ (g : G) ∈ Gal M
section
variable {F M : Fld} {Γ : Type} [Group Γ] (Q : Quo F M Γ)
def Quo.IsFixedFieldOf₂ (H : Subgroup Γ) (k : Fld) : Prop := ∀ g, g ∈ Gal k ↔ ∃ h : g ∈ Gal F, Q.q ⟨g, h⟩ ∈ H
structure Mod (A : Type) [CommRing A] [Algebra ℂ A] where
  act : Γ →* (A ≃ₐ[ℂ] A)
  cl : (Γ → ℂ) →ₐ[ℂ] A
  st : A →ₐ[ℂ] A
  u : A
  Rep : A → Fn → Prop
  ex : ∀ a, ∃ Θ, Rep a Θ
  ext : ∀ {a b Θ Θ'}, Rep a Θ → Rep b Θ' → (a = b ↔ AgreeAtAlmostAllPrimes F Θ Θ')
  cong : ∀ {a Θ Θ'}, Rep a Θ → AgreeAtAlmostAllPrimes F Θ Θ' → Rep a Θ'
  mk' : ∀ Θ, (∀ s ∈ Gal M, AgreeAtAlmostAllPrimes F (cjF s Θ) Θ) → ∃ a, Rep a Θ
  zero : Rep 0 0
  add : ∀ {a b Θ Θ'}, Rep a Θ → Rep b Θ' → Rep (a + b) (Θ + Θ')
  mul : ∀ {a b Θ Θ'}, Rep a Θ → Rep b Θ' → Rep (a * b) (Θ * Θ')
  smul : ∀ {a Θ} (c : ℂ), Rep a Θ → Rep (c • a) (c • Θ)
  r_act : ∀ {a Θ} (s : Gal F), Rep a Θ → Rep (act (Q.q s) a) (cjF s Θ)
  r_cl : ∀ f, Rep (cl f) (exF fun g : Gal F => f (Q.q g))
  r_st : ∀ {a Θ}, Rep a Θ → Rep (st a) (stF Θ)
  r_u : Rep u uF
variable {Q} {A : Type} [CommRing A] [Algebra ℂ A]
def Mod.C (m : Mod Q A) (H : Subgroup Γ) : Set A :=
  {a | ∃ (k : Fld) (_ : NumberField k) (π : CF k), Q.IsFixedFieldOf₂ H k ∧ π.f.Unitary ∧ m.Rep a (tf k {π})}
def Mod.IsModelOfData (m : Mod Q A) [Fintype Γ] {N : Subgroup Γ} (D : Dat Γ N A) : Prop :=
  D.act = m.act ∧ D.cl = m.cl ∧ D.st = m.st ∧ D.u = m.u ∧ D.C = m.C
end
def ForAllGaloisQuotients (P : ∀ (F M : Fld) [NumberField F] [NumberField M] (Γ : Type) [Group Γ] [Fintype Γ], Quo F M Γ → Prop) : Prop :=
  ∀ (F M : Fld) [NumberField F] [NumberField M] (Γ : Type) [Group Γ] [Fintype Γ] (Q : Quo F M Γ), P F M Γ Q
def ForAllQuotientModels (P : ∀ (F M : Fld) [NumberField F] [NumberField M] (Γ : Type) [Group Γ] [Fintype Γ] (Q : Quo F M Γ) (A : Type)
    [CommRing A] [Algebra ℂ A], Mod Q A → Prop) : Prop :=
  ForAllGaloisQuotients fun F M _ _ Γ _ _ Q => ∀ (A : Type) [CommRing A] [Algebra ℂ A] (m : Mod Q A), P F M Γ Q A m
def ModEx : Prop := ForAllGaloisQuotients fun F M _ _ Γ _ _ Q => ∃ (A : Type) (_ : CommRing A) (_ : Algebra ℂ A), Nonempty (Mod Q A)
def Fl : Prop := (∀ k k' : Fld, k ≤ k' ↔ Gal k' ≤ Gal k) ∧
  (∀ (k k' : Fld) [NumberField k] [NumberField k'], k ≤ k' → (TotallyRealFunctoriality.IsTotallyRealOrCM₂ k' → TotallyRealFunctoriality.IsTotallyRealOrCM₂ k) ∧ (Gal k').relIndex (Gal k) = k.relfinrank k') ∧
  (∀ (F M : Fld) [NumberField F] [NumberField M], GalOver F M → ∃ (Γ : Type) (_ : Group Γ) (_ : Fintype Γ), Nonempty (Quo F M Γ)) ∧
  (∀ (F X : Fld) [NumberField F], FiniteDimensional ℚ X → ∃ (M : Fld) (_ : NumberField M), GalOver F M ∧ X ≤ M) ∧
  ForAllGaloisQuotients fun F M _ _ Γ _ _ Q => GalOver F M ∧ Fintype.card Γ = F.relfinrank M ∧ Q.IsFixedFieldOf₂ ⊤ F ∧ Q.IsFixedFieldOf₂ ⊥ M ∧
    (∀ H, ∃ (k : Fld) (_ : NumberField k), Q.IsFixedFieldOf₂ H k) ∧ (∀ k, F ≤ k → k ≤ M → ∃ H, Q.IsFixedFieldOf₂ H k) ∧
    ∀ H k, Q.IsFixedFieldOf₂ H k → F ≤ k ∧ k ≤ M ∧ (∀ k', Q.IsFixedFieldOf₂ H k' → k' = k) ∧ (GalOver F k ↔ H.Normal) ∧
      (∀ H' k', Q.IsFixedFieldOf₂ H' k' → (H' ≤ H ↔ k ≤ k') ∧ (H' ≤ H → H'.relIndex H = (Gal k').relIndex (Gal k))) ∧
      (∀ (s : Gal F) k', Q.IsFixedFieldOf₂ (cj (Q.q s) H) k' ↔ CjK s k k') ∧
      (∀ P g, g ∈ Gal F → exF (fun x : Gal F => subgroupIndicator₂ H (Q.q x)) P g = inF k P g) ∧
      ∀ H' k' (Θ : Fn), H' ≤ H → Q.IsFixedFieldOf₂ H' k' → (∀ s ∈ Gal k', cjF s Θ = Θ) → ∀ r : H → Gal F, (∀ h, Q.q (r h) = h) →
        (Nat.card H' : ℂ)⁻¹ • ∑ h : H, cjF (r h) Θ = inducedWeilFunction k k' Θ
def ClassFunctionEmbeddingProperties : Prop := ForAllQuotientModels fun F M _ _ Γ _ _ Q A _ _ m => Function.Injective m.cl ∧
  (∀ g f, m.act g (m.cl f) = m.cl fun x => f (g⁻¹ * x * g)) ∧ (∀ f, m.st (m.cl f) = m.cl fun x => f x⁻¹) ∧
  (∀ g a, m.st (m.act g a) = m.act g (m.st a)) ∧ (∀ a, m.st (m.st a) = a) ∧ m.u ≠ 0 ∧ (∀ g, m.act g m.u = m.u) ∧
  m.st m.u = m.u ∧ (∀ f, m.u * m.cl f = f 1 • m.u) ∧
  (∀ H (k : Fld) [NumberField k], Q.IsFixedFieldOf₂ H k → (∀ t : AutomorphicTensorProduct.Pl k → Multiset ℂ, ∃ a, m.Rep a (multisetTrace k t)) ∧
    (∀ (S : Isob k) a, AutomorphicTensorProduct.Unit S → m.Rep a (tf k S) → a ∈ AddSubmonoid.closure (m.C H)) ∧
    ∀ (π : CF k) a (n : ℕ), m.Rep a (tf k {π}) → (m.u * a = (n : ℂ) • m.u ↔ π.rk = n)) ∧
  ∀ H, (∀ a ∈ m.C H, m.cl (subgroupIndicator₂ H) * a = a ∧ (∀ h ∈ H, m.act h a = a) ∧ (∀ g, m.act g a ∈ m.C (cj g H)) ∧
      ∃ n : ℕ, 0 < n ∧ m.u * a = (n : ℂ) • m.u) ∧
    (∀ c ∈ m.C H, m.u * c = m.u → (∀ a ∈ m.C H, c * a ∈ m.C H) ∧ m.st c ∈ m.C H ∧ c * m.st c = m.cl (subgroupIndicator₂ H)) ∧
    ∀ ψ : H →* ℂˣ, m.cl (ec H ψ) ∈ m.C H
def ModelSubfieldProperties : Prop := ForAllQuotientModels fun F M _ _ Γ _ _ Q A _ _ m => ∀ (N : Subgroup Γ) (F' : Fld) [NumberField F'], Q.IsFixedFieldOf₂ N F' → TotallyRealFunctoriality.IsTotallyRealOrCM₂ F' →
  ∀ H' H, N ≤ H' → H' ≤ H → (∀ a ∈ m.C H, m.cl (subgroupIndicator₂ H') * a ∈ AddSubmonoid.closure (m.C H')) ∧
    ∀ a ∈ m.C H', (Nat.card H' : ℂ)⁻¹ • ∑ h : H, m.act h a ∈ AddSubmonoid.closure (m.C H)
def InC : Prop := ForAllQuotientModels fun F M _ _ Γ _ _ Q A _ _ m => ∃ E : A →+ ℚ, (∀ g a, E (m.act g a) = E a) ∧
  ∀ H, ∀ a ∈ m.C H, ∀ b ∈ m.C H, E (a * m.st b) = if a = b then (Nat.card H : ℚ) else 0
def InD : Prop := ForAllQuotientModels fun F M _ _ Γ _ _ Q A _ _ m =>
  (∀ H, ∀ a ∈ m.C H, ∀ n : ℕ, m.u * a = (n : ℂ) • m.u → ∃ ω ∈ m.C H, m.u * ω = m.u ∧
    ∀ g, cj g H = H → ∀ κ ∈ m.C H, m.u * κ = m.u → m.act g a = κ * a → m.act g ω = κ ^ n * ω) ∧
  ∀ (N : Subgroup Γ) (F' : Fld) [NumberField F'], N.Normal → Q.IsFixedFieldOf₂ N F' → TotallyRealFunctoriality.IsTotallyRealOrCM₂ F' →
    ∀ H' H, N ≤ H' → H' ≤ H → ∀ c ∈ m.C H', m.u * c = m.u → ∃ c' ∈ m.C H, m.u * c' = m.u ∧
      m.cl (subgroupIndicator₂ N) * c' = ∏ q : H ⧸ H'.subgroupOf H, m.act (q.out : H) (m.cl (subgroupIndicator₂ N) * c)
def Inst : Prop := ForAllQuotientModels fun F M _ _ Γ _ _ Q A _ _ m => ∀ (N : Subgroup Γ) (F' : Fld) [NumberField F'], N.Normal → Q.IsFixedFieldOf₂ N F' →
  TotallyRealFunctoriality.IsTotallyRealOrCM₂ F' → ∃ D : Dat Γ N A, m.IsModelOfData D
section
variable {L : Type} [Field L] [NumberField L]
def cjA (σ : L ≃+* L) (x : IdeleGroup₃ L) : IdeleGroup₃ L := adelicDet (cjE (ι := Fin 1) σ (scA x))
def HasTrivialNorm (σ : L ≃+* L) (p : ℕ) (κ : Hecke L) : Prop := ∀ x, ∏ j ∈ Finset.range p, κ.χ ((cjA σ)^[j] x) = 1
def Cob (σ : L ≃+* L) (κ : Hecke L) : Prop := ∃ l : Hecke L, (∀ x, ‖(l.χ x : ℂ)‖ = 1) ∧ ∀ x, l.χ (cjA σ x) * κ.χ x = l.χ x
end
def IsCyclicPrimeDegree (K L : Fld) (p : ℕ) (s : G) (σ : L ≃+* L) : Prop := GalOver K L ∧ p.Prime ∧ (Gal L).relIndex (Gal K) = p ∧
  s ∈ Gal K ∧ s ∉ Gal L ∧ ∀ a : L, (σ a : Qb) = s a
def ForAllCyclicExtensions (P : ∀ (K L : Fld) [NumberField K] [NumberField L], ℕ → (L ≃+* L) → Hecke L → Prop) : Prop :=
  ∀ (K L : Fld) [NumberField K] [NumberField L] p s σ (κ : Hecke L), IsCyclicPrimeDegree K L p s σ → UH κ → HasTrivialNorm σ p κ → P K L p σ κ
def Hne {L : Fld} [NumberField L] (σ : L ≃+* L) (κ : Hecke L) : Prop :=
  ∀ᶠ w in cofinite, below σ.toRingHom w = w → val κ w ≠ 1
def HilbertNinetyDichotomy : Prop := ForAllCyclicExtensions fun K L _ _ p σ κ => Hne σ κ ∨ Cob σ κ
def TwistedTraceFormulaCriterion : Prop := ForAllCyclicExtensions fun K L _ _ p σ κ => ∀ (h : K ≤ L) (π : CF L) (w w' : AutomorphicTensorProduct.Pl L), π.f.Unitary → π.f.cj σ = π.f.tw κ →
  below σ.toRingHom w ≠ w → und h w' ≠ und h w → SCusp (π.f.loc w) → SCusp (π.f.loc w') → ¬ Hne σ κ
def Red : Prop := ForAllCyclicExtensions fun K L _ _ p σ κ => ∀ (F' : Fld) [NumberField F'] (h : L ≤ F') (π : CF L) (π' : CF F') (w : AutomorphicTensorProduct.Pl F'),
  GalOver K F' → TotallyRealFunctoriality.IsTotallyRealOrCM₂ F' → π.f.Unitary → π'.f.Unitary → π.f.cj σ = π.f.tw κ → WBC h {π} {π'} → SCusp (π'.f.loc w) → ¬ Hne σ κ
def InR : Prop := ForAllQuotientModels fun F M _ _ Γ _ _ Q A _ _ m => ∀ D : Dat Γ ⊥ A, m.IsModelOfData D → TotallyRealFunctoriality.IsTotallyRealOrCM₂ M → ∀ (π : CF M) a, π.f.Unitary →
  m.Rep a (tf M {π}) → (∃ w, SCusp (π.f.loc w)) → D.NonformalDescentInput a
def InvariantCharNormTimesFiniteOrder : Prop := ∀ (F F' : Fld) [NumberField F] [NumberField F'] (h : F ≤ F') (χ : Hecke F'), GalOver F F' → UH χ →
  (∀ (s : G) (σ : F' ≃+* F'), s ∈ Gal F → (∀ a : F', (σ a : Qb) = s a) → ∀ x, χ.χ (cjA σ x) = χ.χ x) →
  ∃ z : Hecke F, UH z ∧ IsOfFinOrder (χ.χ * (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm h z).χ)
def HCj : Prop := ∀ (k : Fld) [NumberField k] (σ : k ≃+* k) (χ : Hecke k), ∃ χ' : Hecke k, (∀ x, χ'.χ x = χ.χ (cjA σ x)) ∧
  (∀ᶠ v in cofinite, val χ' (below σ.toRingHom v) = val χ v) ∧
  (∀ τ : k ≃+* k, ∀ x, cjA σ (cjA τ x) = cjA (σ * τ) x) ∧ ∀ x, cjA (1 : k ≃+* k) x = x
def IsConjInvariantGaloisChar (F : Fld) {F' : Fld} (χ : Gal F' →* ℂˣ) : Prop := ∀ s ∈ Gal F, ∀ x y : Gal F', (y : G) = s * x * s⁻¹ → χ y = χ x
def CuspFormDescent₂ : Prop := ∀ (F F' : Fld) [NumberField F] [NumberField F'] (π' : CF F'), GalOver F F' → TotallyRealFunctoriality.IsTotallyRealOrCM₂ F' → π'.f.Unitary →
  (∀ s ∈ Gal F, AgreeAtAlmostAllPrimes F (cjF s (tf F' {π'})) (tf F' {π'})) → (∃ w, SCusp (π'.f.loc w)) ∨ π'.rk.Coprime (F.relfinrank F') →
  ∃ (χ : Gal F' →* ℂˣ) (π : CF F), SolubleTowers.HasFiniteLevel₅ χ ∧ IsConjInvariantGaloisChar F χ ∧ π.f.Unitary ∧ π.rk = π'.rk ∧
    AgreeAtAlmostAllPrimes F (inF F' * tf F {π}) (exF (fun g => (χ g : ℂ)) * tf F' {π'})
def ScG {K F' : Fld} {n : ℕ} (θ : Gal K →* Mat n) (χ : Gal F' →* ℂˣ) : Prop :=
  ∀ (x : Gal F') (y : Gal K), (y : G) = x → θ y = (χ x : ℂ) • (1 : Mat n)
def lift (F : Fld) {K : Fld} [NumberField K] (π₀ : CF K) {n : ℕ} (θ : Gal K →* Mat n) : Fn :=
  inducedWeilFunction F K (exF (fun g => (θ g).trace) * tf K {π₀})
def CuspFormFibres : Prop := ∀ (F K F' : Fld) [NumberField F] [NumberField K] [NumberField F'] (π' : CF F') (π₀ : CF K) (χ : Gal F' →* ℂˣ),
  F ≤ K → K ≤ F' → GalOver F F' → TotallyRealFunctoriality.IsTotallyRealOrCM₂ F' → π'.f.Unitary → π₀.f.Unitary →
  (∀ s ∈ Gal F, AgreeAtAlmostAllPrimes F (cjF s (tf F' {π'})) (tf F' {π'}) → s ∈ Gal K) → SolubleTowers.HasFiniteLevel₅ χ → IsConjInvariantGaloisChar K χ →
  AgreeAtAlmostAllPrimes F (inF F' * tf K {π₀}) (exF (fun g => (χ g : ℂ)) * tf F' {π'}) →
  (∀ n (θ : Gal K →* Mat n), SolubleTowers.HasFiniteLevel₅ θ → Irr θ → ScG θ χ⁻¹ →
    (∃ π : CF F, π.f.Unitary ∧ π.rk = π'.rk * n * F.relfinrank K ∧ AgreeAtAlmostAllPrimes F (tf F {π}) (lift F π₀ θ)) ∧
    ∀ n' (θ' : Gal K →* Mat n'), SolubleTowers.HasFiniteLevel₅ θ' → Irr θ' → ScG θ' χ⁻¹ → AgreeAtAlmostAllPrimes F (lift F π₀ θ) (lift F π₀ θ') →
      ∀ g, (θ g).trace = (θ' g).trace) ∧
  ∀ (π : CF F) (S : Isob F'), π.f.Unitary → AutomorphicTensorProduct.Unit S → AgreeAtAlmostAllPrimes F (inF F' * tf F {π}) (tf F' ({π'} + S)) →
    ∃ n, ∃ θ : Gal K →* Mat n, SolubleTowers.HasFiniteLevel₅ θ ∧ Irr θ ∧ ScG θ χ⁻¹ ∧ AgreeAtAlmostAllPrimes F (tf F {π}) (lift F π₀ θ)
end NonSolubleDescent
end
end
section
open scoped NumberField Topology ENNReal ComplexConjugate Classical InnerProductSpace
open MeasureTheory Filter Matrix NumberField
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace NonSolubleDescent
open SimpleTraceFormula SimpleTraceFormula.SpectralComparison LocalHarmonicAnalysis SymplecticTransfer EisensteinContinuation.N
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (GA finitePlaceEmbeddingGL Cusp rationalToAdelicGL₄ adelicDet cjE Hecke)
section stf
variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H]
  [T2Space H] [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
  {Γ : Subgroup H} [Countable Γ] {μ : Measure H} [μ.IsHaarMeasure] [μ.IsMulRightInvariant] {D : Set H}
structure IsAutomorphicMultiplier (Γ : Subgroup H) (𝒩 : Set (Subgroup H)) (m : H →* ℂ) : Prop where
  cont : Continuous m
  nm : ∀ x, ‖m x‖ = 1
  lat : ∀ γ ∈ Γ, m γ = 1
  uni : ∀ U ∈ 𝒩, ∀ u ∈ U, m u = 1
structure IsTwistedIntertwiner (𝒩 : Set (Subgroup H)) (hD : IsFundamentalDomain Γ D μ) (θ : H ≃ₜ* H) (m : H →* ℂ)
    (J : (LC 𝒩 hD).E ≃ₗᵢ[ℂ] (LC 𝒩 hD).E) : Prop where
  ex : ∀ f : C2S Γ μ D 𝒩, ∃ f' : C2S Γ μ D 𝒩, f'.1 = (fun x => m x * f.1 (θ x)) ∧ J (jH _ f) = jH _ f'
  int : ∀ g v, m g • J ((LC 𝒩 hD).ρ (θ g) v) = (LC 𝒩 hD).ρ g (J v)
end stf
def SimpleTwistedTraceFormula : Prop := Lat fun H _ _ _ _ _ _ _ _ Γ _ μ _ _ D 𝒩 hD => ∀ (θ : H ≃ₜ* H) (m : H →* ℂ), Aut Γ 𝒩 μ θ → IsAutomorphicMultiplier Γ 𝒩 m →
  ∃ J, IsTwistedIntertwiner 𝒩 hD θ m J ∧ ∀ φ, Adm 𝒩 hD φ →
    HasTr ((J.toContinuousLinearEquiv : _ →L[ℂ] _) * Op (LC 𝒩 hD) μ φ) (∫ x in D, m x * AutomorphicKernel Γ φ (θ x) x ∂μ)
def AdmissibleLeftTranslate : Prop := Lat fun H _ _ _ _ _ _ _ _ Γ _ μ _ _ D 𝒩 hD => ∀ φ, Adm 𝒩 hD φ → HasCompactSupport φ → ∀ g,
  Adm 𝒩 hD (fun x => φ (g⁻¹ * x)) ∧ Op (LC 𝒩 hD) μ (fun x => φ (g⁻¹ * x)) = (LC 𝒩 hD).L g * Op (LC 𝒩 hD) μ φ
def GeometricSideVanishes₂ : Prop := Lat fun H _ _ _ _ _ _ _ _ Γ _ μ _ _ D 𝒩 hD => ∀ (θ : H ≃ₜ* H) (m : H →* ℂ) (φ : H → ℂ),
  (∀ γ ∈ Γ, θ γ ∈ Γ) → IsAutomorphicMultiplier Γ ∅ m → Continuous φ → HasCompactSupport φ →
  (∃ C, IsCompact C ∧ ∀ x, ∀ δ ∈ Γ, φ ((θ x)⁻¹ * δ * x) ≠ 0 → ∃ γ ∈ Γ, γ * x ∈ C) →
  (∀ δ ∈ Γ, (∃ x, φ ((θ x)⁻¹ * δ * x) ≠ 0) → ∃ t, (θ t)⁻¹ * δ * t = δ ∧ m t ≠ 1 ∧
    ∀ b ∈ Γ, (θ b)⁻¹ * δ * b = δ → Commute t b) →
  ∫ x in D, m x * AutomorphicKernel Γ φ (θ x) x ∂μ = 0
def HasEllipticNormSupport {L : Type} [Field L] [NumberField L] {n : ℕ} (σ : L ≃+* L) (p : ℕ) (w : Pl L) (φ : GA L (Fin n) → ℂ) : Prop :=
  ∀ y, φ y ≠ 0 → Ell (cp w (nrm (cjE σ) p y).2)
abbrev sG {L : Type} [Field L] {n : ℕ} (σ : L ≃+* L) : GL (Fin n) L →* GL (Fin n) L := GeneralLinearGroup.map σ.toRingHom
def AdelicTestFunctionStatement : Prop := ∀ (L : Type) [Field L] [NumberField L] (n : ℕ) (c : ℝ) (σ : L ≃+* L) (p : ℕ) (w : Pl L) (φ : GA L (Fin n) → ℂ),
  0 < n → 0 < c → 0 < p → σ ^ p = 1 → HasCompactSupport φ → HasEllipticNormSupport σ p w φ →
  (∃ C, IsCompact C ∧ ∀ x, ∀ δ ∈ Gam L n c, φ ((cjE σ x)⁻¹ * δ * x) ≠ 0 → ∃ γ ∈ Gam L n c, γ * x ∈ C) ∧
  ∀ x (δ : GL (Fin n) L) (k : ℤ), φ ((cjE σ x)⁻¹ * (rationalToAdelicGL₄ L _ δ * AutomorphicRepresentationsGL.scA (AutomorphicRepresentationsGL.aI c) ^ k) * x) ≠ 0 →
    Irreducible (nrm (sG σ) p δ).val.charpoly
def InertPlaceWithRootExists : Prop := ∀ (K L : CharactersWithLocalConditions.Fld) [NumberField K] [NumberField L] p s σ, IsCyclicPrimeDegree K L p s σ → ∀ P : Polynomial L, Irreducible P →
  P.map σ.toRingHom = P → P.Monic → ∃ᶠ w : Pl L in cofinite, AutomorphicTensorProduct.below σ.toRingHom w = w ∧
    (∃ r ∈ closure {x : Fv L w | ∃ a : L, σ a = a ∧ x = algebraMap L _ a}, Polynomial.aeval r P = 0) ∧
    ∃ a : L, σ a = a ∧ ‖algebraMap L (Fv L w) a‖ = (qv w)⁻¹
def IrreducibleNormCentraliser : Prop := ForAllCyclicExtensions fun K L _ _ p σ κ => Hne σ κ → ∀ (n : ℕ) (δ : GL (Fin n) L), 0 < n →
  Irreducible (nrm (sG σ) p δ).val.charpoly → ∃ t : GA L (Fin n), (cjE σ t)⁻¹ * rationalToAdelicGL₄ L _ δ * t = rationalToAdelicGL₄ L _ δ ∧
    κ.χ (adelicDet t) ≠ 1 ∧ ∀ b : GL (Fin n) L, (sG σ b)⁻¹ * δ * b = δ → Commute t (rationalToAdelicGL₄ L _ b)
def mK {L : Type} [Field L] [NumberField L] (n : ℕ) (κ : Hecke L) : GA L (Fin n) →* ℂ :=
  Classical.epsilon fun m => ∀ x, m x = ((κ.χ (adelicDet x))⁻¹ : ℂˣ)
def DeterminantMultiplierProperties : Prop := ForAllCyclicExtensions fun K L _ _ p σ κ => σ ^ p = 1 ∧ ∀ (n : ℕ) (c : ℝ), 0 < n → 0 < c →
  (∀ x, mK n κ x = ((κ.χ (adelicDet x))⁻¹ : ℂˣ)) ∧ IsAutomorphicMultiplier (Gam L n c) (AdelicUnipotentRadicals L n) (mK n κ) ∧
  (∀ x, ∏ j ∈ Finset.range p, mK n κ ((cjE σ)^[j] x) = 1) ∧ ∀ x : GA L (Fin n), (cjE σ)^[p] x = x
def GeometricSideVanishes : Prop := ForAllCyclicExtensions fun K L _ _ p σ κ => Hne σ κ → ∀ (n : ℕ) (c : ℝ) (s : L2Setting L n c) (w : Pl L) (φ : GA L (Fin n) → ℂ),
  0 < n → 0 < c → Continuous φ → HasCompactSupport φ → HasEllipticNormSupport σ p w φ →
  ∫ x in s.D, mK n κ x * AutomorphicKernel (Gam L n c) φ (cjE σ x) x ∂s.μ = 0
def IntertwinerPreservesCuspSpace : Prop := ForAllCyclicExtensions fun K L _ _ p σ κ => ∀ (n : ℕ) (c : ℝ) (s : L2Setting L n c) (τ : Cusp L (Fin n)) J, 0 < n → 0 < c → Triv c τ →
  τ.cj σ = τ.tw κ → IsTwistedIntertwiner (AdelicUnipotentRadicals L n) s.hD (cjE σ) (mK n κ) J → Commute (SpectralComparison.cl J) (s.p τ)
def SeparationAwayFromFinitePlaces : Prop := One fun K _ _ n c s => ∀ (S : Finset (Pl K)) (T : s.π.E →L[ℂ] s.π.E) (τ : Cusp K (Fin n)), Triv c τ →
  (∀ g : GA K (Fin n), (∀ w ∈ S, cp w g.2 = 1) → HasTr (s.π.L g * T) 0) → HasTr (s.p τ * T) 0
def TranslateTracesDetermineOperator : Prop := ∀ (H : Type) [Group H] [TopologicalSpace H] [IsTopologicalGroup H] (π : UnitaryContinuousRep H) (Z : Submodule ℂ π.E)
  (T : π.E →L[ℂ] π.E), π.IrrSub Z → (∀ x, T x ∈ Z) → (∀ x ∈ Zᗮ, T x = 0) → (∀ g, HasTr (π.L g * T) 0) → T = 0
def HeckeTraceFactorsBurnside : Prop := ∀ (G : Type) [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G] (ν : Measure G) [IsTwoSidedHaarMeasure ν], HasCompactOpenSubgroupBasis G →
  ∀ (ρ : AutomorphicComparison.Rp G) (U : Subgroup G) (l : (G → ℂ) → ℂ), ρ.Good → Admis ρ.π → IsCompactOpenSubgroup₄ U →
  (∀ h h' (a : ℂ), IsLocallyConstantCompactSupport₂ h → BiInv U h → IsLocallyConstantCompactSupport₂ h' → BiInv U h' → l (a • h + h') = a * l h + l h' ∧ l (cv ν h h') = l (cv ν h' h)) →
  (∀ h, IsLocallyConstantCompactSupport₂ h → BiInv U h → opR ν ρ h = 0 → l h = 0) → ∃ a : ℂ, ∀ h, IsLocallyConstantCompactSupport₂ h → BiInv U h → l h = a * trR ν ρ h
def TwistedTraceAtSplitPlace : Prop := ∀ (H G : Type) [Group H] [TopologicalSpace H] [MeasurableSpace H] [LG H] [Group G] [TopologicalSpace G]
  [MeasurableSpace G] [LG G] (ν : Measure G) [IsTwoSidedHaarMeasure ν], HasCompactOpenSubgroupBasis G → ∀ (π : UnitaryContinuousRep H) (Z : Submodule ℂ π.E) (pZ J B : π.E →L[ℂ] π.E)
  (m : ℕ) (j : Fin (m + 1) → G →* H) (hj : ∀ k, Continuous (j k)) (H₁ : Subgroup H) (c : Fin (m + 1) → G →* ℂ)
  (ρ : AutomorphicComparison.Rp G) (φ : ρ.Y →ₗ[ℂ] π.E) (U : Subgroup G), π.IrrSub Z → (∀ x, pZ x ∈ Z ∧ x - pZ x ∈ Zᗮ) →
  (∀ k k', k ≠ k' → ∀ a b, Commute (j k a) (j k' b)) → (∀ k a, ∀ x ∈ H₁, Commute x (j k a)) →
  (∀ x : H, ∃ x₁ ∈ H₁, ∃ a : Fin (m + 1) → G, x = x₁ * (List.ofFn fun k => j k (a k)).prod) →
  c 0 = 1 → (∀ k, ∀ u ∈ U, c k u = 1) →
  (∀ k a, c (k + 1) a • (J * π.L (j (k + 1) a)) = c k a • (π.L (j k a) * J)) → Commute J pZ → Commute B pZ →
  (∀ k a, Commute B (π.L (j k a))) → ρ.Good → Admis ρ.π → φ ≠ 0 → (∀ y, φ y ∈ Z) →
  (∀ g y, φ (ρ.π g y) = π.ρ (j 0 g) (φ y)) → IsCompactOpenSubgroup₄ U →
  let O := fun k h => Op (π.comp (j k) (hj k)) ν fun a => c k a * h a
  let W := fun h => B * (O 0 h * (List.ofFn fun k : Fin m => O k.succ (doubleCosetIndicator₄ U 1)).prod) * J
  (∃ t, HasTr (W (doubleCosetIndicator₄ U 1)) t) → ∀ f, IsLocallyConstantCompactSupport₂ f → BiInv U f → trR ν ρ f ≠ 0 →
  (∀ x ∈ H₁, HasTr (pZ * (π.L x * W f)) 0) → ∀ z ∈ Z, W (doubleCosetIndicator₄ U 1) z = 0
def EllipticFunctionNonzeroTrace : Prop := SimpleTraceFormula.Loc fun _ _ _ v n _ _ μ _ => ∀ ρ : AutomorphicComparison.Rp (GLv (Fin n) v), AutomorphicRepresentationsGL.SC ρ → ∀ V ∈ 𝓝 (1 : GLv (Fin n) v),
  ∃ (U : Subgroup (GLv (Fin n) v)) (f : GLv (Fin n) v → ℂ), IsCompactOpenSubgroup₄ U ∧ (U : Set _) ⊆ V ∧ IsLocallyConstantCompactSupport₂ f ∧ BiInv U f ∧ trR μ ρ f ≠ 0 ∧
    ∀ x, f x ≠ 0 → Ell x
def fS {K : Type} [Field K] [NumberField K] {n : ℕ} {ι ι' : Type} {w : ι → Pl K} {w' : ι' → Pl K}
    (f : ∀ i, GLv (Fin n) (w i) → ℂ) (f' : ∀ i, GLv (Fin n) (w' i) → ℂ) : ∀ i, GLv (Fin n) (Sum.elim w w' i) → ℂ
  | .inl i => f i
  | .inr i => f' i
def NonvanishingTestFunctionExists : Prop := One fun K _ _ n c s => ∀ (τ : Cusp K (Fin n)) (ι : Type) [Fintype ι] (w : ι → Pl K) (w₀ : Pl K), Triv c τ →
  Function.Injective w → w₀ ∉ Set.range w → AutomorphicRepresentationsGL.SCusp (τ.loc w₀) →
  ∃ (ι' : Type) (_ : Fintype ι') (w' : ι' → Pl K) (A : ArchimedeanGL₄ K n → ℂ) (f' : ∀ i, GLv (Fin n) (w' i) → ℂ)
    (V : ∀ i, Set (GLv (Fin n) (w i))), Function.Injective (Sum.elim w w') ∧ TensorTestFunction.T4 (mI K n) A ∧ (∀ i, IsLocallyConstantCompactSupport₂ (f' i)) ∧
    (∃ i, CuspLoc (f' i)) ∧ (∀ i, V i ∈ 𝓝 1) ∧ ∀ U : ∀ i, Subgroup (GLv (Fin n) (w i)), (∀ i, IsCompactOpenSubgroup₄ (U i) ∧ (U i : Set _) ⊆ V i) →
      ∃ z ∈ s.Z τ, s.R (ProductTestFunction₃ (Sum.elim w w') A (fS (fun i => doubleCosetIndicator₄ (U i) 1) f')) z ≠ 0
def ProductFunctionOperator : Prop := One fun K _ _ n c s => ∀ (m : ℕ) (ι' : Type) [Fintype ι'] (w : Fin m → Pl K) (w' : ι' → Pl K)
  (A : ArchimedeanGL₄ K n → ℂ) (f' : ∀ i, GLv (Fin n) (w' i) → ℂ), Function.Injective (Sum.elim w w') → TensorTestFunction.T4 (mI K n) A →
  (∀ i, IsLocallyConstantCompactSupport₂ (f' i)) → ∃ B : s.π.E →L[ℂ] s.π.E, (∀ k a, Commute B (s.π.L (finitePlaceEmbeddingGL (w k) a))) ∧
    (∀ τ, Triv c τ → Commute B (s.p τ)) ∧ ∀ f : ∀ k, GLv (Fin n) (w k) → ℂ, (∀ k, IsLocallyConstantCompactSupport₂ (f k)) →
      Continuous (ProductTestFunction₃ (Sum.elim w w') A (fS f f')) ∧ HasCompactSupport (ProductTestFunction₃ (Sum.elim w w') A (fS f f')) ∧
      s.R (ProductTestFunction₃ (Sum.elim w w') A (fS f f')) = B * (List.ofFn fun k => s.Ov (w k) (f k)).prod
def PlacesOverSplitPlace : Prop := ∀ (K L : CharactersWithLocalConditions.Fld) [NumberField K] [NumberField L] (m : ℕ) s σ (h : K ≤ L) (n : ℕ) (w₀ : Pl L),
  IsCyclicPrimeDegree K L (m + 1) s σ → AutomorphicTensorProduct.below σ.toRingHom w₀ ≠ w₀ → ∃ (w : Fin (m + 1) → Pl L)
    (e : ∀ k, GLv (Fin n) (w 0) ≃ₜ* GLv (Fin n) (w k)), w 0 = w₀ ∧ Function.Injective w ∧ (∀ k, AutomorphicTensorProduct.und h (w k) = AutomorphicTensorProduct.und h w₀) ∧
    (∀ a, e 0 a = a) ∧ (∀ k a, cjE σ (finitePlaceEmbeddingGL (w k) (e k a)) = finitePlaceEmbeddingGL (w (k + 1)) (e (k + 1) a)) ∧
    (∀ k (y : GA L (Fin n)), (e (k + 1)).symm (cp (w (k + 1)) (cjE σ y).2) = (e k).symm (cp (w k) y.2)) ∧
    ∀ y : GA L (Fin n), cp (w 0) (nrm (cjE σ) (m + 1) y).2 =
      (List.ofFn fun k : Fin m => (e k.succ).symm (cp (w k.succ) y.2)).prod * cp (w 0) y.2
end NonSolubleDescent
end
end
section
open NumberField Filter
open scoped Classical Pointwise
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace NonSolubleDescent
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory hiding Mat
open CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
namespace TraceFunctionCharacters
section
variable {F M : Fld} [NumberField F] [NumberField M] {Γ : Type} [Group Γ] {Q : Quo F M Γ}
  {A : Type} [CommRing A] [Algebra ℂ A] (m : Mod Q A)

theorem e0m {H : Subgroup G} (f : H → ℂ) {g : G} (h : g ∈ H) : subgroupExtendByZero₃ f g = f ⟨g, h⟩ := by
  simp [subgroupExtendByZero₃, h]
theorem e0n {H : Subgroup G} (f : H → ℂ) {g : G} (h : g ∉ H) : subgroupExtendByZero₃ f g = 0 := by
  simp [subgroupExtendByZero₃, h]

theorem conjFn_extend_comp_quotient (s : Gal F) (f : Γ → ℂ) : cjF (s : G) (exF fun x : Gal F => f (Q.q x)) =
    exF fun x : Gal F => f ((Q.q s)⁻¹ * Q.q x * Q.q s) := by
  funext P g
  simp only [cjF, exF]
  by_cases h : g ∈ Gal F
  · have h' : (s : G)⁻¹ * g * s ∈ Gal F := mul_mem (mul_mem (inv_mem s.2) h) s.2
    have e : (⟨_, h'⟩ : Gal F) = s⁻¹ * ⟨g, h⟩ * s := rfl
    rw [e0m _ h', e0m _ h, e]; simp [map_mul]
  · have h' : (s : G)⁻¹ * g * s ∉ Gal F := fun c => h (by
      have := mul_mem (mul_mem s.2 c) (inv_mem s.2)
      simpa [mul_assoc] using this)
    rw [e0n _ h', e0n _ h]

theorem st_ex (f : Γ → ℂ) : stF (exF fun x : Gal F => f (Q.q x)) = exF fun x : Gal F => f (Q.q x)⁻¹ := by
  funext P g
  simp only [stF, exF]
  by_cases h : g ∈ Gal F
  · have h' : g⁻¹ ∈ Gal F := inv_mem h
    have e : (⟨_, h'⟩ : Gal F) = (⟨g, h⟩ : Gal F)⁻¹ := rfl
    rw [e0m _ h', e0m _ h, e]; simp [map_inv]
  · have h' : g⁻¹ ∉ Gal F := fun c => h (by simpa using inv_mem c)
    rw [e0n _ h', e0n _ h]

theorem starFn_conjFn (s : G) (Θ : Fn) : stF (cjF s Θ) = cjF s (stF Θ) := by
  funext P g
  simp [stF, cjF, mul_assoc]

theorem st_st (Θ : Fn) : stF (stF Θ) = Θ := by
  funext P g
  simp [stF]

theorem conjFn_unitFn (s : G) : cjF s uF = uF := by
  funext P g
  simp only [cjF, uF]
  have : s⁻¹ * g * s = 1 ↔ g = 1 := by
    constructor
    · intro h
      have h2 : g = s * (s⁻¹ * g * s) * s⁻¹ := by group
      rw [h2, h]; simp
    · rintro rfl; simp
  simp [this]

theorem st_u : stF uF = uF := by
  funext P g
  simp [stF, uF]

theorem u_ex (f : Γ → ℂ) : uF * (exF fun x : Gal F => f (Q.q x)) = f 1 • uF := by
  funext P g
  simp only [Pi.mul_apply, Pi.smul_apply, exF, uF, smul_eq_mul]
  by_cases h : g = 1
  · subst h
    rw [e0m _ (one_mem (Gal F))]
    have : (⟨1, one_mem _⟩ : Gal F) = 1 := rfl
    rw [this]; simp
  · simp [h]

theorem ind_ex {H : Subgroup Γ} {k : Fld} (hk : Q.IsFixedFieldOf₂ H k) : (exF fun x : Gal F => subgroupIndicator₂ H (Q.q x)) = inF k := by
  funext P g
  simp only [exF, inF]
  by_cases h : g ∈ Gal F
  · rw [e0m _ h]
    simp only [subgroupIndicator₂]
    by_cases h2 : Q.q ⟨g, h⟩ ∈ H
    · rw [if_pos h2, if_pos ((hk g).2 ⟨h, h2⟩)]
    · rw [if_neg h2, if_neg fun c => h2 ((hk g).1 c).choose_spec]
  · rw [e0n _ h, if_neg fun c => h ((hk g).1 c).choose]

theorem rep_eq {a b : A} {Θ : Fn} (h : Equivalence (AgreeAtAlmostAllPrimes F)) (ha : m.Rep a Θ) (hb : m.Rep b Θ) : a = b :=
  (m.ext ha hb).2 (h.refl Θ)

theorem u_ne (hA : FsA) : m.u ≠ 0 := fun h =>
  (hA F F le_rfl).2.2.2.2.1 ((m.ext (a := m.u) (b := 0) m.r_u m.zero).1 h)

theorem ex_t (hA : FsA) {k : Fld} [NumberField k] (hFk : F ≤ k) (hMk : Gal M ≤ Gal k) (t : AutomorphicTensorProduct.Pl k → Multiset ℂ) :
    ∃ a, m.Rep a (multisetTrace k t) :=
  m.mk' _ fun s hs => by
    rw [((hA F k hFk).2.2.2.2.2 t t).2.2.2.2.2.1 s (hMk hs)]
    exact (hA F F le_rfl).1.refl _

theorem rk_u (hA : FsA) (hU : AuA) {k : Fld} [NumberField k] (hFk : F ≤ k) (π : CF k) {a : A}
    (ha : m.Rep a (tf k {π})) : m.u * a = (π.rk : ℂ) • m.u := by
  have hc : ∀ᶠ v in cofinite, (satI {π} v).card = π.rk := by
    have := ((hU k).1 {π}).2.1
    simpa [rank] using this
  have h := ((hA F k hFk).2.2.2.2.2 (satI {π}) 0).2.2.2.2.2.2.1 π.rk hc
  exact (m.ext (m.mul m.r_u ha) (m.smul _ m.r_u)).2 h

theorem rk_iff (hA : FsA) (hU : AuA) {k : Fld} [NumberField k] (hFk : F ≤ k) (π : CF k) {a : A} (n : ℕ)
    (ha : m.Rep a (tf k {π})) : m.u * a = (n : ℂ) • m.u ↔ π.rk = n := by
  rw [rk_u m hA hU hFk π ha]
  constructor
  · intro h
    have h2 : ((π.rk : ℂ) - n) • m.u = 0 := by rw [sub_smul, h, sub_self]
    rcases smul_eq_zero.1 h2 with h3 | h3
    · exact_mod_cast sub_eq_zero.1 h3
    · exact absurd h3 (u_ne m hA)
  · rintro rfl; rfl

theorem traceFn_zero (k : Fld) [NumberField k] : tf k 0 = 0 := by
  funext P g
  simp [tf, multisetTrace, satI]

theorem traceFn_add (hA : FsA) {k : Fld} [NumberField k] (hFk : F ≤ k) (S T : Isob k) : tf k (S + T) = tf k S + tf k T := by
  have : satI (S + T) = satI S + satI T := by
    funext v; simp [satI]
  rw [tf, this]
  exact ((hA F k hFk).2.2.2.2.2 _ _).1

theorem mem_closure_of_unitary_isobaric (hA : FsA) {k : Fld} [NumberField k] (hFk : F ≤ k) (hMk : Gal M ≤ Gal k) {H : Subgroup Γ} (hk : Q.IsFixedFieldOf₂ H k)
    (S : Isob k) : AutomorphicTensorProduct.Unit S → ∀ a, m.Rep a (tf k S) → a ∈ AddSubmonoid.closure (m.C H) := by
  have eqv := (hA F F le_rfl).1
  induction S using Multiset.induction_on with
  | empty =>
    intro _ a ha
    rw [traceFn_zero] at ha
    rw [rep_eq m eqv ha m.zero]
    exact zero_mem _
  | cons π S ih =>
    intro hS a ha
    obtain ⟨b, hb⟩ := ex_t m hA hFk hMk (satI {π})
    obtain ⟨c, hc⟩ := ex_t m hA hFk hMk (satI S)
    have e : a = b + c := by
      refine rep_eq m eqv ha ?_
      rw [← Multiset.singleton_add, traceFn_add hA hFk]
      exact m.add hb hc
    rw [e]
    refine add_mem (AddSubmonoid.subset_closure ⟨k, ‹_›, π, hk, hS π (Multiset.mem_cons_self _ _), hb⟩) (ih ?_ c hc)
    exact fun x hx => hS x (Multiset.mem_cons_of_mem hx)

theorem tw_rep (hA : FsA) (hU : AuA) {k : Fld} [NumberField k] (hFk : F ≤ k) (χ : Hecke k) (π : CF k) {c a : A}
    (hc : m.Rep c (tf k {o1 χ})) (ha : m.Rep a (tf k {π})) : m.Rep (c * a) (tf k {cf (π.f.tw χ) π.2}) := by
  have h1 := ((hU k).1 {π}).2.2.2 χ
  have h2 := ((hU k).2.1 χ).1
  have e : twI χ {π} = {cf (π.f.tw χ) π.2} := by simp [twI]
  rw [e] at h1
  have hm := m.mul hc ha
  have ht := ((hA F k hFk).2.2.2.2.2 (satI {o1 χ}) (satI {π})).2.1
  simp only [tf] at hm ⊢
  rw [← ht] at hm
  refine m.cong hm (((hA F k hFk).2.2.2.2.2 _ _).2.2.2.2.2.2.2.1 ?_)
  filter_upwards [h1, h2] with v e1 e2
  rw [e1, e2]; simp [tens]

theorem st_rep (hA : FsA) (hU : AuA) {k : Fld} [NumberField k] (hFk : F ≤ k) (π : CF k) {c : A}
    (hc : m.Rep c (tf k {π})) : m.Rep (m.st c) (tf k {cf π.f.dual π.2}) := by
  have eqv := (hA F F le_rfl).1
  have h1 := ((hU k).1 {π}).2.2.1
  have e : dualI {π} = {cf π.f.dual π.2} := by simp [dualI]
  rw [e] at h1
  have h2 := ((hA F k hFk).2.2.2.2.2 (satI {π}) 0).2.2.1
  have h3 := ((hA F k hFk).2.2.2.2.2 (satI {cf π.f.dual π.2}) (fun v => (satI {π} v).map (·⁻¹))).2.2.2.2.2.2.2.1 h1
  exact m.cong (m.r_st hc) (eqv.symm (eqv.trans h3 h2))

theorem one_rep (hA : FsA) (hU : AuA) {k : Fld} [NumberField k] (hFk : F ≤ k) (χ : Hecke k) {H : Subgroup Γ} (hk : Q.IsFixedFieldOf₂ H k)
    {c : A} (hc : m.Rep c (tf k {o1 χ})) : c * m.st c = m.cl (subgroupIndicator₂ H) := by
  have eqv := (hA F F le_rfl).1
  have hd := st_rep m hA hU hFk (o1 χ) hc
  have h0 : ∀ᶠ v in cofinite, 0 ∉ satI {o1 χ} v := ((hU k).1 {o1 χ}).1
  have h1 := ((hU k).1 {o1 χ}).2.2.1
  have e : dualI {o1 χ} = {cf (o1 χ).f.dual (o1 χ).2} := by simp [dualI]
  rw [e] at h1
  have h2 := ((hU k).2.1 χ).1
  have hm := m.mul hc hd
  have ht := ((hA F k hFk).2.2.2.2.2 (satI {o1 χ}) (satI {cf (o1 χ).f.dual (o1 χ).2})).2.1
  simp only [tf] at hm
  rw [← ht] at hm
  have hr : m.Rep (m.cl (subgroupIndicator₂ H)) (inF k) := ind_ex hk ▸ m.r_cl (subgroupIndicator₂ H)
  have hev := ((hA F k hFk).2.2.2.2.2 (fun v => tens (satI {o1 χ} v) (satI {cf (o1 χ).f.dual (o1 χ).2} v))
    (fun _ => {1})).2.2.2.2.2.2.2.1 (by
      filter_upwards [h0, h1, h2] with v e0 e1 e2
      have hne : val χ v ≠ 0 := fun c => e0 (by rw [e2, c]; simp)
      rw [e1, e2]; simp [tens, hne])
  have hone := ((hA F k hFk).2.2.2.2.2 (satI {o1 χ}) 0).2.2.2.2.1
  exact (m.ext hm hr).2 (eqv.trans hev hone)
end
end TraceFunctionCharacters
end NonSolubleDescent
end
end
section
open NumberField Filter
open scoped Classical Pointwise
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.defProp false
noncomputable section
namespace NonSolubleDescent
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory hiding Mat
open CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
namespace TraceFunctionAlmostEqual
section fs
variable {F k : Fld} [NumberField F] [NumberField k]
theorem ae_symm (hA : FsA) (h : F ≤ k) {a b : Fn} (e : AgreeAtAlmostAllPrimes F a b) : AgreeAtAlmostAllPrimes F b a := (hA F k h).1.symm e
theorem ae_trans (hA : FsA) (h : F ≤ k) {a b c : Fn} (e : AgreeAtAlmostAllPrimes F a b) (e' : AgreeAtAlmostAllPrimes F b c) : AgreeAtAlmostAllPrimes F a c := (hA F k h).1.trans e e'
theorem t_add (hA : FsA) (h : F ≤ k) (t t' : AutomorphicTensorProduct.Pl k → Multiset ℂ) : multisetTrace k (t + t') = multisetTrace k t + multisetTrace k t' :=
  ((hA F k h).2.2.2.2.2 t t').1
theorem multisetTrace_tens (hA : FsA) (h : F ≤ k) (t t' : AutomorphicTensorProduct.Pl k → Multiset ℂ) :
    multisetTrace k (fun v => tens (t v) (t' v)) = multisetTrace k t * multisetTrace k t' := ((hA F k h).2.2.2.2.2 t t').2.1
theorem t_one (hA : FsA) (h : F ≤ k) : AgreeAtAlmostAllPrimes F (multisetTrace k fun _ => {1}) (inF k) := ((hA F k h).2.2.2.2.2 0 0).2.2.2.2.1
theorem conjFn_multisetTrace (hA : FsA) (h : F ≤ k) (t : AutomorphicTensorProduct.Pl k → Multiset ℂ) : ∀ s ∈ Gal k, cjF s (multisetTrace k t) = multisetTrace k t :=
  ((hA F k h).2.2.2.2.2 t 0).2.2.2.2.2.1
theorem traceFunction_ae_eq_of_eventually_eq (hA : FsA) (h : F ≤ k) (t t' : AutomorphicTensorProduct.Pl k → Multiset ℂ) (e : ∀ᶠ v in cofinite, t v = t' v) :
    AgreeAtAlmostAllPrimes F (multisetTrace k t) (multisetTrace k t') := ((hA F k h).2.2.2.2.2 t t').2.2.2.2.2.2.2.1 e
theorem t_inj (hA : FsA) (h : F ≤ k) (t t' : AutomorphicTensorProduct.Pl k → Multiset ℂ) (n : EventuallyNonzeroParameters t) (n' : EventuallyNonzeroParameters t') (e : AgreeAtAlmostAllPrimes F (multisetTrace k t) (multisetTrace k t')) :
    ∀ᶠ v in cofinite, t v = t' v := ((hA F k h).2.2.2.2.2 t t').2.2.2.2.2.2.2.2 n n' e
theorem t_zero : multisetTrace k 0 = 0 := by
  funext P g; simp only [multisetTrace]; split_ifs
  · show (Multiset.map _ (0 : Multiset ℂ)).sum = _
    simp
  · rfl
theorem tens_singleton_singleton (a b : ℂ) : tens {a} {b} = {a * b} := by simp [tens]
theorem tens_s (a : ℂ) (t : Multiset ℂ) : tens {a} t = t.map (a * ·) := by simp [tens]
theorem unit_s {π : CF k} (u : π.f.Unitary) : AutomorphicTensorProduct.Unit ({π} : Isob k) := fun x hx => by
  rw [Multiset.mem_singleton.1 hx]; exact u
theorem nz (hU : AuA) (S : Isob k) : EventuallyNonzeroParameters (satI S) := ((hU k).1 S).1
theorem sing (hA : FsA) (hU : AuA) (h : F ≤ k) (χ : Hecke k) : AgreeAtAlmostAllPrimes F (tf k {o1 χ}) (multisetTrace k fun v => {val χ v}) :=
  traceFunction_ae_eq_of_eventually_eq hA h _ _ ((hU k).2.1 χ).1
theorem val_ne (χ : Hecke k) (v : AutomorphicTensorProduct.Pl k) : val χ v ≠ 0 := Units.ne_zero _
end fs
section md
variable {F M : Fld} [NumberField F] [NumberField M] {Γ : Type} [Group Γ] [Fintype Γ] {Q : Quo F M Γ}
  {A : Type} [CommRing A] [Algebra ℂ A]
theorem fld (hl : Fl) (Q : Quo F M Γ) (H : Subgroup Γ) : ∃ (k : Fld) (_ : NumberField k), Q.IsFixedFieldOf₂ H k :=
  (hl.2.2.2.2 F M Γ Q).2.2.2.2.1 H
def flk (hl : Fl) {H : Subgroup Γ} {k : Fld} (hk : Q.IsFixedFieldOf₂ H k) := (hl.2.2.2.2 F M Γ Q).2.2.2.2.2.2 H k hk
theorem f_le (hl : Fl) {H : Subgroup Γ} {k : Fld} (hk : Q.IsFixedFieldOf₂ H k) : F ≤ k := (flk hl hk).1
theorem uniq (hl : Fl) {H : Subgroup Γ} {k k' : Fld} (hk : Q.IsFixedFieldOf₂ H k) (hk' : Q.IsFixedFieldOf₂ H k') : k' = k := (flk hl hk).2.2.1 k' hk'
theorem le_of (hl : Fl) {H H' : Subgroup Γ} {k k' : Fld} (hk : Q.IsFixedFieldOf₂ H k) (hk' : Q.IsFixedFieldOf₂ H' k') (h : H' ≤ H) : k ≤ k' :=
  ((flk hl hk).2.2.2.2.1 H' k' hk').1.1 h
theorem extend_subgroupIndicator_eq_indicatorFn (hl : Fl) {H : Subgroup Γ} {k : Fld} (hk : Q.IsFixedFieldOf₂ H k) : exF (fun x : Gal F => subgroupIndicator₂ H (Q.q x)) = inF k := by
  funext P g
  by_cases hg : g ∈ Gal F
  · exact (flk hl hk).2.2.2.2.2.2.1 P g hg
  · have h2 : g ∉ Gal k := fun h => by
      obtain ⟨h', _⟩ := (hk g).1 h
      exact hg h'
    simp [exF, subgroupExtendByZero₃, inF, hg, h2]
theorem rep_ind (m : Mod Q A) (hl : Fl) {H : Subgroup Γ} {k : Fld} (hk : Q.IsFixedFieldOf₂ H k) : m.Rep (m.cl (subgroupIndicator₂ H)) (inF k) := by
  have := m.r_cl (subgroupIndicator₂ H)
  rwa [extend_subgroupIndicator_eq_indicatorFn hl hk] at this
theorem rep_sum (m : Mod Q A) {ι : Type} (S : Finset ι) (f : ι → A) (Θ : ι → Fn) (h : ∀ i, m.Rep (f i) (Θ i)) :
    m.Rep (∑ i ∈ S, f i) (∑ i ∈ S, Θ i) := by
  induction S using Finset.induction_on with
  | empty => simpa using m.zero
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha]; exact m.add (h a) ih
theorem a_ex (ha : ClassFunctionEmbeddingProperties) (m : Mod Q A) {H : Subgroup Γ} {k : Fld} [NumberField k] (hk : Q.IsFixedFieldOf₂ H k) (t : AutomorphicTensorProduct.Pl k → Multiset ℂ) :
    ∃ a, m.Rep a (multisetTrace k t) := ((ha F M Γ Q A m).2.2.2.2.2.2.2.2.2.1 H k hk).1 t
theorem a_cl (ha : ClassFunctionEmbeddingProperties) (m : Mod Q A) {H : Subgroup Γ} {k : Fld} [NumberField k] (hk : Q.IsFixedFieldOf₂ H k) (S : Isob k) (a : A)
    (u : AutomorphicTensorProduct.Unit S) (r : m.Rep a (tf k S)) : a ∈ AddSubmonoid.closure (m.C H) :=
  ((ha F M Γ Q A m).2.2.2.2.2.2.2.2.2.1 H k hk).2.1 S a u r
theorem a_rk (ha : ClassFunctionEmbeddingProperties) (m : Mod Q A) {H : Subgroup Γ} {k : Fld} [NumberField k] (hk : Q.IsFixedFieldOf₂ H k) (π : CF k) (a : A) (n : ℕ)
    (r : m.Rep a (tf k {π})) : m.u * a = (n : ℂ) • m.u ↔ π.rk = n :=
  ((ha F M Γ Q A m).2.2.2.2.2.2.2.2.2.1 H k hk).2.2 π a n r
def a_last (ha : ClassFunctionEmbeddingProperties) (m : Mod Q A) (H : Subgroup Γ) := (ha F M Γ Q A m).2.2.2.2.2.2.2.2.2.2 H
theorem act_classFunction_eq_conj (ha : ClassFunctionEmbeddingProperties) (m : Mod Q A) (g : Γ) (f : Γ → ℂ) : m.act g (m.cl f) = m.cl fun x => f (g⁻¹ * x * g) :=
  (ha F M Γ Q A m).2.1 g f
theorem unit_mul_classFunction (ha : ClassFunctionEmbeddingProperties) (m : Mod Q A) (f : Γ → ℂ) : m.u * m.cl f = f 1 • m.u := (ha F M Γ Q A m).2.2.2.2.2.2.2.2.1 f
theorem extendChar_trivial_eq_subgroupIndicator (H : Subgroup Γ) : ec H (1 : H →* ℂˣ) = subgroupIndicator₂ H := by
  funext x; by_cases h : x ∈ H <;> simp [ec, e0, subgroupIndicator₂, h]
theorem hecke_mem (hA : FsA) (hU : AuA) (hl : Fl) (ha : ClassFunctionEmbeddingProperties) (m : Mod Q A) {H : Subgroup Γ} {k : Fld} [NumberField k]
    (hk : Q.IsFixedFieldOf₂ H k) (ω : Hecke k) (u : UH ω) : ∃ b ∈ m.C H, m.u * b = m.u ∧ m.Rep b (multisetTrace k fun v => {val ω v}) := by
  obtain ⟨b, rb⟩ := a_ex ha m hk (satI {o1 ω})
  refine ⟨b, ⟨k, inferInstance, o1 ω, hk, ((hU k).2.1 ω).2.1.1 u, rb⟩, ?_, m.cong rb (sing hA hU (f_le hl hk) ω)⟩
  have := (a_rk ha m hk (o1 ω) b 1 rb).2 rfl
  simpa using this
theorem prod_char (hA : FsA) (hU : AuA) (hl : Fl) (ha : ClassFunctionEmbeddingProperties) (m : Mod Q A) {H : Subgroup Γ} {k : Fld} [NumberField k]
    (hk : Q.IsFixedFieldOf₂ H k) (S : Isob k) (uS : AutomorphicTensorProduct.Unit S) :
    ∃ c ∈ m.C H, m.u * c = m.u ∧ m.Rep c (multisetTrace k fun v => {(satI S v).prod}) := by
  have hF := f_le hl hk
  induction S using Multiset.induction_on with
  | empty =>
    have hm : m.cl (subgroupIndicator₂ H) ∈ m.C H := by
      have := (a_last ha m H).2.2 1
      rwa [extendChar_trivial_eq_subgroupIndicator] at this
    refine ⟨_, hm, ?_, m.cong (rep_ind m hl hk) (ae_symm hA hF ?_)⟩
    · rw [unit_mul_classFunction ha m]; simp [subgroupIndicator₂, H.one_mem]
    · have : (fun v => ({(satI (0 : Isob k) v).prod} : Multiset ℂ)) = fun _ => {1} := by
        funext v; simp [satI]
      rw [this]; exact t_one hA hF
  | cons π S ih =>
    obtain ⟨c, hc, uc, rc⟩ := ih fun x hx => uS x (Multiset.mem_cons_of_mem hx)
    have uπ : π.f.Unitary := uS π (Multiset.mem_cons_self _ _)
    obtain ⟨ω, uω, hω⟩ := ((hU k).2.2.2.1 π uπ).2.2.2
    obtain ⟨b, hb, ub, rb⟩ := hecke_mem hA hU hl ha m hk ω uω
    refine ⟨b * c, ((a_last ha m H).2.1 b hb ub).1 c hc, by rw [← mul_assoc, ub, uc], ?_⟩
    have r := m.mul rb rc
    rw [← multisetTrace_tens hA hF] at r
    refine m.cong r (traceFunction_ae_eq_of_eventually_eq hA hF _ _ ?_)
    filter_upwards [hω] with v e
    have : satI (π ::ₘ S) v = satI {π} v + satI S v := by simp [satI]
    rw [tens_singleton_singleton, this, Multiset.prod_add, e]
end md
theorem sum_cosets {H : Type} [Group H] [Fintype H] (S : Subgroup H) [Fintype (H ⧸ S)] {B : Type} [AddCommMonoid B]
    [Fintype S] (f : H → B) (hf : ∀ h, ∀ x ∈ S, f (h * x) = f h) :
    ∑ h, f h = Nat.card S • ∑ q : H ⧸ S, f q.out := by
  have hb : Function.Bijective fun p : (H ⧸ S) × S => p.1.out * (p.2 : H) := by
    constructor
    · rintro ⟨q, x⟩ ⟨q', x'⟩ e
      simp only at e
      have e1 : q = q' := by
        have := congrArg (fun y : H => (y : H ⧸ S)) e
        simpa using this
      subst e1
      simpa using e
    · intro h
      refine ⟨((h : H ⧸ S), ⟨((h : H ⧸ S).out)⁻¹ * h, ?_⟩), by simp⟩
      exact QuotientGroup.eq.1 (by simp)
  rw [← Function.Bijective.sum_comp hb, Fintype.sum_prod_type]
  simp only [hf _ _ (Subtype.coe_prop _), Finset.sum_const, Finset.card_univ, Nat.card_eq_fintype_card]
  rw [Finset.smul_sum]
end TraceFunctionAlmostEqual
end NonSolubleDescent
end
end
section
open NumberField Filter
open scoped Classical Pointwise
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.defProp false
noncomputable section
namespace NonSolubleDescent
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory hiding Mat
open CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
namespace TraceFunctionAlmostEqual

section pl
variable {k k' : Fld} [NumberField k] [NumberField k']
theorem below_symm_below (σ : k ≃+* k') (v : AutomorphicTensorProduct.Pl k') : below σ.symm.toRingHom (below σ.toRingHom v) = v := by
  rw [← AutomorphicTensorProduct.below_comp]
  exact (AutomorphicTensorProduct.below_ext (RingHom.ext fun x => by simp) v).trans (AutomorphicTensorProduct.below_id v)
theorem eventually_cofinite_below (σ : k' ≃+* k) {P : AutomorphicTensorProduct.Pl k' → Prop} (e : ∀ᶠ w in cofinite, P w) :
    ∀ᶠ v : AutomorphicTensorProduct.Pl k in cofinite, P (below σ.toRingHom v) := by
  have hi : Function.Injective (below σ.toRingHom : AutomorphicTensorProduct.Pl k → AutomorphicTensorProduct.Pl k') :=
    Function.LeftInverse.injective (below_symm_below σ)
  exact hi.tendsto_cofinite.eventually e
end pl
section md
variable {F M : Fld} [NumberField F] [NumberField M] {Γ : Type} [Group Γ] [Fintype Γ] {Q : Quo F M Γ}
  {A : Type} [CommRing A] [Algebra ℂ A]
theorem rep_avg (hl : Fl) (m : Mod Q A) {H H' : Subgroup Γ} {k k' : Fld} (hk : Q.IsFixedFieldOf₂ H k) (hk' : Q.IsFixedFieldOf₂ H' k') (h : H' ≤ H)
    {c : A} {Θ : Fn} (hc : m.Rep c Θ) (inv : ∀ s ∈ Gal k', cjF s Θ = Θ) :
    m.Rep ((Nat.card H' : ℂ)⁻¹ • ∑ h : H, m.act h c) (inducedWeilFunction k k' Θ) := by
  choose r hr using fun h : H => Q.surj (h : Γ)
  have e := (flk hl hk).2.2.2.2.2.2.2 H' k' Θ h hk' inv r hr
  rw [← e]
  refine m.smul _ (rep_sum m Finset.univ _ _ fun h => ?_)
  have := m.r_act (r h) hc
  rwa [hr] at this
theorem rep_pow (hA : FsA) (m : Mod Q A) {k : Fld} [NumberField k] (hF : F ≤ k) {κ : A} {x : AutomorphicTensorProduct.Pl k → ℂ}
    (r : m.Rep κ (multisetTrace k fun v => {x v})) (n : ℕ) : m.Rep (κ ^ (n + 1)) (multisetTrace k fun v => {x v ^ (n + 1)}) := by
  induction n with
  | zero => simpa using r
  | succ n ih =>
    rw [pow_succ κ]
    have := m.mul ih r
    rw [← multisetTrace_tens hA hF] at this
    have e : (fun v => tens {x v ^ (n + 1)} {x v}) = fun v => ({x v ^ (n + 1 + 1)} : Multiset ℂ) := by
      funext v; rw [tens_singleton_singleton, ← pow_succ]
    rwa [e] at this
end md
theorem modelSubfieldProperties_holds (hA : FsA) (hR : FsR) (hI : FsI) (hU : AuA) (hl : Fl) (ha : ClassFunctionEmbeddingProperties) (ai : TotallyRealFunctoriality.WeakInductionRealOrCM) (bc : TotallyRealFunctoriality.WeakBaseChangeRealOrCM) : ModelSubfieldProperties := by
  intro F M _ _ Γ _ _ Q A _ _ m N F' _ hN tF H' H hNH' hH'H
  obtain ⟨k', _, hk'⟩ := fld hl Q H'
  obtain ⟨k, _, hk⟩ := fld hl Q H
  have hkk : k ≤ k' := le_of hl hk hk' hH'H
  have hk'F : k' ≤ F' := le_of hl hk' hN hNH'
  have tk' : TotallyRealFunctoriality.IsTotallyRealOrCM₂ k' := (hl.2.1 k' F' hk'F).1 tF
  have tk : TotallyRealFunctoriality.IsTotallyRealOrCM₂ k := (hl.2.1 k k' hkk).1 tk'
  have hFk : F ≤ k := f_le hl hk
  have hFk' : F ≤ k' := f_le hl hk'
  constructor
  · rintro a ⟨k2, _, π, h2, u, r⟩
    obtain rfl := uniq hl h2 hk
    obtain ⟨S, uS, w⟩ := bc k k' hkk tk tk' {π} (unit_s u)
    have e := (hR F k k' hFk (satI {π})).1 hkk
    have e2 : AgreeAtAlmostAllPrimes F (tf k' S) _ := traceFunction_ae_eq_of_eventually_eq hA hFk' _ _ w
    have r2 := m.mul (rep_ind m hl hk') r
    exact a_cl ha m hk' S _ uS (m.cong r2 (ae_symm hA hFk' (ae_trans hA hFk' e2 e)))
  · rintro a ⟨k2, _, π, h2, u, r⟩
    obtain rfl := uniq hl h2 hk'
    obtain ⟨S, uS, w⟩ := ai k k' hkk tk tk' {π} (unit_s u)
    have e : AgreeAtAlmostAllPrimes F (tf k S) (inducedWeilFunction k k' (tf k' {π})) := hI F k k' hkk hFk (satI S) (satI {π}) (nz hU S) (nz hU _) w
    have r2 := rep_avg hl m hk hk' hH'H r (conjFn_multisetTrace hA hFk' _)
    exact a_cl ha m hk S _ uS (m.cong r2 (ae_symm hA hFk e))
section cen
variable {F M : Fld} [NumberField F] [NumberField M] {Γ : Type} [Group Γ] [Fintype Γ] {Q : Quo F M Γ}
  {A : Type} [CommRing A] [Algebra ℂ A]
theorem cen' (hA : FsA) (hR : FsR) (hU : AuA) (hl : Fl) (ha : ClassFunctionEmbeddingProperties) (m : Mod Q A) (H : Subgroup Γ) (a : A) (hC : a ∈ m.C H)
    (n : ℕ) (hn : m.u * a = (n : ℂ) • m.u) : ∃ ω ∈ m.C H, m.u * ω = m.u ∧
    ∀ g, cj g H = H → ∀ κ ∈ m.C H, m.u * κ = m.u → m.act g a = κ * a → m.act g ω = κ ^ n * ω := by
  obtain ⟨k, _, π, hk, uπ, r⟩ := hC
  have hF := f_le hl hk
  have hnr : π.rk = n := (a_rk ha m hk π a n r).1 hn
  obtain ⟨ω, uω, hω⟩ := ((hU k).2.2.2.1 π uπ).2.2.2
  obtain ⟨b, hb, ub, rb⟩ := hecke_mem hA hU hl ha m hk ω uω
  refine ⟨b, hb, ub, ?_⟩
  rintro g hg κ ⟨k2, _, π2, h2, u2, r2⟩ uκ e
  obtain rfl := uniq hl h2 hk
  have h1 : π2.rk = 1 := (a_rk ha m hk π2 κ 1 r2).1 (by simpa using uκ)
  obtain ⟨χ, rfl⟩ := (hU k).2.2.1 π2 h1
  have rκ := m.cong r2 (sing hA hU hF χ)
  obtain ⟨s, rfl⟩ := Q.surj g
  have cjk : CjK s k k := ((flk hl hk).2.2.2.2.2.1 s k).1 (by rw [hg]; exact hk)
  obtain ⟨σ, hσ, hσt⟩ := (hR F k k hF (satI {π})).2 s.1 s.2 cjk
  obtain ⟨σ', hσ', hσt'⟩ := (hR F k k hF (fun v => {val ω v})).2 s.1 s.2 cjk
  obtain rfl : σ = σ' := RingEquiv.ext fun x => Subtype.ext ((hσ x).trans (hσ' x).symm)
  obtain ⟨T, nT, eT⟩ : ∃ T : AutomorphicTensorProduct.Pl k → Multiset ℂ, EventuallyNonzeroParameters T ∧ ∀ᶠ v in cofinite, T (below σ.toRingHom v) = satI {π} v :=
    ⟨_, nz hU _, ((hU k).2.2.2.2.2 σ π).2⟩
  have e1 := hσt T eT
  have ra : m.Rep (m.act (Q.q s) a) (cjF s (tf k {π})) := m.r_act s r
  have rb2 : m.Rep (κ * a) (multisetTrace k fun v => tens {val χ v} (satI {π} v)) := by
    rw [multisetTrace_tens hA hF]; exact m.mul rκ r
  rw [e] at ra
  have e2 : AgreeAtAlmostAllPrimes F (cjF s (tf k {π})) (multisetTrace k fun v => tens {val χ v} (satI {π} v)) := (m.ext ra rb2).1 rfl
  have n2 : EventuallyNonzeroParameters fun v => tens {val χ v} (satI {π} v) := by
    filter_upwards [nz hU {π}] with v h0 hm
    rw [tens_s] at hm
    obtain ⟨x, hx, e⟩ := Multiset.mem_map.1 hm
    rcases mul_eq_zero.1 e with h | h
    · exact val_ne χ v h
    · exact h0 (h ▸ hx)
  have e3 := t_inj hA hF _ _ nT n2 (ae_trans hA hF e1 e2)
  have e4 : ∀ᶠ w in cofinite, (T w).prod = val χ w ^ n * val ω w := by
    filter_upwards [e3, hω, ((hU k).1 {π}).2.1] with w a1 a2 a3
    have a4 : (satI {π} w).card = n := by rw [a3, ← hnr]; simp [rank]
    rw [a1, tens_s, Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate, a4, Multiset.map_id', a2]
  have e5 : ∀ᶠ v in cofinite, val ω v = val χ (below σ.toRingHom v) ^ n * val ω (below σ.toRingHom v) := by
    filter_upwards [eventually_cofinite_below σ e4, eT, hω] with v a1 a2 a3
    rw [a2, ← a3] at a1
    exact a1
  have e6 := hσt' (fun w => {val χ w ^ n * val ω w}) (by
    filter_upwards [e5] with v a
    rw [← a])
  have ra2 := m.r_act s rb
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by
    have h3 : 0 < n := hnr ▸ π.2
    omega⟩
  have rp := rep_pow hA m hF rκ j
  have rm : m.Rep (κ ^ (j + 1) * b) (multisetTrace k fun w => {val χ w ^ (j + 1) * val ω w}) := by
    have := m.mul rp rb
    rw [← multisetTrace_tens hA hF] at this
    simpa only [tens_singleton_singleton] using this
  exact (m.ext ra2 rm).2 (ae_symm hA hF e6)
end cen
end TraceFunctionAlmostEqual
end NonSolubleDescent
end
end
section
open NumberField Filter
open scoped Classical Pointwise
set_option linter.unusedVariables false
noncomputable section
namespace NonSolubleDescent
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory hiding Mat
open CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
namespace TraceFunctionModel
section ae
variable {F : Fld} {Θ Θ' Ψ Ψ' Φ : Fn}
theorem off_l {B B' : Finset ℕ} {P : Ideal Zb} (h : Off (B ∪ B') P) : Off B P :=
  fun p hp => h p (Finset.mem_union_left _ hp)
theorem off_r {B B' : Finset ℕ} {P : Ideal Zb} (h : Off (B ∪ B') P) : Off B' P :=
  fun p hp => h p (Finset.mem_union_right _ hp)
theorem ae_refl (Θ : Fn) : AgreeAtAlmostAllPrimes F Θ Θ := ⟨∅, fun _ _ _ _ _ => rfl⟩
theorem ae_symm (h : AgreeAtAlmostAllPrimes F Θ Θ') : AgreeAtAlmostAllPrimes F Θ' Θ := by
  obtain ⟨B, h⟩ := h
  exact ⟨B, fun P hP hO g hg => (h P hP hO g hg).symm⟩
theorem ae_trans (h : AgreeAtAlmostAllPrimes F Θ Θ') (h' : AgreeAtAlmostAllPrimes F Θ' Φ) : AgreeAtAlmostAllPrimes F Θ Φ := by
  obtain ⟨B, h⟩ := h
  obtain ⟨B', h'⟩ := h'
  exact ⟨B ∪ B', fun P hP hO g hg => (h P hP (off_l hO) g hg).trans (h' P hP (off_r hO) g hg)⟩
theorem ae_add (h : AgreeAtAlmostAllPrimes F Θ Θ') (h' : AgreeAtAlmostAllPrimes F Ψ Ψ') : AgreeAtAlmostAllPrimes F (Θ + Ψ) (Θ' + Ψ') := by
  obtain ⟨B, h⟩ := h
  obtain ⟨B', h'⟩ := h'
  refine ⟨B ∪ B', fun P hP hO g hg => ?_⟩
  simp only [Pi.add_apply, h P hP (off_l hO) g hg, h' P hP (off_r hO) g hg]
theorem ae_mul (h : AgreeAtAlmostAllPrimes F Θ Θ') (h' : AgreeAtAlmostAllPrimes F Ψ Ψ') : AgreeAtAlmostAllPrimes F (Θ * Ψ) (Θ' * Ψ') := by
  obtain ⟨B, h⟩ := h
  obtain ⟨B', h'⟩ := h'
  refine ⟨B ∪ B', fun P hP hO g hg => ?_⟩
  simp only [Pi.mul_apply, h P hP (off_l hO) g hg, h' P hP (off_r hO) g hg]
theorem ae_sub : AgreeAtAlmostAllPrimes F (Θ - Θ') 0 ↔ AgreeAtAlmostAllPrimes F Θ Θ' := by
  constructor
  · rintro ⟨B, h⟩
    exact ⟨B, fun P hP hO g hg => sub_eq_zero.1 (h P hP hO g hg)⟩
  · rintro ⟨B, h⟩
    exact ⟨B, fun P hP hO g hg => sub_eq_zero.2 (h P hP hO g hg)⟩
end ae
theorem conjFn_one (Θ : Fn) : cjF 1 Θ = Θ := by
  funext P g; simp [cjF]
theorem conjFn_mul_eq_conjFn_conjFn (s t : G) (Θ : Fn) : cjF (s * t) Θ = cjF s (cjF t Θ) := by
  funext P g; simp [cjF, mul_smul, mul_assoc]
theorem cjF_stF_comm (s : G) (Θ : Fn) : cjF s (stF Θ) = stF (cjF s Θ) := by
  funext P g; simp [cjF, stF, mul_assoc]
theorem conjFn_unitFn_eq (s : G) : cjF s uF = uF := by
  funext P g; simp only [cjF, uF]
  have : s⁻¹ * g * s = 1 ↔ g = 1 := by
    constructor
    · intro h
      have : g = s * (s⁻¹ * g * s) * s⁻¹ := by group
      rw [this, h]; group
    · rintro rfl; group
  simp [this]
def cjH (s : G) : Fn →ₐ[ℂ] Fn where
  toFun := cjF s
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl
def stH : Fn →ₐ[ℂ] Fn where
  toFun := stF
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl
def R (F M : Fld) : Subalgebra ℂ Fn where
  carrier := {Θ | ∀ s ∈ Gal M, AgreeAtAlmostAllPrimes F (cjF s Θ) Θ}
  mul_mem' ha hb s hs := ae_mul (ha s hs) (hb s hs)
  add_mem' ha hb s hs := ae_add (ha s hs) (hb s hs)
  algebraMap_mem' c s hs := ae_refl _
theorem mem_R {F M : Fld} {Θ : Fn} : Θ ∈ R F M ↔ ∀ s ∈ Gal M, AgreeAtAlmostAllPrimes F (cjF s Θ) Θ := Iff.rfl
def I (F M : Fld) : Ideal (R F M) where
  carrier := {Θ | AgreeAtAlmostAllPrimes F Θ.1 0}
  add_mem' {a b} ha hb := by
    have := ae_add ha hb
    simpa using this
  zero_mem' := ae_refl _
  smul_mem' c x hx := by
    have := ae_mul (ae_refl c.1) hx
    simpa using this
abbrev AA (F M : Fld) : Type := R F M ⧸ I F M
def kk (F M : Fld) : R F M →ₐ[ℂ] AA F M := Ideal.Quotient.mkₐ ℂ (I F M)
theorem kk_surjective (F M : Fld) : Function.Surjective (kk F M) := Ideal.Quotient.mkₐ_surjective ℂ (I F M)
section
variable {F M : Fld}
theorem class_eq_iff_agreeAtAlmostAllPrimes {a b : R F M} : kk F M a = kk F M b ↔ AgreeAtAlmostAllPrimes F a.1 b.1 := by
  show Ideal.Quotient.mk _ a = Ideal.Quotient.mk _ b ↔ _
  rw [Ideal.Quotient.eq]
  exact ae_sub
def rs (φ : Fn →ₐ[ℂ] Fn) (hR : ∀ Θ ∈ R F M, φ Θ ∈ R F M) : R F M →ₐ[ℂ] R F M :=
  (φ.comp (R F M).val).codRestrict (R F M) fun x => hR _ x.2
def lf (φ : Fn →ₐ[ℂ] Fn) (hR : ∀ Θ ∈ R F M, φ Θ ∈ R F M)
    (hA : ∀ Θ Θ', AgreeAtAlmostAllPrimes F Θ Θ' → AgreeAtAlmostAllPrimes F (φ Θ) (φ Θ')) : AA F M →ₐ[ℂ] AA F M :=
  Ideal.Quotient.liftₐ (I F M) ((kk F M).comp (rs φ hR)) fun a ha => by
    have h0 : AgreeAtAlmostAllPrimes F a.1 0 := ha
    have h1 : AgreeAtAlmostAllPrimes F (φ a.1) 0 := by simpa using hA _ _ h0
    exact Ideal.Quotient.eq_zero_iff_mem.2 h1
theorem lf_apply_kk (φ : Fn →ₐ[ℂ] Fn) (hR : ∀ Θ ∈ R F M, φ Θ ∈ R F M)
    (hA : ∀ Θ Θ', AgreeAtAlmostAllPrimes F Θ Θ' → AgreeAtAlmostAllPrimes F (φ Θ) (φ Θ')) {Θ : Fn} (h : Θ ∈ R F M) :
    lf φ hR hA (kk F M ⟨Θ, h⟩) = kk F M ⟨φ Θ, hR Θ h⟩ := rfl
def IsRepresentedBy₂ (a : AA F M) (Θ : Fn) : Prop := ∃ h : Θ ∈ R F M, kk F M ⟨Θ, h⟩ = a
end
section
variable {F M : Fld} {Γ : Type} [Group Γ] (Q : Quo F M Γ)
  (hc : ∀ s ∈ Gal F, ∀ Θ Θ', AgreeAtAlmostAllPrimes F Θ Θ' → AgreeAtAlmostAllPrimes F (cjF s Θ) (cjF s Θ'))
  (hs : ∀ Θ Θ', AgreeAtAlmostAllPrimes F Θ Θ' → AgreeAtAlmostAllPrimes F (stF Θ) (stF Θ'))
include Q in
theorem gal_le : Gal M ≤ Gal F := IntermediateField.fixingSubgroup_antitone Q.le
include Q in
theorem nrm {s t : G} (hs : s ∈ Gal F) (ht : t ∈ Gal M) : s⁻¹ * t * s ∈ Gal M := by
  have h1 := gal_le Q ht
  have h2 : (⟨s⁻¹ * t * s, (Gal F).mul_mem ((Gal F).mul_mem ((Gal F).inv_mem hs) h1) hs⟩ : Gal F)
      = (⟨s, hs⟩ : Gal F)⁻¹ * ⟨t, h1⟩ * ⟨s, hs⟩ := rfl
  have h3 := (Q.ker ⟨t, h1⟩).2 ht
  have := (Q.ker ⟨s⁻¹ * t * s, (Gal F).mul_mem ((Gal F).mul_mem ((Gal F).inv_mem hs) h1) hs⟩).1
    (by rw [h2, map_mul, map_mul, h3]; simp)
  exact this
include Q hc in
theorem cjH_mem_R {s : G} (h : s ∈ Gal F) : ∀ Θ ∈ R F M, cjH s Θ ∈ R F M := by
  intro Θ hΘ t ht
  have e : cjF t (cjF s Θ) = cjF s (cjF (s⁻¹ * t * s) Θ) := by
    rw [← conjFn_mul_eq_conjFn_conjFn, ← conjFn_mul_eq_conjFn_conjFn]; congr 1; group
  show AgreeAtAlmostAllPrimes F (cjF t (cjF s Θ)) (cjF s Θ)
  rw [e]
  exact hc s h _ _ (hΘ _ (nrm Q h ht))
def aG (s : Gal F) : AA F M →ₐ[ℂ] AA F M := lf (cjH s.1) (cjH_mem_R Q hc s.2) (hc s.1 s.2)
def aM : Gal F →* (AA F M →ₐ[ℂ] AA F M) where
  toFun := aG Q hc
  map_one' := by
    refine AlgHom.ext fun x => ?_
    obtain ⟨⟨Θ, h⟩, rfl⟩ := kk_surjective F M x
    refine (lf_apply_kk _ _ _ h).trans (congrArg _ (Subtype.ext (conjFn_one Θ)))
  map_mul' s t := by
    refine AlgHom.ext fun x => ?_
    obtain ⟨⟨Θ, h⟩, rfl⟩ := kk_surjective F M x
    have e : (aG Q hc s * aG Q hc t) (kk F M ⟨Θ, h⟩) =
        kk F M ⟨cjF s.1 (cjF t.1 Θ), cjH_mem_R Q hc s.2 _ (cjH_mem_R Q hc t.2 _ h)⟩ := rfl
    rw [e]
    exact (lf_apply_kk _ _ _ h).trans (congrArg _ (Subtype.ext (conjFn_mul_eq_conjFn_conjFn s.1 t.1 Θ)))
def aE : Gal F →* (AA F M ≃ₐ[ℂ] AA F M) :=
  (AlgEquiv.algHomUnitsEquiv ℂ (AA F M)).toMonoidHom.comp (aM Q hc).toHomUnits
theorem actionEquiv_apply (s : Gal F) (x : AA F M) : aE Q hc s x = aG Q hc s x := rfl
theorem quotient_ker_le_action_ker : Q.q.ker ≤ (aE Q hc).ker := by
  intro s hs
  have hm : (s : G) ∈ Gal M := (Q.ker s).1 hs
  refine (MonoidHom.mem_ker).2 (AlgEquiv.ext fun x => ?_)
  obtain ⟨⟨Θ, h⟩, rfl⟩ := kk_surjective F M x
  rw [actionEquiv_apply]
  exact (lf_apply_kk _ _ _ h).trans (class_eq_iff_agreeAtAlmostAllPrimes.2 (h _ hm))
def act : Γ →* (AA F M ≃ₐ[ℂ] AA F M) :=
  Q.q.liftOfRightInverse (Function.surjInv Q.surj) (Function.rightInverse_surjInv Q.surj) ⟨aE Q hc, quotient_ker_le_action_ker Q hc⟩
theorem act_q (s : Gal F) (x : AA F M) : act Q hc (Q.q s) x = aG Q hc s x := by
  have := MonoidHom.liftOfRightInverse_comp_apply Q.q (Function.surjInv Q.surj)
    (Function.rightInverse_surjInv Q.surj) ⟨aE Q hc, quotient_ker_le_action_ker Q hc⟩ s
  exact DFunLike.congr_fun this x
def clF (f : Γ → ℂ) : Fn := exF fun g : Gal F => f (Q.q g)
theorem conjFn_classFn (f : Γ → ℂ) {s : G} (h : s ∈ Gal M) : cjF s (clF Q f) = clF Q f := by
  have hF := gal_le Q h
  have q1 := (Q.ker ⟨s, hF⟩).2 h
  funext P g
  simp only [cjF, clF, exF, subgroupExtendByZero₃]
  by_cases hg : g ∈ Gal F
  · have h2 : s⁻¹ * g * s ∈ Gal F := (Gal F).mul_mem ((Gal F).mul_mem ((Gal F).inv_mem hF) hg) hF
    rw [dif_pos h2, dif_pos hg]
    have h3 : (⟨s⁻¹ * g * s, h2⟩ : Gal F) = (⟨s, hF⟩ : Gal F)⁻¹ * ⟨g, hg⟩ * ⟨s, hF⟩ := rfl
    rw [h3, map_mul, map_mul, map_inv, q1]; simp
  · have h2 : s⁻¹ * g * s ∉ Gal F := fun h2 => hg (by
      have := (Gal F).mul_mem ((Gal F).mul_mem hF h2) ((Gal F).inv_mem hF)
      have e : s * (s⁻¹ * g * s) * s⁻¹ = g := by group
      rwa [e] at this)
    rw [dif_neg h2, dif_neg hg]
theorem classFn_mem_ring (f : Γ → ℂ) : clF Q f ∈ R F M := fun s h => by
  rw [conjFn_classFn Q f h]; exact ae_refl _
theorem classFn_add (f f' : Γ → ℂ) : clF Q (f + f') = clF Q f + clF Q f' := by
  funext P g
  simp only [clF, exF, subgroupExtendByZero₃, Pi.add_apply]
  split_ifs <;> simp
theorem classFn_smul (c : ℂ) (f : Γ → ℂ) : clF Q (c • f) = c • clF Q f := by
  funext P g
  simp only [clF, exF, subgroupExtendByZero₃, Pi.smul_apply]
  split_ifs <;> simp
theorem classFn_mul₂ (f f' : Γ → ℂ) : clF Q (f * f') = clF Q f * clF Q f' := by
  funext P g
  simp only [clF, exF, subgroupExtendByZero₃, Pi.mul_apply]
  split_ifs <;> simp
theorem classFn_one_agreeAtAlmostAllPrimes : AgreeAtAlmostAllPrimes F (clF Q (1 : Γ → ℂ)) 1 := by
  refine ⟨∅, fun P hP hO g hg => ?_⟩
  have h : WW F P ≤ Gal F := (Subgroup.closure_le _).2 fun φ hφ => hφ.1
  simp [clF, exF, subgroupExtendByZero₃, h hg]
def clL : (Γ → ℂ) →ₗ[ℂ] AA F M where
  toFun f := kk F M ⟨clF Q f, classFn_mem_ring Q f⟩
  map_add' f f' := by
    rw [← map_add]; exact congrArg _ (Subtype.ext (classFn_add Q f f'))
  map_smul' c f := by
    rw [RingHom.id_apply, ← map_smul]; exact congrArg _ (Subtype.ext (classFn_smul Q c f))
def cl : (Γ → ℂ) →ₐ[ℂ] AA F M :=
  AlgHom.ofLinearMap (clL Q)
    (by
      rw [← map_one (kk F M)]
      exact class_eq_iff_agreeAtAlmostAllPrimes.2 (classFn_one_agreeAtAlmostAllPrimes Q))
    (fun f f' => by
      show kk F M _ = kk F M _ * kk F M _
      rw [← map_mul]; exact congrArg _ (Subtype.ext (classFn_mul₂ Q f f')))
include hs in
theorem st_R : ∀ Θ ∈ R F M, stH Θ ∈ R F M := by
  intro Θ hΘ t ht
  show AgreeAtAlmostAllPrimes F (cjF t (stF Θ)) (stF Θ)
  rw [cjF_stF_comm]
  exact hs _ _ (hΘ t ht)
theorem u_R : uF ∈ R F M := fun s _ => by rw [conjFn_unitFn_eq]; exact ae_refl _
def mod : Mod Q (AA F M) where
  act := act Q hc
  cl := cl Q
  st := lf stH (st_R hs) hs
  u := kk F M ⟨uF, u_R⟩
  Rep := IsRepresentedBy₂
  ex a := by
    obtain ⟨⟨Θ, h⟩, rfl⟩ := kk_surjective F M a
    exact ⟨Θ, h, rfl⟩
  ext := by
    rintro _ _ Θ Θ' ⟨h, rfl⟩ ⟨h', rfl⟩
    exact class_eq_iff_agreeAtAlmostAllPrimes
  cong := by
    rintro _ Θ Θ' ⟨h, rfl⟩ e
    refine ⟨fun s hs' => ae_trans (ae_symm (hc s (gal_le Q hs') _ _ e)) (ae_trans (h s hs') e), ?_⟩
    exact class_eq_iff_agreeAtAlmostAllPrimes.2 (ae_symm e)
  mk' Θ h := ⟨_, h, rfl⟩
  zero := ⟨(R F M).zero_mem, map_zero (kk F M)⟩
  add := by
    rintro _ _ Θ Θ' ⟨h, rfl⟩ ⟨h', rfl⟩
    exact ⟨(R F M).add_mem h h', map_add (kk F M) ⟨Θ, h⟩ ⟨Θ', h'⟩⟩
  mul := by
    rintro _ _ Θ Θ' ⟨h, rfl⟩ ⟨h', rfl⟩
    exact ⟨(R F M).mul_mem h h', map_mul (kk F M) ⟨Θ, h⟩ ⟨Θ', h'⟩⟩
  smul := by
    rintro _ Θ c ⟨h, rfl⟩
    exact ⟨(R F M).smul_mem h c, map_smul (kk F M) c ⟨Θ, h⟩⟩
  r_act := by
    rintro _ Θ s ⟨h, rfl⟩
    exact ⟨cjH_mem_R Q hc s.2 Θ h, ((act_q Q hc s _).trans (lf_apply_kk _ _ _ h)).symm⟩
  r_cl f := ⟨classFn_mem_ring Q f, rfl⟩
  r_st := by
    rintro _ Θ ⟨h, rfl⟩
    exact ⟨st_R hs Θ h, (lf_apply_kk stH (st_R hs) hs h).symm⟩
  r_u := ⟨u_R, rfl⟩
end
end TraceFunctionModel
theorem modEx (hF : FsA) : ModEx := by
  intro F M _ _ Γ _ _ Q
  obtain ⟨-, -, hc, hs, -⟩ := hF F F le_rfl
  exact ⟨TraceFunctionModel.AA F M, inferInstance, inferInstance, ⟨TraceFunctionModel.mod Q hc hs⟩⟩
end NonSolubleDescent
end
end
section
open NumberField Filter
open scoped Classical Pointwise
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace NonSolubleDescent
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory hiding Mat
open CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
namespace LiftedIrreducibleTraces

theorem lft {P R T : Type} [Group P] [Group R] [Monoid T] (q : P →* R) (hs : Function.Surjective q) (θ : P →* T)
    (h : ∀ x, q x = 1 → θ x = 1) : ∃ θ' : R →* T, ∀ x, θ' (q x) = θ x := by
  have e : ∀ x y, q x = q y → θ x = θ y := fun x y hxy => by
    have h1 : q (y⁻¹ * x) = 1 := by rw [map_mul, map_inv, hxy, inv_mul_cancel]
    calc θ x = θ (y * (y⁻¹ * x)) := by rw [mul_inv_cancel_left]
      _ = θ y := by rw [map_mul, h _ h1, mul_one]
  choose r hr using hs
  refine ⟨{toFun := fun g => θ (r g), map_one' := ?_, map_mul' := ?_}, fun x => ?_⟩
  · show θ (r 1) = 1
    rw [← map_one θ]
    exact e _ _ (by rw [hr, map_one])
  · intro a b
    show θ (r (a * b)) = θ (r a) * θ (r b)
    rw [← map_mul]
    exact e _ _ (by rw [hr, map_mul, hr, hr])
  · exact e _ _ (hr _)

theorem irr_comp {P R : Type} [Group P] [Group R] {n : ℕ} (q : P →* R) (hs : Function.Surjective q) (ρ : R →* Mat n) :
    Irr (ρ.comp q) ↔ Irr ρ := by
  constructor
  · rintro ⟨h, hv⟩
    exact ⟨h, fun V hV => hv V fun g v hv' => hV (q g) v hv'⟩
  · rintro ⟨h, hv⟩
    refine ⟨h, fun V hV => hv V fun g v hv' => ?_⟩
    obtain ⟨x, rfl⟩ := hs g
    exact hV x v hv'

theorem conjFn_extend_trace₂ {k : Fld} {n : ℕ} (θ : Gal k →* Mat n) {s : G} (hs : s ∈ Gal k) :
    cjF s (exF fun g : Gal k => (θ g).trace) = exF fun g : Gal k => (θ g).trace := by
  funext P g
  simp only [cjF, exF]
  by_cases h : g ∈ Gal k
  · have h' : s⁻¹ * g * s ∈ Gal k := mul_mem (mul_mem (inv_mem hs) h) hs
    rw [TraceFunctionCharacters.e0m _ h', TraceFunctionCharacters.e0m _ h]
    have e : (⟨_, h'⟩ : Gal k) = (⟨s, hs⟩ : Gal k)⁻¹ * ⟨g, h⟩ * ⟨s, hs⟩ := rfl
    rw [e, map_mul, map_mul, Matrix.trace_mul_comm, ← mul_assoc, ← map_mul, mul_inv_cancel, map_one, one_mul]
  · have h' : s⁻¹ * g * s ∉ Gal k := fun c => h (by
      have := mul_mem (mul_mem hs c) (inv_mem hs)
      simpa [mul_assoc] using this)
    rw [TraceFunctionCharacters.e0n _ h', TraceFunctionCharacters.e0n _ h]

theorem conjFn_map_mul (s : G) (Θ Θ' : Fn) : cjF s (Θ * Θ') = cjF s Θ * cjF s Θ' := rfl

section
variable {F M : Fld} [NumberField F] [NumberField M] {Γ : Type} [Group Γ] {Q : Quo F M Γ}

def qk {k : Fld} (hle : Gal k ≤ Gal F) {H : Subgroup Γ} (hk : Q.IsFixedFieldOf₂ H k) : Gal k →* H :=
  (Q.q.comp (Subgroup.inclusion hle)).codRestrict H fun g => by
    obtain ⟨h, h2⟩ := (hk g).1 g.2
    exact h2

variable {k : Fld} (hle : Gal k ≤ Gal F) {H : Subgroup Γ} (hk : Q.IsFixedFieldOf₂ H k)

theorem coe_qk_eq_q (g : Gal k) : (qk hle hk g : Γ) = Q.q ⟨g, hle g.2⟩ := rfl

theorem qk_surjective : Function.Surjective (qk hle hk) := by
  rintro ⟨x, hx⟩
  obtain ⟨s, rfl⟩ := Q.surj x
  exact ⟨⟨s, (hk s).2 ⟨s.2, hx⟩⟩, Subtype.ext rfl⟩

theorem qk_eq_one_iff_mem_Gal (g : Gal k) : qk hle hk g = 1 ↔ (g : G) ∈ Gal M := by
  rw [Subtype.ext_iff]
  exact Q.ker _

theorem finiteLevel_comp_quotient {T : Type} [Monoid T] (ρ : H →* T) : SolubleTowers.HasFiniteLevel₅ (ρ.comp (qk hle hk)) :=
  ⟨M, inferInstance, fun g hg => by
    rw [MonoidHom.comp_apply, (qk_eq_one_iff_mem_Gal hle hk g).2 hg, map_one]⟩

theorem ex_e0 (f : H → ℂ) :
    (exF fun x : Gal F => e0 H f (Q.q x)) = exF fun g : Gal k => f (qk hle hk g) := by
  funext P g
  simp only [exF]
  by_cases h : g ∈ Gal F
  · rw [TraceFunctionCharacters.e0m _ h]
    by_cases h2 : Q.q ⟨g, h⟩ ∈ H
    · have h3 : g ∈ Gal k := (hk g).2 ⟨h, h2⟩
      rw [TraceFunctionCharacters.e0m _ h3]
      simp only [e0, dif_pos h2]
      rfl
    · have h3 : g ∉ Gal k := fun c => h2 ((hk g).1 c).choose_spec
      rw [TraceFunctionCharacters.e0n _ h3]
      simp only [e0, dif_neg h2]
  · have h3 : g ∉ Gal k := fun c => h (hle c)
    rw [TraceFunctionCharacters.e0n _ h, TraceFunctionCharacters.e0n _ h3]

theorem extend_extendChar_eq_of_comp_eq (ψ : H →* ℂˣ) (χ : Gal k →* ℂˣ) (e : ∀ x, ψ (qk hle hk x) = χ x) :
    (exF fun x : Gal F => ec H ψ (Q.q x)) = exF fun g : Gal k => ((χ g : ℂˣ) : ℂ) := by
  have := ex_e0 hle hk fun x => ((ψ x : ℂˣ) : ℂ)
  simp only [e] at this
  exact this

theorem ex_tr {n : ℕ} (ρ : H →* Mat n) :
    (exF fun x : Gal F => trF H ρ (Q.q x)) = exF fun g : Gal k => ((ρ.comp (qk hle hk)) g).trace :=
  ex_e0 hle hk fun x => (ρ x).trace

theorem sc_iff {F' K : Fld} (hN : Gal F' ≤ Gal F) (hK : Gal K ≤ Gal F) (hNK : Gal F' ≤ Gal K) {N H : Subgroup Γ}
    (iN : Q.IsFixedFieldOf₂ N F') (iH : Q.IsFixedFieldOf₂ H K) {χ : Gal F' →* ℂˣ} {χb : N →* ℂˣ} (e1 : ∀ x, χb (qk hN iN x) = χ x) {n : ℕ}
    {θ : Gal K →* Mat n} {ρ : H →* Mat n} (e2 : ∀ y, ρ (qk hK iH y) = θ y) : ScG θ χ⁻¹ ↔ IsScalarCharacterOn ρ χb⁻¹ := by
  constructor
  · intro h x y hxy
    obtain ⟨s, rfl⟩ := qk_surjective hN iN x
    have hy : y = qk hK iH ⟨s, hNK s.2⟩ := Subtype.ext hxy
    rw [hy, e2, h s ⟨s, hNK s.2⟩ rfl, MonoidHom.inv_apply, MonoidHom.inv_apply, e1]
  · intro h x y hxy
    have hq : (qk hK iH y : Γ) = qk hN iN x := congrArg Q.q (Subtype.ext hxy)
    rw [← e2, h _ _ hq, MonoidHom.inv_apply, MonoidHom.inv_apply, e1]

theorem rep_sum {A : Type} [CommRing A] [Algebra ℂ A] (m : Mod Q A) {I : Type} (s : Finset I) (f : I → A) (g : I → Fn)
    (h : ∀ i, m.Rep (f i) (g i)) : m.Rep (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  induction s using Finset.induction_on with
  | empty => simpa using m.zero
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha]; exact m.add (h a) ih

theorem rep_i [Fintype Γ] (hl : Fl) {A : Type} [CommRing A] [Algebra ℂ A] (m : Mod Q A) {N : Subgroup Γ} (D : Dat Γ N A)
    (e1 : D.act = m.act) {K : Fld} [NumberField K] {H : Subgroup Γ} (iH : Q.IsFixedFieldOf₂ H K) {x : A} {Θ : Fn} (hx : m.Rep x Θ)
    (inv : ∀ s ∈ Gal K, cjF s Θ = Θ) : m.Rep (D.i ⊤ H x) (inducedWeilFunction F K Θ) := by
  obtain ⟨-, -, iT, -, -, -, L⟩ := hl.2.2.2.2 F M Γ Q
  let r : (⊤ : Subgroup Γ) → Gal F := fun h => Classical.choose (Q.surj h)
  have hr : ∀ h, Q.q (r h) = h := fun h => Classical.choose_spec (Q.surj h)
  have LT := (L ⊤ F iT).2.2.2.2.2.2.2 H K Θ le_top iH inv r hr
  rw [← LT, Dat.i]
  refine m.smul _ ?_
  have e : ∑ h : (⊤ : Subgroup Γ), D.act h x = ∑ h : (⊤ : Subgroup Γ), m.act (Q.q (r h)) x := by
    simp only [hr, e1]
  rw [e]
  exact rep_sum m _ _ _ fun h => m.r_act (r h) hx

theorem exists_unitary_cuspForm_of_mem_top [Fintype Γ] (hl : Fl) {A : Type} [CommRing A] [Algebra ℂ A] (m : Mod Q A) {a : A} (h : a ∈ m.C ⊤) :
    ∃ π : CF F, π.f.Unitary ∧ m.Rep a (tf F {π}) := by
  obtain ⟨k, nk, π, ik, uπ, rπ⟩ := h
  obtain ⟨-, -, iT, -, -, -, L⟩ := hl.2.2.2.2 F M Γ Q
  obtain rfl := (L ⊤ F iT).2.2.1 k ik
  exact ⟨π, uπ, rπ⟩
end

theorem extendChar_apply_one {Γ : Type} [Group Γ] (H : Subgroup Γ) (ψ : H →* ℂˣ) : ec H ψ 1 = 1 := by
  have : (⟨1, one_mem H⟩ : H) = 1 := rfl
  simp only [ec, e0, dif_pos (one_mem H), this, map_one, Units.val_one]

theorem ind_one {Γ : Type} [Group Γ] (H : Subgroup Γ) : subgroupIndicator₂ H 1 = 1 := by
  simp [subgroupIndicator₂, one_mem]

theorem tr_mem {Γ : Type} [Group Γ] (H : Subgroup Γ) {n : ℕ} (ρ : H →* Mat n) (x : H) : trF H ρ x = (ρ x).trace := by
  simp only [trF, e0, dif_pos x.2]

theorem tr_one {Γ : Type} [Group Γ] (H : Subgroup Γ) {n : ℕ} (ρ : H →* Mat n) : trF H ρ 1 = n := by
  have := tr_mem H ρ 1
  rw [map_one, Matrix.trace_one] at this
  simpa using this
end LiftedIrreducibleTraces
end NonSolubleDescent
end
end
section
open NumberField Filter
open scoped Classical Pointwise
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace NonSolubleDescent
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory hiding Mat
open CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
open LiftedIrreducibleTraces in
theorem cuspFormFibres_holds (hF : FormalFibres) (hB : Bas) (hi : Inst) (hm : ModEx) (hA : FsA) (hU : AuA) (hl : Fl) : CuspFormFibres := by
  intro F K F' _ _ _ π' π₀ χ hFK hKF' go tr uπ' uπ₀ stab flχ invχ hAe
  have hFF' : F ≤ F' := hFK.trans hKF'
  obtain ⟨N₀, fd₀, hχ₀⟩ := flχ
  obtain ⟨M, nM, goM, leM⟩ := hl.2.2.2.1 F (F' ⊔ N₀) inferInstance
  have l1 : F' ≤ M := le_sup_left.trans leM
  have gM : Gal M ≤ Gal F' := (hl.1 _ _).1 l1
  have g0 : Gal M ≤ Gal N₀ := (hl.1 _ _).1 (le_sup_right.trans leM)
  have gNK : Gal F' ≤ Gal K := (hl.1 _ _).1 hKF'
  have gK : Gal K ≤ Gal F := (hl.1 _ _).1 hFK
  have gN : Gal F' ≤ Gal F := gNK.trans gK
  obtain ⟨Γ, _, _, ⟨Q⟩⟩ := hl.2.2.1 F M goM
  obtain ⟨A, _, _, ⟨m⟩⟩ := hm F M Γ Q
  obtain ⟨-, -, iT, -, -, exH, L⟩ := hl.2.2.2.2 F M Γ Q
  obtain ⟨N, iN⟩ := exH F' hFF' l1
  obtain ⟨H, iH⟩ := exH K hFK (hKF'.trans l1)
  have nN : N.Normal := (L N F' iN).2.2.2.1.1 go
  obtain ⟨D, e1, e2, e3, e4, e5⟩ := hi F M Γ Q A m N F' nN iN tr
  have hNH : N ≤ H := ((L H K iH).2.2.2.2.1 N F' iN).1.2 hKF'
  have hχM : ∀ x : Gal F', (x : G) ∈ Gal M → χ x = 1 := fun x hx => hχ₀ x (g0 hx)
  obtain ⟨χb, eχ⟩ := lft (qk gN iN) (qk_surjective gN iN) χ fun x hx => hχM x ((qk_eq_one_iff_mem_Gal gN iN x).1 hx)
  obtain ⟨a, ra⟩ : ∃ a, m.Rep a (tf F' {π'}) := TraceFunctionCharacters.ex_t m hA hFF' gM _
  obtain ⟨b, rb⟩ : ∃ b, m.Rep b (tf K {π₀}) := TraceFunctionCharacters.ex_t m hA hFK (gM.trans gNK) _
  have ma : a ∈ D.C N := by rw [e5]; exact ⟨F', _, π', iN, uπ', ra⟩
  have mb : b ∈ D.C H := by rw [e5]; exact ⟨K, _, π₀, iH, uπ₀, rb⟩
  have rχ : m.Rep (m.cl (ec N χb)) (exF fun g : Gal F' => ((χ g : ℂˣ) : ℂ)) :=
    extend_extendChar_eq_of_comp_eq gN iN χb χ eχ ▸ m.r_cl (ec N χb)
  have rN : m.Rep (m.cl (subgroupIndicator₂ N)) (inF F') := TraceFunctionCharacters.ind_ex iN ▸ m.r_cl (subgroupIndicator₂ N)
  have sN : D.cl (subgroupIndicator₂ N) * b = D.cl (ec N χb) * a := by
    rw [e2]
    exact (m.ext (m.mul rN rb) (m.mul rχ ra)).2 hAe
  have sa : ∀ g, D.act g a = a → g ∈ H := fun g hg => by
    obtain ⟨s, rfl⟩ := Q.surj g
    have r := m.r_act s ra
    rw [← e1, hg] at r
    obtain ⟨h', h2⟩ := (iH s).1 (stab s s.2 ((m.ext r ra).1 rfl))
    exact h2
  have iχ : ∀ g ∈ H, ∀ x y : N, (y : Γ) = g * x * g⁻¹ → χb y = χb x := fun g hg x y hxy => by
    obtain ⟨s, rfl⟩ := Q.surj g
    obtain ⟨x, rfl⟩ := qk_surjective gN iN x
    obtain ⟨y, rfl⟩ := qk_surjective gN iN y
    have hs : (s : G) ∈ Gal K := (iH s).2 ⟨s.2, hg⟩
    let z : Gal F' := ⟨s * x * (s : G)⁻¹, go.2 s s.2 x x.2⟩
    have hz : qk gN iN y = qk gN iN z := Subtype.ext (by
      rw [hxy, coe_qk_eq_q, coe_qk_eq_q, ← map_inv, ← map_mul, ← map_mul]
      rfl)
    rw [hz, eχ, eχ]
    exact invχ s hs x z rfl
  obtain ⟨I1, I2⟩ := hF Γ N A D H hNH a ma sa χb iχ b ⟨mb, sN⟩
  set qH := qk gK iH with hqH
  have sH : Function.Surjective qH := qk_surjective gK iH
  have key : ∀ n (θ : Gal K →* Mat n), ScG θ χ⁻¹ → ∃ ρ : H →* Mat n, ρ.comp qH = θ := fun n θ h => by
    obtain ⟨ρ, e⟩ := lft qH sH θ fun y hy => by
      have hyM := (qk_eq_one_iff_mem_Gal gK iH y).1 hy
      rw [h ⟨y, gM hyM⟩ y rfl, MonoidHom.inv_apply, hχM ⟨y, gM hyM⟩ hyM, inv_one, Units.val_one, one_smul]
    exact ⟨ρ, MonoidHom.ext e⟩
  have rt : ∀ n (ρ : H →* Mat n), m.Rep (D.i ⊤ H (D.cl (trF H ρ) * b)) (lift F π₀ (ρ.comp qH)) := fun n ρ => by
    have r1 : m.Rep (D.cl (trF H ρ) * b) (exF (fun g => ((ρ.comp qH) g).trace) * tf K {π₀}) := by
      rw [e2]
      exact m.mul (ex_tr gK iH ρ ▸ m.r_cl (trF H ρ)) rb
    refine rep_i hl m D e1 iH r1 fun s hs => ?_
    rw [conjFn_map_mul, conjFn_extend_trace₂ _ hs]
    exact congrArg _ (((hA F K hFK).2.2.2.2.2 (satI {π₀}) 0).2.2.2.2.2.1 s hs)
  have ub : D.u * b = (π'.rk : ℂ) • D.u := by
    calc D.u * b = D.u * (D.cl (subgroupIndicator₂ N) * b) := by rw [← mul_assoc, D.u_cl, ind_one, one_smul]
      _ = D.u * a := by rw [sN, ← mul_assoc, D.u_cl, extendChar_apply_one, one_smul]
      _ = (π'.rk : ℂ) • D.u := by rw [e4]; exact TraceFunctionCharacters.rk_u m hA hU hFF' π' ra
  have eπ₀ : π₀.rk = π'.rk := (TraceFunctionCharacters.rk_iff m hA hU hFK π₀ π'.rk rb).1 (by rw [← e4]; exact ub)
  refine ⟨fun n θ flθ irrθ scθ => ?_, fun π S uπ uS h => ?_⟩
  · obtain ⟨ρ, rfl⟩ := key n θ scθ
    have irρ := (irr_comp qH sH ρ).1 irrθ
    have scρ := (sc_iff gN gK gNK iN iH eχ (θ := ρ.comp qH) (ρ := ρ) fun _ => rfl).1 scθ
    obtain ⟨c1, c2⟩ := I1 n ρ irρ scρ
    rw [e5] at c1
    obtain ⟨π, uπ, rπ⟩ := exists_unitary_cuspForm_of_mem_top hl m c1
    refine ⟨⟨π, uπ, ?_, (m.ext rπ (rt n ρ)).1 rfl⟩, fun n' θ' flθ' irrθ' scθ' hae g => ?_⟩
    · have d1 : D.Dim (D.cl (trF H ρ) * b) ((n : ℂ) * π'.rk) := by
        show D.u * (D.cl (trF H ρ) * b) = _
        rw [← mul_assoc, D.u_cl, tr_one, smul_mul_assoc, ub, smul_smul]
      have d2 := (hB Γ N A D).2.2.2.2.1 ⊤ H _ _ le_top d1
      have ei : H.relIndex ⊤ = F.relfinrank K :=
        (((L ⊤ F iT).2.2.2.2.1 H K iH).2 le_top).trans (hl.2.1 F K hFK).2
      refine (TraceFunctionCharacters.rk_iff m hA hU le_rfl π _ rπ).1 ?_
      have d3 : D.u * D.i ⊤ H (D.cl (trF H ρ) * b) = _ := d2
      rw [e4, ei] at d3
      rw [d3]
      push_cast
      ring_nf
    · obtain ⟨ρ', rfl⟩ := key n' θ' scθ'
      have irρ' := (irr_comp qH sH ρ').1 irrθ'
      have scρ' := (sc_iff gN gK gNK iN iH eχ (θ := ρ'.comp qH) (ρ := ρ') fun _ => rfl).1 scθ'
      have := c2 n' ρ' irρ' scρ' ((m.ext (rt n ρ) (rt n' ρ')).2 hae)
      have e := congrFun this (qH g : Γ)
      rwa [tr_mem, tr_mem] at e
  · obtain ⟨c, rc⟩ : ∃ c, m.Rep c (tf F {π}) := TraceFunctionCharacters.ex_t m hA le_rfl (gM.trans gN) _
    obtain ⟨a', ra'⟩ : ∃ a', m.Rep a' (tf F' S) := TraceFunctionCharacters.ex_t m hA hFF' gM _
    have mc : c ∈ D.C ⊤ := by rw [e5]; exact ⟨F, _, π, iT, uπ, rc⟩
    have ca : a' ∈ AddSubmonoid.closure (D.C N) := by
      rw [e5]; exact TraceFunctionCharacters.mem_closure_of_unitary_isobaric m hA hFF' gM iN S uS a' ra'
    have er : D.r N c = a + a' := by
      have r2 := m.add ra ra'
      rw [← TraceFunctionCharacters.traceFn_add hA hFF'] at r2
      show D.cl (subgroupIndicator₂ N) * c = _
      rw [e2]
      exact (m.ext (m.mul rN rc) r2).2 h
    obtain ⟨S₂, -, -, hc⟩ := (hB Γ N A D).2.2.2.2.2.2.1 N a' ca
    have hip : D.ip N (D.r N c) a = 1 + S₂.count a := by
      have o := D.orth N a ma a ma
      rw [if_pos rfl] at o
      have c0 : (Nat.card N : ℚ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
      rw [← (hc a ma).1, er]
      simp only [Dat.ip, add_mul, map_add, add_div, o, div_self c0]
    have ne : D.ip N (D.r N c) a ≠ 0 := by
      rw [hip]; positivity
    obtain ⟨n, ρ, irρ, scρ, eρ⟩ := I2 c mc ne
    exact ⟨n, ρ.comp qH, finiteLevel_comp_quotient gK iH ρ, (irr_comp qH sH ρ).2 irρ,
      (sc_iff gN gK gNK iN iH eχ (θ := ρ.comp qH) (ρ := ρ) fun _ => rfl).2 scρ, (m.ext rc (rt n ρ)).1 eρ⟩
end NonSolubleDescent
end
end
section
open NumberField Filter
open scoped Classical Pointwise
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace NonSolubleDescent
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory hiding Mat
open CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
namespace TraceFunctionCharacters
section
variable {F M : Fld} [NumberField F] [NumberField M] {Γ : Type} [Group Γ] {Q : Quo F M Γ}
  {A : Type} [CommRing A] [Algebra ℂ A] (m : Mod Q A)

theorem cl_inj (hA : FsA) (hG : AuG) (hgo : GalOver F M) : Function.Injective m.cl := by
  intro f f' e
  have h0 : m.cl (f - f') = 0 := by rw [map_sub, e, sub_self]
  have r : m.Rep 0 (exF fun g : Gal F => (f - f') (Q.q g)) := h0 ▸ m.r_cl (f - f')
  have ae := (m.ext r m.zero).1 rfl
  have z := (hG F F le_rfl).2.2 M (fun g => (f - f') (Q.q g)) inferInstance hgo
    (fun g h hh => by rw [map_mul, (Q.ker h).2 hh, mul_one]) ae
  funext x
  obtain ⟨s, rfl⟩ := Q.surj x
  have := congrFun z s
  simpa [sub_eq_zero] using this

def chr {k : Fld} (hle : Gal k ≤ Gal F) {H : Subgroup Γ} (hk : Q.IsFixedFieldOf₂ H k) (ψ : H →* ℂˣ) : Gal k →* ℂˣ :=
  ψ.comp ((Q.q.comp (Subgroup.inclusion hle)).codRestrict H fun g => by
    obtain ⟨h, h2⟩ := (hk g).1 g.2
    exact h2)

theorem finiteLevel_pullbackChar {k : Fld} (hle : Gal k ≤ Gal F) {H : Subgroup Γ} (hk : Q.IsFixedFieldOf₂ H k) (ψ : H →* ℂˣ) : SolubleTowers.HasFiniteLevel₅ (chr hle hk ψ) := by
  refine ⟨M, inferInstance, fun g hg => ?_⟩
  have h1 : Q.q (Subgroup.inclusion hle g) = 1 := (Q.ker _).2 hg
  have h2 : (Q.q.comp (Subgroup.inclusion hle)).codRestrict H (fun g => by
      obtain ⟨h, h2⟩ := (hk g).1 g.2
      exact h2) g = 1 := Subtype.ext h1
  simp only [chr, MonoidHom.comp_apply]
  rw [h2, map_one]

theorem extend_extendChar_eq_pullbackChar {k : Fld} (hle : Gal k ≤ Gal F) {H : Subgroup Γ} (hk : Q.IsFixedFieldOf₂ H k) (ψ : H →* ℂˣ) :
    (exF fun x : Gal F => ec H ψ (Q.q x)) = exF fun g : Gal k => ((chr hle hk ψ g : ℂˣ) : ℂ) := by
  funext P g
  simp only [exF]
  by_cases h : g ∈ Gal F
  · rw [e0m _ h]
    by_cases h2 : Q.q ⟨g, h⟩ ∈ H
    · have h3 : g ∈ Gal k := (hk g).2 ⟨h, h2⟩
      rw [e0m _ h3]
      simp only [ec, e0, chr, dif_pos h2]
      rfl
    · have h3 : g ∉ Gal k := fun c => h2 ((hk g).1 c).choose_spec
      rw [e0n _ h3]
      simp only [ec, e0, dif_neg h2]
  · have h3 : g ∉ Gal k := fun c => h (hle c)
    rw [e0n _ h, e0n _ h3]

end
end TraceFunctionCharacters
theorem inA (hA : FsA) (hR : FsR) (hU : AuA) (hG : AuG) (hl : Fl) : ClassFunctionEmbeddingProperties := by
  intro F M _ _ Γ _ _ Q A _ _ m
  obtain ⟨hgo, -, -, -, hex, -, hall⟩ := hl.2.2.2.2 F M Γ Q
  have eqv := (hA F F le_rfl).1
  have hb : ∀ (H : Subgroup Γ) (k : Fld), Q.IsFixedFieldOf₂ H k → F ≤ k ∧ Gal M ≤ Gal k ∧ Gal k ≤ Gal F := fun H k hk =>
    ⟨(hall H k hk).1, (hl.1 k M).1 (hall H k hk).2.1, (hl.1 F k).1 (hall H k hk).1⟩
  refine ⟨TraceFunctionCharacters.cl_inj m hA hG hgo, ?_, ?_, ?_, ?_, TraceFunctionCharacters.u_ne m hA, ?_, ?_, ?_, ?_, ?_⟩
  · intro g f
    obtain ⟨s, rfl⟩ := Q.surj g
    have r := m.r_act s (m.r_cl f)
    rw [TraceFunctionCharacters.conjFn_extend_comp_quotient] at r
    exact TraceFunctionCharacters.rep_eq m eqv r (m.r_cl _)
  · intro f
    have r := m.r_st (m.r_cl f)
    rw [TraceFunctionCharacters.st_ex] at r
    exact TraceFunctionCharacters.rep_eq m eqv r (m.r_cl _)
  · intro g a
    obtain ⟨s, rfl⟩ := Q.surj g
    obtain ⟨Θ, h⟩ := m.ex a
    have r := m.r_st (m.r_act s h)
    rw [TraceFunctionCharacters.starFn_conjFn] at r
    exact TraceFunctionCharacters.rep_eq m eqv r (m.r_act s (m.r_st h))
  · intro a
    obtain ⟨Θ, h⟩ := m.ex a
    have r := m.r_st (m.r_st h)
    rw [TraceFunctionCharacters.st_st] at r
    exact TraceFunctionCharacters.rep_eq m eqv r h
  · intro g
    obtain ⟨s, rfl⟩ := Q.surj g
    have r := m.r_act s m.r_u
    rw [TraceFunctionCharacters.conjFn_unitFn] at r
    exact TraceFunctionCharacters.rep_eq m eqv r m.r_u
  · have r := m.r_st m.r_u
    rw [TraceFunctionCharacters.st_u] at r
    exact TraceFunctionCharacters.rep_eq m eqv r m.r_u
  · intro f
    have r := m.mul m.r_u (m.r_cl f)
    rw [TraceFunctionCharacters.u_ex] at r
    exact TraceFunctionCharacters.rep_eq m eqv r (m.smul _ m.r_u)
  · intro H k _ hk
    obtain ⟨hFk, hMk, -⟩ := hb H k hk
    exact ⟨TraceFunctionCharacters.ex_t m hA hFk hMk, fun S a hS ha => TraceFunctionCharacters.mem_closure_of_unitary_isobaric m hA hFk hMk hk S hS a ha,
      fun π a n ha => TraceFunctionCharacters.rk_iff m hA hU hFk π n ha⟩
  · intro H
    refine ⟨?_, ?_, ?_⟩
    · rintro a ⟨k, _, π, hk, hπ, ha⟩
      obtain ⟨hFk, hMk, hkF⟩ := hb H k hk
      refine ⟨?_, ?_, ?_, π.rk, π.2, TraceFunctionCharacters.rk_u m hA hU hFk π ha⟩
      · have r := m.mul (m.r_cl (subgroupIndicator₂ H)) ha
        rw [TraceFunctionCharacters.ind_ex hk, tf, ((hA F k hFk).2.2.2.2.2 _ 0).2.2.2.1] at r
        exact TraceFunctionCharacters.rep_eq m eqv r ha
      · intro h hh
        obtain ⟨s, rfl⟩ := Q.surj h
        have hs : (s : G) ∈ Gal k := (hk s).2 ⟨s.2, hh⟩
        have r := m.r_act s ha
        rw [tf, ((hA F k hFk).2.2.2.2.2 _ 0).2.2.2.2.2.1 s hs] at r
        exact TraceFunctionCharacters.rep_eq m eqv r ha
      · intro g
        obtain ⟨s, rfl⟩ := Q.surj g
        obtain ⟨k', nk', hk'⟩ := hex (cj (Q.q s) H)
        have hc : CjK s k k' := ((hall H k hk).2.2.2.2.2.1 s k').1 hk'
        obtain ⟨σ, -, hσ⟩ := (hR F k k' hFk (satI {π})).2 s s.2 hc
        obtain ⟨π', hu, -, hev⟩ := (hU k).2.2.2.2.1 k' σ π hπ
        exact ⟨k', nk', π', hk', hu, m.cong (m.r_act s ha) (eqv.symm (hσ _ hev))⟩
    · rintro c ⟨k, _, π, hk, hπ, hc⟩ hcu
      obtain ⟨hFk, hMk, hkF⟩ := hb H k hk
      have h1 : π.rk = 1 := (TraceFunctionCharacters.rk_iff m hA hU hFk π 1 hc).1 (by simpa using hcu)
      obtain ⟨χ, rfl⟩ := (hU k).2.2.1 π h1
      have hχ : UH χ := ((hU k).2.1 χ).2.1.2 hπ
      refine ⟨?_, ?_, TraceFunctionCharacters.one_rep m hA hU hFk χ hk hc⟩
      · rintro a ⟨k₂, _, π₂, hk₂, hπ₂, ha⟩
        obtain rfl := (hall H k hk).2.2.1 k₂ hk₂
        exact ⟨k₂, ‹_›, cf (π₂.f.tw χ) π₂.2, hk, ((hU k₂).2.2.2.1 π₂ hπ₂).2.2.1 χ hχ, TraceFunctionCharacters.tw_rep m hA hU hFk χ π₂ hc ha⟩
      · exact ⟨k, ‹_›, cf (o1 χ).f.dual (o1 χ).2, hk, ((hU k).2.2.2.1 _ hπ).1, TraceFunctionCharacters.st_rep m hA hU hFk _ hc⟩
    · intro ψ
      obtain ⟨k, _, hk⟩ := hex H
      obtain ⟨hFk, hMk, hkF⟩ := hb H k hk
      obtain ⟨η, hη, hae⟩ := (hG F k hFk).1 _ (TraceFunctionCharacters.finiteLevel_pullbackChar hkF hk ψ)
      have r := m.r_cl (ec H ψ)
      rw [TraceFunctionCharacters.extend_extendChar_eq_pullbackChar hkF hk] at r
      exact ⟨k, ‹_›, o1 η, hk, ((hU k).2.1 η).2.1.1 hη, m.cong r (eqv.symm hae)⟩
end NonSolubleDescent
end
end
section
open NumberField Filter
open scoped Classical Pointwise
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.defProp false
noncomputable section
namespace NonSolubleDescent
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory hiding Mat
open CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
namespace TraceFunctionAlmostEqual
section
variable {Γ : Type} [Group Γ]
theorem subgroupIndicator_conj_of_normal {N : Subgroup Γ} (hN : N.Normal) (g : Γ) : (fun x => subgroupIndicator₂ N (g⁻¹ * x * g)) = subgroupIndicator₂ N := by
  funext x
  have e : g⁻¹ * x * g ∈ N ↔ x ∈ N := by
    constructor
    · intro h
      have := hN.conj_mem _ h g
      simpa [mul_assoc] using this
    · intro h
      have := hN.conj_mem _ h g⁻¹
      simpa using this
  simp [subgroupIndicator₂, e]
theorem cj_eq_self_of_normal {N : Subgroup Γ} (hN : N.Normal) (g : Γ) : cj g N = N := by
  ext x
  simp only [cj, Subgroup.mem_map]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact hN.conj_mem _ hy g
  · intro h
    exact ⟨g⁻¹ * x * g, by simpa using hN.conj_mem _ h g⁻¹, by simp [mul_assoc]⟩
theorem subgroupIndicator_mul_self₂ (H : Subgroup Γ) : subgroupIndicator₂ H * subgroupIndicator₂ H = (subgroupIndicator₂ H : Γ → ℂ) := by
  funext x; by_cases h : x ∈ H <;> simp [subgroupIndicator₂, h]
end
variable {F M : Fld} [NumberField F] [NumberField M] {Γ : Type} [Group Γ] [Fintype Γ] {Q : Quo F M Γ}
  {A : Type} [CommRing A] [Algebra ℂ A]
theorem act_N (ha : ClassFunctionEmbeddingProperties) (m : Mod Q A) {N : Subgroup Γ} (hN : N.Normal) (g : Γ) : m.act g (m.cl (subgroupIndicator₂ N)) = m.cl (subgroupIndicator₂ N) := by
  rw [act_classFunction_eq_conj ha m, subgroupIndicator_conj_of_normal hN]
theorem e_rep (hA : FsA) (hR : FsR) (m : Mod Q A) {F' : Fld} [NumberField F'] (hF : F ≤ F') (s : Gal F) (cjk : CjK s F' F')
    {e : A} {z : AutomorphicTensorProduct.Pl F' → ℂ} (hz : ∀ w, z w ≠ 0) (r : m.Rep e (multisetTrace F' fun w => {z w})) :
    ∃ y : AutomorphicTensorProduct.Pl F' → ℂ, (∀ w, y w ≠ 0) ∧ m.Rep (m.act (Q.q s) e) (multisetTrace F' fun w => {y w}) := by
  obtain ⟨σ, -, hσt⟩ := (hR F F' F' hF (fun w => {z w})).2 s.1 s.2 cjk
  refine ⟨fun w => z (below σ.symm.toRingHom w), fun w => hz _, m.cong (m.r_act s r) (ae_symm hA hF (hσt _ ?_))⟩
  exact Eventually.of_forall fun v => by
    show ({z (below σ.symm.toRingHom (below σ.toRingHom v))} : Multiset ℂ) = _
    rw [below_symm_below]
theorem exists_transfer_prod_cosets (hA : FsA) (hR : FsR) (hI : FsI) (hU : AuA) (hl : Fl) (ha : ClassFunctionEmbeddingProperties) (ai : TotallyRealFunctoriality.WeakInductionRealOrCM) (m : Mod Q A) (N : Subgroup Γ)
    (F' : Fld) [NumberField F'] (hNn : N.Normal) (hN : Q.IsFixedFieldOf₂ N F') (tF : TotallyRealFunctoriality.IsTotallyRealOrCM₂ F') (H' H : Subgroup Γ) (hNH' : N ≤ H')
    (hH'H : H' ≤ H) (c : A) (hc : c ∈ m.C H') (uc : m.u * c = m.u) : ∃ c' ∈ m.C H, m.u * c' = m.u ∧
    m.cl (subgroupIndicator₂ N) * c' = ∏ q : H ⧸ H'.subgroupOf H, m.act (q.out : H) (m.cl (subgroupIndicator₂ N) * c) := by
  obtain ⟨k', _, hk'⟩ := fld hl Q H'
  obtain ⟨k, _, hk⟩ := fld hl Q H
  have hkk : k ≤ k' := le_of hl hk hk' hH'H
  have hk'F : k' ≤ F' := le_of hl hk' hN hNH'
  have hkF : k ≤ F' := hkk.trans hk'F
  have tk' : TotallyRealFunctoriality.IsTotallyRealOrCM₂ k' := (hl.2.1 k' F' hk'F).1 tF
  have tk : TotallyRealFunctoriality.IsTotallyRealOrCM₂ k := (hl.2.1 k k' hkk).1 tk'
  have hFk : F ≤ k := f_le hl hk
  have hFk' : F ≤ k' := f_le hl hk'
  have hFF : F ≤ F' := f_le hl hN
  have hinv : ∀ h ∈ H', m.act h c = c := fun h hh => ((a_last ha m H').1 c hc).2.1 h hh
  obtain ⟨k2, _, π, h3, uπ, r⟩ := hc
  obtain rfl := uniq hl h3 hk'
  have h1 : π.rk = 1 := (a_rk ha m hk' π c 1 r).1 (by simpa using uc)
  obtain ⟨χ, rfl⟩ := (hU k').2.2.1 π h1
  obtain ⟨S, uS, w⟩ := ai k k' hkk tk tk' {o1 χ} (unit_s uπ)
  have eI : AgreeAtAlmostAllPrimes F (tf k S) (inducedWeilFunction k k' (tf k' {o1 χ})) :=
    hI F k k' hkk hFk (satI S) (satI {o1 χ}) (nz hU S) (nz hU _) w
  have rX := m.cong (rep_avg hl m hk hk' hH'H r (conjFn_multisetTrace hA hFk' _)) (ae_symm hA hFk eI)
  have hd : ∀ g, m.cl (subgroupIndicator₂ N) * m.act g c = m.act g (m.cl (subgroupIndicator₂ N) * c) := fun g => by
    rw [map_mul, act_N ha m hNn]
  have hid : m.cl (subgroupIndicator₂ N) * m.cl (subgroupIndicator₂ N) = m.cl (subgroupIndicator₂ N) := by rw [← map_mul, subgroupIndicator_mul_self₂]
  have r0 : m.Rep (m.cl (subgroupIndicator₂ N) * c) (multisetTrace F' fun w => {val χ (und hk'F w) ^ fd hk'F w}) := by
    refine m.cong (m.mul (rep_ind m hl hN) r) (ae_trans hA hFF (ae_symm hA hFF ((hR F k' F' hFk' _).1 hk'F))
      (traceFunction_ae_eq_of_eventually_eq hA hFF _ _ ?_))
    filter_upwards [BaseChangeAndInduction.eventually_placeUnder (h := hk'F) ((hU k').2.1 χ).1] with w a
    rw [a, Multiset.map_singleton]
  have hz : ∀ q : H ⧸ H'.subgroupOf H, ∃ z : AutomorphicTensorProduct.Pl F' → ℂ, (∀ w, z w ≠ 0) ∧
      m.Rep (m.act (q.out : H) (m.cl (subgroupIndicator₂ N) * c)) (multisetTrace F' fun w => {z w}) := fun q => by
    obtain ⟨s, hs⟩ := Q.surj (q.out : H)
    have cjk : CjK s F' F' := ((flk hl hN).2.2.2.2.2.1 s F').1 (by rw [cj_eq_self_of_normal hNn]; exact hN)
    rw [← hs]
    exact e_rep hA hR m hFF s cjk (fun w => pow_ne_zero _ (val_ne _ _)) r0
  choose z nzz rz using hz
  have rS : ∀ T : Finset (H ⧸ H'.subgroupOf H), m.Rep (∑ q ∈ T, m.act (q.out : H) (m.cl (subgroupIndicator₂ N) * c))
      (multisetTrace F' (∑ q ∈ T, fun w => ({z q w} : Multiset ℂ))) := fun T => by
    induction T using Finset.induction_on with
    | empty => simpa [t_zero] using m.zero
    | insert a s ha' ih =>
      rw [Finset.sum_insert ha', Finset.sum_insert ha', t_add hA hFF]
      exact m.add (rz a) ih
  have hcN : m.cl (subgroupIndicator₂ N) * ((Nat.card H' : ℂ)⁻¹ • ∑ h : H, m.act h c) =
      ∑ q : H ⧸ H'.subgroupOf H, m.act (q.out : H) (m.cl (subgroupIndicator₂ N) * c) := by
    rw [Algebra.mul_smul_comm, Finset.mul_sum]
    simp only [hd]
    rw [sum_cosets (H'.subgroupOf H) (fun h : H => m.act (h : Γ) (m.cl (subgroupIndicator₂ N) * c)) ?_]
    · have hcard : Nat.card (H'.subgroupOf H) = Nat.card H' := Nat.card_congr (Subgroup.subgroupOfEquivOfLe hH'H).toEquiv
      have h0 : (Nat.card H' : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
      rw [hcard, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀ h0, one_smul]
    · intro h x hx
      have hx' : ((x : H) : Γ) ∈ H' := hx
      simp only [Subgroup.coe_mul, map_mul, AlgEquiv.mul_apply, act_N ha m hNn, hinv _ hx']
  have r1 := m.cong (m.mul (rep_ind m hl hN) rX) (ae_symm hA hFF ((hR F k F' hFk (satI S)).1 hkF))
  rw [hcN] at r1
  have e7 := (m.ext r1 (rS Finset.univ)).1 rfl
  have n1 : EventuallyNonzeroParameters fun w => (satI S (und hkF w)).map (· ^ fd hkF w) := by
    filter_upwards [BaseChangeAndInduction.eventually_placeUnder (h := hkF) (nz hU S)] with w a hm
    obtain ⟨x, hx, e⟩ := Multiset.mem_map.1 hm
    exact pow_ne_zero _ (fun h0 : x = 0 => a (h0 ▸ hx)) e
  have n2 : EventuallyNonzeroParameters (∑ q, fun w => ({z q w} : Multiset ℂ)) := Eventually.of_forall fun w hm => by
    rw [Finset.sum_apply, Multiset.mem_sum] at hm
    obtain ⟨q, _, hq⟩ := hm
    exact nzz q w (Multiset.mem_singleton.1 hq).symm
  have e8 := t_inj hA hFF _ _ n1 n2 e7
  obtain ⟨c', hc', uc', rc'⟩ := prod_char hA hU hl ha m hk S uS
  refine ⟨c', hc', uc', ?_⟩
  have r3 := m.cong (m.mul (rep_ind m hl hN) rc') (ae_symm hA hFF ((hR F k F' hFk _).1 hkF))
  have rP : ∀ T : Finset (H ⧸ H'.subgroupOf H), m.Rep (m.cl (subgroupIndicator₂ N) * ∏ q ∈ T, m.act (q.out : H) (m.cl (subgroupIndicator₂ N) * c))
      (multisetTrace F' fun w => {∏ q ∈ T, z q w}) := fun T => by
    induction T using Finset.induction_on with
    | empty => simpa using m.cong (rep_ind m hl hN) (ae_symm hA hFF (t_one hA hFF))
    | insert a s ha' ih =>
      rw [Finset.prod_insert ha', mul_left_comm]
      have := m.mul (rz a) ih
      rw [← multisetTrace_tens hA hFF] at this
      simpa only [tens_singleton_singleton, Finset.prod_insert ha'] using this
  have hone : m.cl (subgroupIndicator₂ N) * ∏ q : H ⧸ H'.subgroupOf H, m.act (q.out : H) (m.cl (subgroupIndicator₂ N) * c) =
      ∏ q : H ⧸ H'.subgroupOf H, m.act (q.out : H) (m.cl (subgroupIndicator₂ N) * c) := by
    have he : ∀ g, m.cl (subgroupIndicator₂ N) * m.act g (m.cl (subgroupIndicator₂ N) * c) = m.act g (m.cl (subgroupIndicator₂ N) * c) := fun g => by
      rw [← hd, ← mul_assoc, hid]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (QuotientGroup.mk 1 : H ⧸ H'.subgroupOf H)), ← mul_assoc, he]
  have r4 := rP Finset.univ
  rw [hone] at r4
  refine (m.ext r3 r4).2 (traceFunction_ae_eq_of_eventually_eq hA hFF _ _ ?_)
  filter_upwards [e8] with w a
  have a2 := congrArg Multiset.prod a
  rw [Multiset.prod_map_pow, Multiset.map_id', Finset.sum_apply, Multiset.prod_sum] at a2
  simp only [Multiset.prod_singleton] at a2
  rw [Multiset.map_singleton, a2]
end TraceFunctionAlmostEqual
end NonSolubleDescent
end
end
section
open NumberField Filter
open scoped Classical Pointwise
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.defProp false
noncomputable section
namespace NonSolubleDescent
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory hiding Mat
open CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
theorem inB (hA : FsA) (hR : FsR) (hI : FsI) (hU : AuA) (hl : Fl) (ha : ClassFunctionEmbeddingProperties) (ai : TotallyRealFunctoriality.WeakInductionRealOrCM) (bc : TotallyRealFunctoriality.WeakBaseChangeRealOrCM) : ModelSubfieldProperties :=
  TraceFunctionAlmostEqual.modelSubfieldProperties_holds hA hR hI hU hl ha ai bc
theorem inD (hA : FsA) (hR : FsR) (hI : FsI) (hU : AuA) (hl : Fl) (ha : ClassFunctionEmbeddingProperties) (ai : TotallyRealFunctoriality.WeakInductionRealOrCM) (bc : TotallyRealFunctoriality.WeakBaseChangeRealOrCM) : InD := by
  intro F M _ _ Γ _ _ Q A _ _ m
  exact ⟨fun H a hC n hn => TraceFunctionAlmostEqual.cen' hA hR hU hl ha m H a hC n hn,
    fun N F' _ hNn hN tF H' H h1 h2 c hc uc => TraceFunctionAlmostEqual.exists_transfer_prod_cosets hA hR hI hU hl ha ai m N F' hNn hN tF H' H h1 h2 c hc uc⟩
theorem inst (ha : ClassFunctionEmbeddingProperties) (hb : ModelSubfieldProperties) (hc : InC) (hd : InD) : Inst := by
  intro F M _ _ Γ _ _ Q A _ _ m N F' _ hNn hN tF
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, -, h11⟩ := ha F M Γ Q A m
  obtain ⟨E, hE, hE'⟩ := hc F M Γ Q A m
  have hB := hb F M Γ Q A m N F' hN tF
  obtain ⟨d1, d2⟩ := hd F M Γ Q A m
  exact ⟨{ act := m.act, cl := m.cl, st := m.st, u := m.u, E := E, C := m.C, nrm := hNn, cl_inj := h1, act_cl := h2,
           st_cl := h3, st_act := h4, st_st := h5, u_ne := h6, u_act := h7, u_st := h8, u_cl := h9, E_act := hE,
           supp := fun H a h => (h11 H).1 a h |>.1
           inv := fun H a h => (h11 H).1 a h |>.2.1
           conj := fun H g a h => (h11 H).1 a h |>.2.2.1 g
           dim := fun H a h => (h11 H).1 a h |>.2.2.2
           orth := hE'
           res := fun H' H a b => (hB H' H a b).1
           ind := fun H' H a b => (hB H' H a b).2
           tw := fun H c h u => ((h11 H).2.1 c h u).1
           chr := fun H c h u => ((h11 H).2.1 c h u).2
           art := fun H ψ => (h11 H).2.2 ψ
           cen := d1
           restrictCharacter := fun H' H a b => d2 N F' hNn hN tF H' H a b }, rfl, rfl, rfl, rfl, rfl⟩
end NonSolubleDescent
end
end
section
open scoped NumberField Pointwise Classical Topology
open CharactersWithLocalConditions WeilDeligneTheory WeilDeligneTheory.F IsDedekindDomain NumberField Filter Polynomial
noncomputable section
namespace NonSolubleDescent
namespace AutomorphismFixingRoot
lemma ex_g {K L : Fld} (le : K ≤ L) {s : G} {σ : L ≃+* L} (hs : s ∈ Gal K) (hσ : ∀ a : L, (σ a : Qb) = s a)
    {P : L[X]} (hi : Irreducible P) (hP : P.map σ.toRingHom = P) (hm : P.Monic) :
    ∃ (α : Qb) (g : G), aeval α P = 0 ∧ g ∈ Gal K ∧ g α = α ∧ ∀ a : L, (σ a : Qb) = g a := by
  have : IsAlgClosure L Qb := ⟨inferInstance, inferInstance⟩
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_aeval_eq_zero Qb P (degree_pos_of_irreducible hi).ne'
  have e : P = minpoly L α := minpoly.eq_of_irreducible_of_monic hi hα hm
  have h1 : aeval (s α) P = 0 := by
    have c : (algebraMap L Qb).comp σ.toRingHom = (s : Qb →+* Qb).comp (algebraMap L Qb) := RingHom.ext hσ
    rw [← hP, aeval_def, eval₂_map, c]
    exact (hom_eval₂ P (algebraMap L Qb) (s : Qb →+* Qb) α).symm.trans (by rw [← aeval_def, hα, map_zero])
  obtain ⟨t, ht⟩ := minpoly.exists_algEquiv_of_root (K := L) (Algebra.IsAlgebraic.isAlgebraic α) (e ▸ h1)
  refine ⟨α, t.restrictScalars ℚ * s, hα, mul_mem (mem_Gal.2 fun x hx => t.commutes ⟨x, le hx⟩) hs, ht, fun a => ?_⟩
  change _ = t (s a)
  rw [← hσ]
  exact (t.commutes (σ a)).symm
lemma root {x z y : Pt} (h : x.IsLocalExtension z) (h' : z.IsLocalExtension y) (nm : ∀ g : G, ∀ a ∈ Gal y.k, g * a * g⁻¹ ∈ Gal y.k)
    {α : y.k} (hα : ∀ g ∈ x.D, g α = α) {P : z.k[X]} (hP : aeval (α : Qb) P = 0) :
    ∃ r ∈ closure (Set.range fun a : x.k => algebraMap z.k z.K (inc h.1 a)), aeval r P = 0 := by
  obtain ⟨f, hf⟩ := (ext x z h).exists
  obtain ⟨j, hj⟩ := (ext z y h').exists
  have l := ClassFieldsTheory.Loc.le_tr h h'
  have hc := ClassFieldsTheory.Loc.ext_comp h.1 h'.1 hf hj
  obtain ⟨g1, r, rs, -, -, rp⟩ := ClassFieldsTheory.locGal x y l (fun g hg a ha =>
    have hg' : g ∈ Dec y.P := l.2 ▸ hg.1
    ⟨(Dec y.P).mul_mem ((Dec y.P).mul_mem hg' ha.1) ((Dec y.P).inv_mem hg'), nm g a ha.2⟩) _ hc
  let _ := (j.comp f).toAlgebra
  have := fin_ext l.1 hc
  obtain ⟨b, hb⟩ := (IsGalois.mem_range_algebraMap_iff_fixed (F := x.K) (algebraMap y.k y.K α)).2 fun τ => by
    obtain ⟨t, rfl⟩ := rs τ
    exact rp t α α (hα t t.2).symm
  refine ⟨f b, ?_, j.injective ?_⟩
  · refine (HeightOneSpectrum.denseRange_algebraMap x.k x.v).induction_on b
      (isClosed_closure.preimage hf.1) fun a => subset_closure ⟨a, (hf.2 a _ rfl).symm⟩
  · have e : j (f b) = algebraMap y.k y.K α := hb
    have c : j.comp (algebraMap z.k z.K) = (algebraMap y.k y.K).comp (inc h'.1) :=
      RingHom.ext fun a => hj.2 a _ rfl
    have h0 : eval₂ (inc h'.1) α P = 0 := (algebraMap y.k Qb).injective (by
      rw [hom_eval₂, map_zero]; exact hP)
    rw [aeval_def, hom_eval₂, e, c, ← hom_eval₂, h0, map_zero, map_zero]
end AutomorphismFixingRoot
open AutomorphismFixingRoot in
theorem rT (hC : CharactersWithLocalConditions.Chebotarev) : InertPlaceWithRootExists := by
  intro K L _ _ p s σ ⟨⟨le, _⟩, _, _, hs, _, hσ⟩ P hi hP hm
  obtain ⟨α, g, hα, gK, gα, gσ⟩ := ex_g le hs hσ hi hP hm
  have : FiniteDimensional ℚ (IntermediateField.adjoin ℚ {α}) :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral α)
  obtain ⟨N, fN, lN, nm⟩ := exists_normal (L ⊔ IntermediateField.adjoin ℚ {α})
  have LN : L ≤ N := le_sup_left.trans lN
  have αN : α ∈ N := lN (le_sup_right (b := IntermediateField.adjoin ℚ {α}) (IntermediateField.mem_adjoin_simple_self ℚ α))
  rw [Filter.frequently_cofinite_iff_infinite]
  intro hfin
  have hp : ∀ w : AdelicSymplecticBasics.Pl L, ∃ q : ℕ, q.Prime ∧ (q : 𝓞 L) ∈ w.asIdeal := fun w => by
    obtain ⟨Q, h1, h2⟩ := exists_over L w
    obtain ⟨q, a, b⟩ := exists_prime_under Q
    exact ⟨q, a, h2 ▸ (nat_mem_under L Q q).2 b⟩
  choose q q1 q2 using hp
  obtain ⟨Q, hQ, hB, hI, φ, hφ, e⟩ := hC K N fN ⟨le.trans LN, fun a _ => nm a⟩ g gK (hfin.toFinset.image q)
    (fun a ha => by obtain ⟨w, -, rfl⟩ := Finset.mem_image.1 ha; exact q1 w)
  let x := ptP K inferInstance Q hQ
  let z := ptP L inferInstance Q hQ
  let y := ptP N fN Q hQ
  have xz : x.IsLocalExtension z := ⟨le, rfl⟩
  have φg : ∀ a ∈ N, φ a = g a := fun a ha => ((AlgEquiv.symm_apply_eq φ).1 (mem_Gal.1 e a ha)).symm
  have fx : ∀ a : K, σ (inc xz.1 a) = inc xz.1 a := fun a =>
    Subtype.ext ((hσ _).trans (mem_Gal.1 hs _ a.2))
  refine hB (q z.v) (Finset.mem_image_of_mem q (hfin.mem_toFinset.2 ⟨?_, ?_, ?_⟩)) ((nat_mem_under L Q _).1 (q2 z.v))
  · obtain ⟨F, hF⟩ := A.exists_localTransport (x := z) (x' := z) (s := φ) (σ := σ) (fun a => (gσ a).trans (φg _ (LN a.2)).symm)
      (MulAction.mem_stabilizer_iff.1 (frob_Dec hφ)).symm
    exact BaseChangeAndInduction.below_eq.2 hF.ov.symm
  · obtain ⟨r, h1, h2⟩ := root (y := y) xz ⟨LN, rfl⟩ nm (α := ⟨α, αN⟩) (fun d hd => by
      obtain ⟨j, i, hi, n, hn, rfl⟩ := CharactersWithLocalConditions.cyc N (le.trans LN) hφ hd.2 hd.1
      have : φ ∈ MulAction.stabilizer G α := (φg α αN).trans gα
      exact mul_mem (mul_mem (pow_mem this j) (mem_Gal.1 (hI hi) α αN)) (mem_Gal.1 hn α αN)) hα
    exact ⟨r, closure_mono (X := z.K) (by rintro _ ⟨a, rfl⟩; exact ⟨_, fx a, rfl⟩) h1, h2⟩
  · obtain ⟨a, ha⟩ := x.v.valuation_exists_uniformizer x.k
    have h1 := WeilDeligneTheory.L.val_e xz a
    rw [Subgroup.relIndex_eq_one.2 (show LocalInertiaGroup x.k x.P ≤ LocalInertiaGroup z.k x.P from fun g hg => ⟨hg.1, Gal_anti LN (hI hg)⟩),
      pow_one] at h1
    refine ⟨inc xz.1 a, fx a, (SymplecticTransfer.norm_of_val z.v (k := -1) ?_).trans (zpow_neg_one _)⟩
    exact (HeightOneSpectrum.valuedAdicCompletion_eq_valuation' z.v _).trans (h1.trans ha)
end NonSolubleDescent
end
end
section
open scoped Topology InnerProductSpace ComplexConjugate ENNReal
open MeasureTheory Filter
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
noncomputable section
namespace NonSolubleDescent.TwistedIntertwinerConvolution
open SimpleTraceFormula SimpleTraceFormula.SimpleTraceFormulaKernel LocalHarmonicAnalysis SymplecticTransfer EisensteinContinuation.N
variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H]
  [T2Space H] [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
  {Γ : Subgroup H} [Countable Γ] {μ : Measure H} [μ.IsHaarMeasure] [μ.IsMulRightInvariant] {D : Set H}
  {𝒩 : Set (Subgroup H)} (hD : IsFundamentalDomain Γ D μ) {m : H →* ℂ}
def cm (m : H →* ℂ) : H →* ℂ := (starRingEnd ℂ : ℂ →+* ℂ).toMonoidHom.comp m
theorem cm_apply (x : H) : cm m x = conj (m x) := rfl
theorem mlt_cm_of_mlt (h : IsAutomorphicMultiplier Γ 𝒩 m) : IsAutomorphicMultiplier Γ 𝒩 (cm m) :=
  ⟨Complex.continuous_conj.comp h.cont, fun x => by rw [cm_apply, Complex.norm_conj, h.nm],
    fun γ hγ => by rw [cm_apply, h.lat γ hγ, map_one], fun U hU u hu => by rw [cm_apply, h.uni U hU u hu, map_one]⟩
theorem cm_mul (h : IsAutomorphicMultiplier Γ 𝒩 m) (x : H) : cm m x * m x = 1 := by
  rw [cm_apply, Complex.conj_mul', h.nm]; simp
theorem mul_cm (h : IsAutomorphicMultiplier Γ 𝒩 m) (x : H) : m x * cm m x = 1 := by rw [mul_comm, cm_mul h]
theorem automorphicMultiplier_mul_mem (h : IsAutomorphicMultiplier Γ 𝒩 m) {f : H → ℂ} (hf : f ∈ C2S Γ μ D 𝒩) : (fun x => m x * f x) ∈ C2S Γ μ D 𝒩 :=
  have c : Continuous fun x => m x * f x := h.cont.mul hf.1
  ⟨c, fun γ hγ x => by simp only [map_mul, h.lat γ hγ, one_mul, hf.2.1 γ hγ],
    MemLp.congr_norm hf.2.2.1 c.aestronglyMeasurable (.of_forall fun x => by simp [h.nm]),
    fun U hU ν E q g => by
      show ∫ u in E, m (u.1 * g) * f (u.1 * g) ∂ν = 0
      have e : ∀ u : U, m (u.1 * g) = m g := fun u => by rw [map_mul, h.uni U hU _ u.2, one_mul]
      simp only [e]
      rw [integral_const_mul, hf.2.2.2 U hU ν E q g, mul_zero]⟩
include hD in
theorem exM (h : IsAutomorphicMultiplier Γ 𝒩 m) : ∃ M : (LC 𝒩 hD).E ≃ₗᵢ[ℂ] (LC 𝒩 hD).E,
    (∀ f f' : C2S Γ μ D 𝒩, f'.1 = (fun x => m x * f.1 x) → M (jH _ f) = jH _ f') ∧
    ∀ g v, m g • M ((LC 𝒩 hD).ρ g v) = (LC 𝒩 hD).ρ g (M v) := by
  let T : C2S Γ μ D 𝒩 ≃ₗ[ℂ] C2S Γ μ D 𝒩 :=
    { toFun := fun v => ⟨_, automorphicMultiplier_mul_mem h v.2⟩
      invFun := fun v => ⟨_, automorphicMultiplier_mul_mem (mlt_cm_of_mlt h) v.2⟩
      map_add' := fun a b => Subtype.ext (funext fun x => mul_add _ _ _)
      map_smul' := fun c a => Subtype.ext (funext fun x => mul_left_comm _ _ _)
      left_inv := fun v => Subtype.ext (funext fun x => by
        show cm m x * (m x * v.1 x) = v.1 x
        rw [← mul_assoc, cm_mul h, one_mul])
      right_inv := fun v => Subtype.ext (funext fun x => by
        show m x * (cm m x * v.1 x) = v.1 x
        rw [← mul_assoc, mul_cm h, one_mul]) }
  have d := denseRange_jH (cuspidalL2Space_closed_invariant (𝒩 := 𝒩) hD)
  have n : ∀ v, ‖jH (cuspidalL2Space_closed_invariant hD) (T v)‖ = ‖jH (cuspidalL2Space_closed_invariant hD) v‖ := fun v => by
    rw [norm_hilbertEmbedding, norm_hilbertEmbedding]
    exact congrArg _ (eLpNorm_congr_norm_ae (T v).2.1.aestronglyMeasurable v.2.1.aestronglyMeasurable (.of_forall fun x => by
      show ‖m x * v.1 x‖ = _
      simp [h.nm]))
  have Mj := T.extendOfIsometry_eq _ _ d d n
  refine ⟨T.extendOfIsometry _ _ d d n, fun f f' e => (Mj f).trans (congrArg _ (Subtype.ext e.symm)), fun g v => ?_⟩
  set M := T.extendOfIsometry _ _ d d n
  show m g • M (π0 _ g v) = π0 _ g (M v)
  refine d.induction_on v (isClosed_eq (by fun_prop) (by fun_prop)) fun v => ?_
  rw [π0_j _ hD, Mj, Mj, π0_j _ hD, ← map_smul]
  refine congrArg _ (Subtype.ext (funext fun x => ?_))
  show m g * (m x * v.1 (x * g)) = m (x * g) * v.1 (x * g)
  rw [map_mul, ← mul_assoc, mul_comm (m g)]
include hD in
theorem exJ {θ : H ≃ₜ* H} (A : Aut Γ 𝒩 μ θ) (h : IsAutomorphicMultiplier Γ 𝒩 m) : ∃ J, IsTwistedIntertwiner 𝒩 hD θ m J := by
  obtain ⟨I, hI⟩ := exI hD A
  obtain ⟨M, h1, h2⟩ := exM hD h
  refine ⟨I.trans M, fun f => ⟨⟨_, automorphicMultiplier_mul_mem h (memθ hD A f.2)⟩, rfl, ?_⟩, fun g v => ?_⟩
  · show M (I _) = _
    rw [hI.fn f ⟨_, memθ hD A f.2⟩ rfl]
    exact h1 _ _ rfl
  · show m g • M (I _) = _
    rw [hI.int, h2]; rfl
theorem rep_twistedIntertwiner {θ : H ≃ₜ* H} (hm : IsAutomorphicMultiplier Γ 𝒩 m) {J S w} (hJ : IsTwistedIntertwiner 𝒩 hD θ m J) (h : Rep hD S w) :
    Rep (𝒩 := 𝒩) hD ((J.toContinuousLinearEquiv : _ →L[ℂ] _) * S) fun x => conj (m x) • w (θ x) := by
  refine ⟨fun v => ?_, ?_⟩
  · obtain ⟨mm, e⟩ := h.1 v
    obtain ⟨f', e1, e2⟩ := hJ.ex ⟨_, mm⟩
    have t : (fun x => ⟪conj (m x) • w (θ x), v⟫_ℂ) = f'.1 := by
      rw [e1]; funext x; simp [mul_comm]
    have m2 : (fun x => ⟪conj (m x) • w (θ x), v⟫_ℂ) ∈ C2S Γ μ D 𝒩 := t ▸ f'.2
    exact ⟨m2, (congrArg (jH _) (Subtype.ext t)).trans (e2.symm.trans (congrArg J e))⟩
  · obtain ⟨C, hC⟩ := h.2
    exact ⟨C, fun x => by rw [norm_smul, Complex.norm_conj, hm.nm, one_mul]; exact hC _⟩
theorem convolution_left_translate (a b : H → ℂ) (g : H) : (fun x => cv μ a b (g⁻¹ * x)) = cv μ (fun x => a (g⁻¹ * x)) b := by
  ext x
  simp only [cv]
  rw [← integral_mul_left_eq_self _ g⁻¹]
  simp [mul_assoc]
end NonSolubleDescent.TwistedIntertwinerConvolution
namespace NonSolubleDescent
open SimpleTraceFormula SimpleTraceFormula.SimpleTraceFormulaKernel LocalHarmonicAnalysis SymplecticTransfer EisensteinContinuation.N TwistedIntertwinerConvolution
theorem simpleTwistedTraceFormula_holds : SimpleTwistedTraceFormula := by
  intro H _ _ _ _ _ _ _ _ Γ _ μ _ _ D 𝒩 hD hf hΓ θ m A hm
  obtain ⟨J, hJ⟩ := exJ hD A hm
  refine ⟨J, hJ, fun φ ⟨c, _, ⟨r, a, κ, hs, e⟩, hc⟩ => ?_⟩
  have iκ : ∀ j, Integrable (κ j) μ := fun j => adj_adj (κ j) ▸ adj_int (hs j).2.1
  have ic := fun j => integrable_groupConvolution (hs j).1.1 (iκ j)
  have hφ : Integrable φ μ := (integrable_finsetSum _ fun j _ => ic j).congr e.symm
  choose w hw using fun j => ex_rep hD hf (hs j).1.2
  choose u hu using fun j => ex_rep hD hf (hs j).2.2
  have eo : Op (LC 𝒩 hD) μ φ = ∑ j, Op (LC 𝒩 hD) μ (a j) * star (Op (LC 𝒩 hD) μ (adj (κ j))) := by
    rw [Op_ae _ e, Op_sum _ _ ic]
    exact Finset.sum_congr rfl fun j _ => by rw [integratedOperator_convolution _ (hs j).1.1 (iκ j), Op_adj _ (iκ j), star_star]
  choose C hC using fun j => (hw j).2
  choose C' hC' using fun j => (hu j).2
  have b : ∀ x y, ‖∑ j, ⟪w j x, u j y⟫_ℂ‖ ≤ ∑ j, C j * C' j := fun x y => (norm_sum_le _ _).trans
    (Finset.sum_le_sum fun j _ => (norm_inner_le_norm _ _).trans
      (mul_le_mul (hC j x) (hC' j y) (norm_nonneg _) ((norm_nonneg _).trans (hC j x))))
  have k := all_of_ae hD hf c.measurable hφ (L := fun x y => ∑ j, ⟪w j x, u j y⟫_ℂ)
    (fun x => by simpa only [Function.comp_def, Complex.conj_conj] using Complex.continuous_conj.comp (hc x).1)
    (fun x => continuous_finsetSum _ fun j _ => (hu j).cont' _) (fun y => continuous_finsetSum _ fun j _ => (hw j).cont _)
    b (fun x γ hγ y => by simp only [(hu _).inv hγ]) (ae_inv hD (fun γ hγ x h => by
      simp only [(hw _).inv hγ, ← h]; exact funext (UnitaryTraceComparison.Tr.K_l φ hγ x)) (ker_ae hD hf hφ c hc hw hu eo))
  have t := fun j => (rep_twistedIntertwiner hD hm hJ (hw j)).tr hf (hu j)
  have e3 : ∀ z, m z * AutomorphicKernel Γ φ (θ z) z = ∑ j, ⟪conj (m z) • w j (θ z), u j z⟫_ℂ := fun z => by
    rw [k]; simp [Finset.mul_sum, mul_comm]
  simp only [e3]
  rw [eo, Finset.mul_sum, integral_finsetSum _ fun j _ => (t j).2]
  exact hasTr_sum traceCalculus_holds _ _ _ fun j => (t j).1
theorem admissibleLeftTranslate_holds : AdmissibleLeftTranslate := by
  intro H _ _ _ _ _ _ _ _ Γ _ μ _ _ D 𝒩 hD hf hΓ φ h s g
  have A := SimpleTraceFormula.adm H Γ μ D 𝒩 hD hf hΓ
  have c : Continuous fun x => φ (g⁻¹ * x) := h.cont.comp (continuous_const.mul continuous_id)
  have cs : HasCompactSupport fun x => φ (g⁻¹ * x) := s.comp_homeomorph (Homeomorph.mulLeft g⁻¹)
  have ia : Integrable φ μ := h.cont.integrable_of_hasCompactSupport s
  obtain ⟨r, a, κ, hs, e⟩ := h.fac
  refine ⟨⟨c, (A.1 _ c cs).1, ⟨r, fun j x => a j (g⁻¹ * x), κ, fun j =>
    ⟨(A.2.2.1 _ _ (hs j).1 (hs j).1.1).2 g, (hs j).2⟩, ?_⟩, fun x => ?_⟩, Op_left _ ia g⟩
  · refine ((measurePreserving_mul_left μ g⁻¹).quasiMeasurePreserving.ae_eq_comp e).trans (.of_forall fun x => ?_)
    show ∑ j, cv μ (a j) (κ j) (g⁻¹ * x) = ∑ j, cv μ (fun y => a j (g⁻¹ * y)) (κ j) x
    exact Finset.sum_congr rfl fun j _ => congrFun (convolution_left_translate (a j) (κ j) g) x
  · have t : (fun y => conj (AutomorphicKernel Γ (fun x => φ (g⁻¹ * x)) x y)) = fun y => conj (AutomorphicKernel Γ φ (x * g) y) :=
      funext fun y => congrArg _ (tsum_congr fun δ => congrArg φ (by simp [mul_assoc]))
    rw [t]
    exact h.cusp (x * g)
end NonSolubleDescent
end
end
