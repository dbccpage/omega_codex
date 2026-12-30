import Gln.Functoriality.SmallRank.AutomorphicForms.EisensteinContinuation.IntermediateStatements
import Gln.Functoriality.SmallRank.AutomorphicForms.GenuineSections.FinitenessAndBounds
import Gln.Functoriality.SmallRank.Statements.SymplecticTransfer.ThetaEisensteinHypotheses
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace EisensteinContinuation.C
open SymplecticTransfer AdelicSymplecticBasics AdelicThetaCover
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ}
  {ψ : GlobalAddCharacter F S0} {M : Mps ψ n} {C : SemilocalMetaplecticCovers ψ n}
theorem genFn_add {f g : AdelicMetaplecticGroup C M → ℂ} (h : GenFn C M f) (h' : GenFn C M g) : GenFn C M (f + g) := by
  obtain ⟨a1, a2, J0, J, a3, a4, a5, a6⟩ := h
  obtain ⟨b1, b2, J0', J', b3, b4, b5, b6⟩ := h'
  refine ⟨fun z e x hz => by simp [a1 z e x hz, b1 z e x hz, mul_add], fun x => (a2 x).add (b2 x),
    fun v => J0 v ⊓ J0' v, fun v => J v ⊓ J' v, fun v => (a3 v).inter (b3 v), fun v => (a4 v).inter (b4 v),
    (a5.and b5).mono fun v e => by simp [e.1, e.2], fun k p q r => funext fun x => ?_⟩
  exact congrArg₂ (· + ·)
    (congrFun (a6 k p (fun v => let ⟨j, a, b⟩ := q v; ⟨j, a.1, b⟩) fun v => let ⟨j, a, b⟩ := r v; ⟨j, a.1, b⟩) x)
    (congrFun (b6 k p (fun v => let ⟨j, a, b⟩ := q v; ⟨j, a.2, b⟩) fun v => let ⟨j, a, b⟩ := r v; ⟨j, a.2, b⟩) x)
theorem genFn_smul (c : ℂ) {f : AdelicMetaplecticGroup C M → ℂ} (h : GenFn C M f) : GenFn C M (c • f) := by
  obtain ⟨a1, a2, J0, J, a3, a4, a5, a6⟩ := h
  refine ⟨fun z e x hz => by simp [a1 z e x hz, mul_left_comm], fun x => (a2 x).const_smul c,
    J0, J, a3, a4, a5, fun k p q r => funext fun x => ?_⟩
  exact congrArg (c • ·) (congrFun (a6 k p q r) x)
theorem genFn_zero : GenFn C M 0 :=
  ⟨by simp, fun _ => continuous_const, ⊤, ⊤, fun _ => isOpen_univ, fun _ => isOpen_univ,
    .of_forall fun _ => rfl, fun _ _ _ _ => rfl⟩
abbrev MetaplecticMaximalCompact (C : SemilocalMetaplecticCovers ψ n) (M : Mps ψ n) := {k : AdelicMetaplecticGroup C M // prH C M k ∈ AdelicMaximalCompactSp S0 n}
def onK (φ : AdelicMetaplecticGroup C M → ℂ) (x : AdelicMetaplecticGroup C M) : MetaplecticMaximalCompact C M → ℂ := fun k => φ (x * k.1)
def 𝒯 (f : AdelicMetaplecticGroup C M → ℂ) : Submodule ℂ (MetaplecticMaximalCompact C M → ℂ) :=
  Submodule.span ℂ (Set.range fun p : AdelicMetaplecticGroup C M × MetaplecticMaximalCompact C M => onK (rt p.2.1 f) p.1)
def IsFixedByIdempotent (f φ : AdelicMetaplecticGroup C M → ℂ) : Prop := ∀ x, onK φ x ∈ 𝒯 f
def 𝒢 (f : AdelicMetaplecticGroup C M → ℂ) : Submodule ℂ (AdelicMetaplecticGroup C M → ℂ) where
  carrier := {φ | GenFn C M φ ∧ IsFixedByIdempotent f φ}
  zero_mem' := ⟨genFn_zero, fun _ => zero_mem _⟩
  add_mem' a b := ⟨genFn_add a.1 b.1, fun x => add_mem (a.2 x) (b.2 x)⟩
  smul_mem' c _ a := ⟨genFn_smul c a.1, fun x => Submodule.smul_mem _ c (a.2 x)⟩
def 𝒞 (ε f : AdelicMetaplecticGroup C M → ℂ) : Submodule ℂ (AdelicMetaplecticGroup C M → ℂ) where
  carrier := {φ | φ ∈ 𝒢 f ∧ ∀ γ x, prH C M γ ∈ ΓG S0 n → φ (γ * x) = ε γ * φ x}
  zero_mem' := ⟨zero_mem _, by simp⟩
  add_mem' a b := ⟨add_mem a.1 b.1, fun γ x h => by simp [a.2 γ x h, b.2 γ x h, mul_add]⟩
  smul_mem' c _ a := ⟨Submodule.smul_mem _ c a.1, fun γ x h => by simp [a.2 γ x h, mul_left_comm]⟩
def 𝒲 (ρ : Submodule ℂ (NormOneAdelicGL F S0 n → ℂ)) (f : AdelicMetaplecticGroup C M → ℂ) (du : Bool) : Submodule ℂ (AdelicMetaplecticGroup C M → ℂ) where
  carrier := {w | Sec C M ρ du w ∧ IsFixedByIdempotent f w}
  zero_mem' := ⟨⟨genFn_zero, Submodule.finiteDimensional_of_le (S₂ := ⊥) (Submodule.span_le.2 (by
    rintro _ ⟨k, -, rfl⟩; rfl)), fun _ _ _ => rfl, fun _ => ⟨0, zero_mem _, fun _ => by simp [ex]⟩⟩, fun _ => zero_mem _⟩
  add_mem' {a b} ha hb := by
    refine ⟨⟨genFn_add ha.1.1 hb.1.1, ?_, fun u hu x => by simp [ha.1.2.2.1 u hu x, hb.1.2.2.1 u hu x], fun x => ?_⟩,
      fun x => add_mem (ha.2 x) (hb.2 x)⟩
    · have := ha.1.2.1; have := hb.1.2.1
      refine Submodule.finiteDimensional_of_le (S₂ := E4.CompactTranslateSpan a ⊔ E4.CompactTranslateSpan b) (Submodule.span_le.2 ?_)
      rintro _ ⟨k, hk, rfl⟩
      exact Submodule.add_mem_sup (Submodule.subset_span ⟨k, hk, rfl⟩) (Submodule.subset_span ⟨k, hk, rfl⟩)
    · obtain ⟨φ, h, e⟩ := ha.1.2.2.2 x
      obtain ⟨φ', h', e'⟩ := hb.1.2.2.2 x
      exact ⟨φ + φ', add_mem h h', fun t => by simp only [Pi.add_apply, e, e', ex, mul_add]⟩
  smul_mem' c a ha := by
    refine ⟨⟨genFn_smul c ha.1.1, ?_, fun u hu x => by simp [ha.1.2.2.1 u hu x], fun x => ?_⟩,
      fun x => Submodule.smul_mem _ c (ha.2 x)⟩
    · have := ha.1.2.1
      refine Submodule.finiteDimensional_of_le (S₂ := E4.CompactTranslateSpan a) (Submodule.span_le.2 ?_)
      rintro _ ⟨k, hk, rfl⟩
      exact Submodule.smul_mem _ c (Submodule.subset_span ⟨k, hk, rfl⟩)
    · obtain ⟨φ, h, e⟩ := ha.1.2.2.2 x
      exact ⟨c • φ, Submodule.smul_mem _ c h, fun t => by simp only [Pi.smul_apply, e, ex, smul_eq_mul]; ring⟩
def quotientNormSp (g : GA F S0 n) : ℝ := ⨅ γ : Sp n F, (1 + htA (ιG S0 γ * g))
def quotientNormLevi (a : NormOneAdelicGL F S0 n) : ℝ := ⨅ γ : GL (Fin n) F, (1 + htA (mA (rationalToAdelicGL₃ γ * a.1)))
def Rapid (c : NormOneAdelicGL F S0 n → ℂ) : Prop := ∀ r : ℝ, ∃ B, ∀ a, ‖c a‖ ≤ B * quotientNormLevi a ^ r
abbrev C2L (l : LeviMeasureData F S0 n) := C2 ((ΓL F S0 _).subgroupOf (G1 F S0 _)) (𝒩L F S0 _) l.m.μ l.m.D
def metaplecticLeviRestriction (Φ : AdelicMetaplecticGroup C M → ℂ) (x : AdelicMetaplecticGroup C M) (a : NormOneAdelicGL F S0 n) : ℂ := (γH C M a.1)⁻¹ * Φ (mH C M a.1 * x)
def 𝒟 (l : LeviMeasureData F S0 n) (f : AdelicMetaplecticGroup C M → ℂ) : Submodule ℂ (AdelicMetaplecticGroup C M → ℂ) := Submodule.span ℂ
  {Φ | Φ ∈ 𝒢 f ∧ (∀ u ∈ adelicUnipotentRadicalSp S0 (maximalParabolicWeight n n), ∀ x, Φ (nH C M u * x) = Φ x) ∧
    ∀ x, metaplecticLeviRestriction Φ x ∈ C2L l ∧ Rapid (metaplecticLeviRestriction Φ x)}
def 𝒵 (l : LeviMeasureData F S0 n) (ρ : Submodule ℂ (NormOneAdelicGL F S0 n → ℂ)) : Set (NormOneAdelicGL F S0 n → ℂ) :=
  {c | c ∈ C2L l ∧ Rapid c ∧ ∀ φ ∈ ρ, ∀ du : Bool, ∫ a in l.m.D,
    ex φ (if du then (starGL a.1.1, starGL a.1.2) else a.1) * starRingEnd ℂ (c a) ∂l.m.μ = 0}
def IsTest (f h : AdelicMetaplecticGroup C M → ℂ) : Prop := GenFn C M h ∧
  (∃ K, IsCompact K ∧ ∀ x, h x ≠ 0 → prH C M x ∈ K) ∧
  (∀ x, ∃ a : (InfinitePlace F → Fin n ⊕ Fin n → Fin n ⊕ Fin n → ℝ) → ℂ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) a ∧
    ∀ᶠ y in 𝓝 (1 : ∀ w, (C.re w).G), h (x * ((y, 1), 1)) = a fun w i j => ((C.re w).pr (y w)).val i j) ∧
  ∀ y, (fun k : MetaplecticMaximalCompact C M => h (k.1⁻¹ * y)) ∈ 𝒯 f
def Rop (μ : Measure (GA F S0 n)) (h φ : AdelicMetaplecticGroup C M → ℂ) (x : AdelicMetaplecticGroup C M) : ℂ :=
  ∫ g, h (liftH C M g) * φ (x * liftH C M g) ∂μ
abbrev MaximalParabolicIndex (n : ℕ) := {j : ℕ // 1 ≤ j ∧ j ≤ n}
def lev (u : GA F S0 n) : AdelicGL F S0 (Fin n) :=
  Classical.epsilon fun a => a ∈ LeviUnipotentRadical F S0 n ∧ (mA a)⁻¹ * u ∈ adelicUnipotentRadicalSp S0 (maximalParabolicWeight n n)
def uH (C : SemilocalMetaplecticCovers ψ n) (M : Mps ψ n) (u : GA F S0 n) : AdelicMetaplecticGroup C M := mH C M (lev u) * nH C M ((mA (lev u))⁻¹ * u)
def splitCentreElement (C : SemilocalMetaplecticCovers ψ n) (M : Mps ψ n) (t : ℝ) : AdelicMetaplecticGroup C M :=
  mH C M (E2.zA S0 n (t / (Fintype.card (InfinitePlace F) * Fintype.card (Fin n)))) * (mH C M 1)⁻¹
def τx (τ : Fin n → ℝ) (i : ℕ) : ℝ := if h : i < n then τ ⟨i, h⟩ else 0
def root (τ : Fin n → ℝ) (j : ℕ) : ℝ :=
  Real.exp (if j < n then τx τ (j - 1) - τx τ j else 2 * τx τ (j - 1))
def InSiegelSetWithMaxRoot (Ω : Set (GA F S0 n)) (t : ℝ) (g : GA F S0 n) (j : MaximalParabolicIndex n) (a : ℝ) : Prop :=
  ∃ ω ∈ Ω, ∃ τ d, IsArchimedeanDiagonal τ d ∧ ∃ k ∈ AdelicMaximalCompactSp S0 n, g = ω * mA d * k ∧ a = root τ j.1 ∧
    ∀ i : MaximalParabolicIndex n, t ≤ root τ i.1 ∧ root τ i.1 ≤ a
def IsΩ (Ω : Set (GA F S0 n)) : Prop := IsCompact Ω ∧ ∀ ω ∈ Ω, ∃ u ∈ adelicUnipotentRadicalSp S0 (wtB n),
  ∃ b : AdelicGL F S0 (Fin n), b.1.val.IsDiag ∧ b.2.val.IsDiag ∧ ω = u * mA b
def IsSect (σ : GA F S0 n → AdelicMetaplecticGroup C M) : Prop := (∀ g, prH C M (σ g) = g) ∧
  ∀ φ, GenFn C M φ → Measurable fun g => φ (σ g)
structure Setup (C : SemilocalMetaplecticCovers ψ n) (M : Mps ψ n) where
  hn : 1 ≤ n
  Rp : Set (Sp n F)
  hR : IsRepsP Rp
  ν : ∀ j : MaximalParabolicIndex n, Measure (adelicUnipotentRadicalSp (F := F) S0 (maximalParabolicWeight n j.1))
  E : ∀ j : MaximalParabolicIndex n, Set (adelicUnipotentRadicalSp (F := F) S0 (maximalParabolicWeight n j.1))
  q : ∀ j, IsQ (ΓG S0 n) _ (ν j) (E j)
  σ : GA F S0 n → AdelicMetaplecticGroup C M
  hσ : IsSect σ
  Ω : Set (GA F S0 n)
  hΩ : IsΩ Ω
  t : ℝ
  ht : 0 < t
def dataOf (m : SymplecticMeasureData F S0 n) (l : LeviMeasureData F S0 n) (ε : AdelicMetaplecticGroup C M → ℂ) (ρ : Submodule ℂ (NormOneAdelicGL F S0 n → ℂ))
    (f : AdelicMetaplecticGroup C M → ℂ) (S : Setup C M) : Data (AdelicMetaplecticGroup C M) where
  Y := GA F S0 n
  μ := m.μ.restrict m.D
  σ := S.σ
  nrm x := quotientNormSp (prH C M x)
  H x := Real.log (AdelicIwasawaHeight (prH C M x))
  ρ := ((n : ℝ) + 1) / 2
  𝒢 := 𝒢 f
  𝒞 := 𝒞 ε f
  𝒟 := 𝒟 l f
  𝒲₁ := 𝒲 ρ f false
  𝒲₂ := 𝒲 ρ f true
  J := MaximalParabolicIndex n
  p := ⟨n, S.hn, le_rfl⟩
  N j := adelicUnipotentRadicalSp (F := F) S0 (maximalParabolicWeight n j.1)
  ν j := (S.ν j).restrict (S.E j)
  nn _ u x := uH C M u.1 * x
  cf _ u := (γH C M (lev u.1))⁻¹
  Γ := S.Rp
  act γ x := liftH C M (ιG S0 γ.1) * x
  e γ := ε (liftH C M (ιG S0 γ.1))
  U := adelicUnipotentRadicalSp (F := F) S0 (maximalParabolicWeight n n)
  νU := S.ν ⟨n, S.hn, le_rfl⟩
  wu u x := (longWeylElementLift C M)⁻¹ * nH C M u.1 * x
  c0 := ε (longWeylElementLift C M)
  ℋ := {h // IsTest f h}
  R h := Rop m.μ h.1
  z t x := splitCentreElement C M t * x
  Sieg y j a := InSiegelSetWithMaxRoot S.Ω S.t (prH C M y) j a
  A := NormOneAdelicGL F S0 n
  μL := l.m.μ.restrict l.m.D
  nL := quotientNormLevi
  mm a x := mH C M a.1 * x
  γ a := (γH C M a.1)⁻¹
  𝒵 := 𝒵 l ρ
end EisensteinContinuation.C
