import Gln.GaussianModel.FormsAsCovers.Correspondence.Main
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Tempered.ExponentBound.Hypotheses

open Filter Complex ComplexConjugate AutomorphicGLn.Statement FormsAsCovers.Close.Spectrum

noncomputable section
namespace GeneralLinearForms.Link.R

section
variable {k : Type} [Field k] [NumberField k]
def Eig (a : Place k → Multiset ℂ) : Prop := ∃ n ≥ 1, ∃ f : FormsOfAllRanks.Statement.Eigenform n k, ∀ᶠ v in cofinite, a v = FormsAsCovers.Statement.params f v
def Sum (a : Place k → Multiset ℂ) : Prop := ∃ l : Multiset (Place k → Multiset ℂ), (∀ c ∈ l, Eig c) ∧ ∀ᶠ v in cofinite, a v = l.bind (· v)
def sub (F : Forms k) (P : F.Form → Prop) : Forms k := ⟨{σ // P σ}, (F.rank ·.1), (F.α ·.1), (F.cond ·.1), (F.arch ·.1)⟩
def Closed (E : (Place k → Multiset ℂ) → Prop) : Prop :=
  ∀ a, E a → E (fun v => (a v).map conj) ∧ ∀ t : ℝ, E fun v => (a v).map (· * (ResidueFieldSize v : ℂ) ^ (-(t * I)))
variable (k) in
def res (γ : ℕ → Multiset ℂ) (v : Place k) : Multiset ℂ := (γ (below v)).map (· ^ LanglandsGroupTheory.primeDegree v)
end

def SequenceTheoremsPassToClosedSubfamily : Prop := ∀ (k : Type) [Field k] [NumberField k] (F : Forms k) (E : (Place k → Multiset ℂ) → Prop), Closed E →
  Nonempty F.ImaginaryQuadraticCuspFormHypotheses → Nonempty (sub F fun σ => E (F.α σ)).ImaginaryQuadraticCuspFormHypotheses
def AdelicHypothesesRestrictToSubfamily : Prop := ∀ (k : Type) [Field k] [NumberField k] (F : Forms k) (V : ∀ n, F.Form → Submodule ℂ (Adelic.G k n → ℂ)) (P : F.Form → Prop),
  (∀ n σ, V n σ ≠ ⊥ → P σ) → Adelic.AdelicCuspFormHypotheses F V → Adelic.AdelicCuspFormHypotheses (sub F P) fun n σ => V n σ.1
def St_cusp : Prop := ∀ (k : Type) [Field k] [NumberField k] [IsImaginaryQuadratic k] (n : ℕ) (φ : Adelic.G k n → ℂ), Adelic.IsCuspidal φ → φ ≠ 0 →
  RamanujanBound.Statement.IsCuspForm fun g => φ (toG g)
def St_sat : Prop := ∀ (k : Type) [Field k] [NumberField k] [IsImaginaryQuadratic k] (n : ℕ), 1 ≤ n → ∀ (v : Place k) (φ : Adelic.G k n → ℂ) (α : Fin n → ℂ),
  Adelic.Fixed (Adelic.congruence n {v} 0) φ → (∀ j, Adelic.hecke v j φ = Adelic.heckeValue n v j (Finset.univ.val.map α) • φ) →
  RamanujanBound.Statement.HasSatake v (fun g => φ (toG g)) α
def Vec : Prop := ∀ (k : Type) [Field k] [NumberField k] [IsImaginaryQuadratic k] (F : Forms k) (V : ∀ n, F.Form → Submodule ℂ (Adelic.G k n → ℂ)),
  Nonempty F.ImaginaryQuadraticCuspFormHypotheses → Adelic.AdelicCuspFormHypotheses F V → ∀ n σ, V n σ ≠ ⊥ → Eig (F.α σ)
def St_vec : Prop := St_cusp → St_sat → Vec
def St_cl : Prop := ∀ (k : Type) [Field k] [NumberField k], Closed (Eig (k := k))
def St_ind : Prop := FormsAsCovers.Summit.Tempered.KnownAtInfinity → ∀ (k : Type) [Field k] [NumberField k] [IsImaginaryQuadratic k] (γ : ℕ → Multiset ℂ), Sum (res k γ) →
  ∃ δ : Place ℚ → Multiset ℂ, Sum δ ∧ ∀ᶠ p : Place ℚ in cofinite, (δ p).sum = (1 + quadChar k (ResidueFieldSize p)) * (γ (ResidueFieldSize p)).sum
def St_mem : Prop := ∀ (k : Type) [Field k] [NumberField k] [IsImaginaryQuadratic k] (Q : RationalCuspForms) (F : Forms k), Q.RationalCuspFormHypotheses → Q.BaseChange F → FormsAsCovers.Statement.Complete Q →
  ∀ (π : Q.Form) (δ : Place ℚ → Multiset ℂ), (∀ᶠ p : Place ℚ in cofinite, ∀ z ∈ Q.α π (ResidueFieldSize p), ‖z‖ = 1) → Sum δ →
    (∀ᶠ p : Place ℚ in cofinite, (δ p).sum = (1 + quadChar k (ResidueFieldSize p)) * (Q.α π (ResidueFieldSize p)).sum) → Eig fun p : Place ℚ => Q.α π (ResidueFieldSize p)
def PlaceOverPrimeBelowAndNorm : Prop := ∀ (k : Type) [Field k] [NumberField k] (p : Nat.Primes), ∀ w ∈ Maass.Legs.primesAbove ℚ p, ∀ v ∈ Maass.Legs.primesAbove k p, below v = ResidueFieldSize w

def Real : Prop := FormsAsCovers.Summit.Tempered.KnownAtInfinity → ∀ (Q : RationalCuspForms) (F : AllForms), AllSatisfyClassicalTheorems Q F → FormsAsCovers.Statement.Complete Q →
  ∀ {L : GaussianFoundations.Lin} [GaussianFoundations.World L] [GaussianFoundations.Integers.Large L] {Θ : GaussianFoundations.Integers.Theta L} {Z : GaussianFoundations.Flow} {N : GaussianFoundations.Integers.Cover Θ Z},
    LanglandsGroupTheory.Equipped L → LanglandsGroupTheory.Labels N (CyclotomicField 4 ℚ) → ∀ π, (LanglandsGroupTheory.Represents Θ fun p : Place ℚ => Q.α π (ResidueFieldSize p)) → Eig fun p : Place ℚ => Q.α π (ResidueFieldSize p)

theorem glue : SequenceTheoremsPassToClosedSubfamily → AdelicHypothesesRestrictToSubfamily → St_cusp → St_sat → St_vec → St_cl → St_ind → St_mem → PlaceOverPrimeBelowAndNorm → Real := by
  intro subP subA cusp sat vec cl ind mem pl hI Q F hK hC L _ _ Θ Z N hE Λ π hπ
  have := FormsAsCovers.Close.cyclotomic
  have : IsImaginaryQuadratic (CyclotomicField 4 ℚ) := FormsAsCovers.Close.isImaginaryQuadratic
  obtain ⟨⟨hP, V, hV⟩, hB⟩ := hK.2 (CyclotomicField 4 ℚ)
  have known : (sub (F _) fun σ => Eig ((F (CyclotomicField 4 ℚ)).α σ)).SatisfiesClassicalTheorems :=
    ⟨subP _ _ _ (cl _) hP, _, subA _ _ V _ (vec cusp sat _ _ V hP hV) hV⟩
  have hr : LanglandsGroupTheory.Represents Θ (res (CyclotomicField 4 ℚ) (Q.α π)) :=
    hπ.restrict Λ (.of_forall fun p w hw v hv => by rw [res, pl _ p w hw v hv])
  obtain ⟨l, -, hl⟩ := FormsAsCovers.Close.exists_forms hE known hr
  obtain ⟨δ, hδ, e⟩ := ind hI _ (Q.α π) ⟨l.map fun σ => (F _).α σ.1, fun c hc => by
    obtain ⟨σ, -, rfl⟩ := Multiset.mem_map.1 hc
    exact σ.2, hl.mono fun v h => by rw [Multiset.bind_map]; exact h⟩
  exact mem _ Q _ hK.1 hB hC π δ (FormsAsCovers.Close.tempered_of_represents hπ).1 hδ e

end GeneralLinearForms.Link.R
