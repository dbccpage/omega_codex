import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.LocalCoefficientSystems
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.StrongApproximation
import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.PrimeTrichotomy
import Gln.Functoriality.SmallRank.HeckeAlgebras.Congruences.InducedPrime

open scoped NumberField TensorProduct Matrix Topology Classical Pointwise
open IsDedekindDomain NumberField AutomorphyLiftingStatement CharactersWithLocalConditions
open CellEstimates.HeckeCongruences (forms StabTriv)
open AutomorphicComparison (Rp)
open WeilDeligneTheory (Mat Pt)

set_option linter.unusedSectionVars false
namespace DefiniteUnitaryGroup

theorem cop {k : Type} [Field k] [NumberField k] (w : Pl k) {a b : ℕ} (h : a.Coprime b)
    (ha : (a : 𝓞 k) ∈ w.asIdeal) (hb : (b : 𝓞 k) ∈ w.asIdeal) : False := by
  obtain ⟨x, y, e⟩ := (Nat.Coprime.cast (R := 𝓞 k) h)
  exact w.isPrime.ne_top ((Ideal.eq_top_iff_one _).2
    (e ▸ add_mem (Ideal.mul_mem_left _ _ ha) (Ideal.mul_mem_left _ _ hb)))

theorem fin_over {k : Type} [Field k] [NumberField k] {N : ℕ} (h : N ≠ 0) :
    {w : Pl k | (N : 𝓞 k) ∈ w.asIdeal}.Finite :=
  (Ideal.finite_factors (I := Ideal.span {(N : 𝓞 k)}) (by simpa using h)).subset fun w hw =>
    Ideal.dvd_span_singleton.2 hw

theorem adj_ext {O A : Type} [CommRing O] [Ring A] [Algebra O A] [Algebra O ℂ] {I : Type} {T : I → A}
    {φ ψ : Algebra.adjoin O (Set.range T) →ₐ[O] ℂ}
    (h : ∀ i, φ ⟨T i, Algebra.subset_adjoin ⟨i, rfl⟩⟩ = ψ ⟨T i, Algebra.subset_adjoin ⟨i, rfl⟩⟩) : φ = ψ := by
  ext ⟨x, hx⟩
  induction hx using Algebra.adjoin_induction with
  | mem _ h' => obtain ⟨i, rfl⟩ := h'; exact h i
  | algebraMap o => exact (φ.commutes o).trans (ψ.commutes o).symm
  | add a b ha hb e f => exact (map_add φ ⟨a, ha⟩ ⟨b, hb⟩).trans ((congrArg₂ _ e f).trans (map_add ψ ⟨a, ha⟩ ⟨b, hb⟩).symm)
  | mul a b ha hb e f => exact (map_mul φ ⟨a, ha⟩ ⟨b, hb⟩).trans ((congrArg₂ _ e f).trans (map_mul ψ ⟨a, ha⟩ ⟨b, hb⟩).symm)

def ExB : Prop := ∀ (m l : ℕ) [Fact l.Prime] (F E₀ : Fld) [NumberField ↥(F ⊔ E₀)] [IsCMField ↥(F ⊔ E₀)]
  (C : AdConj ↥(F ⊔ E₀)) (S : Finset (Pl ↥(F ⊔ E₀))), TR F → ImaginaryQuadratic E₀ → m.Prime → m ≠ 2 → m < l →
  HasSplitImaginaryQuadratic ↥(F ⊔ E₀) l → S.Nonempty → (∀ w ∈ S, conjPlace _ w ≠ w ∧ conjPlace _ w ∈ S ∧ (l : 𝓞 ↥(F ⊔ E₀)) ∉ w.asIdeal) →
  (∀ w : Pl ↥(F ⊔ E₀), conjPlace _ w = w → IsUnramifiedOverRat w) →
  ∃ (B : Type) (_ : DivisionRing B) (_ : Algebra ↥(F ⊔ E₀) B) (_ : StarRing B) (_ : StarModule ↥(F ⊔ E₀) B)
    (_ : FiniteDimensional ↥(F ⊔ E₀) B), Datum B m C S ∧ ReducedNormSurjectiveNormOne m ↥(F ⊔ E₀) B
theorem exists_algebra_of_cyclicExtensionChoice (a : TKn) (b : CyclicExtensionChoice) : ExB := fun m _ _ F E₀ _ _ C S hF hE hm h2 _ _ S0 hS un => by
  obtain ⟨L, _, _, _, σ, cL, x, h⟩ := b m F E₀ S hF hE hm h2 S0 fun w hw => ⟨(hS w hw).1, (hS w hw).2.1⟩
  exact a m _ C S L σ cL x hm h2 S0 (fun w hw => ⟨(hS w hw).1, (hS w hw).2.1⟩) un h

theorem ex_setup (T : DefiniteUnitaryStatements) (h33 : ExB) {m : ℕ} (hm : m.Prime) (h2 : m ≠ 2) {F E₀ : Fld}
    [NumberField ↥(F ⊔ E₀)] [IsCMField ↥(F ⊔ E₀)] (hF : TR F) (hE : ImaginaryQuadratic E₀) (C : AdConj ↥(F ⊔ E₀))
    (un : ∀ P : Ideal Zb, P.IsMaximal → Ine P ⊓ Gal F ≤ Gal E₀)
    (sp : ∀ P : Ideal Zb, P.IsMaximal → ¬ UnramAt P F → SplitAt P F E₀) (S : Finset (Pl ↥(F ⊔ E₀)))
    (N : ℕ) (S0 : S.Nonempty) (hS : ∀ w ∈ S, conjPlace _ w ≠ w ∧ conjPlace _ w ∈ S) :
    ∃ (l : ℕ) (_ : Fact l.Prime) (B : Type) (_ : DivisionRing B) (_ : Algebra ↥(F ⊔ E₀) B) (_ : StarRing B)
      (_ : StarModule ↥(F ⊔ E₀) B) (_ : FiniteDimensional ↥(F ⊔ E₀) B), m < l ∧ N < l ∧ HasSplitImaginaryQuadratic ↥(F ⊔ E₀) l ∧
      (∀ w ∈ S, (l : 𝓞 ↥(F ⊔ E₀)) ∉ w.asIdeal) ∧ ReducedNormSurjectiveNormOne m ↥(F ⊔ E₀) B ∧ Nonempty (Setup m B C S) := by
  obtain ⟨d, δ, d0, e, hδ⟩ := hE
  have mδ : δ ∈ F ⊔ E₀ := (le_sup_right : E₀ ≤ F ⊔ E₀) (hδ ▸ IntermediateField.mem_adjoin_simple_self ℚ δ)
  obtain ⟨l, _, h1, h3⟩ := (T.emb ↥(F ⊔ E₀)).2.2 d ⟨δ, mδ⟩ (m + N + ∑ w ∈ S, Ideal.absNorm w.asIdeal) d0
    (Subtype.ext (by simpa using e))
  have hl : ∀ w ∈ S, (l : 𝓞 ↥(F ⊔ E₀)) ∉ w.asIdeal := fun w hw h => by
    have := Finset.single_le_sum (f := fun w : Pl ↥(F ⊔ E₀) => Ideal.absNorm w.asIdeal)
      (fun _ _ => Nat.zero_le _) hw
    exact cop w (Nat.coprime_of_lt_prime (Ideal.absNorm_eq_zero_iff.not.2 w.ne_bot) (by omega) Fact.out) h
      (Ideal.absNorm_mem _)
  have uq : ∀ w : Pl ↥(F ⊔ E₀), conjPlace _ w = w → IsUnramifiedOverRat w := fun w hw => by
    obtain ⟨P, hP, ho⟩ := WeilDeligneTheory.exists_over _ w
    have a := (T.pl F E₀ hF ⟨d, δ, d0, e, hδ⟩).2 P w hP ho
    have b : UnramAt P F := by
      by_contra h
      exact a.1.2 (sp P hP h) hw
    exact a.2.1 fun g hg => mem_Gal_sup.2 ⟨b hg, un P hP ⟨hg, b hg⟩⟩
  obtain ⟨B, _, _, _, _, this, D, kn⟩ := h33 m l F E₀ C S hF ⟨d, δ, d0, e, hδ⟩ hm h2 (by omega) h3 S0
    (fun w hw => ⟨(hS w hw).1, (hS w hw).2, hl w hw⟩) uq
  exact ⟨l, inferInstance, B, inferInstance, inferInstance, inferInstance, inferInstance, this, by omega,
    by omega, h3, hl, kn, mkSetup T hm h2 D uq⟩

end DefiniteUnitaryGroup
