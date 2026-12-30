import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingTotallyReal.MonodromyStatement
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalGlobalCompatibility.TrivialMonodromy
import Gln.Functoriality.SmallRank.LocalFields.WeilGroup.NilpotentExpLog
import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingRings.FontaineLaffailleStatements
import Gln.Functoriality.SmallRank.GaloisRepresentations.TensorProductLifting.UnipotentTensorKernel
import Gln.Functoriality.SmallRank.GaloisRepresentations.WeilDeligne.PrimitiveTraces
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglandsRankOne.GaloisSide
import Gln.Functoriality.SmallRank.GaloisRepresentations.WeilDeligne.Main
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalGlobalCompatibility.OrthogonalUnipotent
import Gln.Functoriality.SmallRank.GaloisRepresentations.RankOne.DeterminantNormalisations
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement Polynomial
open AutomorphicRepresentationsGL (Cusp)
noncomputable section
namespace AutomorphyLifting.MonodromyCompatibility
open AutomorphyLifting.E AutomorphyLifting.X AutomorphyLifting.Y
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HarrisFields Fil HasCongruentHeckePolynomials GaloisPatchingTheorem
variable {l n : ℕ} [Fact l.Prime]
def parameterJordanType {x : WeilDeligneTheory.Pt} (φ : WeilDeligneTheory.Par x) : Multiset ℕ :=
  φ.bind fun a => Multiset.replicate ⌊(a.1.1.1 1).re⌋₊ (a.1.2 + 1)
def recT {K : Fld} [NumberField K] (π : Cusp K (Fin n)) (P : Ideal Zb) (hP : P.IsMaximal) : WeilDeligneTheory.Par (pt K P hP) :=
  AutomorphicRepresentationsGL.rec' (pt K P hP) _ ((π.loc (pt K P hP).v).tw ((1 - (n : ℂ)) / 2))
def localWeilDeligneParameter (K : Fld) [NumberField K] (P : Ideal Zb) (hP : P.IsMaximal) (ι : Ql l ≃+* ℂ) (r : Rep n (Ol l)) :
    WeilDeligneTheory.Par (pt K P hP) :=
  WeilDeligneTheory.wdPar (pt K P hP) ι fun g => (gen r g).val
def Dom {s : ℕ} (b : Fin s → ℕ) (lam : Multiset ℕ) : Prop :=
  ∀ I : Finset (Fin s), ∑ j ∈ I, b j ≤ (lam.map fun k => min k I.card).sum
def GRm {s : ℕ} (lam : Multiset ℕ) (b : Fin s → ℕ) : Prop :=
  ∃ (t : ℕ) (f : Fin t → ℕ) (M : Fin t → Finset (Fin s)), (Finset.univ.val.map f) = lam ∧
    (∀ j, (M j).card = f j) ∧ ∀ i : Fin s, (Finset.univ.filter fun j => i ∈ M j).card = b i
def GaloisInertiaSatisfiesJordanTypeEquations (K : Fld) (P : Ideal Zb) {s : ℕ} (b : Fin s → ℕ) (r : Rep n (Ol l)) : Prop :=
  ∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ g ∈ Ine P ⊓ Gal K ⊓ Gal N, TameTaylorWilesSystems.JordanTypeEquations b (fun _ => (1 : Ql l)) (gen r g).val
structure Hy (C : ℕ) (K : Fld) [NumberField K] (ι : Ql l ≃+* ℂ) (π : Cusp K (Fin n)) (r : Rep n (Ol l)) : Prop where
  big : C < l
  one : 1 < n
  fd : Fd K
  cyc : n * n < (Gal (cyc l)).relIndex (Gal K)
  conjSelfDual₂ : IsUnitaryConjSelfDual π
  ra : π.IsRegularAlgebraic
  attachedMonodromyRep : IsAttachedHalfExponent π ι (hf n) r
  adequate₂ : Big K (red r)
  sph : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → Sph π P

def JtX : Prop := ∀ n : ℕ, ∃ C : ℕ, ∀ (l : ℕ) [Fact l.Prime] (K : Fld) [NumberField K] (ι : Ql l ≃+* ℂ)
  (π : Cusp K (Fin n)) (r : Rep n (Ol l)), Hy C K ι π r →
  ∀ P (hP : P.IsMaximal), (l : Zb) ∉ P → parameterJordanType (localWeilDeligneParameter K P hP ι r) = parameterJordanType (recT π P hP)
def SpX : Prop := ∀ n : ℕ, ∃ C : ℕ, ∀ (l : ℕ) [Fact l.Prime] (K : Fld) [NumberField K] (ι : Ql l ≃+* ℂ)
  (π : Cusp K (Fin n)) (r : Rep n (Ol l)), Hy C K ι π r →
  ∀ P (hP : P.IsMaximal), (l : Zb) ∉ P → ∀ (a : WeilDeligneTheory.BoundedIrreducibleWeilCharacter (pt K P hP).k (pt K P hP).P) (j : ℕ) (x : ℝ),
    recT π P hP = {((a, j), x)} →
    ∃ (a' : WeilDeligneTheory.BoundedIrreducibleWeilCharacter (pt K P hP).k (pt K P hP).P) (x' : ℝ), localWeilDeligneParameter K P hP ι r = {((a', j), x')} ∧ (∀ g ∈ WeilDeligneTheory.LocalInertiaGroup (pt K P hP).k (pt K P hP).P, a'.1 g = a.1 g) ∧
      ∃ z : ℂ, z ^ ((j + 1) * ⌊(a.1 1).re⌋₊) = 1 ∧ ∀ g ∈ WeilDeligneTheory.WW (pt K P hP).k (pt K P hP).P,
        a'.1 g * WeilDeligneTheory.nrm (pt K P hP).k (pt K P hP).P x' g =
          z ^ WeilDeligneTheory.deg (pt K P hP).k (pt K P hP).P g * (a.1 g * WeilDeligneTheory.nrm (pt K P hP).k (pt K P hP).P x g)
def LocalGlobalRankThreeTotallyReal : Prop := ∃ C : ℕ, ∀ (l : ℕ) [Fact l.Prime] (ι : Ql l ≃+* ℂ) (π : AutomorphicRepresentationsGL.FC 3) (r : Rep 3 (Ol l)), C < l →
  π.IsRegularAlgebraicSelfDual → 9 < (Gal (cyc l)).relIndex (Gal π.k) → AutomorphyLifting.TrivialMonodromyCompatibility.IsAttachedSemisimple π l ι r → Big π.k (red r) →
  (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → Sph π.π P) →
  ∀ P hP, (l : Zb) ∉ P → WeilDeligneTheory.wdPar (π.pt P hP) ι (fun g => (gen r g).val) = π.normalizedTwistParameter P hP

def Comb : Prop := ∀ (n : ℕ) (lam mu : Multiset ℕ), 0 ∉ lam → 0 ∉ mu → lam.sum = n → mu.sum = n →
  (∀ (s : ℕ) (b : Fin s → ℕ), (∀ j, 0 < b j) → ∑ j, b j = n → (GRm lam b ↔ Dom b mu)) → lam = mu
def GaloisJordanTypeDominance : Prop := ∀ (l n : ℕ) [Fact l.Prime] (K : Fld) [NumberField K] (ι : Ql l ≃+* ℂ) (r : Rep n (Ol l))
  (P : Ideal Zb) (hP : P.IsMaximal), (l : Zb) ∉ P → IsRep (Gal K) r →
  0 ∉ parameterJordanType (localWeilDeligneParameter K P hP ι r) ∧ (parameterJordanType (localWeilDeligneParameter K P hP ι r)).sum = n ∧
  ∀ (s : ℕ) (b : Fin s → ℕ), (∀ j, 0 < b j) → ∑ j, b j = n → (GaloisInertiaSatisfiesJordanTypeEquations K P b r ↔ Dom b (parameterJordanType (localWeilDeligneParameter K P hP ι r)))
def GalUp : Prop := ∀ (l n : ℕ) [Fact l.Prime] (K K' : Fld) (P : Ideal Zb) (r : Rep n (Ol l)) (s : ℕ)
  (b : Fin s → ℕ), K ≤ K' → FiniteDimensional ℚ K' → (GaloisInertiaSatisfiesJordanTypeEquations K P b r ↔ GaloisInertiaSatisfiesJordanTypeEquations K' P b r)
def AutomorphicJordanTypeIwahori : Prop := ∀ (n : ℕ) (K : Fld) [NumberField K] (π : Cusp K (Fin n)) (P : Ideal Zb) (hP : P.IsMaximal),
  0 < n → π.Unitary → HasIwahoriFixedVector π P → 0 ∉ parameterJordanType (recT π P hP) ∧ (parameterJordanType (recT π P hP)).sum = n ∧
  ∀ (s : ℕ) (b : Fin s → ℕ), (∀ j, 0 < b j) → ∑ j, b j = n → (HasParahoricFixedVector π P b ↔ GRm (parameterJordanType (recT π P hP)) b)
def BcJ : Prop := ∀ n : ℕ, ∃ C : ℕ, ∀ C' : ℕ, C ≤ C' → ∀ (l : ℕ) [Fact l.Prime] (K : Fld) [NumberField K]
  (ι : Ql l ≃+* ℂ) (π : Cusp K (Fin n)) (r : Rep n (Ol l)), Hy C' K ι π r → ∀ P (hP : P.IsMaximal), (l : Zb) ∉ P →
  ∃ (K' : Fld) (_ : NumberField K') (π' : Cusp K' (Fin n)), K ≤ K' ∧ Hy C' K' ι π' r ∧ HasIwahoriFixedVector π' P ∧
    parameterJordanType (recT π' P hP) = parameterJordanType (recT π P hP)
end AutomorphyLifting.MonodromyCompatibility
end
end
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement Polynomial
open AutomorphicRepresentationsGL (Cusp)
noncomputable section
namespace AutomorphyLifting.MonodromyCompatibility
open AutomorphyLifting.E AutomorphyLifting.X AutomorphyLifting.Y
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HarrisFields Fil HasCongruentHeckePolynomials GaloisPatchingTheorem
def JordanTypeTotallyReal : Prop := ∀ n : ℕ, ∃ C : ℕ, ∀ (l : ℕ) [Fact l.Prime] (ι : Ql l ≃+* ℂ) (π : AutomorphicRepresentationsGL.FC n) (r : Rep n (Ol l)),
  C < l → n.Prime → π.IsRegularAlgebraicSelfDual → n * n < (Gal (cyc l)).relIndex (Gal π.k) → AutomorphyLifting.TrivialMonodromyCompatibility.IsAttachedSemisimple π l ι r → Big π.k (red r) →
  (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → Sph π.π P) →
  ∀ P hP, (l : Zb) ∉ P → parameterJordanType (WeilDeligneTheory.wdPar (π.pt P hP) ι (fun g => (gen r g).val)) = parameterJordanType (π.normalizedTwistParameter P hP)
def BaseChangeTotallyRealIwahori : Prop := ∀ n : ℕ, ∃ C : ℕ, ∀ C' : ℕ, C ≤ C' → ∀ (l : ℕ) [Fact l.Prime] (ι : Ql l ≃+* ℂ) (π : AutomorphicRepresentationsGL.FC n)
  (r : Rep n (Ol l)), C' < l → n.Prime → π.IsRegularAlgebraicSelfDual → n * n < (Gal (cyc l)).relIndex (Gal π.k) → AutomorphyLifting.TrivialMonodromyCompatibility.IsAttachedSemisimple π l ι r →
  Big π.k (red r) → (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → Sph π.π P) → ∀ P hP, (l : Zb) ∉ P →
  ∃ (K' : Fld) (_ : NumberField K') (π' : Cusp K' (Fin n)), π.k ≤ K' ∧ Hy C' K' ι π' r ∧ HasIwahoriFixedVector π' P ∧
    parameterJordanType (recT π' P hP) = parameterJordanType (π.normalizedTwistParameter P hP)
def OrthogonalMonodromyRankThree : Prop := ∀ (l : ℕ) [Fact l.Prime] (ι : Ql l ≃+* ℂ) (π : AutomorphicRepresentationsGL.FC 3) (r : Rep 3 (Ol l)),
  π.IsRegularAlgebraicSelfDual → AutomorphyLifting.TrivialMonodromyCompatibility.IsAttachedSemisimple π l ι r → Big π.k (red r) →
  ∀ P hP, (l : Zb) ∉ P → parameterJordanType (WeilDeligneTheory.wdPar (π.pt P hP) ι (fun g => (gen r g).val)) ≠ {2, 1}
def FrobeniusCompatibilitySpecialRankThree : Prop := ∀ (l : ℕ) [Fact l.Prime] (ι : Ql l ≃+* ℂ) (π : AutomorphicRepresentationsGL.FC 3) (r : Rep 3 (Ol l)),
  π.IsRegularAlgebraicSelfDual → AutomorphyLifting.TrivialMonodromyCompatibility.IsAttachedSemisimple π l ι r → Big π.k (red r) →
  ∀ P hP, (l : Zb) ∉ P → parameterJordanType (WeilDeligneTheory.wdPar (π.pt P hP) ι (fun g => (gen r g).val)) = {3} →
    parameterJordanType (π.normalizedTwistParameter P hP) = {3} → WeilDeligneTheory.wdPar (π.pt P hP) ι (fun g => (gen r g).val) = π.normalizedTwistParameter P hP
end AutomorphyLifting.MonodromyCompatibility
end
end
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement Polynomial
open AutomorphicRepresentationsGL (Cusp)
noncomputable section
namespace AutomorphyLifting.MonodromyCompatibility
open AutomorphyLifting.E AutomorphyLifting.X AutomorphyLifting.Y
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HarrisFields Fil HasCongruentHeckePolynomials GaloisPatchingTheorem
theorem jordanTypeCM_of_exactMonodromy (hM : ExactMonodromy) (hC : Comb) (hG : GaloisJordanTypeDominance) (hU : GalUp) (hA : AutomorphicJordanTypeIwahori) (hB : BcJ) : JtX := by
  intro n
  obtain ⟨C₁, h1⟩ := hM n
  obtain ⟨C₂, h2⟩ := hB n
  refine ⟨max C₁ C₂, ?_⟩
  intro l _ K _ ι π r hy P hP hl
  obtain ⟨K', _, π', hKK', hy', hIw, hjt⟩ := h2 (max C₁ C₂) (le_max_right _ _) l K ι π r hy P hP hl
  rw [← hjt]
  obtain ⟨h0g, hsg, hg⟩ := hG l n K ι r P hP hl hy.attachedMonodromyRep.1
  obtain ⟨h0a, hsa, ha⟩ := hA n K' π' P hP (by have := hy.one; omega) hy'.conjSelfDual₂.1 hIw
  symm
  refine hC n _ _ h0a h0g hsa hsg fun s b hb hsum => ?_
  rw [← ha s b hb hsum, ← hg s b hb hsum, hU l n K K' P r s b hKK' inferInstance]
  exact h1 l K' ι π' r (lt_of_le_of_lt (le_max_left _ _) hy'.big) hy'.one hy'.fd hy'.cyc hy'.conjSelfDual₂ hy'.ra
    hy'.attachedMonodromyRep hy'.adequate₂ hy'.sph P hP hl hIw s b hb hsum
end AutomorphyLifting.MonodromyCompatibility
end
end
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement Polynomial
open AutomorphicRepresentationsGL (Cusp)
noncomputable section
namespace AutomorphyLifting.MonodromyCompatibility
open AutomorphyLifting.E AutomorphyLifting.X AutomorphyLifting.Y
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HarrisFields Fil HasCongruentHeckePolynomials GaloisPatchingTheorem
namespace JordanTypeDimensionThree
theorem dim_pos {k : Fld} {P : Ideal Zb} (a : WeilDeligneTheory.BoundedIrreducibleWeilCharacter k P) : 1 ≤ ⌊(a.1 1).re⌋₊ := by
  obtain ⟨m, ρ, -, hI, -, he⟩ := a.2
  have h1 : (1 : G) ∈ WeilDeligneTheory.WW k P := one_mem _
  have : a.1 1 = (m : ℂ) := by
    rw [he]; simp only [WeilDeligneTheory.ch, WeilDeligneTheory.subgroupExtendByZero₃, dif_pos h1]
    have : (⟨1, h1⟩ : WeilDeligneTheory.WW k P) = 1 := rfl
    rw [this, map_one, Matrix.trace_one, Fintype.card_fin]
  rw [this, Complex.natCast_re, Nat.floor_natCast]
  exact hI.1
theorem exists_two_le_mem_parameterJordanType {x : WeilDeligneTheory.Pt} {φ : WeilDeligneTheory.Par x} (h : ¬ AutomorphyLifting.TrivialMonodromyCompatibility.NoN φ) : ∃ k ∈ parameterJordanType φ, 2 ≤ k := by
  simp only [AutomorphyLifting.TrivialMonodromyCompatibility.NoN, not_forall] at h
  obtain ⟨e, he, hj⟩ := h
  refine ⟨e.1.2 + 1, ?_, by omega⟩
  simp only [parameterJordanType, Multiset.mem_bind, Multiset.mem_replicate]
  exact ⟨e, he, by have := dim_pos e.1.1; omega, rfl⟩
theorem sum_zero {t : Multiset ℕ} (h0 : 0 ∉ t) (hs : t.sum = 0) : t = 0 := by
  rw [Multiset.sum_eq_zero_iff] at hs
  rcases Multiset.empty_or_exists_mem t with h | ⟨x, hx⟩
  · exact h
  · exact absurd (hs x hx ▸ hx) h0
theorem eq_three {s : Multiset ℕ} (h0 : 0 ∉ s) (hs : s.sum = 3) (hne : s ≠ {2, 1}) (h2 : ∃ k ∈ s, 2 ≤ k) :
    s = {3} := by
  obtain ⟨k, hk, hk2⟩ := h2
  obtain ⟨t, rfl⟩ := Multiset.exists_cons_of_mem hk
  rw [Multiset.sum_cons] at hs
  have h0t : 0 ∉ t := fun h => h0 (Multiset.mem_cons_of_mem h)
  have hk3 : k = 2 ∨ k = 3 := by omega
  rcases hk3 with rfl | rfl
  · exfalso; apply hne
    rcases Multiset.empty_or_exists_mem t with h | ⟨x, hx⟩
    · subst h; simp at hs
    · obtain ⟨u, rfl⟩ := Multiset.exists_cons_of_mem hx
      rw [Multiset.sum_cons] at hs
      have hx0 : x ≠ 0 := fun e => h0t (e ▸ Multiset.mem_cons_self _ _)
      have hx1 : x = 1 := by omega
      have hu : u = 0 := sum_zero (fun h => h0t (Multiset.mem_cons_of_mem h)) (by omega)
      subst hx1; subst hu; rfl
  · have : t = 0 := sum_zero h0t (by omega)
    subst this; rfl
end JordanTypeDimensionThree
open JordanTypeDimensionThree
theorem jordanTypeTotallyReal_of_baseChange (hM : ExactMonodromy) (hC : Comb) (hG : GaloisJordanTypeDominance) (hU : GalUp) (hA : AutomorphicJordanTypeIwahori) (hB : BaseChangeTotallyRealIwahori) : JordanTypeTotallyReal := by
  intro n
  obtain ⟨C₁, h1⟩ := hM n
  obtain ⟨C₂, h2⟩ := hB n
  refine ⟨max C₁ C₂, ?_⟩
  intro l _ ι π r hl hn hR hc hA' hBg hS P hP hlP
  obtain ⟨K', _, π', hKK', hy', hIw, hjt⟩ := h2 (max C₁ C₂) (le_max_right _ _) l ι π r hl hn hR hc hA' hBg hS P hP hlP
  rw [← hjt]
  obtain ⟨h0g, hsg, hg⟩ := hG l n π.k ι r P hP hlP hA'.1.1
  obtain ⟨h0a, hsa, ha⟩ := hA n K' π' P hP (by have := hy'.one; omega) hy'.conjSelfDual₂.1 hIw
  symm
  refine hC n _ _ h0a h0g hsa hsg fun s b hb hsum => ?_
  exact (ha s b hb hsum).symm.trans ((h1 l K' ι π' r (lt_of_le_of_lt (le_max_left _ _) hy'.big) hy'.one hy'.fd
    hy'.cyc hy'.conjSelfDual₂ hy'.ra hy'.attachedMonodromyRep hy'.adequate₂ hy'.sph P hP hlP hIw s b hb hsum).trans
    ((hU l n π.k K' P r s b hKK' inferInstance).symm.trans (hg s b hb hsum)))
theorem localGlobalRankThreeTotallyReal_of_jordanType (h1 : AutomorphyLifting.TrivialMonodromyCompatibility.LocalGlobalTrivialMonodromyTotallyReal) (hG : GaloisJordanTypeDominance) (hJ : JordanTypeTotallyReal) (hO : OrthogonalMonodromyRankThree) (hF : FrobeniusCompatibilitySpecialRankThree) : LocalGlobalRankThreeTotallyReal := by
  obtain ⟨C, hC⟩ := hJ 3
  refine ⟨C, fun l _ ι π r hl hR h9 hA hB hS P hP hlP => ?_⟩
  by_cases hN : AutomorphyLifting.TrivialMonodromyCompatibility.NoN (π.normalizedTwistParameter P hP)
  · exact h1 3 π l ι r Nat.prime_three hR hA P hP hlP hN
  · have hjt := hC l ι π r hl Nat.prime_three hR h9 hA hB hS P hP hlP
    obtain ⟨h0, hs, -⟩ := hG l 3 π.k ι r P hP hlP hA.1.1
    have h3 : parameterJordanType (WeilDeligneTheory.wdPar (π.pt P hP) ι (fun g => (gen r g).val)) = {3} :=
      eq_three h0 hs (hO l ι π r hR hA hB P hP hlP) (hjt ▸ exists_two_le_mem_parameterJordanType hN)
    exact hF l ι π r hR hA hB P hP hlP h3 (hjt ▸ h3)
end AutomorphyLifting.MonodromyCompatibility
end
end
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement Polynomial
open AutomorphicRepresentationsGL (Cusp)
noncomputable section
namespace AutomorphyLifting.MonodromyCompatibility
open AutomorphyLifting.E AutomorphyLifting.X AutomorphyLifting.Y
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HarrisFields Fil HasCongruentHeckePolynomials GaloisPatchingTheorem

namespace JordanTypePartSums
lemma gal_anti {K K' : Fld} (h : K ≤ K') : Gal K' ≤ Gal K :=
  IntermediateField.fixingSubgroup_antitone h
end JordanTypePartSums

theorem galUp : GalUp := by
  intro l n _ K K' P r s b hKK' hfd
  constructor
  · rintro ⟨N, hN, hg⟩
    refine ⟨N, hN, fun g hgm => hg g ?_⟩
    obtain ⟨⟨h1, h2⟩, h3⟩ := Subgroup.mem_inf.1 hgm |>.imp_left Subgroup.mem_inf.1
    exact Subgroup.mem_inf.2 ⟨Subgroup.mem_inf.2 ⟨h1, JordanTypePartSums.gal_anti hKK' h2⟩, h3⟩
  · rintro ⟨N, hN, hg⟩
    have := hN
    refine ⟨N ⊔ K', inferInstance, fun g hgm => hg g ?_⟩
    obtain ⟨⟨h1, h2⟩, h3⟩ := Subgroup.mem_inf.1 hgm |>.imp_left Subgroup.mem_inf.1
    rw [Gal_sup] at h3
    obtain ⟨h4, h5⟩ := Subgroup.mem_inf.1 h3
    exact Subgroup.mem_inf.2 ⟨Subgroup.mem_inf.2 ⟨h1, h5⟩, h4⟩

end AutomorphyLifting.MonodromyCompatibility
end
end
section
open scoped Matrix Classical
open Finset Module
noncomputable section
namespace AutomorphyLifting.MonodromyCompatibility.JordanTypePartSums

theorem sum_range_ite_sub_succ_eq (d : ℕ → ℤ) (J m : ℕ) :
    ∑ j ∈ range m, (if J ≤ j then d j - d (j + 1) else 0) = d (min J m) - d m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, ih]
    by_cases h : J ≤ m
    · rw [if_pos h, min_eq_left h, min_eq_left (by omega)]; ring
    · rw [if_neg h, min_eq_right (by omega), min_eq_right (by omega)]; ring

theorem comb (n : ℕ) (e d r : ℕ → ℕ) (he : ∀ j, e j + d (j + 1) = d j) (hd : ∀ j, d j + r (j + 1) = r j)
    (hn : r n = 0) (J : ℕ) : ∑ j ∈ range n, e j * min (j + 1) J + r J = r 0 := by
  have hr : ∀ j, n ≤ j → r j = 0 := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base => exact hn
    | succ j _ ih => have := hd j; omega
  have hd0 : ∀ j, n ≤ j → d j = 0 := fun j hj => by have := hd j; have := hr j hj; omega
  have T : ∀ J, ∑ j ∈ range n, (if J ≤ j then e j else 0) = d J := by
    intro J
    have h1 := sum_range_ite_sub_succ_eq (fun j => (d j : ℤ)) J n
    have h2 : ∑ j ∈ range n, (if J ≤ j then (e j : ℤ) else 0) =
        ∑ j ∈ range n, (if J ≤ j then (d j : ℤ) - d (j + 1) else 0) :=
      sum_congr rfl fun j _ => by
        have := he j
        split_ifs
        · omega
        · rfl
    rw [h1] at h2
    have h3 : (d (min J n) : ℤ) - d n = d J := by
      rw [hd0 n le_rfl]
      by_cases h : J ≤ n
      · rw [min_eq_left h]; simp
      · rw [min_eq_right (by omega), hd0 J (by omega), hd0 n le_rfl]; simp
    have h4 := h2.trans h3
    exact_mod_cast h4
  induction J with
  | zero => simp
  | succ J ih =>
    have e1 : ∑ j ∈ range n, e j * min (j + 1) (J + 1) =
        ∑ j ∈ range n, e j * min (j + 1) J + ∑ j ∈ range n, (if J ≤ j then e j else 0) := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun j _ => ?_
      by_cases h : J ≤ j
      · rw [if_pos h, min_eq_right (by omega), min_eq_right (by omega)]; ring
      · rw [if_neg h, min_eq_left (by omega), min_eq_left (by omega)]; ring
    rw [e1, T J]
    have := hd J
    omega

theorem finrank_ker_inf_range_pow_add_finrank_range_pow_succ {E W : Type} [Field E] [AddCommGroup W] [Module E W] [FiniteDimensional E W]
    (f : Module.End E W) (j : ℕ) :
    finrank E (LinearMap.ker f ⊓ LinearMap.range (f ^ j) : Submodule E W) +
      finrank E (LinearMap.range (f ^ (j + 1))) = finrank E (LinearMap.range (f ^ j)) := by
  set p := LinearMap.range (f ^ j)
  let g : p →ₗ[E] W := f ∘ₗ p.subtype
  have h1 := LinearMap.finrank_range_add_finrank_ker g
  have h2 : LinearMap.range g = LinearMap.range (f ^ (j + 1)) := by
    rw [LinearMap.range_comp, Submodule.range_subtype, pow_succ', Module.End.mul_eq_comp,
      LinearMap.range_comp]
  have h3 : finrank E (LinearMap.ker g) = finrank E (LinearMap.ker f ⊓ p : Submodule E W) := by
    rw [← Submodule.finrank_map_subtype_eq p (LinearMap.ker g), LinearMap.ker_comp,
      Submodule.map_comap_subtype, inf_comm]
  rw [← h2, ← h3]; omega

theorem rank_map_eq {E E' : Type} [Field E] [Field E'] (ι : E →+* E') {a : ℕ}
    (M : Matrix (Fin a) (Fin a) E) : (M.map ι).rank = M.rank := by
  apply le_antisymm
  · have := TameTaylorWilesSystems.TameRingJordanTypes.rank_mono (RingHom.id E) ι (fun x hx => by
      rw [RingHom.mem_ker] at hx ⊢; simp [show x = 0 from hx]) M
    simpa using this
  · have := TameTaylorWilesSystems.TameRingJordanTypes.rank_mono ι (RingHom.id E) (fun x hx => by
      rw [RingHom.mem_ker] at hx ⊢; exact (map_eq_zero_iff ι ι.injective).1 hx) M
    simpa using this

theorem exp_rank {E : Type} [Field E] [CharZero E] {a : ℕ} {N : Matrix (Fin a) (Fin a) E}
    (hN : IsNilpotent N) (t : E) (j : ℕ) :
    ((IsNilpotent.exp (t • N) - 1) ^ j).rank ≤ (N ^ j).rank ∧
      (t ≠ 0 → ((IsNilpotent.exp (t • N) - 1) ^ j).rank = (N ^ j).rank) := by
  obtain ⟨Y, c, e⟩ := WeilDeligneTheory.exp_expand (hN.smul t)
  have cXY : Commute (t • N) Y := c _ (.refl _)
  have cXU : Commute (t • N) (1 + t • N * Y) :=
    (Commute.one_right _).add_right ((Commute.refl _).mul_right cXY)
  have hU : IsUnit (1 + t • N * Y) := (cXY.isNilpotent_mul_right (hN.smul t)).isUnit_one_add
  have e2 : (IsNilpotent.exp (t • N) - 1) ^ j = N ^ j * (t ^ j • (1 + t • N * Y) ^ j) := by
    rw [show IsNilpotent.exp (t • N) - 1 = t • N * (1 + t • N * Y) by rw [e]; noncomm_ring,
      cXU.mul_pow, smul_pow, Matrix.mul_smul, Matrix.smul_mul]
  rw [e2]
  refine ⟨Matrix.rank_mul_le_left _ _, fun ht => ?_⟩
  refine Matrix.rank_mul_eq_left_of_isUnit_det _ _ ?_
  rw [Matrix.det_smul]
  exact (isUnit_iff_ne_zero.2 (pow_ne_zero _ (pow_ne_zero j ht))).mul
    ((Matrix.isUnit_iff_isUnit_det _).1 (hU.pow j))

theorem exp_charpoly {E : Type} [Field E] [CharZero E] {a : ℕ} {N : Matrix (Fin a) (Fin a) E}
    (hN : IsNilpotent N) (t : E) :
    (IsNilpotent.exp (t • N)).charpoly = (Polynomial.X - Polynomial.C 1) ^ a :=
  PolarisedDeformation.mt1.charpoly_of_nil (IsNilpotent.isNilpotent_exp_sub_one (hN.smul t))

end AutomorphyLifting.MonodromyCompatibility.JordanTypePartSums
end
end
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement Polynomial
open AutomorphicRepresentationsGL (Cusp)
noncomputable section
namespace AutomorphyLifting.MonodromyCompatibility
open AutomorphyLifting.E AutomorphyLifting.X AutomorphyLifting.Y
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HarrisFields Fil HasCongruentHeckePolynomials GaloisPatchingTheorem
namespace TotallyRealIwahoriBaseChange

theorem bind_replicate {α β : Type} (M : Multiset α) (f : α → ℕ) (b : β) :
    M.bind (fun c => Multiset.replicate (f c) b) = Multiset.replicate (M.map f).sum b := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons a M ih => simp [Multiset.cons_bind, ih, Multiset.replicate_add]

theorem irr_one {k : Fld} {P : Ideal Zb} (c : WeilDeligneTheory.BoundedIrreducibleWeilCharacter k P) : ∃ d : ℕ, c.1 1 = d ∧ WeilDeligneTheory.IsSmoothCharacterBounded True k P d c.1 := by
  obtain ⟨d, ρ, sm, -, bd, e⟩ := c.2
  refine ⟨d, ?_, ρ, sm, fun _ => bd, e⟩
  rw [e, WeilDeligneTheory.ch, WeilDeligneTheory.subgroupExtendByZero_of_mem₂ _ (Subgroup.one_mem _)]
  have : ρ ⟨1, Subgroup.one_mem _⟩ = 1 := map_one ρ
  rw [this, Matrix.trace_one]
  simp

theorem floor_nat (d : ℕ) : ⌊((d : ℂ)).re⌋₊ = d := by simp

theorem dim_res {x y : WeilDeligneTheory.Pt} {s : G} (o : WeilDeligneTheory.Ov x y s) (a : WeilDeligneTheory.BoundedIrreducibleWeilCharacter x.k x.P) :
    ((WeilDeligneTheory.boundedConstituents y.k y.P (WeilDeligneTheory.restrictConjCharacter y.W s a.1)).map fun c => ⌊(c.1 1).re⌋₊).sum = ⌊(a.1 1).re⌋₊ := by
  obtain ⟨d, hd, hB⟩ := irr_one a
  have hs := (o.res LocalCoefficients.wlf.weil hB).sum_boundedConstituents
  have h1 := congrFun hs 1
  rw [WeilDeligneTheory.restrictConjCharacter_of_mem (Subgroup.one_mem _), mul_one, inv_mul_cancel, hd] at h1
  rw [hd, floor_nat]
  have key : ∀ M : Multiset (WeilDeligneTheory.BoundedIrreducibleWeilCharacter y.k y.P), (((M.map fun c => c.1).sum 1 : ℂ)) =
      (((M.map fun c => ⌊(c.1 1).re⌋₊).sum : ℕ) : ℂ) := by
    intro M
    induction M using Multiset.induction_on with
    | empty => simp
    | cons c M ih =>
      obtain ⟨e, he, -⟩ := irr_one c
      simp only [Multiset.map_cons, Multiset.sum_cons, Pi.add_apply, ih, he, floor_nat, Nat.cast_add]
  rw [key] at h1
  exact_mod_cast h1

theorem parameterJordanType_restrict {x y : WeilDeligneTheory.Pt} {s : G} (o : WeilDeligneTheory.Ov x y s) (φ : WeilDeligneTheory.Par x) : parameterJordanType (AutomorphicRepresentationsGL.resP x y s φ) = parameterJordanType φ := by
  unfold parameterJordanType AutomorphicRepresentationsGL.resP
  rw [Multiset.bind_assoc]
  refine Multiset.bind_congr fun a _ => ?_
  have e : ∀ (M : Multiset (WeilDeligneTheory.BoundedIrreducibleWeilCharacter y.k y.P)) (j : ℕ) (t : ℝ),
      (((M.map fun c => ((c, j) : WeilDeligneTheory.IrrF y)).map fun c => ((c, t) : WeilDeligneTheory.IrrF y × ℝ)).bind
        fun b => Multiset.replicate ⌊(b.1.1.1 1).re⌋₊ (b.1.2 + 1)) =
      Multiset.replicate (M.map fun c => ⌊(c.1 1).re⌋₊).sum (j + 1) := by
    intro M j t
    induction M using Multiset.induction_on with
    | empty => simp
    | cons c M ih => simp only [Multiset.map_cons, Multiset.cons_bind, ih, Multiset.sum_cons, Multiset.replicate_add]
  exact (e _ a.1.2 a.2).trans (by rw [dim_res o])

end TotallyRealIwahoriBaseChange
end AutomorphyLifting.MonodromyCompatibility
end
end
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement Polynomial
open AutomorphicRepresentationsGL (Cusp)
noncomputable section
namespace AutomorphyLifting.MonodromyCompatibility
open AutomorphyLifting.E AutomorphyLifting.X AutomorphyLifting.Y
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HarrisFields Fil HasCongruentHeckePolynomials GaloisPatchingTheorem
namespace GaloisSquareCharacter
variable {k : Fld} {P : Ideal Zb}
theorem char_one (a : WeilDeligneTheory.BoundedIrreducibleWeilCharacter k P) (ha : ⌊(a.1 1).re⌋₊ = 1) :
    ∃ f : WeilDeligneTheory.WW k P →* ℂ, (∀ w, ‖f w‖ = 1) ∧ ∀ g, a.1 g = WeilDeligneTheory.subgroupExtendByZero₃ (fun w : WeilDeligneTheory.WW k P => f w) g := by
  obtain ⟨m, ρ, -, -, ⟨C, hC⟩, he⟩ := a.2
  have h1 : (1 : G) ∈ WeilDeligneTheory.WW k P := one_mem _
  have hm : a.1 1 = (m : ℂ) := by
    rw [he]; simp only [WeilDeligneTheory.ch, WeilDeligneTheory.subgroupExtendByZero₃, dif_pos h1]
    have : (⟨1, h1⟩ : WeilDeligneTheory.WW k P) = 1 := rfl
    rw [this, map_one, Matrix.trace_one, Fintype.card_fin]
  rw [hm, Complex.natCast_re, Nat.floor_natCast] at ha
  subst ha
  let f : WeilDeligneTheory.WW k P →* ℂ :=
    { toFun := fun w => ρ w 0 0
      map_one' := by simp
      map_mul' := fun u v => by simp [map_mul, Matrix.mul_apply] }
  have hb : ∀ w, ‖f w‖ ≤ C := fun w => hC w 0 0
  have hle : ∀ w, ‖f w‖ ≤ 1 := by
    intro w
    by_contra h
    rw [not_le] at h
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt C h
    have := hb (w ^ n)
    rw [map_pow, norm_pow] at this
    linarith
  refine ⟨f, fun w => ?_, fun g => ?_⟩
  · have hw : f w * f w⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
    have hn : ‖f w‖ * ‖f w⁻¹‖ = 1 := by rw [← norm_mul, hw, norm_one]
    have := hle w; have := hle w⁻¹
    have h0 : 0 ≤ ‖f w‖ := norm_nonneg _
    have h0' : 0 ≤ ‖f w⁻¹‖ := norm_nonneg _
    nlinarith
  · rw [he]; simp only [WeilDeligneTheory.ch, WeilDeligneTheory.subgroupExtendByZero₃]
    split_ifs <;> simp [f, Matrix.trace_fin_one]
theorem nrm_eq (x : WeilDeligneTheory.Pt) (s : ℝ) (g : G) :
    WeilDeligneTheory.nrm x.k x.P (s : ℂ) g = (((x.q : ℝ) ^ ((WeilDeligneTheory.deg x.k x.P g : ℝ) * s) : ℝ) : ℂ) := by
  unfold WeilDeligneTheory.nrm
  rw [Complex.ofReal_cpow (Nat.cast_nonneg _)]
  push_cast; rfl
theorem q_gt (x : WeilDeligneTheory.Pt) : (1 : ℝ) < x.q := by exact_mod_cast (WeilDeligneTheory.monodromy_and_kummer_and_steinberg.1.phi x).2.2.1
theorem rpow_pow (x : WeilDeligneTheory.Pt) (e : ℝ) (n : ℕ) : ((x.q : ℝ) ^ e) ^ n = (x.q : ℝ) ^ (e * n) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
theorem rpow_inj (x : WeilDeligneTheory.Pt) {e e' : ℝ} (h : (x.q : ℝ) ^ e = (x.q : ℝ) ^ e') : e = e' := by
  have hq := q_gt x
  have hl : 0 < Real.log (x.q : ℝ) := Real.log_pos hq
  have := congrArg Real.log h
  rw [Real.log_rpow (by linarith), Real.log_rpow (by linarith)] at this
  exact mul_right_cancel₀ hl.ne' this
theorem core (x : WeilDeligneTheory.Pt) (a b : WeilDeligneTheory.BoundedIrreducibleWeilCharacter x.k x.P) (ha : ⌊(a.1 1).re⌋₊ = 1) (hb : ⌊(b.1 1).re⌋₊ = 1)
    (u v s t : ℝ)
    (h3 : ∀ g ∈ x.W, (a.1 g * WeilDeligneTheory.nrm x.k x.P u g) ^ 3 = (b.1 g * WeilDeligneTheory.nrm x.k x.P v g) ^ 3)
    (hs : ∀ g ∈ x.W, (a.1 g * WeilDeligneTheory.nrm x.k x.P u g) ^ 2 = WeilDeligneTheory.nrm x.k x.P s g)
    (ht : ∀ g ∈ x.W, (b.1 g * WeilDeligneTheory.nrm x.k x.P v g) ^ 2 = WeilDeligneTheory.nrm x.k x.P t g) : a = b ∧ u = v := by
  obtain ⟨f, hf1, hfa⟩ := char_one a ha
  obtain ⟨f', hf1', hfb⟩ := char_one b hb
  have hA : ∀ g (hg : g ∈ x.W), a.1 g = f ⟨g, hg⟩ := fun g hg => by rw [hfa]; simp [WeilDeligneTheory.subgroupExtendByZero₃, hg]
  have hB : ∀ g (hg : g ∈ x.W), b.1 g = f' ⟨g, hg⟩ := fun g hg => by rw [hfb]; simp [WeilDeligneTheory.subgroupExtendByZero₃, hg]
  obtain ⟨hΦ, hd, -⟩ := (WeilDeligneTheory.monodromy_and_kummer_and_steinberg.1.phi x)
  have hq := q_gt x
  have nA : ‖a.1 (WeilDeligneTheory.Phi x.k x.P)‖ = 1 := by rw [hA _ hΦ]; exact hf1 _
  have nB : ‖b.1 (WeilDeligneTheory.Phi x.k x.P)‖ = 1 := by rw [hB _ hΦ]; exact hf1' _
  have nN : ∀ e : ℝ, ‖WeilDeligneTheory.nrm x.k x.P e (WeilDeligneTheory.Phi x.k x.P)‖ = (x.q : ℝ) ^ (-e) := fun e => by
    rw [nrm_eq, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity), hd]; push_cast; ring_nf
  have e1 := congrArg norm (h3 _ hΦ)
  have e2 := congrArg norm (hs _ hΦ)
  simp only [norm_pow, norm_mul, nA, nB, nN, one_mul] at e1 e2
  rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity)] at e1
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at e2
  have huv : u = v := by have := rpow_inj x e1; push_cast at this; linarith
  have hsu : s = 2 * u := by have := rpow_inj x e2; push_cast at this; linarith
  subst huv hsu
  refine ⟨Subtype.ext (funext fun g => ?_), rfl⟩
  by_cases hg : g ∈ x.W
  · have hN : WeilDeligneTheory.nrm x.k x.P u g ≠ 0 := by rw [nrm_eq]; exact_mod_cast (by positivity : (0:ℝ) < _).ne'
    have hN2 : WeilDeligneTheory.nrm x.k x.P u g ^ 2 = WeilDeligneTheory.nrm x.k x.P ((2 * u : ℝ)) g := by
      rw [nrm_eq, nrm_eq, ← Complex.ofReal_pow, rpow_pow]; congr 2; push_cast; ring
    have a2 : a.1 g ^ 2 = 1 := by
      have := hs g hg
      rw [mul_pow, hN2] at this
      exact (mul_eq_right₀ (by rw [← hN2]; exact pow_ne_zero 2 hN)).1 this
    have a3 : a.1 g ^ 3 = b.1 g ^ 3 := by
      have := h3 g hg
      rw [mul_pow, mul_pow] at this
      exact mul_right_cancel₀ (pow_ne_zero 3 hN) this
    have hb2 : b.1 g ^ 2 = 1 := by
      have h := ht g hg
      have ht' : t = 2 * u := by
        have e3 := congrArg norm (ht _ hΦ)
        simp only [norm_pow, norm_mul, nB, nN, one_mul] at e3
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at e3
        have := rpow_inj x e3; push_cast at this; linarith
      subst ht'
      rw [mul_pow, hN2] at h
      exact (mul_eq_right₀ (by rw [← hN2]; exact pow_ne_zero 2 hN)).1 h
    calc a.1 g = a.1 g ^ 3 := by rw [pow_succ, a2, one_mul]
      _ = b.1 g ^ 3 := a3
      _ = b.1 g := by rw [pow_succ, hb2, one_mul]
  · rw [hfa, hfb]; simp [WeilDeligneTheory.subgroupExtendByZero₃, hg]
end GaloisSquareCharacter
end AutomorphyLifting.MonodromyCompatibility
end
end
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement Polynomial
open AutomorphicRepresentationsGL (Cusp)
noncomputable section
namespace AutomorphyLifting.MonodromyCompatibility
open AutomorphyLifting.E AutomorphyLifting.X AutomorphyLifting.Y
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HarrisFields Fil HasCongruentHeckePolynomials GaloisPatchingTheorem
namespace GaloisSquareCharacter
theorem shape {x : WeilDeligneTheory.Pt} {φ : WeilDeligneTheory.Par x} (h : parameterJordanType φ = {3}) :
    ∃ (a : WeilDeligneTheory.BoundedIrreducibleWeilCharacter x.k x.P) (u : ℝ), φ = {((a, 2), u)} ∧ ⌊(a.1 1).re⌋₊ = 1 := by
  rcases Multiset.empty_or_exists_mem φ with h0 | ⟨e, he⟩
  · subst h0; simp [parameterJordanType] at h
  · obtain ⟨ψ, rfl⟩ := Multiset.exists_cons_of_mem he
    obtain ⟨⟨a, j⟩, u⟩ := e
    have hd := JordanTypeDimensionThree.dim_pos a
    simp only [parameterJordanType, Multiset.cons_bind] at h
    have hc := congrArg Multiset.card h
    rw [Multiset.card_add, Multiset.card_replicate, Multiset.card_singleton] at hc
    have hb : ψ.bind (fun a => Multiset.replicate ⌊(a.1.1.1 1).re⌋₊ (a.1.2 + 1)) = 0 :=
      Multiset.card_eq_zero.1 (by omega)
    have hψ : ψ = 0 := by
      rcases Multiset.empty_or_exists_mem ψ with h0 | ⟨e', he'⟩
      · exact h0
      · exfalso
        have : e'.1.2 + 1 ∈ ψ.bind (fun a => Multiset.replicate ⌊(a.1.1.1 1).re⌋₊ (a.1.2 + 1)) :=
          Multiset.mem_bind.2 ⟨e', he', Multiset.mem_replicate.2 ⟨by have := JordanTypeDimensionThree.dim_pos e'.1.1; omega, rfl⟩⟩
        rw [hb] at this; simp at this
    subst hψ
    have h1 : ⌊(a.1 1).re⌋₊ = 1 := by simp at hc; omega
    rw [hb, add_zero, h1, Multiset.replicate_one, Multiset.singleton_inj] at h
    have hj : j = 2 := by simpa using h
    subst hj
    exact ⟨a, u, rfl, h1⟩
def DetEq : Prop := ∀ (l : ℕ) [Fact l.Prime] (ι : Ql l ≃+* ℂ) (π : AutomorphicRepresentationsGL.FC 3) (r : Rep 3 (Ol l)),
  π.IsRegularAlgebraicSelfDual → AutomorphyLifting.TrivialMonodromyCompatibility.IsAttachedSemisimple π l ι r → Big π.k (red r) → ∀ P hP, (l : Zb) ∉ P →
  ∀ (a b : WeilDeligneTheory.BoundedIrreducibleWeilCharacter (π.pt P hP).k (π.pt P hP).P) (u v : ℝ),
    WeilDeligneTheory.wdPar (π.pt P hP) ι (fun g => (gen r g).val) = {((a, 2), u)} → π.normalizedTwistParameter P hP = {((b, 2), v)} →
    ∀ g ∈ (π.pt P hP).W, (a.1 g * WeilDeligneTheory.nrm (π.pt P hP).k (π.pt P hP).P u g) ^ 3 =
      (b.1 g * WeilDeligneTheory.nrm (π.pt P hP).k (π.pt P hP).P v g) ^ 3
def GalSq : Prop := ∀ (l : ℕ) [Fact l.Prime] (ι : Ql l ≃+* ℂ) (π : AutomorphicRepresentationsGL.FC 3) (r : Rep 3 (Ol l)),
  π.IsRegularAlgebraicSelfDual → AutomorphyLifting.TrivialMonodromyCompatibility.IsAttachedSemisimple π l ι r → Big π.k (red r) → ∀ P hP, (l : Zb) ∉ P →
  ∀ (a : WeilDeligneTheory.BoundedIrreducibleWeilCharacter (π.pt P hP).k (π.pt P hP).P) (u : ℝ), ⌊(a.1 1).re⌋₊ = 1 →
    WeilDeligneTheory.wdPar (π.pt P hP) ι (fun g => (gen r g).val) = {((a, 2), u)} →
    ∃ s : ℝ, ∀ g ∈ (π.pt P hP).W, (a.1 g * WeilDeligneTheory.nrm (π.pt P hP).k (π.pt P hP).P u g) ^ 2 =
      WeilDeligneTheory.nrm (π.pt P hP).k (π.pt P hP).P s g
def AutSq : Prop := ∀ (π : AutomorphicRepresentationsGL.FC 3), π.IsRegularAlgebraicSelfDual → ∀ P hP,
  ∀ (b : WeilDeligneTheory.BoundedIrreducibleWeilCharacter (π.pt P hP).k (π.pt P hP).P) (v : ℝ), ⌊(b.1 1).re⌋₊ = 1 → π.normalizedTwistParameter P hP = {((b, 2), v)} →
    ∃ s : ℝ, ∀ g ∈ (π.pt P hP).W, (b.1 g * WeilDeligneTheory.nrm (π.pt P hP).k (π.pt P hP).P v g) ^ 2 =
      WeilDeligneTheory.nrm (π.pt P hP).k (π.pt P hP).P s g
end GaloisSquareCharacter
theorem frobeniusCompatibilitySpecialRankThree_of_squares (hD : GaloisSquareCharacter.DetEq) (hG : GaloisSquareCharacter.GalSq) (hA : GaloisSquareCharacter.AutSq) : FrobeniusCompatibilitySpecialRankThree := by
  intro l _ ι π r hR hAt hB P hP hlP h1 h2
  obtain ⟨a, u, ea, da⟩ := GaloisSquareCharacter.shape h1
  obtain ⟨b, v, eb, db⟩ := GaloisSquareCharacter.shape h2
  obtain ⟨s, hs⟩ := hG l ι π r hR hAt hB P hP hlP a u da ea
  obtain ⟨t, ht⟩ := hA π hR P hP b v db eb
  obtain ⟨rfl, rfl⟩ := GaloisSquareCharacter.core _ a b da db u v s t (hD l ι π r hR hAt hB P hP hlP a b u v ea eb) hs ht
  rw [ea, eb]
end AutomorphyLifting.MonodromyCompatibility
end
end
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement Polynomial
open AutomorphicRepresentationsGL (Cusp)
noncomputable section
namespace AutomorphyLifting.MonodromyCompatibility
open AutomorphyLifting.E AutomorphyLifting.X AutomorphyLifting.Y
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HarrisFields Fil HasCongruentHeckePolynomials GaloisPatchingTheorem
namespace OrthogonalMonodromyRank
def SdJ : Prop := ∀ (l : ℕ) [Fact l.Prime] (ι : Ql l ≃+* ℂ) (π : AutomorphicRepresentationsGL.FC 3) (r : Rep 3 (Ol l)),
  π.IsRegularAlgebraicSelfDual → AutomorphyLifting.TrivialMonodromyCompatibility.IsAttachedSemisimple π l ι r → Big π.k (red r) →
  ∃ (J : Matrix (Fin 3) (Fin 3) (Ql l)) (θ : G → Ql l), Jᵀ = J ∧ J.det ≠ 0 ∧
    (∀ g ∈ Gal π.k, (gen r g).valᵀ * J * (gen r g).val = θ g • J) ∧
    ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∉ P → ∀ g ∈ Ine P ⊓ Gal π.k, θ g = 1
theorem rk_zero {l : ℕ} [Fact l.Prime] {M : Matrix (Fin 3) (Fin 3) (Ql l)} (h : TameTaylorWilesSystems.RkLe M 0) : M = 0 := by
  ext i j
  have := h (fun _ => i) (fun _ => j)
  simpa [Matrix.det_unique] using this
theorem rk_top {l : ℕ} [Fact l.Prime] (M : Matrix (Fin 3) (Fin 3) (Ql l)) : TameTaylorWilesSystems.RkLe M 3 := by
  intro f g
  obtain ⟨a, b, hab, e⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp)
  exact Matrix.det_zero_of_row_eq hab (by ext k; simp [Matrix.submatrix, e])
theorem orthogonalMonodromyRankThree_of_dominance (hG : GaloisJordanTypeDominance) (hS : SdJ) : OrthogonalMonodromyRankThree := by
  intro l _ ι π r hR hA hB P hP hlP hjt
  obtain ⟨J, θ, hJ, hdet, hinv, hθ⟩ := hS l ι π r hR hA hB
  obtain ⟨-, -, hg⟩ := hG l 3 π.k ι r P hP hlP hA.1.1
  have hjt' : parameterJordanType (localWeilDeligneParameter π.k P hP ι r) = {2, 1} := hjt
  have d2 : Dom ![2, 1] (parameterJordanType (localWeilDeligneParameter π.k P hP ι r)) := by
    rw [hjt']; intro I
    have hc : I.card ≤ 2 := by simpa using Finset.card_le_univ I
    rcases (by omega : I.card = 0 ∨ I.card = 1 ∨ I.card = 2) with h | h | h
    · rw [Finset.card_eq_zero] at h; subst h; simp
    · obtain ⟨a, rfl⟩ := Finset.card_eq_one.1 h
      fin_cases a <;> simp [Multiset.insert_eq_cons]
    · have : I = Finset.univ := Finset.eq_univ_of_card I (by simpa using h)
      subst this; simp [Fin.sum_univ_two, Multiset.insert_eq_cons]
  have d3 : ¬ Dom ![3] (parameterJordanType (localWeilDeligneParameter π.k P hP ι r)) := by
    rw [hjt']; intro h; have := h Finset.univ; simp [Multiset.insert_eq_cons] at this
  obtain ⟨N₁, fN, h2⟩ := (hg 2 ![2, 1] (by decide) (by decide)).2 d2
  have n3 := mt (hg 1 ![3] (by decide) (by decide)).1 d3
  simp only [GaloisInertiaSatisfiesJordanTypeEquations, not_exists, not_and, not_forall] at n3
  obtain ⟨g, hgm, hng⟩ := n3 N₁ fN
  have t2 := h2 g hgm
  set σ := (gen r g).val with hσ
  have hgK : g ∈ Gal π.k := hgm.1.2
  have hgI : g ∈ Ine P ⊓ Gal π.k := hgm.1
  have hsq : (σ - 1) ^ 2 = 0 := by
    have := rk_zero (t2.2 Finset.univ)
    simpa [Fin.prod_univ_two, map_mul, map_sub] using this
  have ne1 : σ - 1 ≠ 0 := by
    intro h0
    apply hng
    refine ⟨by rw [t2.1]; simp [Fin.prod_univ_two]; ring, fun I => ?_⟩
    rcases Finset.eq_empty_or_nonempty I with rfl | ⟨i, hi⟩
    · simpa using rk_top _
    · have : I = Finset.univ := Finset.eq_univ_of_forall fun j => Subsingleton.elim i j ▸ hi
      subst this
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_one, map_sub, aeval_X,
        aeval_C, Finset.sum_const, smul_eq_mul, Matrix.cons_val_fin_one]
      rw [show σ - algebraMap (Ql l) _ 1 = σ - 1 by simp, h0]
      intro f g; simp
  have iso : (1 + (σ - 1))ᵀ * J * (1 + (σ - 1)) = J := by
    rw [add_sub_cancel, hinv g hgK, hθ P hP hlP g hgI, one_smul]
  exact ne1 (SquareZeroIsometryTrivial.iso_trivial two_ne_zero hJ hdet (by rw [← pow_two]; exact hsq) iso)
end OrthogonalMonodromyRank
end AutomorphyLifting.MonodromyCompatibility
end
end
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement Polynomial
open AutomorphicRepresentationsGL (Cusp)
noncomputable section
set_option linter.unusedSimpArgs false
namespace AutomorphyLifting.MonodromyCompatibility
open AutomorphyLifting.E AutomorphyLifting.X AutomorphyLifting.Y
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HarrisFields Fil HasCongruentHeckePolynomials GaloisPatchingTheorem
namespace GlobalDeterminantCharacter
theorem nrm_pow (x : WeilDeligneTheory.Pt) (s : ℂ) (w : x.W) (k : ℕ) :
    WeilDeligneTheory.nrm x.k x.P s ((w ^ k : x.W) : G) = WeilDeligneTheory.nrm x.k x.P s (w : G) ^ k := by
  have hW : WeilDeligneTheory.T.Weil := WeilDeligneTheory.monodromy_and_kummer_and_steinberg.1
  have d : WeilDeligneTheory.deg x.k x.P ((w ^ k : x.W) : G) = k * WeilDeligneTheory.deg x.k x.P (w : G) := by
    induction k with
    | zero => simpa using ((hW.ker x 1 (one_mem _)).1).2 (one_mem _)
    | succ m ih =>
      rw [pow_succ, Subgroup.coe_mul, hW.mul x _ (w ^ m).2 _ w.2, ih]; push_cast; ring
  unfold WeilDeligneTheory.nrm
  rw [d, ← Complex.cpow_nat_mul]; congr 1; push_cast; ring
theorem dim_one {x : WeilDeligneTheory.Pt} {a : WeilDeligneTheory.BoundedIrreducibleWeilCharacter x.k x.P} {u : ℝ} {V : WeilDeligneTheory.WeilDeligneRep₂ x.k x.P ℂ 3}
    (e : V.par = {((a, 2), u)}) : ⌊(a.1 1).re⌋₊ = 1 := by
  have h := LocalCoefficients.wlf.par.dim x 3 V
  rw [e] at h
  simp only [SymmetricPowerDeduction.Loc.parameterDim, WeilDeligneTheory.locOf, Multiset.map_singleton, Multiset.sum_singleton] at h
  omega
theorem det_single (x : WeilDeligneTheory.Pt) (a : WeilDeligneTheory.BoundedIrreducibleWeilCharacter x.k x.P) (u : ℝ) (V : WeilDeligneTheory.WeilDeligneRep₂ x.k x.P ℂ 3)
    (e : V.par = {((a, 2), u)}) (w : x.W) :
    (V.ρ w).det = (a.1 w * WeilDeligneTheory.nrm x.k x.P u w) ^ 3 := by
  obtain ⟨f, -, hf⟩ := GaloisSquareCharacter.char_one a (dim_one e)
  have hf' : ∀ w : x.W, a.1 w = f w := fun w => by rw [hf]; simp [WeilDeligneTheory.subgroupExtendByZero₃]
  have hq : (x.q : ℂ) ≠ 0 := by exact_mod_cast (zero_lt_one.trans (GaloisSquareCharacter.q_gt x)).ne'
  have hc : WeilDeligneTheory.chP x V.par = a.1 * WeilDeligneTheory.seg x 2 (u : ℂ) := by
    rw [e]; unfold WeilDeligneTheory.chP; erw [Multiset.map_singleton, Multiset.sum_singleton]
  have hs : ∀ g, WeilDeligneTheory.seg x 2 (u : ℂ) g = WeilDeligneTheory.nrm x.k x.P (u + 1) g + WeilDeligneTheory.nrm x.k x.P u g + WeilDeligneTheory.nrm x.k x.P (u - 1) g := by
    intro g
    simp only [WeilDeligneTheory.seg, Finset.sum_apply, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    push_cast
    ring_nf
  have D : AutomorphicRepresentationsGL.ZelevinskyClassification.HasDeterminantCharacter₂ x (WeilDeligneTheory.ch V.ρ) (fun w => (a.1 w * WeilDeligneTheory.nrm x.k x.P u w) ^ 3) := fun w =>
    ⟨{f w * WeilDeligneTheory.nrm x.k x.P (u + 1) w, f w * WeilDeligneTheory.nrm x.k x.P u w, f w * WeilDeligneTheory.nrm x.k x.P (u - 1) w}, fun k => ?_, ?_⟩
  · exact congrFun ((AutomorphicRepresentationsGL.ZelevinskyClassification.dt_character_det V.ρ).uniq D) w
  · rw [← LocalCoefficients.wlf.par.chP, hc, Pi.mul_apply, hs, hf', map_pow, nrm_pow, nrm_pow, nrm_pow]
    simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton, Multiset.sum_cons,
      Multiset.sum_singleton]
    ring
  · simp only [Multiset.insert_eq_cons, Multiset.prod_cons, Multiset.prod_singleton, hf']
    have e2 : WeilDeligneTheory.nrm x.k x.P ((u : ℂ) + 1) w * WeilDeligneTheory.nrm x.k x.P ((u : ℂ) - 1) w = WeilDeligneTheory.nrm x.k x.P (u : ℂ) w ^ 2 := by
      unfold WeilDeligneTheory.nrm
      rw [← Complex.cpow_add _ _ hq, sq, ← Complex.cpow_add _ _ hq]
      congr 1; ring
    linear_combination (f w) ^ 3 * WeilDeligneTheory.nrm x.k x.P (u : ℂ) w * e2
end GlobalDeterminantCharacter
end AutomorphyLifting.MonodromyCompatibility
end
end
