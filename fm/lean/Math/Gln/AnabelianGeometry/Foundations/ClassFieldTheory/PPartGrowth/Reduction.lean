import Mathlib
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.PPartGrowth.SeparableStatements
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.ArtinSchreierCharacters.InConstants

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

def ExistsConstExtInConstClosure : Prop :=
  ∀ (p : ℕ), p.Prime →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K], B.IsFunField ka K →
  ∀ f : ℕ, 0 < f →
    ∃ K1 : IntermediateField K (HE.Cl K), IsConstantExtensionOfDegree ka K1 f ∧ FiniteDimensional K K1 ∧
      ∀ z ∈ K1, z ∈ constantExtensionSubfield p K

def ConstExtUnramifiedCharacter : Prop :=
  ∀ (l p : ℕ) [Fact l.Prime], p.Prime → l ≠ p →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K], B.IsFunField ka K →
  ∀ (f : ℕ) (K1 : IntermediateField K (HE.Cl K)), IsConstantExtensionOfDegree ka K1 f → FiniteDimensional K K1 →
    (∀ z ∈ K1, z ∈ constantExtensionSubfield p K) →
    ∃ et0 : HE.GK K →* (PadicAlgCl l)ˣ, et0.ker = K1.fixingSubgroup ∧
      IsOpen ((K1.fixingSubgroup : Subgroup (HE.GK K)) : Set (HE.GK K)) ∧
      ∀ w : ValuationSubring (HE.Cl K), w ≠ ⊤ → ∀ i, HE.InertAt i w → et0 i = 1

def ConstExtIsFunctionField : Prop :=
  ∀ (p : ℕ), p.Prime →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K], B.IsFunField ka K →
  ∀ (f : ℕ) (K1 : IntermediateField K (HE.Cl K)), IsConstantExtensionOfDegree ka K1 f → FiniteDimensional K K1 →
    (∀ z ∈ K1, z ∈ constantExtensionSubfield p K) →
    ∃ (ka1 : Type) (_ : Field ka1) (_ : Finite ka1) (_ : CharP ka1 p) (_ : Algebra ka1 K1),
      B.IsFunField ka1 K1 ∧ Nat.card ka1 = Nat.card ka ^ f

def ConstExtDegreeOnePlace : Prop :=
  ∀ (p : ℕ), p.Prime →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K], B.IsFunField ka K →
  ∀ (f : ℕ) (K1 : IntermediateField K (HE.Cl K)), IsConstantExtensionOfDegree ka K1 f → FiniteDimensional K K1 →
    (∀ z ∈ K1, z ∈ constantExtensionSubfield p K) →
  ∀ (ka1 : Type) [Field ka1] [Finite ka1] [CharP ka1 p] [Algebra ka1 K1], B.IsFunField ka1 K1 →
    Nat.card ka1 = Nat.card ka ^ f →
  ∀ x0 : B.HPlace ka K, x0.deg = 1 → ∃ x1 : B.HPlace ka1 K1, x1.deg = 1

def OrderPHeckePullback : Prop :=
  ∀ (l p : ℕ) [Fact l.Prime], p.Prime → l ≠ p →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K], B.IsFunField ka K →
  ∀ (pi : B.HPlace ka K → Kˣ), (∀ V, B.IsUnif V (pi V : K)) →
  ∀ ch ∈ HeckeCharacterSet l (∅ : Finset (B.HPlace ka K)) p,
  ∀ (f : ℕ) (K1 : IntermediateField K (HE.Cl K)), IsConstantExtensionOfDegree ka K1 f → FiniteDimensional K K1 →
    (∀ z ∈ K1, z ∈ constantExtensionSubfield p K) →
  ∀ (ka1 : Type) [Field ka1] [Finite ka1] [CharP ka1 p] [Algebra ka1 K1], B.IsFunField ka1 K1 →
    Nat.card ka1 = Nat.card ka ^ f →
  ∀ (pi1 : B.HPlace ka1 K1 → K1ˣ), (∀ V, B.IsUnif V (pi1 V : K1)) →
    ∃ ch1 ∈ HeckeCharacterSet l (∅ : Finset (B.HPlace ka1 K1)) p,
      HasPullbackValues pi (∅ : Finset (B.HPlace ka1 K1)) ch (fun w => ch1 (piE pi1 (Finsupp.single w 1)))

def UnramifiedClassesDescend : Prop :=
  ∀ (p : ℕ), p.Prime →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K], B.IsFunField ka K →
    letI := SubfieldInclusionAlgebra (constantExtensionSubfield_k p K)
  ∀ V : AddSubgroup (constantExtensionSubfield p K), (V : Set (constantExtensionSubfield p K)).Finite →
    (∀ a ∈ V, ∀ P : B.HPlace (ClosureConstantField (K := K) p) (constantExtensionSubfield p K), ∃ b : constantExtensionSubfield p K, a - (b ^ p - b) ∈ P.1) →
    ∃ f0 : ℕ, 0 < f0 ∧ ∀ f : ℕ, f0 ∣ f →
    ∀ K1 : IntermediateField K (HE.Cl K), IsConstantExtensionOfDegree ka K1 f → FiniteDimensional K K1 →
      (∀ z ∈ K1, z ∈ constantExtensionSubfield p K) →
      ∀ a ∈ V, ∃ ha : (a : HE.Cl K) ∈ K1,
        ∀ (ka1 : Type) [Field ka1] [Finite ka1] [CharP ka1 p] [Algebra ka1 K1], B.IsFunField ka1 K1 →
          ∀ x : B.HPlace ka1 K1, ∃ b : K1, (⟨(a : HE.Cl K), ha⟩ : K1) - (b ^ p - b) ∈ x.1

theorem unramifiedClassesInSepConstExt_of (hB : Base) (hK1 : ExistsConstExtInConstClosure) (hE : ConstExtUnramifiedCharacter) (hA : ConstExtIsFunctionField) (hX : ConstExtDegreeOnePlace)
    (hC : OrderPHeckePullback) (hD : UnramifiedClassesDescend) : UnramifiedClassesInSepConstExt := by
  intro l p _ hp hlp ka K _ _ _ _ _ hK pi hpi x0 hdeg ch hch hT0
  let _ := SubfieldInclusionAlgebra (constantExtensionSubfield_k p K)
  intro V hVf hVi hVu
  have : Fact p.Prime := ⟨hp⟩
  have : CharP K p := charP_of_injective_algebraMap (algebraMap ka K).injective p
  have : CharP (HE.Cl K) p := charP_of_injective_algebraMap (algebraMap K (HE.Cl K)).injective p
  obtain ⟨f, hf0, hfD⟩ := hD p hp ka K hK V hVf hVu
  obtain ⟨K1, hCE, hfd, hKN⟩ := hK1 p hp ka K hK f hf0
  have hDV := hfD f dvd_rfl K1 hCE hfd hKN
  obtain ⟨et0, het0⟩ := hE l p hp hlp ka K hK f K1 hCE hfd hKN
  obtain ⟨ka1, _, _, _, _, hK1f, hcard⟩ := hA p hp ka K hK f K1 hCE hfd hKN
  choose t ht using (hB ka1 K1 hK1f).1
  have ht0 : ∀ V, t V ≠ 0 := fun V h0 => by
    have := B.Voc_unif_ne_zero V (ht V)
    rw [h0, map_zero] at this
    exact this rfl
  let pi1 : B.HPlace ka1 K1 → K1ˣ := fun V => Units.mk0 (t V) (ht0 V)
  have hpi1 : ∀ V, B.IsUnif V (pi1 V : K1) := fun V => ht V
  obtain ⟨x1, hx1⟩ := hX p hp ka K hK f K1 hCE hfd hKN ka1 hK1f hcard x0 hdeg
  obtain ⟨ch1, hch1, hrel⟩ :=
    hC l p hp hlp ka K hK pi hpi ch hch f K1 hCE hfd hKN ka1 hK1f hcard pi1 hpi1
  let V1 : AddSubgroup K1 :=
    { carrier := {b : K1 | ∃ a ∈ V, (a : HE.Cl K) = (b : HE.Cl K)}
      zero_mem' := ⟨0, V.zero_mem, rfl⟩
      add_mem' := by
        rintro b b' ⟨a, ha, e⟩ ⟨a', ha', e'⟩
        exact ⟨a + a', V.add_mem ha ha', by push_cast; rw [e, e']⟩
      neg_mem' := by
        rintro b ⟨a, ha, e⟩
        exact ⟨-a, V.neg_mem ha, by push_cast; rw [e]⟩ }
  have hV1f : (V1 : Set K1).Finite := by
    have h1 : (V1 : Set K1) ⊆ Subtype.val ⁻¹' ((fun a : constantExtensionSubfield p K => (a : HE.Cl K)) '' (V : Set (constantExtensionSubfield p K))) := by
      rintro b ⟨a, ha, e⟩
      exact ⟨a, ha, e⟩
    exact ((hVf.image _).preimage Subtype.val_injective.injOn).subset h1
  have : Finite V1 := hV1f.to_subtype
  refine ⟨f, K1, hCE, hfd, hKN, ⟨et0, het0⟩, ka1, inferInstance, inferInstance, inferInstance,
    inferInstance, hK1f, hcard, pi1, hpi1, ⟨V1, hV1f, ?_, ?_, ?_⟩, ⟨x1, hx1⟩, ch1, hch1, hrel⟩
  · let g : V → V1 := fun a => ⟨⟨(a.1 : HE.Cl K), (hDV a.1 a.2).1⟩, a.1, a.2, rfl⟩
    refine Nat.card_le_card_of_injective g ?_
    intro a a' h
    have := congrArg (fun b : V1 => ((b : K1) : HE.Cl K)) h
    exact Subtype.ext (Subtype.ext this)
  · rintro b ⟨a, ha, e⟩ z c hzc
    have : Fintype ka1 := Fintype.ofFinite ka1
    obtain ⟨n, -, hn⟩ := FiniteField.card ka1 p
    set c0 : HE.Cl K := ((algebraMap ka1 K1 c : K1) : HE.Cl K)
    have hc0 : c0 ∈ HE.kSet (K := K) p := by
      refine ⟨n, n.2, ?_⟩
      have hc : c ^ (p ^ (n : ℕ)) = c := by rw [← hn]; exact FiniteField.pow_card c
      show ((algebraMap ka1 K1 c : K1) : HE.Cl K) ^ (p ^ (n : ℕ)) = _
      rw [← IntermediateField.coe_pow, ← map_pow, hc]
    obtain ⟨c', hc', hc'e⟩ := ArtinSchreierConstants.as_kSet (K := K) p c0 hc0
    have hc'N : c' ∈ constantExtensionSubfield p K := constantExtensionSubfield_k p K (Subfield.subset_closure hc')
    have hzN : (z : HE.Cl K) ∈ constantExtensionSubfield p K := hKN _ z.2
    let Z : constantExtensionSubfield p K := ⟨(z : HE.Cl K) + c', (constantExtensionSubfield p K).add_mem hzN hc'N⟩
    have hZ : Z ^ p - Z = a := by
      apply Subtype.ext
      show ((z : HE.Cl K) + c') ^ p - ((z : HE.Cl K) + c') = (a : HE.Cl K)
      have hcc : ((algebraMap ka1 K1 c : K1) : HE.Cl K) = c' ^ p - c' := hc'e.symm
      rw [e, ← hzc]
      push_cast
      rw [add_pow_char, hcc]
      ring
    have ha0 := hVi a ha Z hZ
    apply Subtype.ext
    rw [← e, ha0]
    rfl
  · rintro b ⟨a, ha, e⟩ x
    obtain ⟨ha', H⟩ := hDV a ha
    obtain ⟨b', hb'⟩ := H ka1 hK1f x
    have : (⟨(a : HE.Cl K), ha'⟩ : K1) = b := Subtype.ext e
    rw [this] at hb'
    exact ⟨b', hb'⟩

end FunctionFieldLFunctionRoots
end G
end PadicSections
