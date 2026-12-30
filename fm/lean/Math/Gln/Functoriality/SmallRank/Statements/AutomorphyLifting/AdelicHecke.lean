import Gln.Functoriality.SmallRank.HeckeAlgebras.Congruences.Statement

open scoped NumberField
open IsDedekindDomain NumberField

namespace AutomorphyLiftingStatement

section
variable (E : Type) [Field E] [NumberField E] [IsCMField E]

abbrev Ad : Type := FiniteAdeleRing (𝓞 E) E
abbrev Pl : Type := HeightOneSpectrum (𝓞 E)

noncomputable def conjPlace (w : Pl E) : Pl E :=
  HeightOneSpectrum.comap (IsCMField.ringOfIntegersComplexConj E).toRingEquiv.toRingHom
    (IsCMField.ringOfIntegersComplexConj E).surjective w

structure AdConj where
  c : Ad E ≃+* Ad E
  invol : ∀ x, c (c x) = x
  ext : ∀ a : E, c (algebraMap E (Ad E) a) = algebraMap E (Ad E) (IsCMField.complexConj E a)
  val : ∀ (x : Ad E) (w : Pl E), Valued.v (c x (conjPlace E w)) = Valued.v (x w)

variable {E}

noncomputable def AdConj.u (C : AdConj E) : (Ad E)ˣ →* (Ad E)ˣ := Units.map C.c.toRingHom.toMonoidHom

noncomputable def U1 (C : AdConj E) : Subgroup (Ad E)ˣ := (MonoidHom.id _ * C.u).ker

def IsIntUnit (x : (Ad E)ˣ) : Prop := ∀ w : Pl E, Valued.v ((x : Ad E) w) = 1

def IsIdeleSupportedAt (w : Pl E) (a : w.adicCompletion E) (y : (Ad E)ˣ) : Prop :=
  (y : Ad E) w = a ∧ ∀ v, v ≠ w → (y : Ad E) v = 1

def Generates (C : AdConj E) (W : Finset (Pl E)) : Prop :=
  ∀ x ∈ U1 C, ∃ a : Eˣ, (a : E) * IsCMField.complexConj E a = 1 ∧
    ∃ k ∈ U1 C, IsIntUnit k ∧
    ∃ h ∈ Subgroup.closure {z | ∃ w ∈ W, ∃ ϖ y, Valued.v ϖ = WithZero.exp (-1 : ℤ) ∧
        IsIdeleSupportedAt w ϖ y ∧ z = y * (C.u y)⁻¹},
      x = FiniteAdeleRing.unitEmbedding (𝓞 E) E a * h * k
end

def ClassCheb : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] (B : Finset (HeightOneSpectrum (𝓞 E)))
    (κ : ClassGroup (𝓞 E)), ∃ w : HeightOneSpectrum (𝓞 E), w ∉ B ∧ (Ideal.absNorm w.asIdeal).Prime ∧
      ClassGroup.mk0 ⟨w.asIdeal, mem_nonZeroDivisors_of_ne_zero w.ne_bot⟩ = κ

def ExistsSplitUniformiserPlaces : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (C : AdConj E) (B : Finset (Pl E)),
    ∃ W : Finset (Pl E), W.Nonempty ∧ (∀ w ∈ W, conjPlace E w ≠ w ∧ w ∉ B ∧ conjPlace E w ∉ B) ∧ Generates C W

def NoOrder : Prop :=
  ∀ (E B : Type) [Field E] [NumberField E] [DivisionRing B] [Algebra E B] [Algebra.IsCentral E B]
    (m t : ℕ), 0 < m → Module.finrank E B = m ^ 2 → t.Prime → m + 1 < t → ¬ (t : ℤ) ∣ discr E →
    ∀ x : B, orderOf x ≠ t

structure Adelic (m t₁ t₂ : ℕ) (ζ : ℂ) (E : Type) [Field E] [NumberField E] [IsCMField E]
    (C : AdConj E) (W : Finset (Pl E)) (B : Type) [DivisionRing B] [Algebra E B] [StarRing B]
    (G : Type) [Group G] [TopologicalSpace G] where
  central : Algebra.IsCentral E B
  dim : Module.finrank E B = m ^ 2
  second_kind : ∀ a : E, star (algebraMap E B a) = algebraMap E B (IsCMField.complexConj E a)
  top : IsTopologicalGroup G
  j : unitary B →* G
  j_inj : Function.Injective j
  K : Subgroup G
  K_open : IsOpen (K : Set G)
  θ : K →* CellEstimates.HeckeCongruences.cyc ζ
  θ_pow : ∀ k, θ k ^ (t₁ * t₂) = 1
  finite_cosets : ∃ X : Finset G, ∀ x, ∃ γ ∈ j.range, ∃ a ∈ X, ∃ k ∈ K, x = γ * a * k
  finite_stab : ∀ x : G, {k : G | k ∈ K ∧ x * k * x⁻¹ ∈ j.range}.Finite
  I : Type
  p : I → CellEstimates.HeckeCongruences.Place K θ
  g : I → G
  J : I → Finset G
  T : I → Module.End (CellEstimates.HeckeCongruences.cyc ζ) (CellEstimates.HeckeCongruences.forms j.range K θ)
  hecke : ∀ i, CellEstimates.HeckeCongruences.IsHecke (p i) (g i) (J i) (T i)
  comm : ∀ i i', T i * T i' = T i' * T i
  inv_mem : ∀ i, ∃ J' S, CellEstimates.HeckeCongruences.IsHecke (p i) (g i)⁻¹ J' S ∧
    S ∈ Algebra.adjoin (CellEstimates.HeckeCongruences.cyc ζ) (Set.range T)
  ι : ∀ w ∈ W, GL (Fin m) (w.adicCompletion E) →* G
  ι_inj : ∀ w hw, Function.Injective (ι w hw)
  idx : ∀ w ∈ W, I
  loc_eq : ∀ w hw, (p (idx w hw)).loc = (ι w hw).range
  K_loc : ∀ w hw x, ι w hw x ∈ K ↔ x ∈ (Matrix.GeneralLinearGroup.map (n := Fin m)
    (algebraMap (w.adicCompletionIntegers E) (w.adicCompletion E))).range
  g_eq : ∀ w hw, ∃ (ϖ : w.adicCompletion E) (x : GL (Fin m) (w.adicCompletion E)),
    Valued.v ϖ = WithZero.exp (-1 : ℤ) ∧ g (idx w hw) = ι w hw x ∧
    (x : Matrix (Fin m) (Fin m) (w.adicCompletion E)) =
      Matrix.diagonal fun i => if i.val = 0 then ϖ else 1
  Nrd : G →* (Ad E)ˣ
  Nrd_mem : ∀ x, Nrd x ∈ U1 C
  reducedNorm₂ : unitary B →* Eˣ
  Nrd_j : ∀ b, Nrd (j b) = FiniteAdeleRing.unitEmbedding (𝓞 E) E (reducedNorm₂ b)
  Nrd_ι : ∀ w hw (x : GL (Fin m) (w.adicCompletion E)) y,
    IsIdeleSupportedAt w (Matrix.det (x : Matrix (Fin m) (Fin m) (w.adicCompletion E))) y →
    Nrd (ι w hw x) = y * (C.u y)⁻¹
  Nrd_K : ∀ y ∈ U1 C, IsIntUnit y → ∃ k ∈ K, Nrd k = y
  hasse : ∀ a : Eˣ, (a : E) * IsCMField.complexConj E a = 1 →
    (∀ φ : E →+* ℂ, ∃ x ∈ Matrix.unitaryGroup (Fin m) ℂ, x.det = φ a) → ∃ b, reducedNorm₂ b = a
  approx : ∀ w hw x, Nrd x = 1 → x ∈ closure {z | ∃ b, ∃ s : GL (Fin m) (w.adicCompletion E),
    reducedNorm₂ b = 1 ∧
    Matrix.det (s : Matrix (Fin m) (Fin m) (w.adicCompletion E)) = 1 ∧ z = j b * ι w hw s}

abbrev Adelic.alg {m t₁ t₂ : ℕ} {ζ : ℂ} {E : Type} [Field E] [NumberField E] [IsCMField E]
    {C : AdConj E} {W : Finset (Pl E)} {B : Type} [DivisionRing B] [Algebra E B] [StarRing B]
    {G : Type} [Group G] [TopologicalSpace G] (D : Adelic m t₁ t₂ ζ E C W B G) :
    Subalgebra (CellEstimates.HeckeCongruences.cyc ζ) (Module.End (CellEstimates.HeckeCongruences.cyc ζ) (CellEstimates.HeckeCongruences.forms D.j.range D.K D.θ)) :=
  Algebra.adjoin (CellEstimates.HeckeCongruences.cyc ζ) (Set.range D.T)

def HeckeCosetCountCongruence : Prop :=
  ∀ (m t₁ t₂ : ℕ) (ζ : ℂ) (E : Type) [Field E] [NumberField E] [IsCMField E]
    (C : AdConj E) (W : Finset (Pl E)) (B : Type) [DivisionRing B] [Algebra E B] [StarRing B]
    (G : Type) [Group G] [TopologicalSpace G] (D : Adelic m t₁ t₂ ζ E C W B G),
    0 < m → t₁.Prime → t₂.Prime → t₁ ≠ t₂ → IsPrimitiveRoot ζ (t₁ * t₂) →
    (∀ t ∈ ({t₁, t₂} : Set ℕ), m + 1 < t ∧ ¬ (t : ℤ) ∣ discr E ∧ ∀ w ∈ W,
      (Ideal.absNorm w.asIdeal ^ m - 1) / (Ideal.absNorm w.asIdeal - 1) < t) →
    W.Nonempty → (∀ w ∈ W, conjPlace E w ≠ w) → Generates C W →
    Nontrivial (CellEstimates.HeckeCongruences.forms D.j.range D.K D.θ) ∧
    Module.Free (CellEstimates.HeckeCongruences.cyc ζ) (CellEstimates.HeckeCongruences.forms D.j.range D.K D.θ) ∧
    Module.Finite (CellEstimates.HeckeCongruences.cyc ζ) (CellEstimates.HeckeCongruences.forms D.j.range D.K D.θ) ∧
    (∀ e ∈ D.alg, e * e = e → e = 0 ∨ e = 1) ∧ CellEstimates.HeckeCongruences.AllOrNone (CellEstimates.HeckeCongruences.cyc ζ) D.alg

def AdConjExists : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsCMField E], Nonempty (AdConj E)

end AutomorphyLiftingStatement
