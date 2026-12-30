import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.ConjugateSelfDualCharacters
import Gln.Functoriality.SmallRank.PadicHodgeTheory.CharacterPeriods.GaloisFrobeniusEquation
import Gln.Functoriality.SmallRank.HeckeAlgebras.Congruences.InducedPrime
import Gln.ArtinConjecture.GaloisFields.Statements.GlobalData.AlgebraicCharacter

set_option autoImplicit false

open scoped NumberField Pointwise
open NumberField IsDedekindDomain DworkFamily.St ArtinGalois.Data
noncomputable section
namespace ArtinGaloisProofs.AlgebraicCharacterExistence₂

def IsCMFieldOfCMGalois : Prop := ∀ (K : Fld) [NumberField K], IsCMSubfield K → IsCMField K

def WtM : Prop := ∀ (p : ℕ) [Fact p.Prime] (E Mf : Fld) (j : Qb →+* Ql p) (ι : Ql p ≃+* ℂ),
  (∃ a : ℚ, a < 0 ∧ E = sqrtF a ∧ ¬ ∃ b : ℚ, b ^ 2 = a) → E ≤ Mf → FiniteDimensional ℚ Mf → IsCMSubfield Mf →
  ∀ w : (Qb →+* Ql p) → ℤ, (∀ σ σ' : Qb →+* Ql p, (∀ x ∈ Mf, σ x = σ' x) → w σ = w σ') →
  ∃ m : (Mf →+* ℂ) → ℤ, (∀ φ, m (ComplexEmbedding.conjugate φ) = -m φ) ∧
    ∀ σ : Qb →+* Ql p, (∀ x ∈ E, σ x = j x) → m (ι.toRingHom.comp (σ.comp (algebraMap Mf Qb))) = w σ

def CharsP : Prop := ∀ (p : ℕ) [Fact p.Prime] (E K : Fld) [NumberField K] [IsCMField K] (j : Qb →+* Ql p), 7 ≤ p →
  (∃ a : ℚ, a < 0 ∧ E = sqrtF a ∧ ¬ ∃ b : ℚ, b ^ 2 = a) → SplitIn E p → E ≤ K → UnrIn K p →
  ∀ m : (K →+* ℂ) → ℤ, (∀ φ, m (ComplexEmbedding.conjugate φ) = -m φ) →
  ∃ θ : AutomorphicRepresentationsGL.Hecke K, LocalCoefficients.Alg θ (fun τ => -m τ) ∧ (∀ x, θ.χ (AutomorphicRepresentationsGL.cjI (AutomorphicRepresentationsGL.cc0 K) x) = (θ.χ x)⁻¹) ∧
    (∀ (P : Ideal Zb) (hP : P.IsMaximal) (j' : Qb →+* Ql p), Ind j' P → (∀ x ∈ E, j' x = j x) →
      ∀ u ∈ WeilDeligneTheory.F.CompletionUnits (AutomorphicRepresentationsGL.ptk K P hP).v, θ.loc (AutomorphicRepresentationsGL.ptk K P hP).v u = 1) ∧
    ∀ (P : Ideal Zb) (hP : P.IsMaximal), (p : Zb) ∉ P → ∃ n : ℕ, 0 < n ∧ Nat.Coprime n p ∧
      ∀ u ∈ WeilDeligneTheory.F.CompletionUnits (AutomorphicRepresentationsGL.ptk K P hP).v, θ.loc (AutomorphicRepresentationsGL.ptk K P hP).v u ^ n = 1

def InertP : Prop := ∀ (l : ℕ) [Fact l.Prime] (K : Fld) [NumberField K] (ι : Ql l ≃+* ℂ) (θ : AutomorphicRepresentationsGL.Hecke K)
  (a : (K →+* ℂ) → ℤ) (ν : CharactersWithLocalConditions.G → (AutomorphyLiftingStatement.Ol l)ˣ), LocalCoefficients.IsRChar ι θ a ν →
  ∀ (P : Ideal Zb) (hP : P.IsMaximal), (l : Zb) ∉ P → ∀ n : ℕ,
    (∀ u ∈ WeilDeligneTheory.F.CompletionUnits (AutomorphicRepresentationsGL.ptk K P hP).v, θ.loc (AutomorphicRepresentationsGL.ptk K P hP).v u ^ n = 1) → ∀ g ∈ Ine P ⊓ Gal K, ν g ^ n = 1

def CharacterConjugationInverse : Prop := ∀ (l : ℕ) [Fact l.Prime] (K : Fld) [NumberField K] [IsCMField K] (ι : Ql l ≃+* ℂ)
  (θ : AutomorphicRepresentationsGL.Hecke K) (a : (K →+* ℂ) → ℤ) (ν : CharactersWithLocalConditions.G → (AutomorphyLiftingStatement.Ol l)ˣ), LocalCoefficients.IsRChar ι θ a ν →
  (∀ τ, a (ComplexEmbedding.conjugate τ) = -a τ) → (∀ x, θ.χ (AutomorphicRepresentationsGL.cjI (AutomorphicRepresentationsGL.cc0 K) x) = (θ.χ x)⁻¹) →
  ∀ c, RegularReciprocity.St.IsComplexConjugationElement c → ∀ g ∈ Gal K, ν (c * g * c) = (ν g)⁻¹

def HodgeTateTransport : Prop := ∀ (p : ℕ) [Fact p.Prime] (k : Fld) (P : Ideal Zb) (j : Qb →+* Ql p) (γ : Γ p)
  (ρ : Rep p 1) (M : Multiset ℤ), Ind j P →
  Ind ((γ : Ql p →+* Ql p).comp j) P ∧ res j γ ∈ DecompositionGroupAt P ∧
  (HasHodgeTateWeightMultiset (localGaloisSubgroup ((γ : Ql p →+* Ql p).comp j) k P) (pullbackToLocalGalois ((γ : Ql p →+* Ql p).comp j) ρ) 1 M →
    HasHodgeTateWeightMultiset (localGaloisSubgroup j k P) (pullbackToLocalGalois j ρ) γ M)

def V0P : Prop := ∀ (K : Fld) [NumberField K] [IsCMField K] (p : ℕ) [Fact p.Prime], 7 ≤ p → UnrIn K p →
  ∃ v₀ : AutomorphicTensorProduct.Pl K, (p : 𝓞 K) ∉ v₀.asIdeal ∧ (p : 𝓞 K) ∉ (AutomorphicTensorProduct.cv v₀).asIdeal ∧
    ¬ p ∣ Nat.card (𝓞 K ⧸ v₀.asIdeal) - 1 ∧ ¬ p ∣ Nat.card (𝓞 K ⧸ (AutomorphicTensorProduct.cv v₀).asIdeal) - 1

def LocOrd : Prop := ∀ (K : Fld) [NumberField K] (ψ : AutomorphicRepresentationsGL.Hecke K) (v : AutomorphicTensorProduct.Pl K) (p : ℕ) [Fact p.Prime],
  (p : 𝓞 K) ∉ v.asIdeal → ¬ p ∣ Nat.card (𝓞 K ⧸ v.asIdeal) - 1 →
  ∃ n : ℕ, 0 < n ∧ Nat.Coprime n p ∧ ∀ u ∈ WeilDeligneTheory.F.CompletionUnits v, ψ.loc v u ^ n = 1

def Φ (l : ℕ) [Fact l.Prime] : (AutomorphyLiftingStatement.Ol l)ˣ →* GL (Fin 1) (Ql l) :=
  (Matrix.GeneralLinearGroup.map (algebraMap (AutomorphyLiftingStatement.Ol l) (Ql l))).comp
    (Units.map (Matrix.scalar (Fin 1) : AutomorphyLiftingStatement.Ol l →+* Matrix (Fin 1) (Fin 1) (AutomorphyLiftingStatement.Ol l)).toMonoidHom)

theorem gen_r1 {l : ℕ} [Fact l.Prime] (ν : CharactersWithLocalConditions.G → (AutomorphyLiftingStatement.Ol l)ˣ) (g : CharactersWithLocalConditions.G) :
    AutomorphyLiftingStatement.gen (WeilDeligneTheory.r1 ν) g = Φ l (ν g) :=
  Matrix.GeneralLinearGroup.ext fun i j => by
    fin_cases i; fin_cases j; simp [AutomorphyLiftingStatement.gen, WeilDeligneTheory.r1, TensorProductLifting.dg, Φ]

theorem of_split (h1 : IsCMFieldOfCMGalois) (h2 : WtM) (h3 : CharsP) (h4 : InertP) (h5 : CharacterConjugationInverse) (h6 : HodgeTateTransport) :
    ArtinGalois.BNodes14.AlgEx := by
  unfold ArtinGalois.BNodes14.AlgEx
  intro p _ E j hp hE hS Mf hEM hfd hcm hu w hw
  letI : NumberField Mf := { to_charZero := inferInstance, to_finiteDimensional := hfd }
  have : IsCMField Mf := h1 Mf hcm
  obtain ⟨ι⟩ := CellEstimates.HeckeCongruences.exists_iota p
  obtain ⟨m, hm, hmw⟩ := h2 p E Mf j ι hE hEM hfd hcm w hw
  obtain ⟨θ, alg, hcj, hT, hoff⟩ := h3 p E Mf j hp hE hS hEM hu m hm
  obtain ⟨ν, hν⟩ := LocalCoefficients.rChar θ _ alg ι
  have hr : AutomorphyLiftingStatement.IsRep (Gal Mf) (WeilDeligneTheory.r1 ν) := TensorProductLifting.isRep_diagonalCharacters_iff.2 fun _ => hν.ch
  refine ⟨fun g => AutomorphyLiftingStatement.gen (WeilDeligneTheory.r1 ν) g, ⟨fun a ha b hb => ?_, hr.2⟩, ?_, ?_, ?_⟩
  · simp only [gen_r1, hν.ch.1 a ha b hb, map_mul]
  · intro P hP hpP g hg
    obtain ⟨n, hn, hcop, hun⟩ := hoff P hP hpP
    refine ⟨n, hn, hcop, ?_⟩
    have := h4 p Mf ι θ _ ν hν P hP hpP n hun g hg
    simp only [gen_r1, ← map_pow, this, map_one]
  · intro c hc g hg
    have := h5 p Mf ι θ _ ν hν (fun τ => by simp [hm]) hcj c hc g hg
    simp only [gen_r1, this, map_inv]
  · intro P hPo j' hj' hjE
    have hl := LocalCoefficients.rChar_at_l hν P hPo.1 hPo.2
    refine ⟨Mf, le_rfl, hfd, by simp [Subgroup.relIndex_self], ?_, fun γ => ?_⟩
    · exact ((hl.2.2 (hT P hPo.1 j' hj' hjE)).2).2 j' hj'
    · obtain ⟨hInd, hDec, hmove⟩ := h6 p Mf P j' γ (fun g => AutomorphyLiftingStatement.gen (WeilDeligneTheory.r1 ν) g) _ hj'
      apply hmove
      have d := (hl.1.2 _ hInd).2
      have hE' : ∀ x ∈ E, ((γ : Ql p →+* Ql p).comp j') x = j x := fun x hx => by
        rw [← hjE x hx, RingHom.comp_apply]
        have e := PadicHodge.res_spec j' γ x
        have s := hS P hPo.1 hPo.2 (res j' γ) hDec 1 x hx
        simp only [AlgEquiv.one_apply] at s
        rw [show (PadicHodge.res j' γ) x = x from s] at e
        exact e.symm
      dsimp only at d
      rw [hmw _ hE'] at d
      exact d

end ArtinGaloisProofs.AlgebraicCharacterExistence₂
