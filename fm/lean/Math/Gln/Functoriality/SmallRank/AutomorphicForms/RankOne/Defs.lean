import Gln.Functoriality.SmallRank.PadicGroups.ZelevinskyClassification.Statement02
import Gln.Functoriality.SmallRank.Statements.AutomorphicRepresentations.ClassificationAndLFunctions
section
open NumberField Matrix
noncomputable section
namespace LocalCoefficients
open AutomorphicRepresentationsGL WeilDeligneTheory SymmetricPowerDeduction.Loc
open AutomorphicComparison (Rp GLv)
abbrev chr (x : Pt) (χ : x.Kˣ →* ℂˣ) : Rp (GLv (Fin 1) x.v) := twC (triv _) (χ.comp GeneralLinearGroup.det)
def Tate11 : Prop := ∀ (x : Pt) (χ χ' : x.Kˣ →* ℂˣ) (ρ ρ' : Rp (GLv (Fin 1) x.v)) ψ, Continuous χ → Continuous χ' →
  IsIsomorphicRep ρ (chr x χ) → IsIsomorphicRep ρ' (chr x χ') → GoodPsi x ψ →
  (∀ P, LF ρ ρ' ψ P → ∀ s, evq x.v P s = ParameterLFactorInv (parameterOfQuasicharacter x (χ * χ')) s) ∧
  ∀ P Pd ε, HasPairLAndEpsilonFactors ρ ρ' ψ P Pd ε → ∀ s, evq x.v P s = ParameterLFactorInv (parameterOfQuasicharacter x (χ * χ')) s ∧
    evq x.v Pd s = ParameterLFactorInv (parameterOfQuasicharacter x (χ * χ')⁻¹) s ∧ ε s = epsPsi x ψ (parameterOfQuasicharacter x (χ * χ')) s
end LocalCoefficients
end
end
section
open NumberField Matrix
noncomputable section
namespace LocalCoefficients
open AutomorphicRepresentationsGL WeilDeligneTheory SymmetricPowerDeduction.Loc
open AutomorphicComparison (Rp GLv)
abbrev WeilParameterAssignment (x : Pt) : Type 1 := ∀ n, Rp (GLv (Fin n) x.v) → (x.W →* Mat n ℂ)
def PairLFactorCompatible (x : Pt) (s : WeilParameterAssignment x) (n m : ℕ) (ρ : Rp (GLv (Fin n) x.v)) (ρ' : Rp (GLv (Fin m) x.v))
    (ψ : AddChar x.K Circle) : Prop :=
  ∀ P, SC ρ → SC ρ' → GoodPsi x ψ → LF ρ ρ' ψ P →
    ∀ z, evq x.v P z = ParameterLFactorInv (parameterOfCharacter x (ch (s n ρ) * ch (s m ρ'))) z
def PairEpsilonFactorCompatible (x : Pt) (s : WeilParameterAssignment x) (n m : ℕ) (ρ : Rp (GLv (Fin n) x.v)) (ρ' : Rp (GLv (Fin m) x.v))
    (ψ : AddChar x.K Circle) : Prop :=
  ∀ P Pd ε, SC ρ → SC ρ' → GoodPsi x ψ → HasPairLAndEpsilonFactors ρ ρ' ψ P Pd ε →
    ∀ z, ε z = epsPsi x ψ (parameterOfCharacter x (ch (s n ρ) * ch (s m ρ'))) z
def SmoothAndCentralChar (x : Pt) (s : WeilParameterAssignment x) : Prop := (∀ n ρ, SC ρ → Smooth (s n ρ)) ∧
  ∀ n ρ ω, SC ρ → IsLocalCentralCharacter ρ ω → ∀ w, (s n ρ w).det = ω (weilReciprocityMap x w)
theorem link_pair {x : Pt} {s : WeilParameterAssignment x} (h : IsSch x s) :
    SmoothAndCentralChar x s ∧ ∀ n m ρ ρ' ψ, PairLFactorCompatible x s n m ρ ρ' ψ ∧ PairEpsilonFactorCompatible x s n m ρ ρ' ψ :=
  ⟨⟨fun n ρ a => (h.irr n ρ a).1, h.cc⟩, fun n m ρ ρ' ψ => ⟨h.pairL n m ρ ρ' ψ, h.pairE n m ρ ρ' ψ⟩⟩
def Stab_ (n : ℕ) : Prop := ∀ (x : Pt) (ρ : Rp (GLv (Fin n) x.v)) ω (σ : x.W →* Mat n ℂ) ψ, ρ.Good → IsLocalCentralCharacter ρ ω →
  Smooth σ → (∀ w, (σ w).det = ω (weilReciprocityMap x w)) → GoodPsi x ψ → ∃ N : ℕ, ∀ (χ : x.Kˣ →* ℂˣ) ρ', Continuous χ →
    N ≤ cond x χ → IsIsomorphicRep ρ' (chr x χ) →
    (∀ P, LF ρ ρ' ψ P → P = 1 ∧ ∀ z, evq x.v P z = ParameterLFactorInv (parameterOfCharacter x (ch σ * chQ x χ)) z) ∧
    ∀ P Pd ε, HasPairLAndEpsilonFactors ρ ρ' ψ P Pd ε → P = 1 ∧ Pd = 1 ∧ ∀ z, ε z = epsPsi x ψ (parameterOfCharacter x (ch σ * chQ x χ)) z
def PairFactorsStableRange (n : ℕ) : Prop := ∀ (x : Pt) (s : WeilParameterAssignment x), SmoothAndCentralChar x s → ∀ ρ ψ, ∃ N : ℕ, ∀ (χ : x.Kˣ →* ℂˣ) ρ',
  Continuous χ → N ≤ cond x χ → IsIsomorphicRep ρ' (chr x χ) → PairLFactorCompatible x s n 1 ρ ρ' ψ ∧ PairEpsilonFactorCompatible x s n 1 ρ ρ' ψ
end LocalCoefficients
end
end
section
open NumberField Matrix
noncomputable section
namespace LocalCoefficients
open AutomorphicRepresentationsGL WeilDeligneTheory SymmetricPowerDeduction.Loc
open AutomorphicComparison (Rp GLv ParabolicInducedSpace Quo)
def spQ (x : Pt) (χ : x.Kˣ →* ℂˣ) (k : ℕ) : Par x := (parameterOfQuasicharacter x χ).map fun a => ((a.1.1, k), a.2)
def CharStd (x : Pt) {n : ℕ} (ρ : Rp (GLv (Fin n) x.v)) (φ : Par x) : Prop := ρ.Good ∧
  ∃ (β : SymplecticTransfer.Blocks n) (Δ : ∀ i, Rp (GLv (β.B i) x.v)) (χ : Fin β.r → x.Kˣ →* ℂˣ) (k : Fin β.r → ℕ) (t : Fin β.r → ℝ),
    Antitone t ∧ (∀ i, Continuous (χ i) ∧ (∀ z, ‖(χ i z : ℂ)‖ = ‖(z : x.K)‖ ^ t i) ∧
      IsSeg (chr x (χ i)) (k i) (reindexToFin (Δ i))) ∧ Quo (ParabolicInducedSpace β Δ 0) ρ ∧ φ = ∑ i, spQ x (χ i) (k i)
def Agree (x : Pt) (ψ : AddChar x.K Circle) (φ : Par x) (P Pd : Polynomial ℂ) (ε : ℂ → ℂ) : Prop := ∀ s : ℂ,
  P.eval ((SymplecticTransfer.qv x.v : ℂ) ^ (-s)) = ParameterLFactorInv φ s ∧ Pd.eval ((SymplecticTransfer.qv x.v : ℂ) ^ (-s)) = ParameterLFactorInv (dualP φ) s ∧
    ε s = epsPsi x ψ φ s
def PsPair : Prop := ∀ (x : Pt) (n m : ℕ) (ρ : Rp (GLv (Fin n) x.v)) (ρ' : Rp (GLv (Fin m) x.v)) φ φ' ψ P Pd ε,
  0 < n → 0 < m → CharStd x ρ φ → CharStd x ρ' φ' → GoodPsi x ψ → Generic ρ ψ → Generic ρ' ψ →
  HasPairLAndEpsilonFactors ρ ρ' ψ P Pd ε → Agree x ψ (tenP φ φ') P Pd ε
def PsRec : Prop := ∀ (x : Pt) (r : RecFun x), IsRec x r → ∀ (n : ℕ) (ρ : Rp (GLv (Fin n) x.v)) φ,
  CharStd x ρ φ → r _ ρ = φ
end LocalCoefficients
end
end
section
open NumberField Matrix
noncomputable section
namespace LocalCoefficients
open AutomorphicRepresentationsGL WeilDeligneTheory SymmetricPowerDeduction.Loc
open AutomorphicComparison (Rp GLv ParabolicInducedSpace Quo IsSubquotientRep)
open scoped Classical
def IsUnramifiedQuasiCharacter (x : Pt) (χ : x.Kˣ →* ℂˣ) : Prop := ∀ u : x.Kˣ, ‖(u : x.K)‖ = 1 → χ u = 1
def InverseTateLFactor (x : Pt) (χ : x.Kˣ →* ℂˣ) (s : ℂ) : ℂ := if IsUnramifiedQuasiCharacter x χ then 1 - χ (SymplecticTransfer.unif x.v) * (SymplecticTransfer.qv x.v : ℂ) ^ (-s) else 1
def specialFrobeniusDet (x : Pt) (χ : x.Kˣ →* ℂˣ) (k : ℕ) (s : ℂ) : ℂ := if IsUnramifiedQuasiCharacter x χ then
  ∏ i ∈ Finset.range k, -(χ (SymplecticTransfer.unif x.v) * (SymplecticTransfer.qv x.v : ℂ) ^ (-(s + k / 2 - (i + 1 : ℕ)))) else 1
abbrev borelBlockCharacter (x : Pt) {n : ℕ} (χ : Fin n → x.Kˣ →* ℂˣ) (i : Fin (borel n).r) : Rp (GLv ((borel n).B i) x.v) :=
  twC (triv _) ((χ i).comp GeneralLinearGroup.det)
def PsChar : Prop := ∀ (x : Pt) (n : ℕ) (χ : Fin n → x.Kˣ →* ℂˣ) (χ' : x.Kˣ →* ℂˣ) (t : Fin n → ℝ) ρ ρ' ψ P Pd ε, 0 < n →
  (∀ i, Continuous (χ i)) → Continuous χ' → Antitone t → (∀ i z, ‖(χ i z : ℂ)‖ = ‖(z : x.K)‖ ^ t i) →
  Rp.Good ρ → Quo (ParabolicInducedSpace (borel n) (borelBlockCharacter x χ) 0) ρ → IsIsomorphicRep ρ' (chr x χ') → GoodPsi x ψ → Generic ρ ψ →
  HasPairLAndEpsilonFactors ρ ρ' ψ P Pd ε → ∀ s, evq x.v P s = ∏ i, InverseTateLFactor x (χ i * χ') s ∧ evq x.v Pd s = ∏ i, InverseTateLFactor x (χ i * χ')⁻¹ s ∧
    ε s = ∏ i, epsPsi x ψ (parameterOfQuasicharacter x (χ i * χ')) s
def StChar : Prop := ∀ (x : Pt) (n k : ℕ) (χ χ' : x.Kˣ →* ℂˣ) (ρ : Rp (GLv (Fin n) x.v)) ρ' ψ P Pd ε,
  Continuous χ → Continuous χ' → IsSeg (chr x χ) k ρ → IsIsomorphicRep ρ' (chr x χ') → GoodPsi x ψ → HasPairLAndEpsilonFactors ρ ρ' ψ P Pd ε → ∀ s,
  evq x.v P s = InverseTateLFactor x (χ * χ') (s + k / 2) ∧ evq x.v Pd s = InverseTateLFactor x (χ * χ')⁻¹ (s + k / 2) ∧
    ε s = (∏ i ∈ Finset.range (k + 1), epsPsi x ψ (parameterOfQuasicharacter x (χ * χ')) (s + k / 2 - i)) * specialFrobeniusDet x (χ * χ') k s
def StSt : Prop := ∀ (x : Pt) (n m k k' : ℕ) (χ χ' : x.Kˣ →* ℂˣ) (ρ : Rp (GLv (Fin n) x.v)) (ρ' : Rp (GLv (Fin m) x.v))
  ψ P Pd ε, Continuous χ → Continuous χ' → IsSeg (chr x χ) k ρ → IsSeg (chr x χ') k' ρ' → GoodPsi x ψ →
  HasPairLAndEpsilonFactors ρ ρ' ψ P Pd ε → Agree x ψ (∑ i ∈ Finset.range (min k k' + 1), spQ x (χ * χ') (k + k' - 2 * i)) P Pd ε ∧ ∀ s,
    evq x.v P s = ∏ i ∈ Finset.range (min k k' + 1), InverseTateLFactor x (χ * χ') (s + (k + k' - 2 * i : ℕ) / 2) ∧
    evq x.v Pd s = ∏ i ∈ Finset.range (min k k' + 1), InverseTateLFactor x (χ * χ')⁻¹ (s + (k + k' - 2 * i : ℕ) / 2)
def IsStChar : Prop := ∀ (x : Pt) (n : ℕ) (ρ : Rp (GLv (Fin n) x.v)), 0 < n → IsSt ρ → ∃ z : ℂ,
  Quo (ParabolicInducedSpace (borel n) (fun _ => triv _) fun i : Fin n => z - rhoB n i) ρ ∧
  ∀ (χ' : x.Kˣ →* ℂˣ) ρ' ψ P Pd ε, Continuous χ' → IsIsomorphicRep ρ' (chr x χ') → GoodPsi x ψ → HasPairLAndEpsilonFactors ρ ρ' ψ P Pd ε → ∀ s,
    evq x.v P s = InverseTateLFactor x χ' (s + z + (n - 1) / 2) ∧ evq x.v Pd s = InverseTateLFactor x χ'⁻¹ (s - z + (n - 1) / 2) ∧
    ε s = (∏ i ∈ Finset.range n, epsPsi x ψ (parameterOfQuasicharacter x χ') (s + z + (n - 1) / 2 - i)) * specialFrobeniusDet x χ' (n - 1) (s + z)
end LocalCoefficients
end
end
section
open NumberField Matrix
noncomputable section
namespace LocalCoefficients
open AutomorphicRepresentationsGL WeilDeligneTheory SymmetricPowerDeduction.Loc
open AutomorphicComparison (Rp GLv ParabolicInducedSpace Quo IsSubquotientRep)
def IsSpecialWeilDeligne (x : Pt) (χ : x.Kˣ →* ℂˣ) (k : ℕ) (V : WeilDeligneRep₂ x.k x.P ℂ (k + 1)) : Prop :=
  (∀ w : x.W, V.ρ w = diagonal fun j : Fin (k + 1) => (χ (weilReciprocityMap x w) : ℂ) * nrm x.k x.P ((k : ℂ) / 2 - (j : ℕ)) w) ∧
  V.N = of fun i j : Fin (k + 1) => if j.val = i.val + 1 then 1 else 0
def SpecialWeilDeligneParameter : Prop := ∀ (x : Pt) (χ : x.Kˣ →* ℂˣ) (k : ℕ), Continuous χ →
  (∃ V, IsSpecialWeilDeligne x χ k V) ∧ ∀ V, IsSpecialWeilDeligne x χ k V → V.par = spQ x χ k
def RecTwistedSteinberg : Prop := ∀ (x : Pt) (n k : ℕ) (χ : x.Kˣ →* ℂˣ) (ρ : Rp (GLv (Fin n) x.v)), Continuous χ →
  IsSeg (chr x χ) k ρ → (∃ V, IsSpecialWeilDeligne x χ k V) ∧ ∀ V, IsSpecialWeilDeligne x χ k V → rec' x _ ρ = V.par
def RecUnramifiedTwistSteinberg : Prop := ∀ (x : Pt) (k : ℕ) (z : ℂ) (ρ : Rp (GLv (Fin (k + 1)) x.v)), ρ.Good →
  Quo (ParabolicInducedSpace (borel (k + 1)) (fun _ => AutomorphicRepresentationsGL.triv _) fun i : Fin (k + 1) => z - rhoB (k + 1) i) ρ →
  ∃ V : WeilDeligneRep₂ x.k x.P ℂ (k + 1), (∀ w : x.W, V.ρ w = diagonal fun j : Fin (k + 1) => nrm x.k x.P (z + k / 2 - (j : ℕ)) w) ∧
    (V.N = of fun i j : Fin (k + 1) => if j.val = i.val + 1 then 1 else 0) ∧ rec' x _ ρ = V.par
def HeckeRecUnramifiedFrobenius : Prop := ∀ (x : Pt) (n : ℕ) (ρ : Rp (GLv (Fin n) x.v)) (α : Fin n → ℂ), ρ.Good → HeckeM ρ α →
  Unr (rec' x _ ρ) ∧ sat (rec' x _ ρ) = ms α ∧ (∀ w : x.W, chP x (rec' x _ ρ) w = ∑ a, α a ^ (-deg x.k x.P w)) ∧
    ∀ s, ParameterLFactorInv (rec' x _ ρ) s = ∏ a, (1 - α a * (SymplecticTransfer.qv x.v : ℂ) ^ (-s))
def RecAbsDet : Prop := ∀ (x : Pt) (n : ℕ) (s : ℂ), Unr (rec' x (Fin n) ((AutomorphicRepresentationsGL.triv _).tw s)) ∧
  (∀ w : x.W, chP x (rec' x (Fin n) ((AutomorphicRepresentationsGL.triv _).tw s)) w = ∑ a : Fin n, nrm x.k x.P (s - rhoB n a) w) ∧
  rec' x (Fin 1) ((AutomorphicRepresentationsGL.triv _).tw s) = parameterOfCharacter x (nrm x.k x.P s * WeilDeligneTheory.triv x.W)
def UnlinkedSegmentInduction : Prop := ∀ (x : Pt) (n : ℕ) (ρ : Rp (GLv (Fin n) x.v)) (β : SymplecticTransfer.Blocks n) (Δ : ∀ i, Rp (GLv (β.B i) x.v))
  (χ : Fin β.r → x.Kˣ →* ℂˣ) (k : Fin β.r → ℕ) (c : ∀ i, SC (chr x (χ i))), (∀ i, Continuous (χ i)) →
  (∀ i, IsSeg (chr x (χ i)) (k i) (reindexToFin (Δ i))) → (∀ i j, ¬ Sg.Linked ⟨1, _, k i, c i⟩ ⟨1, _, k j, c j⟩) →
  ρ.Good → IsSubquotientRep (ParabolicInducedSpace β Δ 0) ρ → CharStd x ρ (∑ i, spQ x (χ i) (k i)) ∧ ∀ ψ, GoodPsi x ψ → Generic ρ ψ
def PsAll : Prop := ∀ (x : Pt) (n : ℕ) (ρ : Rp (GLv (Fin n) x.v)) (χ : Fin n → x.Kˣ →* ℂˣ) ψ, 0 < n →
  (∀ i, Continuous (χ i)) → ρ.Good → IsSubquotientRep (ParabolicInducedSpace (borel n) (borelBlockCharacter x χ) 0) ρ → GoodPsi x ψ → Generic ρ ψ →
  ∃ φ, CharStd x ρ φ ∧ sup φ = ∑ i, parameterOfQuasicharacter x (χ i)
def PsIrr : Prop := ∀ (x : Pt) (n : ℕ) (ρ : Rp (GLv (Fin n) x.v)) (β : SymplecticTransfer.Blocks n) (Δ : ∀ i, Rp (GLv (β.B i) x.v))
  (χ : Fin β.r → x.Kˣ →* ℂˣ) (k : Fin β.r → ℕ), (∀ i, Continuous (χ i)) →
  (∀ i, IsSeg (chr x (χ i)) (k i) (reindexToFin (Δ i))) → ρ.Good → IsIsomorphicRep ρ (parabolicProduct β Δ) →
  CharStd x ρ (∑ i, spQ x (χ i) (k i)) ∧ ∀ ψ, GoodPsi x ψ → Generic ρ ψ
def PsProd : Prop := ∀ (x : Pt) (n m : ℕ) (ρ : Rp (GLv (Fin n) x.v)) (ρ' : Rp (GLv (Fin m) x.v)) (β : SymplecticTransfer.Blocks n)
  (β' : SymplecticTransfer.Blocks m) (Δ : ∀ i, Rp (GLv (β.B i) x.v)) (Δ' : ∀ i, Rp (GLv (β'.B i) x.v)) (χ : Fin β.r → x.Kˣ →* ℂˣ)
  (χ' : Fin β'.r → x.Kˣ →* ℂˣ) (k : Fin β.r → ℕ) (k' : Fin β'.r → ℕ) ψ, 0 < n → 0 < m → (∀ i, Continuous (χ i)) →
  (∀ i, Continuous (χ' i)) → (∀ i, IsSeg (chr x (χ i)) (k i) (reindexToFin (Δ i))) → (∀ i, IsSeg (chr x (χ' i)) (k' i) (reindexToFin (Δ' i))) →
  ρ.Good → ρ'.Good → IsIsomorphicRep ρ (parabolicProduct β Δ) → IsIsomorphicRep ρ' (parabolicProduct β' Δ') → GoodPsi x ψ → (∃ P Pd ε, HasPairLAndEpsilonFactors ρ ρ' ψ P Pd ε) ∧
  ∀ P Pd ε, HasPairLAndEpsilonFactors ρ ρ' ψ P Pd ε → Agree x ψ (tenP (∑ i, spQ x (χ i) (k i)) (∑ i, spQ x (χ' i) (k' i))) P Pd ε
def PsGen : Prop := ∀ (x : Pt) (n m : ℕ) (ρ : Rp (GLv (Fin n) x.v)) (ρ' : Rp (GLv (Fin m) x.v))
  (χ : Fin n → x.Kˣ →* ℂˣ) (χ' : Fin m → x.Kˣ →* ℂˣ) ψ, 0 < n → 0 < m → (∀ i, Continuous (χ i)) → (∀ i, Continuous (χ' i)) →
  ρ.Good → ρ'.Good → IsSubquotientRep (ParabolicInducedSpace (borel n) (borelBlockCharacter x χ) 0) ρ → IsSubquotientRep (ParabolicInducedSpace (borel m) (borelBlockCharacter x χ') 0) ρ' → GoodPsi x ψ →
  Generic ρ ψ → Generic ρ' ψ → ∃ φ φ', CharStd x ρ φ ∧ CharStd x ρ' φ' ∧ sup φ = ∑ i, parameterOfQuasicharacter x (χ i) ∧
    sup φ' = ∑ i, parameterOfQuasicharacter x (χ' i) ∧ (∃ P Pd ε, HasPairLAndEpsilonFactors ρ ρ' ψ P Pd ε) ∧
    ∀ P Pd ε, HasPairLAndEpsilonFactors ρ ρ' ψ P Pd ε → Agree x ψ (tenP φ φ') P Pd ε
end LocalCoefficients
end
end
section
open NumberField Matrix
noncomputable section
namespace LocalCoefficients
open AutomorphicRepresentationsGL WeilDeligneTheory SymmetricPowerDeduction.Loc
open AutomorphicComparison (Rp GLv)
def SteinbergFactorsWeilDeligne : Prop := ∀ (x : Pt) (k : ℕ) (χ χ' : x.Kˣ →* ℂˣ) ψ, Continuous χ → Continuous χ' → GoodPsi x ψ →
  (∃ (ρ : Rp (GLv (Fin (k + 1)) x.v)) (V : _), IsSeg (chr x χ) k ρ ∧ IsSpecialWeilDeligne x (χ * χ') k V ∧
    ∃ P Pd ε, HasPairLAndEpsilonFactors ρ (chr x χ') ψ P Pd ε) ∧
  ∀ (n : ℕ) (ρ : Rp (GLv (Fin n) x.v)) V Vd P Pd ε, IsSeg (chr x χ) k ρ → IsSpecialWeilDeligne x (χ * χ') k V →
    IsSpecialWeilDeligne x (χ * χ')⁻¹ k Vd → HasPairLAndEpsilonFactors ρ (chr x χ') ψ P Pd ε → ∀ s, evq x.v P s = V.InverseLFactor₂ s ∧ evq x.v Pd s = Vd.InverseLFactor₂ s ∧ ε s = V.eps x ψ s
def PairFactorsWeilDeligne : Prop := ∀ (x : Pt) (n m N : ℕ) (ρ : Rp (GLv (Fin n) x.v)) (ρ' : Rp (GLv (Fin m) x.v)) φ φ' ψ P Pd ε
  (U : WeilDeligneRep₂ x.k x.P ℂ N), 0 < n → 0 < m → CharStd x ρ φ → CharStd x ρ' φ' → GoodPsi x ψ → Generic ρ ψ → Generic ρ' ψ →
  HasPairLAndEpsilonFactors ρ ρ' ψ P Pd ε → U.par = tenP (l := locOf x) φ φ' → ∀ s, evq x.v P s = U.InverseLFactor₂ s ∧ ε s = U.eps x ψ s
end LocalCoefficients
end
end
section
open NumberField Matrix Filter Topology
noncomputable section
namespace LocalCoefficients
open AutomorphicRepresentationsGL CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory LocalHarmonicAnalysis SymmetricPowerDeduction.Loc
section
variable {K : SymmetricPowerDeduction.TotallyRealSubfield} {n m : ℕ}
def RankinSelbergFunEqAt (π : Cusp K.K (Fin n)) (π' : Cusp K.K (Fin m)) : Prop := ∀ P Pd ε P' Pd' ε',
  0 < n → 0 < m → π.Unitary → π'.Unitary → AreRankinSelbergLocalFactors π π' P Pd ε → AreRankinSelbergLocalFactors π.dual π'.dual P' Pd' ε' →
  ∃ L L' : ℂ → ℂ, MeromorphicNFOn L Set.univ ∧ MeromorphicNFOn L' Set.univ ∧
    Cont P (tR π π') 1 L ∧ Cont P' (tR π.dual π'.dual) 1 L' ∧ ∀ z : ℂ, ∀ᶠ s in 𝓝[≠] z,
      L s = (∏ᶠ v, ε v s) * (∏ w, parameterEpsilon (tR π π' w) s) * L' (1 - s)
def RankinSelbergEntireAt (π : Cusp K.K (Fin n)) (π' : Cusp K.K (Fin m)) : Prop := ∀ P Pd ε,
  0 < n → 0 < m → π.Unitary → π'.Unitary → AreRankinSelbergLocalFactors π π' P Pd ε →
  (∀ (h : n = m) (t : ℂ), ¬ CuspIsometricEquivalent π' (h ▸ π.dual.twAbs t)) → ∃ L, Differentiable ℂ L ∧ Cont P (tR π π') 1 L
def RankinSelbergPolesAt (π π' : Cusp K.K (Fin n)) : Prop := ∀ P Pd ε,
  0 < n → π.Unitary → π'.Unitary → AreRankinSelbergLocalFactors π π' P Pd ε → CuspIsometricEquivalent π' π.dual →
  ∃ L, DifferentiableOn ℂ L {0, 1}ᶜ ∧ Cont P (tR π π') 1 L ∧
    meromorphicOrderAt L 0 = (-1 : ℤ) ∧ meromorphicOrderAt L 1 = (-1 : ℤ)
def RankinSelbergBddStripsAt (π : Cusp K.K (Fin n)) (π' : Cusp K.K (Fin m)) : Prop := ∀ P Pd ε (L : ℂ → ℂ),
  0 < n → 0 < m → Cen π.1 0 → Cen π'.1 0 → AreRankinSelbergLocalFactors π π' P Pd ε → Differentiable ℂ L → Cont P (tR π π') 1 L →
  ∀ a b : ℝ, ∃ e > (0 : ℝ), ∃ C : ℝ, ∀ s : ℂ, e ≤ |s.im| → a ≤ s.re → s.re ≤ b → ‖s * (s - 1) * L s‖ ≤ C
def ShahidiNonvanishingAt (π : Cusp K.K (Fin n)) : Prop := ∀ (S : Finset (SymmetricPowerDeduction.Pl K)) α (L : ℂ → ℂ)
  (x₀ : ℝ), 0 < n → π.Unitary → (∀ w, Sum.inr w ∈ S) → HeckeS π S α → MeromorphicOn L Set.univ →
  (∀ s : ℂ, x₀ < s.re → SymAt S α s (L s)) → ∀ s : ℂ, s.re = 1 → meromorphicOrderAt L s ≤ 0
end
def RankinSelbergFunEqRank (n m : ℕ) : Prop := ∀ (K : SymmetricPowerDeduction.TotallyRealSubfield) (π : Cusp K.K (Fin n)) (π' : Cusp K.K (Fin m)), RankinSelbergFunEqAt π π'
def RankinSelbergEntireRank (n m : ℕ) : Prop := ∀ (K : SymmetricPowerDeduction.TotallyRealSubfield) (π : Cusp K.K (Fin n)) (π' : Cusp K.K (Fin m)), RankinSelbergEntireAt π π'
def RankinSelbergPolesRank (n : ℕ) : Prop := ∀ (K : SymmetricPowerDeduction.TotallyRealSubfield) (π π' : Cusp K.K (Fin n)), RankinSelbergPolesAt π π'
def RankinSelbergBddStripsRank (n m : ℕ) : Prop := ∀ (K : SymmetricPowerDeduction.TotallyRealSubfield) (π : Cusp K.K (Fin n)) (π' : Cusp K.K (Fin m)), RankinSelbergBddStripsAt π π'
def ShahidiNonvanishingRank (n : ℕ) : Prop := ∀ (K : SymmetricPowerDeduction.TotallyRealSubfield) (π : Cusp K.K (Fin n)), ShahidiNonvanishingAt π
theorem arthurClozel_rankinSelberg_funEq_iff_forall_rank : RankinSelbergContinuationAndFE ↔ ∀ n m, RankinSelbergFunEqRank n m := ⟨fun h n m K => h K n m, fun h K n m => h n m K⟩
theorem moeglinWaldspurger_rankinSelbergEntire_iff_forall_rank : RankinSelbergEntire ↔ ∀ n m, RankinSelbergEntireRank n m := ⟨fun h n m K => h K n m, fun h K n m => h n m K⟩
theorem moeglinWaldspurger_rankinSelbergPoles_iff_forall_rank : RankinSelbergPoles ↔ ∀ n, RankinSelbergPolesRank n := ⟨fun h n K => h K n, fun h K n => h n K⟩
theorem rankinSelbergBoundedInStrips_iff_forall_rank : RankinSelbergBoundedInStrips ↔ ∀ n m, RankinSelbergBddStripsRank n m := ⟨fun h n m K => h K n m, fun h K n m => h n m K⟩
theorem partialSymExtSquareNonvanishing_iff : PartialSymExtSquareNonvanishing ↔ ∀ n, ShahidiNonvanishingRank n := ⟨fun h n K => h K n, fun h K n => h n K⟩
def Fam {K : SymmetricPowerDeduction.TotallyRealSubfield} (π π' : Cusp K.K (Fin 1)) : Prop := ∃ (χ χ' : Hecke K.K) (ω : IdeleGroup₃ K.K →* ℂˣ) (t : ℝ),
  π.IsChar χ ∧ π'.IsChar χ' ∧ IsOpen (ω.ker : Set (IdeleGroup₃ K.K)) ∧
  ∀ x, (χ.χ x : ℂ) * χ'.χ x = ω x * (abI x : ℂ) ^ (t * Complex.I)
end LocalCoefficients
end
end
