import Gln.ArtinConjecture.GaloisFields.Statements.InducedRepresentation.FieldAndCharacters
import Gln.ArtinConjecture.GaloisFields.LocalFields.MatrixSchwartzFunctions.CongruenceBoxesRank
import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.DoubleCosetCount
set_option autoImplicit false
open scoped Classical NumberField
open NumberField

namespace ArtinGaloisProofs.B3low

theorem exists_addChar_ne (F : Type) [Field F] [Finite F] : ∃ ψ : AddChar F ℂ, ψ ≠ 1 := by
  obtain ⟨ψ, hψ⟩ := (AddChar.exists_apply_ne_zero (a := (1 : F))).2 one_ne_zero
  exact ⟨ψ, fun h => hψ (by rw [h]; rfl)⟩

theorem exists_irr_matrix (F : Type) [Field F] [Finite F] (n : ℕ) [NeZero n] :
    ∃ β : Matrix (Fin n) (Fin n) F, Irreducible β.charpoly := by
  have := Fintype.ofFinite F
  obtain ⟨-, hpr, -⟩ := FiniteField.card F (ringChar F)
  haveI : Fact (ringChar F).Prime := ⟨hpr⟩
  let L := FiniteField.Extension F (ringChar F) n
  let pb := Field.powerBasisOfFiniteOfSeparable F L
  have hdim : pb.dim = n := pb.finrank.symm.trans (FiniteField.finrank_extension F (ringChar F) n)
  refine ⟨(Algebra.leftMulMatrix pb.basis pb.gen).reindex (finCongr hdim) (finCongr hdim), ?_⟩
  rw [Matrix.charpoly_reindex, charpoly_leftMulMatrix]
  exact minpoly.irreducible pb.isIntegral_gen

theorem finite_res {K : Type} [Field K] [NumberField K] (w : RamanujanSelberg.Pl K) :
    Finite (IsLocalRing.ResidueField (w.adicCompletionIntegers K)) := by
  apply Nat.finite_of_card_ne_zero
  rw [AutomorphyLiftingStatement.card_res]
  exact fun h0 => w.ne_bot (Ideal.absNorm_eq_zero_iff.1 h0)

theorem exists_choices {K : Type} [Field K] [NumberField K] (w : RamanujanSelberg.Pl K) (n : ℕ) [NeZero n] :
    (∃ ϖ : (LocalCorrespondence.lf w).Kˣ, RamanujanSelberg.Unif w ϖ) ∧ (∃ ψ₀ : AddChar (ArtinGalois.EllipticPrimeRank.LocalResidueField₂ (LocalCorrespondence.lf w)) ℂ, ψ₀ ≠ 1) ∧
      ∃ β : Matrix (Fin n) (Fin n) (ArtinGalois.EllipticPrimeRank.LocalResidueField₂ (LocalCorrespondence.lf w)), Irreducible β.charpoly := by
  haveI := finite_res w
  exact ⟨ArtinGaloisProofs.CongruenceBoxRanks.exists_unif (LocalCorrespondence.lf w), exists_addChar_ne _, exists_irr_matrix _ n⟩

theorem condLe_mono {K : DworkFamily.St.Fld} [NumberField K] [IsCMField K] {e e' : ℕ} {w : RamanujanSelberg.Pl K} {f : RamanujanSelberg.Form K}
    (h : ArtinGalois.FieldTowers.CondLe e w f) (hle : e ≤ e') : ArtinGalois.FieldTowers.CondLe e' w f := by
  obtain ⟨ϖ, φ', hϖ, hsp, hne, hinv⟩ := h
  refine ⟨ϖ, φ', hϖ, hsp, hne, fun g hg hrow => hinv g hg fun i j hi => (hrow i j hi).trans ?_⟩
  rw [map_pow, map_pow]
  have h1 : Valued.v ϖ.val ≤ 1 := by
    unfold RamanujanSelberg.Unif at hϖ; rw [hϖ, ← WithZero.exp_zero]; exact WithZero.exp_le_exp.2 (by norm_num)
  exact pow_le_pow_right_of_le_one' h1 hle

end ArtinGaloisProofs.B3low
