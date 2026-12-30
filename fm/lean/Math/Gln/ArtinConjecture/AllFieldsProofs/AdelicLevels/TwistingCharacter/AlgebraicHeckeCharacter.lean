import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.AutomorphicCount.Statement
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.AlgebraicCharacterExistence
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.LimitFieldLemmas
import Gln.ArtinConjecture.AllFieldsProofs.AdelicLevels.TwistingCharacter.ConjugateSelfDualDeterminant
import Gln.ArtinConjecture.AllFieldsProofs.AdelicLevels.TwistingCharacter.DeterminantWeight
import Gln.ArtinConjecture.AllFieldsProofs.AdelicLevels.TwistingCharacter.WeightDivisibility
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.DeterminantTwistingCharacter.AlgebraicHeckeCharacterData
open ArtinSoluble ArtinSoluble.L NumberField ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinAllFieldsProofs.EligibleFormCount
open C.Zeta (emb grp)
set_option linter.unusedSectionVars false
variable {p : ℕ} [Fact p.Prime] {C : Const p} {k : DworkFamily.St.Fld} [NumberField k] [IsCMField k] {w : ℕ}
  {ι : PadicAlgCl p ≃+* ℂ} {f : RamanujanSelberg.Form k} {r : DworkFamily.St.Rep p C.N}

theorem emb_eq_iff {g h : GQ} : emb k g = emb k h ↔ ∀ x ∈ k, g x = h x :=
  ⟨fun e x hx => Qb.toC.injective (RingHom.congr_fun e ⟨x, hx⟩), fun e => RingHom.ext fun x => congrArg Qb.toC (e x x.2)⟩

structure Data (C : Const p) (k : DworkFamily.St.Fld) [NumberField k] (r : DworkFamily.St.Rep p C.N) (w : ℕ) where
  j : PadicHodge.Qp p ≃+* ℂ
  η : AutomorphicRepresentationsGL.Hecke k
  m : GQ → ℤ
  a : (k →+* ℂ) → ℤ
  ν : CharactersWithLocalConditions.G → (AutomorphyLiftingStatement.Ol p)ˣ
  alg : LocalCoefficients.Alg η a
  rchar : LocalCoefficients.IsRChar j η a ν
  eq : ∀ g ∈ DworkFamily.St.Gal k, ((ν g).1 : PadicHodge.Qp p) = DeterminantWeightDivisibility.del r g
  wt : ∀ g, a (emb k g) = (w : ℤ) * m g
  fix : ∀ (g : GQ) (s : PadicHodge.Γ p), s (C.B.j C.B.root) = C.B.j C.B.root →
    a (emb k (g * C.B.toZ.loc g s)) = a (emb k g)

theorem isChar (hL : Linked C k w ι f r) : Z.IsChar (grp k) .univ (DeterminantWeightDivisibility.del r) :=
  ⟨DeterminantWeightDivisibility.del_cont hL, DeterminantWeightDivisibility.del_one hL, fun _ ha _ hb => DeterminantWeightDivisibility.del_mul hL ha hb, fun _ hv => absurd trivial hv⟩

theorem data (hk : IsGround C k) (hL : Linked C k w ι f r) : Nonempty (Data C k r w) := by
  choose m hm using DeterminantWeightDivisibility.good hk hL
  have W : Z.PadicHeckeCharacter.HasSenWeights C.B.toZ (DeterminantWeightDivisibility.del r) fun g => (w : ℤ) * m g := fun g => hm g 1 rfl
  obtain ⟨η, a, al, ea, av⟩ := W.exists_hecke (K := k) (isChar hL)
  obtain ⟨j, c⟩ := Z.PadicHeckeCharacter.exists_compatible_embedding C.B.toZ.ι
  obtain ⟨ν, hν, e⟩ := av.exists_rChar c al
  refine ⟨⟨j, η, fun g => -m g, -a, ν, al, hν, fun g hg => ?_, fun g => ?_, fun g s hs => ?_⟩⟩
  · exact UniformSpace.Completion.coe_injective _ (e g hg)
  · rw [Pi.neg_apply, mul_neg]
    exact congrArg Neg.neg (congrFun ea g).symm
  · have := Int.cast_injective ((hm g s hs).unique (W.all g s))
    rw [Pi.neg_apply, Pi.neg_apply, neg_inj]
    exact (congrFun ea _).symm.trans (this.symm.trans (congrFun ea g))

end ArtinAllFieldsProofs.DeterminantTwistingCharacter.AlgebraicHeckeCharacterData
