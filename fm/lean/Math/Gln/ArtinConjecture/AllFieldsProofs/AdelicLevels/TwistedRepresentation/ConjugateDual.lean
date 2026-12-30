import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.AutomorphicCount.Statement
import Gln.ArtinConjecture.AllFieldsProofs.AdelicLevels.TwistedRepresentation.Unramified
import Gln.ArtinConjecture.AllFieldsProofs.AdelicLevels.TwistedRepresentation.FrobeniusTrace
import Gln.ArtinConjecture.AllFieldsProofs.AdelicLevels.TwistedRepresentation.Basic
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.SteinbergBlocks.SteinbergPlace
import Gln.ArtinConjecture.AllFieldsProofs.AdelicLevels.TwistedRepresentation.SemisimpleDual

noncomputable section
open ArtinSoluble ArtinSoluble.L NumberField Polynomial
open scoped Matrix Pointwise
namespace ArtinAllFieldsProofs.TwistedDualRep.Dual
variable {p : ℕ} [Fact p.Prime] {k : DworkFamily.St.Fld} [NumberField k] [IsCMField k] {ι : PadicAlgCl p ≃+* ℂ}

abbrev pl (P : Ideal DworkFamily.St.Zb) (hP : P.IsMaximal) : RamanujanSelberg.Pl k := (WeilDeligneTheory.ptP k inferInstance P hP).v

theorem conj_isComplexConjugation : RegularReciprocity.St.IsComplexConjugationElement Qb.conj := ⟨Qb.toC, fun z => Qb.toComplex_conj z⟩

theorem moves : RegularReciprocity.Moves Qb.conj k k :=
  (((RegularReciprocity.basic.cm.2.2.2.2 k inferInstance).2.2.2 ⟨inferInstance, .inr (inferInstance : IsCMField k)⟩).2 _ conj_isComplexConjugation).1

theorem conj_inv : (Qb.conj : DworkFamily.St.AbsGaloisRat)⁻¹ = Qb.conj :=
  inv_eq_of_mul_eq_one_left (AlgEquiv.ext fun x => Qb.toC.injective (by simp [Qb.toComplex_conj]))

theorem coe_cc (x : k) : (Qb.conj (x : Qb) : Qb) = ((IsCMField.complexConj k x : k) : Qb) := by
  refine Qb.toC.injective ?_
  rw [Qb.toComplex_conj]
  exact (IsCMField.complexEmbedding_complexConj k (Qb.toC.comp (algebraMap k Qb)) x).symm

theorem isConjugatePlace_conj_smul (P : Ideal DworkFamily.St.Zb) (hP : P.IsMaximal) (hP' : (Qb.conj • P).IsMaximal) :
    UnitaryTraceFormula.IsConjugatePlace (pl (k := k) P hP) (pl (Qb.conj • P) hP') := by
  intro x y e
  have h : algebraMap (𝓞 k) DworkFamily.St.Zb y = Qb.conj • algebraMap (𝓞 k) DworkFamily.St.Zb x := by
    refine Subtype.ext ?_
    change ((y : k) : Qb) = Qb.conj ((x : k) : Qb)
    rw [coe_cc, e]
  change algebraMap (𝓞 k) DworkFamily.St.Zb x ∈ P ↔ algebraMap (𝓞 k) DworkFamily.St.Zb y ∈ Qb.conj • P
  rw [h, Ideal.smul_mem_pointwise_smul_iff]

theorem conj_dual {f : RamanujanSelberg.Form k} {ρ : DworkFamily.St.Rep p f.n} (h : ArtinGalois.Aut.Belongs ι f ρ) (hd : UnitaryTraceFormula.ConjSelfDual f) :
    ∃ X : GL (Fin f.n) (DworkFamily.St.Ql p), ∀ g ∈ DworkFamily.St.Gal k,
      (ρ g⁻¹).valᵀ = X.val * (ρ (Qb.conj * g * Qb.conj)).val * X⁻¹.val := by
  classical
  have hρ := h.2.1
  have ops := RegularReciprocity.basic.ops p f.n k ρ inferInstance hρ
  obtain ⟨⟨τ, hτ⟩, du⟩ := ops.2.1
  obtain ⟨rτ, tτ, -, -⟩ := du τ hτ
  obtain ⟨rc, -, -, sc, -⟩ := ops.2.2.2.1 Qb.conj k moves
  have sτ : RegularReciprocity.St.IsSemisimpleOver k τ := SemisimpleDual.semisimple_dual₃ hρ h.2.2.1 hτ
  have tr : ∀ g ∈ DworkFamily.St.Gal k, RegularReciprocity.trc (RegularReciprocity.conjugateRep Qb.conj ρ) g = RegularReciprocity.trc τ g := by
    refine RegularReciprocity.basic.dense p k _ _ inferInstance (RegularReciprocity.AutomorphicUniqueness.continuousOn_trace_of_isRep rc) (RegularReciprocity.AutomorphicUniqueness.continuousOn_trace_of_isRep rτ) ?_
    obtain ⟨B, hpB, hB⟩ := SemistableCompatibility.DegreeOneDensityBrauerNesbitt.off_fin (k := k) (Filter.eventually_cofinite.1 hd) p
    refine ⟨B, fun P hP off F hF => ?_⟩
    have np : (p : DworkFamily.St.Zb) ∉ P := off p hpB Fact.out
    have hP' : (Qb.conj • P).IsMaximal := (((RegularReciprocity.basic.frob k inferInstance).1 P hP).2.2.2.2.2.1 _ _ moves).1
    have hmap := ((((RegularReciprocity.basic.frob k inferInstance).1 P hP).2.2.2.2.2.1 _ _ moves).2.2.2.1 F hF)
    have hgood : ∃ a, RamanujanSelberg.Sat (pl P hP) f.φ a ∧ ∀ v', UnitaryTraceFormula.IsConjugatePlace (pl P hP) v' →
        RamanujanSelberg.Sat v' f.φ (a.map (·⁻¹)) :=
      not_not.1 (hB _ P ⟨hP, by ext x; rfl⟩ off)
    obtain ⟨a, sa, sa'⟩ := hgood
    have np1 : (p : 𝓞 k) ∉ (pl P hP).asIdeal := fun m => np (by simpa using Ideal.mem_comap.1 m)
    have np2 : (p : 𝓞 k) ∉ (pl _ hP').asIdeal := fun m => by
      have m' : ((p : ℕ) : DworkFamily.St.Zb) ∈ Qb.conj • P := by simpa using Ideal.mem_comap.1 m
      rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem] at m'
      rw [show Qb.conj⁻¹ • (p : DworkFamily.St.Zb) = p from map_natCast (MulSemiringAction.toRingHom _ DworkFamily.St.Zb Qb.conj⁻¹) p] at m'
      exact np m'
    obtain ⟨W⟩ := Z.Weil.nonempty k ⟨P, hP⟩
    obtain ⟨W'⟩ := Z.Weil.nonempty k ⟨_, hP'⟩
    obtain ⟨F1, hF1, k1⟩ := Tr.core h hP W np1 sa
    obtain ⟨F2, hF2, k2⟩ := Tr.core h hP' W' np2 (sa' _ (isConjugatePlace_conj_smul P hP hP'))
    have same : ∀ {Q : Ideal DworkFamily.St.Zb} (hQ : Q.IsMaximal) (hu : RegularReciprocity.St.UnrAt k Q ρ) {F F' : DworkFamily.St.AbsGaloisRat},
        DworkFamily.St.IsFrob k Q F → DworkFamily.St.IsFrob k Q F' → ρ F = ρ F' := by
      intro Q hQ hu F F' a b
      have i := ((((RegularReciprocity.basic.frob k inferInstance).1 Q hQ).2.2.2.2.1 k inferInstance le_rfl).2 F F' a b)
      rw [Nat.div_self ((RegularReciprocity.basic.frob k inferInstance).1 Q hQ).2.2.1, pow_one] at i
      have := hρ.1 F' b.1 (F'⁻¹ * F) ((DworkFamily.St.Gal k).mul_mem ((DworkFamily.St.Gal k).inv_mem b.1) a.1)
      rwa [mul_inv_cancel_left, hu _ ⟨i, (DworkFamily.St.Gal k).mul_mem ((DworkFamily.St.Gal k).inv_mem b.1) a.1⟩, mul_one] at this
    have u1 : RegularReciprocity.St.UnrAt k P ρ := fun g hg => UnramifiedAwayFromP.core h W np1 ⟨h.1, f.φ, Submodule.subset_span ⟨h.1, f.cusp, .of_forall fun _ _ h => h⟩, f.cusp.ne, a, sa⟩ hg
    have u2 : RegularReciprocity.St.UnrAt k (Qb.conj • P) ρ := fun g hg => UnramifiedAwayFromP.core h W' np2
      ⟨h.1, f.φ, Submodule.subset_span ⟨h.1, f.cusp, .of_forall fun _ _ h => h⟩, f.cusp.ne, _, sa' _ (isConjugatePlace_conj_smul P hP hP')⟩ hg
    apply ι.injective
    rw [tτ _ (inv_mem hF.1), inv_inv]
    simp only [RegularReciprocity.trc, RegularReciprocity.conjugateRep]
    have e1 : ρ F = (ρ F1⁻¹) ^ (-1 : ℤ) := by
      rw [zpow_neg_one, SemisimpleDual.rep_inv hρ hF1.1, inv_inv]; exact same hP u1 hF hF1
    have e2 : ρ (Qb.conj⁻¹ * F⁻¹ * Qb.conj) = (ρ F2⁻¹) ^ (1 : ℤ) := by
      rw [conj_inv, show Qb.conj * F⁻¹ * Qb.conj = (Qb.conj * F * Qb.conj⁻¹)⁻¹ by rw [mul_inv_rev, mul_inv_rev, inv_inv, conj_inv, ← mul_assoc],
        zpow_one, SemisimpleDual.rep_inv hρ hmap.1, SemisimpleDual.rep_inv hρ hF2.1, same hP' u2 hmap hF2]
    rw [e1, e2, k1, k2, Multiset.map_map]
    congr 1
    exact Multiset.map_congr rfl fun z _ => by simp
  obtain ⟨X, hX⟩ := (RegularReciprocity.basic.bn p f.n k _ inferInstance rc).1 τ rτ (sc h.2.2.1) sτ tr
  refine ⟨X, fun g hg => ?_⟩
  have := congrArg Units.val (hX g hg)
  rw [hτ g hg, ← SemisimpleDual.rep_inv hρ hg] at this
  simpa [RegularReciprocity.conjugateRep, conj_inv] using this

end ArtinAllFieldsProofs.TwistedDualRep.Dual
