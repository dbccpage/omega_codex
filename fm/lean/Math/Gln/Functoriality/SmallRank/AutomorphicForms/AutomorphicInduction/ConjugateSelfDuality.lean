import Gln.Functoriality.SmallRank.AutomorphicForms.CyclicBaseChange.SplitExactness
import Gln.Functoriality.SmallRank.RealGroups.ArchimedeanTransfer.Embeddings
import Gln.Functoriality.SmallRank.Statements.BaseChangeAndInduction.ConverseTheorem
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.UnitaryTwists
import Gln.Functoriality.SmallRank.ClassFieldTheory.CyclicExtensions.GrunwaldPrimeDegree
section
open NumberField Filter
open scoped Classical
noncomputable section
namespace BaseChangeAndInduction.InductionSelfDuality
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct
variable {k k' : Fld} [NumberField k] [NumberField k']
theorem cuspForm_mk_injective₂ {n : ℕ} {π π' : Cusp k (Fin n)} {h : 0 < n} (e : cf π h = cf π' h) : π = π' := by
  have := congrArg Subtype.val e
  simpa using this
theorem mem_orb (σ : k' ≃+* k') {d : ℕ} (hd : 0 < d) (b : CF k') : b ∈ orb σ d {b} := by
  rw [TwistActionPoleCount.orb_single]
  exact Multiset.mem_map.2 ⟨0, Multiset.mem_range.2 hd, TwistActionPoleCount.galoisPowerConjugate_zero σ b⟩
theorem isWeakInduction_singleton_unique {d : ℕ} {s σ η} (C : CycExt k k' d s σ η) (hd : d.Prime) (hP : P1) {a b : CF k} {t : CF k'}
    (ua : a.f.Unitary) (ub : b.f.Unitary) (ut : t.f.Unitary) (ha : IsWeakAutomorphicInduction C.le {t} {a}) (hb : IsWeakAutomorphicInduction C.le {t} {b}) : a = b := by
  have e := TwistActionPoleCount.scalarProduct_isWeakInduction C hd hP ((TwistActionPoleCount.unit_single a).2 ua) ((TwistActionPoleCount.unit_single b).2 ub)
    ((TwistActionPoleCount.unit_single t).2 ut) ((TwistActionPoleCount.unit_single t).2 ut) ha hb
  rw [TwistActionPoleCount.isobaricInner_singleton, TwistActionPoleCount.isobaricInner_singleton] at e
  have h1 : 0 < (orb σ d {t}).count t := Multiset.count_pos.2 (mem_orb σ hd.pos t)
  have h2 : a ∈ ({b} : Isob k) := Multiset.count_pos.1 (e ▸ h1)
  exact Multiset.mem_singleton.1 h2
end BaseChangeAndInduction.InductionSelfDuality
namespace BaseChangeAndInduction.CyclicBaseChange₃
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct
theorem inductionConjSelfDual_of_wOps (hW : WeakLiftFormalProperties) (hP : P1) : InductionConjSelfDual := by
  intro k k' _ _ _ _ d s σ η C hd τ Sg uτ uS hw hc
  have hA := (hW k k' C.le {Sg} {Sg} {τ} {τ}).1 hw
  have h1 : IsWeakAutomorphicInduction C.le (dualI {τ}) (dualI {Sg}) := hA.2.2.1
  have h2 := hA.2.2.2.2 (IsCMField.complexConj k).toRingEquiv (IsCMField.complexConj k').toRingEquiv
    (fun a => conj_incl C.le a)
  have e : cjI (IsCMField.complexConj k').toRingEquiv {τ} = dualI {τ} := by
    simp only [cjI, dualI, Multiset.map_singleton, hc]
  rw [e] at h2
  have e1 : dualI {τ} = {cf τ.f.dual τ.2} := by simp only [dualI, Multiset.map_singleton]
  have e2 : dualI {Sg} = {cf Sg.f.dual Sg.2} := by simp only [dualI, Multiset.map_singleton]
  have e3 : cjI (IsCMField.complexConj k).toRingEquiv {Sg} = {cf (Sg.f.cj (IsCMField.complexConj k).toRingEquiv) Sg.2} := by
    simp only [cjI, Multiset.map_singleton]
  rw [e1, e3] at h2
  rw [e1, e2] at h1
  exact InductionSelfDuality.cuspForm_mk_injective₂ (InductionSelfDuality.isWeakInduction_singleton_unique C hd hP (ArthurClozelStrongLifting.unitary_cj_of_unitary uS _) uS.dual uτ.dual h2 h1)
end BaseChangeAndInduction.CyclicBaseChange₃
end
end
section
open NumberField Filter
open scoped Classical
noncomputable section
namespace BaseChangeAndInduction.InductionSelfDuality
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct
variable {k k' : Fld} [NumberField k] [NumberField k']
theorem exists_ext (h : k ≤ k') (ψ : k →+* ℂ) : ∃ φ : k' →+* ℂ, φ.comp (incl h) = ψ := by
  letI := (incl h).toAlgebra
  letI := ψ.toAlgebra
  haveI : IsScalarTower ℚ k k' := IsScalarTower.of_algebraMap_eq fun x => by
    exact (map_ratCast (algebraMap k k') x ▸ (map_ratCast (algebraMap ℚ k') x ▸ (by simp)))
  haveI : Algebra.IsAlgebraic k k' := Algebra.IsAlgebraic.tower_top (K := ℚ) k
  let f : k' →ₐ[k] ℂ := IsAlgClosed.lift
  exact ⟨f.toRingHom, RingHom.ext fun x => f.commutes x⟩
theorem archimedeanParameter_conj₂ [IsTotallyComplex k'] {n : ℕ} (π : Cusp k' (Fin n)) (σ : k' ≃+* k') (φ : k' →+* ℂ) :
    (π.cj σ).parameterAtEmbedding φ = π.parameterAtEmbedding (φ.comp σ.symm.toRingHom) := by
  have := Ar.embeddingParam_galoisConj LocalHarmonicAnalysis.locAll.2.1 π σ (φ.comp σ.symm.toRingHom)
  rwa [show (φ.comp σ.symm.toRingHom).comp σ.toRingHom = φ from RingHom.ext fun x => by simp] at this
theorem pE_orbit_singleton [IsTotallyComplex k'] (σ : k' ≃+* k') (d : ℕ) (b : CF k') (φ : k' →+* ℂ) :
    pE (orb σ d {b}) φ = (Multiset.range d).bind fun j => b.f.parameterAtEmbedding (φ.comp (σ ^ j).symm.toRingHom) := by
  rw [TwistActionPoleCount.orb_single]
  unfold pE
  rw [Multiset.bind_map]
  exact Multiset.bind_congr fun j _ => archimedeanParameter_conj₂ b.f (σ ^ j) φ
theorem pE_singleton (b : CF k) (φ : k →+* ℂ) : pE {b} φ = b.f.parameterAtEmbedding φ := Multiset.singleton_bind _ _
end BaseChangeAndInduction.InductionSelfDuality
namespace BaseChangeAndInduction.CyclicBaseChange₃
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct
theorem inductionSameInfiniteComponents_of_arch (hA : Arch) (hP : P1) : InductionSameInfiniteComponents := by
  intro k k' _ _ _ _ d s σ η C hd n N' hn hN' τ τ₀ Sg Sg₀ uτ uτ₀ uS uS₀ hw hw₀ hs
  have hτ : ∀ φ, τ.parameterAtEmbedding φ = τ₀.parameterAtEmbedding φ := (hA.1 k' n τ τ₀ hn uτ uτ₀).1.2 hs
  have side : ∀ (t : Cusp k' (Fin n)) (a : Cusp k (Fin N')), t.Unitary → a.Unitary → IsWeakAutomorphicInduction C.le {cf t hn} {cf a hN'} →
      ∀ φ : k' →+* ℂ, a.parameterAtEmbedding (φ.comp (incl C.le)) =
        (Multiset.range d).bind fun j => t.parameterAtEmbedding (φ.comp (σ ^ j).symm.toRingHom) := by
    intro t a ut ua hw φ
    have ut' : AutomorphicTensorProduct.Unit {cf t hn} := (TwistActionPoleCount.unit_single _).2 ut
    have ua' : AutomorphicTensorProduct.Unit {cf a hN'} := (TwistActionPoleCount.unit_single _).2 ua
    have hb := ((TwistActionPoleCount.predicate_iff_characterization C hd hP ua' ut').1 hw).1
    have := hA.2 k k' d s σ η C hd inferInstance _ _ ua' (TwistActionPoleCount.unit_orb σ d ut') hb φ
    rw [InductionSelfDuality.pE_orbit_singleton, InductionSelfDuality.pE_singleton] at this
    exact this.symm
  refine (hA.1 k N' Sg Sg₀ hN' uS uS₀).1.1 fun ψ => ?_
  obtain ⟨φ, rfl⟩ := InductionSelfDuality.exists_ext C.le ψ
  rw [side τ Sg uτ uS hw φ, side τ₀ Sg₀ uτ₀ uS₀ hw₀ φ]
  exact Multiset.bind_congr fun j _ => hτ _
end BaseChangeAndInduction.CyclicBaseChange₃
end
end
