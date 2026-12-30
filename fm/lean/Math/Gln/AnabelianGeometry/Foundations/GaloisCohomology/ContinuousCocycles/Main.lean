import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.ContinuousCocycles.Vanishing
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.ContinuousCocycles.ConjugationOperator
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.ContinuousCocycles.Statement

set_option linter.unusedSectionVars false

noncomputable section
namespace PadicSections
namespace G
namespace AffineCurveCorrespondences

open B HR OrderBoundAtPoint RamifiedWittVectors FunctionFieldLFunctionRoots EulerProductAndPowerSums Classical

namespace ContinuousCocyclesMain

variable {K : Type} [Field K] {p l : ℕ} [Fact p.Prime] [Fact l.Prime] [CharP K p] {X : Cv K} {L : Type} [Field L]
  [Algebra (kF (K := K) p) L] [Algebra L (HE.Cl K)] {S : Set (HPlace (kF (K := K) p) L)}

theorem s_ne (hp : p.Prime) (hcl : CharP (HE.Cl K) p) (hX3 : (3 : ℕ∞) ≤ {v | v ∈ X.S ∧ v ≠ ⊤}.encard)
    (hc : ∀ c : kF (K := K) p, algebraMap L (HE.Cl K) (algebraMap _ L c) = (c : HE.Cl K))
    (hR : (algebraMap L (HE.Cl K)).fieldRange = Subfield.closure ((X.F : Set (HE.Cl K)) ∪ HE.kSet (K := K) p))
    (hSgd : ∀ (w : ValuationSubring (HE.Cl K)) (V : HPlace (kF (K := K) p) L),
      w.comap (algebraMap L (HE.Cl K)) = V.1 → (V ∈ S ↔ ¬ Gd X.F X.S w)) : S.Nonempty := by
  have hne : {v | v ∈ X.S ∧ v ≠ ⊤}.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    rw [h, Set.encard_empty] at hX3
    exact absurd hX3 (by decide)
  obtain ⟨v, hvS, hvt⟩ := hne
  obtain ⟨w, hw⟩ := ValuationSubringExtendsAlongEmbedding.exists_comap_eq (algebraMap X.F (HE.Cl K)) v
  have hcw : ∀ c : kF (K := K) p, algebraMap L (HE.Cl K) (algebraMap _ L c) ∈ w := by
    intro c
    rw [hc]
    have hint : IsIntegral ℤ ((kF (K := K) p).subtype c) :=
      (FrobeniusFixedConstants.isAlgebraicOverFiniteField_constantField hp hcl c).map (kF (K := K) p).subtype.toIntAlgHom
    have hi : IsIntegral w ((c : HE.Cl K)) := hint.tower_top
    obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp hi
    rw [← hy]; exact y.2
  have hVt : w.comap (algebraMap L (HE.Cl K)) ≠ ⊤ := by
    intro h
    apply hvt
    rw [← hw]
    ext y
    simp only [ValuationSubring.mem_comap, ValuationSubring.mem_top, iff_true]
    have hy : (y : HE.Cl K) ∈ (algebraMap L (HE.Cl K)).fieldRange := by
      rw [hR]; exact Subfield.subset_closure (Or.inl y.2)
    obtain ⟨r, hr⟩ := hy
    have hr' : r ∈ w.comap (algebraMap L (HE.Cl K)) := by rw [h]; exact ValuationSubring.mem_top r
    rw [ValuationSubring.mem_comap, hr] at hr'
    exact hr'
  let V : HPlace (kF (K := K) p) L := ⟨w.comap (algebraMap L (HE.Cl K)), fun c => hcw c, hVt⟩
  exact ⟨V, (hSgd w V rfl).mpr fun hg => hg.2 (hw ▸ hvS)⟩

end ContinuousCocyclesMain

theorem cocyclesFiniteDimConjExists_of_towerExists (hb : GeometricFunctionFieldTowerExists) : CocyclesFiniteDimConjExists := by
  intro p l _ _ hpl ka K _ _ _ _ _ hfun X a hX m _ _ W hW
  obtain ⟨L, _, _, _, S, rs, hC, -, hT⟩ := hb p l hpl ka K hfun X hX.1 hX.2.1
  obtain ⟨hc, hR, hfunL, halg, -, hSgd, hrs, hker, hsurj, -, hok⟩ := hC
  obtain ⟨hhyp, hg0, -⟩ := hok a hX
  have hp : p.Prime := Fact.out
  have hcl : CharP (HE.Cl K) p := charP_of_injective_algebraMap (algebraMap K (HE.Cl K)).injective p
  have hl0 : ((l : ℕ) : kF (K := K) p) ≠ 0 := by
    intro h
    have h2 : (((l : ℕ) : kF (K := K) p) : HE.Cl K) = 0 := by rw [h]; rfl
    push_cast at h2
    have := (CharP.cast_eq_zero_iff (HE.Cl K) p l).mp h2
    exact hpl ((Nat.prime_dvd_prime_iff_eq hp Fact.out).mp this)
  obtain ⟨-, d, x, hx⟩ := PadicSections.G.TraceFormulaFiniteLevelParts.galoisGroupFreeProL_holds (kF (K := K) p) L (HE.Cl K) l S
    (FrobeniusFixedConstants.isAlgClosed_constantField hp hcl) (FrobeniusFixedConstants.isAlgebraicOverFiniteField_constantField hp hcl) hfunL inferInstance halg hl0 hhyp
    (ContinuousCocyclesMain.s_ne hp hcl hX.2.2.2.2 hc hR hSgd)
  choose gs hgs using fun i => hsurj (x i)
  have hb' : ∀ i, (gs i).1 ∈ HE.barPart (K := K) p X.G := fun i =>
    GeometricPartFixesCompositum.mem_geometricPart_of_fixes_compositum hc hrs (gs i) (fun r => by rw [hgs]; exact (x i).commutes r)
  let Φ : GeometricCocycles p l X W →ₗ[EllAdicAlgClosure l] (Fin d → m → EllAdicAlgClosure l) :=
    { toFun := fun z i => z.1 (gs i), map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have hinj : Function.Injective Φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro z hz
    apply Subtype.ext
    funext g
    exact CocycleVanishing.z_zero hc hR hrs hker hT.1 x hx.1 gs hgs hb' z (fun i => congrFun hz i) g
  exact ⟨Module.Finite.of_injective Φ hinj, hg0, fun g0 _ => exists_isCocycleConjugation p l W hW.1 g0⟩

theorem conditionalCocyclesFiniteDimConj_of_towerExists (hb : GeometricFunctionFieldTowerExists) : ConditionalCocyclesFiniteDimConj := fun _ => cocyclesFiniteDimConjExists_of_towerExists hb
end AffineCurveCorrespondences
end G
end PadicSections
