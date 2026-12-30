import Mathlib
import Gln.AnabelianGeometry.Foundations.Families.MarkedCurves.Transports

noncomputable section

namespace PadicSections
namespace G
namespace CurveFamilyAssembly

open B HR FrobeniusDatumAction GaloisActionValuationRings OrbitRepresentativeChoice TwistedConstantsFunctionField OrbitCurveFamily CurveFamilyTransports TwistedConstantsMarking
open EqualIntermediateFieldCast (tc fieldCast_algebraMap)
open EqualFieldGaloisCast (dc)
open Classical
open scoped Pointwise

section Grp

variable {E Q : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [Group Q] (π : E →* Q)

theorem map_sub_conj (f : π.ker) (Z : Subgroup π.ker) :
    (MulAut.conj f • Z).map π.ker.subtype = MulAut.conj (f : E) • Z.map π.ker.subtype := by
  ext x
  simp only [Subgroup.mem_map, Subgroup.mem_smul_pointwise_iff_exists, MulAut.smul_def,
    MulAut.conj_apply, Subgroup.coe_subtype]
  constructor
  · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩
    exact ⟨z, ⟨z, hz, rfl⟩, by simp⟩
  · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩
    exact ⟨_, ⟨z, hz, rfl⟩, by simp⟩

theorem map_continuousConjKernel_subtype (e : E) (X : Subgroup π.ker) :
    (X.map (continuousConjKernel π e).toMulEquiv.toMonoidHom).map π.ker.subtype = MulAut.conj e • X.map π.ker.subtype := by
  ext x
  simp only [Subgroup.mem_map, Subgroup.mem_smul_pointwise_iff_exists, MulAut.smul_def,
    MulAut.conj_apply, Subgroup.coe_subtype]
  constructor
  · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩
    exact ⟨z, ⟨z, hz, rfl⟩, rfl⟩
  · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩
    exact ⟨_, ⟨z, hz, rfl⟩, rfl⟩

end Grp

variable {p l n g : ℕ} {ka K : Type} [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K]
  {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
  [TotallyDisconnectedSpace E] {π : E →* HE.GK K} {c : Fin n → π.ker} {S₀ : Set (ValuationSubring K)}
  {PL : Set (ValuationSubring (HE.Cl K))}

theorem hce (hMk : CuspClassesInvariant) (hy : AllGeneraHypotheses p l n g π c PL ka S₀) (e : E) :
    ∀ i (f0 : π.ker), ∃ f : π.ker, (MulAut.conj f0 • (Subgroup.zpowers (c i)).topologicalClosure).map
      (continuousConjKernel π e).toMulEquiv.toMonoidHom = MulAut.conj f • (Subgroup.zpowers (c i)).topologicalClosure := by
  intro i f0
  obtain ⟨f, hf, heq⟩ := hMk p l n g ka K E π c S₀ PL hy (e * f0) i
  refine ⟨⟨f, hf⟩, Subgroup.map_injective (f := π.ker.subtype) Subtype.val_injective ?_⟩
  rw [map_continuousConjKernel_subtype, map_sub_conj, map_sub_conj]
  rw [show ((⟨f, hf⟩ : π.ker) : E) = f from rfl, ← heq, map_mul, mul_smul]

theorem it1 (hL : DecompositionActsOnCurve) (hMk : CuspClassesInvariant) (hy : AllGeneraHypotheses p l n g π c PL ka S₀) : ∀ s ∈ PL,
    B.IsFunField (kF (K := K) p) ((fam hL hy).L s) ∧
    B.IsGenus (kF (K := K) p) ((fam hL hy).L s) ((fam hL hy).g : ℤ) ∧
    Function.Injective ((fam hL hy).S s) ∧ twHypS (Set.range ((fam hL hy).S s)) ∧
    IsAlgClosed ((fam hL hy).A s) ∧ Algebra.IsAlgebraic ((fam hL hy).L s) ((fam hL hy).A s) ∧
    IsInertiaMarking π.ker c l ((fam hL hy).S s) ((fam hL hy).al s) := by
  intro s _
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := isHyperbolicCurveData_tw (sg hy s) g ((DD hy s).S) (DD hy s).hC
  exact ⟨h1, h2, h3, h4, h5, h6, mark_tw (sg hy s) (DD hy s).S (hT hy s) c (DD hy s).al
    (continuousConjKernel π (es hy s)) (DD hy s).hM (hce hMk hy (es hy s))⟩

theorem lift_gen (hL : DecompositionActsOnCurve) (hLift : TowerAutomorphismLift₂) (hy : AllGeneraHypotheses p l n g π c PL ka S₀) {r r' : PL}
    (e : r = r') (σ σ' : kF (K := K) p ≃+* kF (K := K) p) (h : HE.GK K) (hh : HE.act h r.1 = r.1)
    (hT1 : @twT (kF (K := K) p) (dat hy r).L (dat hy r).A _ _ (twA σ) _ _ l
        (Set.range fun i => twistedConstantsPlace σ ((dat hy r).S i)) =
      twT (kF (K := K) p) (dat hy r).L (dat hy r).A l (Set.range (dat hy r).S))
    (hT2 : @twT (kF (K := K) p) (dat hy r').L (dat hy r').A _ _ (twA σ') _ _ l
        (Set.range fun i => twistedConstantsPlace σ' ((dat hy r').S i)) =
      twT (kF (K := K) p) (dat hy r').L (dat hy r').A l (Set.range (dat hy r').S))
    (e1 e2 : E)
    (gh : (@twT (kF (K := K) p) (dat hy r).L (dat hy r).A _ _ (twA σ) _ _ l
        (Set.range fun i => twistedConstantsPlace σ ((dat hy r).S i))) ≃+*
      (@twT (kF (K := K) p) (dat hy r').L (dat hy r').A _ _ (twA σ') _ _ l
        (Set.range fun i => twistedConstantsPlace σ' ((dat hy r').S i))))
    (hgh : ∀ x : (dat hy r).L, gh (algebraMap _ _ x) =
      algebraMap _ _ (((trF hL hy r h hh).trans (curveCastEquiv hy e)) x)) :
    ∃ e0 : E, π e0 = h ∧ ∀ τ τ', (∀ x, τ' (gh x) = gh (τ x)) →
      (((continuousConjKernel π e2) ((dat hy r').al (dc hT2 τ')) : π.ker) : E) =
        (e2 * e0 * e1⁻¹) * (((continuousConjKernel π e1) ((dat hy r).al (dc hT1 τ)) : π.ker) : E) * (e2 * e0 * e1⁻¹)⁻¹ := by
  subst e
  let gh0 := ((tc hT1).symm.trans gh).trans (tc hT2)
  have hgh0 : ∀ x : (dat hy r).L, gh0 (algebraMap _ _ x) = algebraMap _ _ (trF hL hy r h hh x) := by
    intro x
    show tc hT2 (gh ((tc hT1).symm (algebraMap _ _ x))) = _
    rw [show (tc hT1).symm (algebraMap _ _ x) = algebraMap _ _ x from rfl, hgh]
    rfl
  obtain ⟨e0, he0, hrel⟩ := hLift p l n g ka K E π c S₀ PL hy r.1 r.2 (dat hy r) (trF hL hy r)
    (isDecompositionActionOnCurve_chosenAction hL hy r) h hh gh0 hgh0
  refine ⟨e0, he0, fun τ τ' hτ => ?_⟩
  have key := hrel (dc hT1 τ) (dc hT2 τ') (fun y => by
    show tc hT2 (τ' ((tc hT2).symm (tc hT2 (gh ((tc hT1).symm y))))) =
      tc hT2 (gh ((tc hT1).symm (tc hT1 (τ ((tc hT1).symm y)))))
    rw [RingEquiv.symm_apply_apply, RingEquiv.symm_apply_apply, hτ])
  simp only [coe_continuousConjKernel]
  rw [key]
  group

theorem it7 (hL : DecompositionActsOnCurve) (hLift : TowerAutomorphismLift₂) (hy : AllGeneraHypotheses p l n g π c PL ka S₀) :
    ∀ g₁ s s' (h : HE.act g₁ s = s'), s ∈ PL →
    ∀ gh : twT (kF (K := K) p) ((fam hL hy).L s) ((fam hL hy).A s) l (Set.range ((fam hL hy).S s)) ≃+*
        twT (kF (K := K) p) ((fam hL hy).L s') ((fam hL hy).A s') l (Set.range ((fam hL hy).S s')),
      (∀ x : (fam hL hy).L s, gh (algebraMap _ _ x) = algebraMap _ _ ((fam hL hy).tr g₁ s s' h x)) →
      ∃ e : E, π e = g₁ ∧ ∀ τ τ', (∀ x, τ' (gh x) = gh (τ x)) →
        (((fam hL hy).al s' τ' : π.ker) : E) = e * ((fam hL hy).al s τ : E) * e⁻¹ := by
  intro g₁ s s' h hs gh hgh
  have hh := hmem hy hs h
  obtain ⟨e0, he0, hr⟩ := lift_gen hL hLift hy (rep_eq hy h) (sg hy s) (sg hy s') _ hh (hT hy s) (hT hy s')
    (es hy s) (es hy s') gh (fun x => by
      refine (hgh x).trans (congrArg _ ?_)
      show curveCastEquiv hy (rep_eq hy h) (trT hL hy (rep hy s) ((gs hy s')⁻¹ * g₁ * gs hy s) x) =
        curveCastEquiv hy (rep_eq hy h) (trF hL hy (rep hy s) ((gs hy s')⁻¹ * g₁ * gs hy s) hh x)
      rw [extendedAction_eq_of_act_eq hL hy _ _ hh])
  refine ⟨es hy s' * e0 * (es hy s)⁻¹, ?_, fun τ τ' hτ => hr τ τ' hτ⟩
  rw [map_mul, map_mul, map_inv, proj_es_eq_gs, proj_es_eq_gs, he0]
  group

theorem curve_family_of_action_lift_marking (hL : DecompositionActsOnCurve) (hLift : TowerAutomorphismLift₂) (hMk : CuspClassesInvariant) : FamCut.CurveFamilyWithTransportsExists := by
  intro p l n g ka K _ _ _ _ _ E _ _ _ _ _ _ π c S₀ PL hy
  exact ⟨fam hL hy, rfl, it1 hL hMk hy, it2 hL hy, it3 hL hy, it4 hL hy, it5 hL hy, it6 hL hy,
    it7 hL hLift hy⟩

end CurveFamilyAssembly
end G
end PadicSections
