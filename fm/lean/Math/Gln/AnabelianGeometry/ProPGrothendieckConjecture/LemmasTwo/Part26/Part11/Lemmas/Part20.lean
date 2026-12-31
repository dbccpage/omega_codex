import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part11.Reduction.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part11.Basic
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.OpenImageReduction.ExtensionProPQuotient
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OneFibre.Steps.Part04
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.ZariskiDensity.HyperellipticTower
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.ConstantsProjection
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.FixedFieldAction

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.K
open AbsoluteGrothendieck IntermediateField
open AbsoluteGrothendieck.L0 (Qb)
open ProPGrothendieck.MeasureValuedCocycles (Pf cy)
theorem no_ker {p : ℕ} [Fact p.Prime] {K Ω P : Type} [Field K] [CharZero K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [T2Space P]
    {M : IntermediateField K Ω} {C : Set (ValuationSubring M)} {h : Ge M →* P} {l : ℕ} (mc : SurfaceActionLimitTower.IsHyperbolicCurveProGroup l Set.univ {{1}} M C h) (t : Ge M) : h t ∈ primeSetResidualKernel {p} {1} ↔ t ∈ MaxProPUnramifiedKernel M ∅ p := by
  obtain ⟨cv, hc, hs, hk, -, hi⟩ := mc
  have := cv.2.2.2.1
  have := compactSpace_Ge M
  rw [ProSigmaSurfaceGroups.map_mem_primeSetResidualKernel_iff h hc hs, klP]
  have i0 : klJ M ∅ ⊆ (h.ker : Set (Ge M)) := fun s ⟨V, a, _, c⟩ => by
    have e : h '' {s | ∀ x ∈ V, V.valuation (s.1 x - x) < 1} ∈ ({{1}} : Set (Set P)) := by rw [hi]; exact ⟨V, a, rfl⟩
    have u : h s ∈ h '' {s | ∀ x ∈ V, V.valuation (s.1 x - x) < 1} := ⟨s, c, rfl⟩
    rw [Set.mem_singleton_iff.1 e] at u
    exact u
  refine ⟨fun m => ?_, fun m => klA (MonoidHom.id _) continuous_id i0 m⟩
  rw [← ProSigmaSurfaceGroups.primeSetResidualKernel_singleton_of_mem (P := Set.univ) trivial]
  refine klA (MonoidHom.id _) continuous_id (fun s u => ?_) m
  have u' : s ∈ h.ker := u
  rw [hk, klE] at u'
  have i1 : klJ M C ⊆ klJ M ∅ := fun s ⟨V, a, _, c⟩ => ⟨V, a, Set.notMem_empty _, c⟩
  exact klA (MonoidHom.id _) continuous_id i1 u'
theorem no_holds : ConditionsNecessary := by
  rintro p _ g K κ P E _ _ _ _ _ _ _ _ _ _ _ j π a b p2 xt hg pa l ⟨Ω, _, _, _, M, C, θ, h, i, mc, ic, is, ij, iθ⟩
  have : CharZero κ := charZero_of_injective_algebraMap (algebraMap K κ).injective
  have : IsAlgClosed κ := IsAlgClosure.isAlgClosed K
  have : Algebra.IsAlgebraic K κ := IsAlgClosure.isAlgebraic
  obtain ⟨F, G, _, _, _, _, _, _, _, _, _, _, _, _, i', ρ, m, fm, m1, m2, m3, m4, sf, -⟩ := OpenImageReduction.q0 p Set.univ K κ P E j π ⟨⟨p2, trivial, fun _ _ _ _ => trivial⟩, xt.1, xt.2.1, xt.2.2.2.2⟩
  obtain ⟨a', b', sf', hy⟩ := sf g a b ⟨hg, (ClosedSurfaceTowers.Cv.rel_nil_eq_prod_commutators a b _).symm.trans pa.1, fun T _ _ _ u v r => by
    obtain ⟨t, ⟨h0, ha, hb, -⟩, hu⟩ := pa.2 T u v Fin.elim0 ((ClosedSurfaceTowers.Cv.rel_nil_eq_prod_commutators u v _).trans r)
    exact ⟨t, ⟨h0, funext ha, funext hb⟩, fun t1 ⟨k0, ka, kb⟩ => hu t1 ⟨k0, congrFun ka, congrFun kb, fun c => c.elim0⟩⟩⟩
  intro e
  refine (hy e (cy p K κ (π e) : ℤ_[p]ˣ)).2 ?_
  have sfp : IsProPSurfaceGroup p a' b' := ⟨sf'.1, sf'.2.1, fun T _ _ pg α β r => sf'.2.2 T (fun q u v => by
    obtain ⟨n, hn⟩ := IsPGroup.iff_card.1 pg
    exact (Nat.prime_dvd_prime_iff_eq u Fact.out).1 (u.dvd_of_dvd_pow (hn ▸ v))) α β r⟩
  have pro : ∀ U : OpenSubgroup F, ∃ e, U.toSubgroup.index = p ^ e := fun U => by
    have := U.toSubgroup.quotient_finite_of_isOpen U.isOpen
    have : U.toSubgroup.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
    have o := Subgroup.isOpen_of_isClosed_of_finiteIndex _ (U.toSubgroup.normalCore_isClosed U.isClosed)
    obtain ⟨n, hn⟩ := (OpenImageReduction.index_eq_pow_iff_primes_mem_singleton o).2 (fm.1.2.2 ⟨⟨U.toSubgroup.normalCore, o⟩, inferInstance⟩)
    obtain ⟨r, -, hr⟩ := (Nat.dvd_prime_pow (Fact.out : p.Prime)).1 (hn ▸ Subgroup.index_dvd_of_le U.toSubgroup.normalCore_le)
    exact ⟨r, hr⟩
  let Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p := { Q := F, g := g, a := a', b := b', odd := p2, sf := sfp, pro := pro }
  have qm := m1.isClosedMap.isQuotientMap m1 m2
  have ρc : Continuous ρ := qm.continuous_iff.2 (by rw [← MonoidHom.coe_comp, m3]; exact xt.2.2.1)
  have ρs : Function.Surjective ρ := fun s => by
    obtain ⟨e, rfl⟩ := xt.2.2.2.1 s
    exact ⟨m e, DFunLike.congr_fun m3 e⟩
  have : Pf F := {}
  have : Pf G := {}
  obtain ⟨κ', k1, -⟩ := k_act (show IsGaloisExtensionByGroup i' ρ from ⟨fm.2.1, fm.2.2.1, ρc, ρs, fm.2.2.2⟩)
  obtain ⟨σ, hσ⟩ := SurfaceActionWeightCriterion.exists_algEquiv_algebraicClosure_eq_algHom θ
  have hG : ∀ t, i t = 1 → ∃ w : Ge M, w.1 = t ∧ h w = 1 := fun t e => by
    have mt : t ∈ Ge M := (mem_Ge_iff_fixes_algebraic M t).2 fun x hx => by
      obtain ⟨c, hc⟩ := σ.surjective ⟨x, mem_algebraicClosure_iff.2 hx⟩
      obtain rfl : θ c = x := (hσ c).symm.trans (congrArg Subtype.val hc)
      rw [← iθ, e, map_one]
      rfl
    exact ⟨⟨t, mt⟩, rfl, xt.2.1 (by rw [ij, e, map_one])⟩
  have gc : SurfaceActionLimitTower.IsCompleteCurveGroup₂ p ρ := ⟨Ω, _, _, ‹_›, M, θ, m.comp i, ⟨mc.1.1, mc.1.2.1, mc.1.2.2.1, mc.1.2.2.2.1, Set.finite_empty⟩, m1.comp ic, m2.comp is, by
    ext s
    rw [MonoidHom.mem_ker, MonoidHom.comp_apply, ← MonoidHom.mem_ker, m4]
    constructor
    · rintro ⟨x, hx, e⟩
      obtain ⟨u, rfl⟩ := mc.2.2.1 x
      obtain ⟨w, w1, w2⟩ := hG (u.1⁻¹ * s) (by rw [map_mul, map_inv, ← ij, e, inv_mul_cancel])
      exact ⟨u * w, (no_ker mc _).1 (by rwa [map_mul, w2, mul_one]), by simp [w1]⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨h t, (no_ker mc t).2 ht, ij t⟩, fun s y => by
    rw [MonoidHom.comp_apply, ← MonoidHom.comp_apply ρ m, m3]
    exact iθ s y⟩
  have : Algebra.IsAlgebraic ℚ κ := Algebra.IsAlgebraic.trans ℚ K κ
  have η : Nonempty (κ →+* Qb p) := ⟨(IsAlgClosed.lift : κ →ₐ[ℚ] Qb p).toRingHom⟩
  obtain ⟨T, t1, t2⟩ := OpenSubgroupCriterionThirdCase.oneFibre_G2_holds p Y κ K G i' ρ κ' (SurfaceActionWeightCriterion.sg_tp_generators Y) Y.sf η fm.2.1 fm.2.2.1 ρc ρs fm.2.2.2 k1 gc
  obtain ⟨ε, hε⟩ := (CurveSurfaceGroup.curveGroupExists_holds p κ (RatFunc κ) (AlgebraicClosure (RatFunc κ)) ∅).1
  obtain ⟨τ, ov⟩ := t2 (m e)
  intro c hc
  obtain rfl : c = κ' (m e) := funext fun q => fm.2.2.1 ((hc q).trans (k1 _ _).symm)
  rw [← m3]
  exact (SurfaceActionWeightCriterion.h2_action_iff_forall_om_comp_eq_mul a' b' (κ' (m e)) _).1 (SurfaceZariskiDensity.actsOnSecondHomologyBy_cyclotomicCharacter_of_Ov (Y := Y) η T t1 hε (σ := (ρ (m e)).toRingEquiv) ⟨ov.1, ov.2.1, by simp⟩)
end ProPGrothendieck.MotivicMarkedExtensions.T1.K
