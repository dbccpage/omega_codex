import Gln.AnabelianGeometry.GrothendieckTeichmuller.FieldTheory.FixedFieldsValuations.Defs

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory.GaloisActionOnCovers
open Polynomial

theorem exists_smul_eq_of_agree_on_invariants {G R K : Type*} [Group G] [CommRing R] [CommRing K] [IsDomain K]
    [MulSemiringAction G R] (φ ψ : R →+* K) (h : ∀ x : R, (∀ g : G, g • x = x) → ψ x = φ x)
    (w : R) (hw : (Set.range fun g : G => g • w).Finite) : ∃ g : G, ψ w = φ (g • w) := by
  classical
  set T := hw.toFinset with hT
  have mem : ∀ x, x ∈ T ↔ ∃ g : G, g • w = x := by intro x; simp [hT]
  set m : R[X] := ∏ x ∈ T, (X - C x) with hm
  have fix : ∀ g : G, g • m = m := by
    intro g
    rw [hm, Finset.smul_prod']
    refine Finset.prod_bij (fun x _ => g • x) ?_ ?_ ?_ ?_
    · intro x hx
      obtain ⟨a, rfl⟩ := (mem x).1 hx
      exact (mem _).2 ⟨g * a, mul_smul _ _ _⟩
    · intro x _ y _ e
      exact MulAction.injective g e
    · intro x hx
      obtain ⟨a, rfl⟩ := (mem x).1 hx
      exact ⟨(g⁻¹ * a) • w, (mem _).2 ⟨_, rfl⟩, by simp [mul_smul]⟩
    · intro x _
      rw [smul_sub, Polynomial.smul_X, Polynomial.smul_C]
  have e : m.map ψ = m.map φ := by
    ext n
    rw [coeff_map, coeff_map]
    refine h _ fun g => ?_
    rw [← coeff_smul, fix]
  have z : (m.map ψ).eval (ψ w) = 0 := by
    rw [hm, Polynomial.map_prod, eval_prod]
    exact Finset.prod_eq_zero ((mem w).2 ⟨1, one_smul _ _⟩) (by simp)
  rw [e, hm, Polynomial.map_prod, eval_prod, Finset.prod_eq_zero_iff] at z
  obtain ⟨x, hx, z⟩ := z
  obtain ⟨g, rfl⟩ := (mem x).1 hx
  exact ⟨g, by simpa [sub_eq_zero] using z⟩

theorem exists_polynomial_coeff_eq_of_finset {R : Type*} [CommRing R] (W : Finset R) :
    ∃ p : R[X], ∀ w ∈ W, ∃ i, p.coeff i = w := by
  classical
  induction W using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert a s _ ih =>
    obtain ⟨p, hp⟩ := ih
    refine ⟨p * X + C a, fun w hw => ?_⟩
    rcases Finset.mem_insert.1 hw with rfl | hw
    · exact ⟨0, by simp⟩
    · obtain ⟨i, hi⟩ := hp w hw
      exact ⟨i + 1, by simp [hi, coeff_C]⟩

theorem exists_smul_forall_eq_of_agree_on_invariants {G R K : Type*} [Group G] [TopologicalSpace G] [CompactSpace G] [CommRing R]
    [CommRing K] [IsDomain K] [MulSemiringAction G R] (φ ψ : R →+* K)
    (h : ∀ x : R, (∀ g : G, g • x = x) → ψ x = φ x)
    (lc : ∀ w : R, IsLocallyConstant fun g : G => g • w) : ∃ g : G, ∀ w, ψ w = φ (g • w) := by
  have lp : ∀ p : R[X], IsLocallyConstant fun g : G => g • p := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p q hp hq => simpa only [smul_add] using hp.comp₂ hq (fun a b => a + b)
    | monomial n a =>
      simp only [smul_monomial]
      exact (lc a).comp (fun x => monomial n x)
  have key := isCompact_univ.inter_iInter_nonempty (fun w : R => {g : G | ψ w = φ (g • w)})
    (fun w => by
      have := ((lc w).comp φ).isClosed_fiber (ψ w)
      simpa only [Function.comp, eq_comm] using this)
    (fun W => by
      obtain ⟨p, hp⟩ := exists_polynomial_coeff_eq_of_finset W
      obtain ⟨g, hg⟩ := exists_smul_eq_of_agree_on_invariants (G := G) (mapRingHom φ) (mapRingHom ψ) (fun x hx => by
        ext n
        simp only [coe_mapRingHom, coeff_map]
        refine h _ fun g => ?_
        rw [← coeff_smul, hx]) p (lp p).range_finite
      refine ⟨g, trivial, ?_⟩
      simp only [Set.mem_iInter, Set.mem_setOf_eq]
      intro w hw
      obtain ⟨i, rfl⟩ := hp w hw
      have := congrArg (fun q => coeff q i) hg
      simpa only [coe_mapRingHom, coeff_map, coeff_smul] using this)
  obtain ⟨g, -, hg⟩ := key
  exact ⟨g, fun w => Set.mem_iInter.1 hg w⟩

theorem isLocallyConstant_galois_apply₂ (w : RatFuncClosure₂) : IsLocallyConstant fun a : RatFuncAbsoluteGaloisGroup => a w := by
  rw [IsLocallyConstant.iff_exists_open]
  intro a
  have o : IsOpen (MulAction.stabilizer RatFuncAbsoluteGaloisGroup w : Set RatFuncAbsoluteGaloisGroup) := stabilizer_isOpen_of_isIntegral w
  refine ⟨(fun b => a⁻¹ * b) ⁻¹' (MulAction.stabilizer RatFuncAbsoluteGaloisGroup w : Set RatFuncAbsoluteGaloisGroup),
    o.preimage (by fun_prop), by simp, fun b hb => ?_⟩
  have e : (a⁻¹ * b) • w = w := hb
  rw [mul_smul, inv_smul_eq_iff] at e
  exact e

def ringHomDomainSubring : Subring RatFuncClosure₂ := (integralClosure (Algebra.adjoin ℚ {tt}) RatFuncClosure₂).toSubring

theorem algebraic_const_mem_domainSubring (c : Qb) : (c : RatFuncClosure₂) ∈ ringHomDomainSubring :=
  IsIntegral.tower_top (R := ℚ) (mem_algebraicClosure_iff'.1 c.2)

def domainSubringHom {j : Qb →+* ℂ} {L : RatFuncClosure₂ → ℂ} (H : IsRingMapOverConstants j L) : ringHomDomainSubring →+* ℂ where
  toFun x := L x
  map_one' := by simpa using H.1 1
  map_zero' := by simpa using H.1 0
  map_mul' x y := (H.2 x x.2 y y.2).2
  map_add' x y := (H.2 x x.2 y y.2).1

theorem aeval_mem_ringHomDomainSubring_and_eq {j : Qb →+* ℂ} {L L1 : RatFuncClosure₂ → ℂ} (H : IsRingMapOverConstants j L) (H1 : IsRingMapOverConstants j L1) {u : RatFuncClosure₂}
    (hu : u ∈ ringHomDomainSubring) (e : L1 u = L u) (q : Qb[X]) :
    aeval u q ∈ ringHomDomainSubring ∧ L1 (aeval u q) = L (aeval u q) := by
  induction q using Polynomial.induction_on with
  | C c => rw [aeval_C]; exact ⟨algebraic_const_mem_domainSubring c, (H1.1 c).trans (H.1 c).symm⟩
  | add p q hp hq =>
    rw [map_add]
    exact ⟨add_mem hp.1 hq.1, by rw [(H.2 _ hp.1 _ hq.1).1, (H1.2 _ hp.1 _ hq.1).1, hp.2, hq.2]⟩
  | monomial n c hp =>
    rw [pow_succ, ← mul_assoc, map_mul, aeval_X]
    exact ⟨mul_mem hp.1 hu, by rw [(H.2 _ hp.1 _ hu).2, (H1.2 _ hp.1 _ hu).2, hp.2, e]⟩

theorem ringHomsConjugateOfAgree_of (a3 : FixedFieldValuationFact3) (g1 : FixedElementQuotientFact1) (g2 : FixedElementQuotientFact2) (t1 : TransitivityLemmaFirst) (t2 : TransitivityLemmaSecond) : RingHomsConjugateOfAgree := by
  intro j L L1 u H H1 hu ht _ e
  rw [Algebra.adjoin_singleton_eq_range_aeval] at ht
  obtain ⟨k, hk⟩ := ht
  have hk' : aeval u k = tt := hk
  haveI : CompactSpace GeometricGaloisGroup₂ := t1
  have lc : ∀ w : RatFuncClosure₂, IsLocallyConstant fun a : GeometricGaloisGroup₂ => a.1 w := fun w =>
    (isLocallyConstant_galois_apply₂ w).comp_continuous continuous_subtype_val
  have cl : IsClosed (MulAction.stabilizer GeometricGaloisGroup₂ u : Set GeometricGaloisGroup₂) := (lc u).isClosed_fiber u
  haveI : CompactSpace (MulAction.stabilizer GeometricGaloisGroup₂ u) := isCompact_iff_compactSpace.1 cl.isCompact
  haveI : IsInvariantSubring (MulAction.stabilizer GeometricGaloisGroup₂ u) ringHomDomainSubring :=
    ⟨fun g x hx => a3 g.1.1 x hx⟩
  obtain ⟨g, hg⟩ := exists_smul_forall_eq_of_agree_on_invariants (G := MulAction.stabilizer GeometricGaloisGroup₂ u) (domainSubringHom H) (domainSubringHom H1)
    (fun x hx => by
      obtain ⟨q, hq⟩ := g2 k u x hk' (g1 k u x hk' fun g hg =>
        congrArg Subtype.val (hx ⟨g, hg⟩)) x.2
      have := (aeval_mem_ringHomDomainSubring_and_eq H H1 hu e q).2
      rw [hq] at this
      exact this)
    (fun w => IsLocallyConstant.desc _ Subtype.val
      ((lc w.1).comp_continuous continuous_subtype_val) Subtype.val_injective)
  exact ⟨g.1, g.2, fun w hw => hg ⟨w, hw⟩⟩

end PadicSections.GrothendieckTeichmullerTheory.GaloisActionOnCovers
