import Gln.Functoriality.SmallRank.GaloisRepresentations.DworkResidualMatching.Defs
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing Polynomial
noncomputable section
namespace DworkFamily.R
namespace L
open PolarisedDeformation

theorem alg (F : Fld) (z : Kb) : ∃ P : Kb[X], P ≠ 0 ∧ ∀ h : FunctionFieldGaloisGroup F, P.IsRoot (h.1 z) := by
  let φ : F[X] →+* Qb[X] := mapRingHom (algebraMap F Qb)
  let a1 : Algebra F[X] Qb[X] := φ.toAlgebra
  have hFQ : Algebra.IsAlgebraic F Qb := Algebra.IsAlgebraic.tower_top (K := ℚ) F
  have hC : ∀ a : Qb, IsIntegral F[X] (C a : Qb[X]) := by
    intro a
    obtain ⟨m, hm, he⟩ : IsIntegral F a := Algebra.IsIntegral.isIntegral a
    refine ⟨m.map C, hm.map _, ?_⟩
    rw [eval₂_map]
    have e : (algebraMap F[X] Qb[X]).comp C = (C : Qb →+* Qb[X]).comp (algebraMap F Qb) := by
      refine RingHom.ext fun x => ?_
      show φ (C x) = _
      simp [φ]
    rw [e, ← hom_eval₂, he, map_zero]
  have hX : IsIntegral F[X] (X : Qb[X]) := by
    have h := isIntegral_algebraMap (R := F[X]) (A := Qb[X]) (x := X)
    have e : algebraMap F[X] Qb[X] X = X := by
      show φ X = X
      simp [φ]
    rwa [e] at h
  have h1 : Algebra.IsIntegral F[X] Qb[X] := ⟨fun q => by
    induction q using Polynomial.induction_on' with
    | add p q hp hq => exact hp.add hq
    | monomial n a =>
      rw [← C_mul_X_pow_eq_monomial]
      exact (hC a).mul (hX.pow n)⟩
  have h2 : Algebra.IsAlgebraic Qb[X] Kb :=
    ⟨fun x => (IsFractionRing.isAlgebraic_iff Qb[X] (FractionRing Qb[X]) Kb).2 (Algebra.IsAlgebraic.isAlgebraic x)⟩
  have h3 : Algebra.IsAlgebraic F[X] Kb := Algebra.IsAlgebraic.trans F[X] Qb[X] Kb
  obtain ⟨p, hp0, hp⟩ := h3.isAlgebraic z
  have hinj : Function.Injective (algebraMap F[X] Kb) := by
    have e1 : Function.Injective (algebraMap Qb[X] Kb) := by
      rw [IsScalarTower.algebraMap_eq Qb[X] (FractionRing Qb[X]) Kb]
      exact (algebraMap (FractionRing Qb[X]) Kb).injective.comp (IsFractionRing.injective Qb[X] (FractionRing Qb[X]))
    exact e1.comp (Polynomial.map_injective _ (algebraMap F Qb).injective)
  refine ⟨p.map (algebraMap F[X] Kb), (Polynomial.map_ne_zero_iff hinj).2 hp0, fun h => ?_⟩
  have e : ((h.1 : Kb ≃+* Kb) : Kb →+* Kb).comp (algebraMap F[X] Kb) = algebraMap F[X] Kb := by
    refine RingHom.ext fun x => ?_
    show h.1 (algebraMap F[X] Kb x) = _
    rw [IsScalarTower.algebraMap_apply F[X] Qb[X] Kb x]
    exact h.2 x
  have k := hom_eval₂ p (algebraMap F[X] Kb) ((h.1 : Kb ≃+* Kb) : Kb →+* Kb) z
  have hp' : eval₂ (algebraMap F[X] Kb) z p = 0 := hp
  rw [e, hp', map_zero] at k
  rw [IsRoot, eval_map]
  exact k.symm

end L

theorem fi : OpenSubgroupFiniteIndex₂ := by
  rintro F K ⟨T, hT⟩
  choose P hP0 hP using fun z => L.alg F z
  let f : FunctionFieldGaloisGroup F → (T → Kb) := fun h z => h.1 z
  have hfin : (Set.range f).Finite :=
    (Set.Finite.pi' fun z : T => Polynomial.finite_setOfPred_isRoot (hP0 z)).subset (by
      rintro _ ⟨h, rfl⟩ z
      exact hP z h)
  have := hfin.to_subtype
  let g : Set.range f → FunctionFieldGaloisGroup F ⧸ K := fun r => QuotientGroup.mk r.2.choose
  have hg : Function.Surjective g := by
    intro q
    induction q using QuotientGroup.induction_on with
    | H h =>
      let r : Set.range f := ⟨f h, h, rfl⟩
      have hc : f r.2.choose = f h := r.2.choose_spec
      refine ⟨r, QuotientGroup.eq.2 (hT _ fun z hz => ?_)⟩
      have e : r.2.choose.1 z = h.1 z := congrFun hc ⟨z, hz⟩
      show (r.2.choose.1).symm (h.1 z) = z
      rw [← e]
      exact RingEquiv.symm_apply_apply _ _
  have : Finite (FunctionFieldGaloisGroup F ⧸ K) := Finite.of_surjective g hg
  exact Subgroup.finiteIndex_of_finite_quotient

namespace L
open PolarisedDeformation
section
variable {L : Fld} {S : Sg (kp L)} {n : ℕ} {K : Type} [Field K]

theorem rho_one (A : PolarisedRepWithAdjoint S L n K) : A.ρ 1 = 1 := by
  have h1 : S.σ 1 ∈ Gal L := by rw [map_one]; exact one_mem _
  have := A.mul 1 1 h1 h1
  rw [mul_one] at this
  exact (mul_eq_left.1 this.symm)

theorem lam_one (A : PolarisedRepWithAdjoint S L n K) : A.lam 1 = 1 := by
  have h1 : S.σ 1 ∈ Gal L := by rw [map_one]; exact one_mem _
  have := A.lmul 1 1 h1 h1
  rw [mul_one] at this
  exact (mul_eq_left.1 this.symm)

theorem innerAut_one_val : C.inn ((1 : GL (Fin n) K)).val = id := by
  funext M
  simp [C.inn]

theorem ad_one (A : PolarisedRepWithAdjoint S L n K) {h : FunctionFieldGaloisGroup (kp L)} (h1 : S.σ h ∈ Gal L) (h2 : A.ρ h = 1) : A.Ad h = 1 := by
  apply DFunLike.coe_injective
  rw [A.adi h h1, h2, innerAut_one_val]
  rfl

def PolarisedRepKernel (A : PolarisedRepWithAdjoint S L n K) : Subgroup (FunctionFieldGaloisGroup (kp L)) where
  carrier := {h | S.σ h ∈ Gal L ∧ A.ρ h = 1 ∧ A.lam h = 1}
  one_mem' := ⟨by rw [map_one]; exact one_mem _, rho_one A, lam_one A⟩
  mul_mem' := by
    rintro a b ⟨a1, a2, a3⟩ ⟨b1, b2, b3⟩
    refine ⟨by rw [map_mul]; exact mul_mem a1 b1, ?_, ?_⟩
    · rw [A.mul a b a1 b1, a2, b2, one_mul]
    · rw [A.lmul a b a1 b1, a3, b3, one_mul]
  inv_mem' := by
    rintro a ⟨a1, a2, a3⟩
    have i1 : S.σ a⁻¹ ∈ Gal L := by rw [map_inv]; exact inv_mem a1
    refine ⟨i1, ?_, ?_⟩
    · have := A.mul a⁻¹ a i1 a1
      rwa [inv_mul_cancel, a2, mul_one, rho_one, eq_comm] at this
    · have := A.lmul a⁻¹ a i1 a1
      rwa [inv_mul_cancel, a3, mul_one, lam_one, eq_comm] at this

theorem gal_le (hC : CM (kp L) L) {g : G} (hg : g ∈ Gal L) : g ∈ Gal (kp L) :=
  (IntermediateField.mem_fixingSubgroup_iff _ _).2 fun x hx =>
    (IntermediateField.mem_fixingSubgroup_iff _ _).1 hg x (hC.le hx)

theorem gal_conj (hC : CM (kp L) L) {s g : G} (hs : s ∈ Gal (kp L)) (hg : g ∈ Gal L) : s * g * s⁻¹ ∈ Gal L := by
  by_cases h : s ∈ Gal L
  · exact mul_mem (mul_mem h hg) (inv_mem h)
  · refine hC.two _ (mul_mem hs (gal_le hC hg)) _ (inv_mem hs) (fun h' => h ?_) (fun h' => h (by simpa using inv_mem h'))
    simpa using mul_mem h' (inv_mem hg)

theorem adjointKernel_normal (A : PolarisedRepWithAdjoint S L n K) (hC : CM (kp L) L) : (PolarisedRepKernel A).Normal := by
  refine ⟨fun g hg s => ?_⟩
  obtain ⟨g1, g2, g3⟩ := hg
  have c1 : S.σ (s * g * s⁻¹) ∈ Gal L := by
    rw [map_mul, map_mul, map_inv]; exact gal_conj hC (S.mem s) g1
  refine ⟨c1, ?_, by rw [A.lcj s g g1, g3]⟩
  by_cases hs : S.σ s ∈ Gal L
  · have i1 : S.σ s⁻¹ ∈ Gal L := by rw [map_inv]; exact inv_mem hs
    have m1 : S.σ (s * g) ∈ Gal L := by rw [map_mul]; exact mul_mem hs g1
    rw [A.mul _ _ m1 i1, A.mul _ _ hs g1, g2, mul_one, ← A.mul _ _ hs i1, mul_inv_cancel, rho_one]
  · apply Units.ext
    rw [A.pol s g hs g1, g2, g3]
    simp

theorem mem_KA_of_inertia {q N : ℕ} [Fact q.Prime] {A : PolarisedRepWithAdjoint S L n (kl q)} {c : Qb} {R : Qb → Qb → Rep n (Ol q)}
    {om : G →* (kl q)ˣ} (hA : IsTransportedFamily A N c R om) (hN : 0 < N) (hc : c ≠ 0) (hC : CM (kp L) L)
    (p0 : MoretBaillyTheory.PlaceOverPoint₂ (0 : Qb)) (h : FunctionFieldGaloisGroup (kp L)) (hS : MemPlaceDecompositionGroup p0 h) (h1 : S.σ h = 1) : h ∈ PolarisedRepKernel A := by
  have hne : (0 : Qb) ^ N ≠ c := by rw [zero_pow hN.ne']; exact hc.symm
  have g1 : S.σ h ∈ Gal L := by rw [h1]; exact one_mem _
  obtain ⟨hom, -, X, hX⟩ := hA.spc 0 p0 L hne hC.fd le_rfl L.zero_mem
  refine ⟨g1, ?_, ?_⟩
  · have e := hom 1 (one_mem _) 1 (one_mem _)
    rw [mul_one] at e
    rw [hX h hS g1, h1, mul_eq_left.1 e.symm]
    simp
  · rw [hA.lamD 0 p0 hne h hS g1, h1, map_one]

theorem Ad_eq_one_of_sigma_eq_one {q : ℕ} [Fact q.Prime] {B : PolarisedRepWithAdjoint S L n (kl q)} {T : Rep n (kl q)} {om : G →* (kl q)ˣ}
    (hB : IsTargetRep B T om) (h : FunctionFieldGaloisGroup (kp L)) (h1 : S.σ h = 1) : B.Ad h = 1 := by
  have g1 : S.σ h ∈ Gal L := by rw [h1]; exact one_mem _
  have e := hB.hom 1 (one_mem _) 1 (one_mem _)
  rw [mul_one] at e
  exact ad_one B g1 (by rw [hB.hρ h g1, h1, mul_eq_left.1 e.symm])

theorem constEmbedding_inj {x y : Qb} (h : kc x = kc y) : x = y :=
  ((algebraMap Qb[X] Kb).comp (C : Qb →+* Qb[X])).injective h

theorem exists_finset_fixing_mem_gal (M : Fld) (hM : FiniteDimensional ℚ M) : ∃ T : Finset Qb, ∀ g : G, (∀ x ∈ T, g x = x) → g ∈ Gal M := by
  let b := Module.finBasis ℚ M
  refine ⟨Finset.univ.image (fun i => ((b i : M) : Qb)), fun g hg => ?_⟩
  have e : (g.toLinearMap.comp M.val.toLinearMap) = M.val.toLinearMap :=
    b.ext fun i => hg _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  exact (IntermediateField.mem_fixingSubgroup_iff M g).2 fun x hx => LinearMap.congr_fun e ⟨x, hx⟩

theorem exists_finset_Ad_eq_one_of_fixes {q : ℕ} [Fact q.Prime] {B : PolarisedRepWithAdjoint S L n (kl q)} {T : Rep n (kl q)} {om : G →* (kl q)ˣ}
    (hB : IsTargetRep B T om) : ∃ Tf : Finset Kb, ∀ h : FunctionFieldGaloisGroup (kp L), S.σ h ∈ Gal L → (∀ z ∈ Tf, h.1 z = z) → B.Ad h = 1 := by
  obtain ⟨M, hM, hT⟩ := hB.sm
  obtain ⟨U, hU⟩ := exists_finset_fixing_mem_gal M hM
  refine ⟨U.image kc, fun h h1 h2 => ad_one B h1 ?_⟩
  rw [hB.hρ h h1]
  refine hT _ h1 (hU _ fun x hx => ?_)
  have := h2 _ (Finset.mem_image_of_mem kc hx)
  rw [S.act] at this
  exact constEmbedding_inj this

end
end L

theorem kx : KX := by
  intro N n p l _ _ Lf S c Rp Rl op ol Ap Bp Al Bl Tp Tl p0 hN hc hC hAp hAl hBp hBl
  refine ⟨L.PolarisedRepKernel Ap ⊓ L.PolarisedRepKernel Al ⊓ Bp.Ad.ker ⊓ Bl.Ad.ker, ?_, ?_, ?_, ?_⟩
  · have := L.adjointKernel_normal Ap hC
    have := L.adjointKernel_normal Al hC
    infer_instance
  · obtain ⟨T1, h1⟩ := hAp.opn
    obtain ⟨T2, h2⟩ := hAl.opn
    obtain ⟨T3, h3⟩ := L.exists_finset_Ad_eq_one_of_fixes hBp
    obtain ⟨T4, h4⟩ := L.exists_finset_Ad_eq_one_of_fixes hBl
    refine ⟨T1 ∪ T2 ∪ T3 ∪ T4, fun h hh => ?_⟩
    have a1 := h1 h fun z hz => hh z (by simp [hz])
    have a2 := h2 h fun z hz => hh z (by simp [hz])
    exact ⟨⟨⟨a1, a2⟩, MonoidHom.mem_ker.2 (h3 h a1.1 fun z hz => hh z (by simp [hz]))⟩,
      MonoidHom.mem_ker.2 (h4 h a1.1 fun z hz => hh z (by simp [hz]))⟩
  · intro h hS h1
    exact ⟨⟨⟨L.mem_KA_of_inertia hAp hN hc hC p0 h hS h1, L.mem_KA_of_inertia hAl hN hc hC p0 h hS h1⟩,
      MonoidHom.mem_ker.2 (L.Ad_eq_one_of_sigma_eq_one hBp h h1)⟩, MonoidHom.mem_ker.2 (L.Ad_eq_one_of_sigma_eq_one hBl h h1)⟩
  · rintro h ⟨⟨⟨a1, a2⟩, a3⟩, a4⟩
    exact ⟨a1.1, a1.2.1, a2.2.1, L.ad_one Ap a1.1 a1.2.1, L.ad_one Al a1.1 a2.2.1,
      MonoidHom.mem_ker.1 a3, MonoidHom.mem_ker.1 a4⟩
end DworkFamily.R
