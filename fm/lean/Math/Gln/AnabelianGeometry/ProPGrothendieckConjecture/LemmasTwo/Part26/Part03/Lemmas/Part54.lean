import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part03.Lemmas.Part53
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.UnramifiedModelStatement
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.FrobeniusLifts.FrobeniusLift.PowerMap
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesBelowTowers.QuotientsThroughProP
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurveGroupHomomorphisms.NonabelianProPQuotient

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.C
open IntermediateField
variable {K κ Ω Ω' F : Type} [Field K] [Field κ] [Algebra K κ] [Field Ω] [Algebra K Ω] [Field Ω'] [Algebra K Ω'] {M : IntermediateField K Ω} {M' : IntermediateField K Ω'}
theorem is_c [Algebra.IsAlgebraic M' Ω'] (θ : Ω ≃ₐ[K] Ω') (h : ∀ z ∈ M, θ z ∈ M') : ∃ c : (Ω' ≃ₐ[M'] Ω') →* (Ω ≃ₐ[M] Ω), Continuous c ∧ ∀ s x, θ (c s x) = s (θ x) := by
  let c : (Ω' ≃ₐ[M'] Ω') →* (Ω ≃ₐ[M] Ω) := .mk' (fun s => { θ.toRingEquiv.trans (s.toRingEquiv.trans θ.symm.toRingEquiv) with
      commutes' := fun z => θ.symm_apply_eq.2 (s.commutes ⟨_, h z z.2⟩) }) fun a b => AlgEquiv.ext fun x => show θ.symm (a (b (θ x))) = θ.symm (a (θ (θ.symm (b (θ x))))) by simp
  have k : ∀ s x, θ (c s x) = s (θ x) := fun s x => θ.apply_symm_apply _
  refine ⟨c, MarkedExtensions₂.B.kf_cont c fun z => ?_, k⟩
  convert isOpen_stabilizer_algEquiv M' (θ z) using 3 with s
  rw [← k, θ.injective.eq_iff]
theorem is_bij [IsAlgClosed Ω'] {C C'} (a : Cv M C) (b : Cv M' C') (θ : Ω' →ₐ[K] Ω) : Function.Bijective θ := by
  have := a.2.2.2.1
  have := b.2.2.2.1
  have t : Algebra.trdeg K Ω = 1 := by rw [← trdeg_add_eq K M, a.2.1, trdeg_eq_zero, add_zero]
  have t' : Algebra.trdeg K Ω' = 1 := by rw [← trdeg_add_eq K M', b.2.1, trdeg_eq_zero, add_zero]
  have : IsAlgClosed θ.fieldRange := .of_ringEquiv _ _ (AlgEquiv.ofInjectiveField θ).toRingEquiv
  have e := trdeg_add_eq K θ.fieldRange (A := Ω)
  rw [show Algebra.trdeg K θ.fieldRange = 1 from (AlgEquiv.ofInjectiveField θ).trdeg_eq.symm.trans t', t, add_comm] at e
  have := trdeg_eq_zero_iff.1 (Cardinal.add_one_inj.1 (e.trans (zero_add 1).symm))
  exact ⟨θ.injective, fun y => let ⟨z, o⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := θ.fieldRange) (K := Ω)).2 y; o ▸ z.2⟩
variable [IsAlgClosure K κ]
theorem is_eps (ϑ : κ →ₐ[K] Ω) : ∃ ε : κ ≃ₐ[K] algebraicClosure K Ω, ∀ y, (ε y : Ω) = ϑ y := by
  have := IsAlgClosure.isAlgClosed K (K := κ)
  let f : κ →ₐ[K] algebraicClosure K Ω := ϑ.codRestrict (algebraicClosure K Ω).toSubalgebra fun y => mem_algebraicClosure_iff.2 ((Algebra.IsAlgebraic.isAlgebraic y).algHom ϑ)
  refine ⟨.ofBijective f (IsAlgClosed.ringHom_bijective_of_isIntegral f.toRingHom fun x => ?_), fun _ => rfl⟩
  obtain ⟨q, m, e⟩ := Algebra.IsIntegral.isIntegral (R := K) x
  exact ⟨q.map (algebraMap K κ), m.map _, by rw [Polynomial.eval₂_map, ← e]; congr 1; exact f.comp_algebraMap⟩
variable [Group F] [TopologicalSpace F] (l : ℕ) [Fact l.Prime] (ϑ : κ →ₐ[K] Ω) (ϑ' : κ →ₐ[K] Ω') (φ : (Ω ≃ₐ[M] Ω) →* F) (φ' : (Ω' ≃ₐ[M'] Ω') →* F)
  (ϖ : (Ω ≃ₐ[M] Ω) → κ ≃ₐ[K] κ) (ϖ' : (Ω' ≃ₐ[M'] Ω') → κ ≃ₐ[K] κ)
def isS : Prop := Cv M ∅ ∧ Continuous φ ∧ Function.Surjective φ ∧ φ.ker = (MaxProPUnramifiedKernel M ∅ l).map (Ge M).subtype ∧ (∃ x ∈ Ge M, ∃ y ∈ Ge M, φ (x * y) ≠ φ (y * x)) ∧ ∀ s y, ϑ (ϖ s y) = s (ϑ y)
variable {l ϑ ϑ' φ φ' ϖ ϖ'} [CharZero K] [IsAlgClosed Ω] [IsAlgClosed Ω'] [IsTopologicalGroup F] [T2Space F] (hv : UnramifiedOnModelStatement) (l2 : l ≠ 2) (sp : IsSubPadic l K)
include hv l2 sp
theorem is_one (a : isS l ϑ φ ϖ) (b : isS l ϑ' φ' ϖ') (c : ∀ s t, φ s = φ' t → ϖ s = ϖ' t) : ∃! f : M' →ₐ[K] M, ∃ θ : Ω' →ₐ[K] Ω, (∀ y, θ (ϑ' y) = ϑ y) ∧ (∀ z : M', θ z = f z) ∧
    ∀ s t, (∀ x, θ (t x) = s (θ x)) → φ' t = φ s := by
  obtain ⟨ε, e⟩ := is_eps ϑ
  obtain ⟨ε', e'⟩ := is_eps ϑ'
  have := a.1.2.2.2.1
  obtain ⟨A, hA⟩ := a.1.1
  refine (existsUnique_congr fun f => exists_congr fun θ => and_congr_left' (ε'.surjective.forall.trans (forall_congr' fun y => by simp [e, e']))).1
    (hv l K Ω Ω' F M M' ∅ A (ε'.symm.trans ε) φ φ' l2 sp hA.symm b.1 b.2.1 b.2.2.1 b.2.2.2.1 b.2.2.2.2.1 a.2.1 (by rw [MonoidHom.range_eq_top.2 a.2.2.1]; exact isOpen_univ)
      (fun V v1 _ s i => ?_) fun s t u => ε'.surjective.forall₂.2 fun x y v => ?_)
  · have f : ∀ x ∈ V, (s x - x)⁻¹ ∈ V → s x = x := fun x w u => sub_eq_zero.1 ((V.mem_nonunits_iff_or.1 (V.mem_nonunits_iff.2 (i x w))).resolve_right (· u))
    have al : ∀ x, IsAlgebraic K x → x ∈ V := fun x w => mem_valuationSubring_of_isIntegral_base V v1 w.isIntegral
    by_cases w : V = ⊤
    · rw [show s = 1 from AlgEquiv.ext fun x => f x (w.ge trivial) (w.ge trivial), map_one]
    exact a.2.2.2.1.ge ⟨⟨s, (mem_Ge_iff_fixes_algebraic M s).2 fun x o => f x (al _ o) (al _ ((isAlgebraic_algEquiv_apply M s o).sub o).inv)⟩, Subgroup.mem_sInf.2 fun U u => u.2.2.2 _ ⟨w, al⟩ id _ i, rfl⟩
  · rw [e', e', ← b.2.2.2.2.2, ← c s t u] at v
    simp [e, ϑ'.injective v, a.2.2.2.2.2]
theorem is_iso (a : isS l ϑ φ ϖ) (b : isS l ϑ' φ' ϖ') (c : ∀ s t, φ s = φ' t → ϖ s = ϖ' t) : ∃ θ : Ω ≃ₐ[K] Ω', (∀ y, θ (ϑ y) = ϑ' y) ∧ (∀ z ∈ M, θ z ∈ M') ∧ ∀ z ∈ M', θ.symm z ∈ M := by
  obtain ⟨f, ⟨η, f1, f2, f3⟩, -⟩ := is_one hv l2 sp a b c
  obtain ⟨g, ⟨θ, g1, g2, g3⟩, -⟩ := is_one hv l2 sp b a fun s t u => (c t s u.symm).symm
  have := b.1.2.2.2.1
  let Θ := AlgEquiv.ofBijective θ (is_bij b.1 a.1 θ)
  have m : ∀ z ∈ M, Θ z ∈ M' := fun z o => Set.mem_of_eq_of_mem (g2 ⟨z, o⟩) (g _).2
  obtain ⟨r, -, hr⟩ := is_c Θ m
  have k : g.comp f = .id K M' := (is_one hv l2 sp b b fun s t u => let ⟨w, o⟩ := a.2.2.1 (φ' s); (c w s o).symm.trans (c w t (o.trans u))).unique
    ⟨θ.comp η, fun y => (congrArg θ (f1 y)).trans (g1 y), fun z => (congrArg θ (f2 z)).trans (g2 _), fun s t u => (f3 (r s) t fun x => θ.injective ((u x).trans (hr s _).symm)).trans (g3 s (r s) (hr s))⟩
    ⟨.id K Ω', fun _ => rfl, fun _ => rfl, fun s t u => congrArg φ' (AlgEquiv.ext u)⟩
  refine ⟨Θ, g1, m, fun z o => Set.mem_of_eq_of_mem (Θ.symm_apply_eq.2 ?_) (f ⟨z, o⟩).2⟩
  exact ((g2 _).trans (congrArg Subtype.val (DFunLike.congr_fun k ⟨z, o⟩))).symm
end ProPGrothendieck.MotivicMarkedExtensions.T1.C
