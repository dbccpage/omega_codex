import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteProP.CubicSteps
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteProP.Families.FamilyOverBase

noncomputable section
namespace ProPGrothendieck.ForallProSigmaSurfaceQuotients
open Subgroup Polynomial IntermediateField
open ProPGrothendieck.SurfaceActionWeightCriterion (PreservesValuationSubring₃)
theorem crossRatio_zero_one {F : Type} [Field F] (x : F) : cr ![0, 1, x] = x := by simp [cr]
theorem injective_zero_one_of_ne {F : Type} [Field F] {x : F} (x0 : x ≠ 0) (x1 : x ≠ 1) : Function.Injective ![0, 1, x] := by
  intro a b l
  fin_cases a <;> fin_cases b <;> simp_all [x0.symm, x1.symm]
theorem exists_hom_algEquiv_adjoin_of_le {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {t : Ω} {L : IntermediateField K Ω} (h : L ≤ K⟮t⟯) : ∃ r : (Ω ≃ₐ[K⟮t⟯] Ω) →* Ω ≃ₐ[L] Ω, (∀ u x, r u x = u x) ∧ ∀ b : Ω ≃ₐ[L] Ω, b t = t → ∃ u, r u = b :=
  ⟨.mk' (fun g => .ofRingEquiv (f := g.toRingEquiv) fun x => g.commutes ⟨x, h x.2⟩) fun _ _ => rfl, fun _ _ => rfl, fun b e =>
    have l : K⟮t⟯ ≤ fixedField (zpowers (b.restrictScalars K)) := adjoin_simple_le_iff.2 fun g => (zpowers_le_of_mem (H := MulAction.stabilizer _ t) e g.2 :)
    ⟨.ofRingEquiv (f := b.toRingEquiv) fun x => l x.2 ⟨_, mem_zpowers _⟩, rfl⟩⟩
theorem algEquiv_adjoin_apply_gen {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {t : Ω} (u : Ω ≃ₐ[K⟮t⟯] Ω) : u t = t := u.commutes (AdjoinSimple.gen K t)
section
variable (k : Type) [Field k]
theorem adjoin_jInvariant_le_adjoin_coordinate : k⟮jj k⟯ ≤ k⟮tt k⟯ :=
  have t := mem_adjoin_simple_self k (tt k)
  adjoin_simple_le_iff.2 (div_mem (pow_mem (add_mem (sub_mem (pow_mem t 2) t) (one_mem _)) 3) (pow_mem (mul_mem t (sub_mem (one_mem _) t)) 2))
theorem isAlgebraic_adjoin_jInvariant [Algebra.IsAlgebraic k⟮tt k⟯ (RatFuncAlgebraicClosure₃ k)] : Algebra.IsAlgebraic k⟮jj k⟯ (RatFuncAlgebraicClosure₃ k) := by
  have n : Transcendental k (tt k) := (transcendental_algebraMap_iff (algebraMap (RatFunc k) (RatFuncAlgebraicClosure₃ k)).injective).2 RatFunc.transcendental_X
  have a : IsAlgebraic k⟮jj k⟯ (tt k) := ⟨(X ^ 2 - X + 1) ^ 3 - C (AdjoinSimple.gen k (jj k)) * (X * (1 - X)) ^ 2, fun h => by simpa using congrArg (eval 0) h, by
    simp only [map_sub, map_mul, map_pow, map_add, map_one, aeval_X, aeval_C, AdjoinSimple.algebraMap_gen]
    rw [jj, div_mul_cancel₀ _ (pow_ne_zero _ (mul_ne_zero (fun h : tt k = 0 => n (h ▸ isAlgebraic_zero)) fun h : 1 - tt k = 0 => n (sub_eq_zero.1 h ▸ isAlgebraic_one))), sub_self]⟩
  have := isAlgebraic_adjoin_simple a.isIntegral
  have l : k⟮tt k⟯ ≤ k⟮jj k⟯⟮tt k⟯.restrictScalars k := adjoin_simple_le_iff.2 (mem_adjoin_simple_self k⟮jj k⟯ _)
  have := isAlgebraic_intermediateField_of_algebraMap_mem (A := k⟮tt k⟯) k⟮jj k⟯⟮tt k⟯ fun z => l z.2
  exact .trans _ k⟮jj k⟯⟮tt k⟯ _
variable {k}
theorem lineGroupDescent_key {p : ℕ} {E : Type} [Group E] [TopologicalSpace E] {S : Finset k} {j : CubicJLineGaloisGroup k →* E} {m : GeometricProPGroup p (pb S) →* E} (h : IsCubicJLineGroup j m) :
    ∃ r : Au k →* CubicJLineGaloisGroup k, (∀ u x, r u x = u x) ∧ ∀ b x, j b = m x → ∃ u, r u = b ∧ mq p _ u = x := by
  obtain ⟨r, r1, r2⟩ := exists_hom_algEquiv_adjoin_of_le (adjoin_jInvariant_le_adjoin_coordinate k)
  refine ⟨r, r1, fun b x e => ?_⟩
  obtain ⟨u, rfl⟩ := QuotientGroup.mk'_surjective _ x
  have : (r u)⁻¹ * b ∈ j.ker := by rw [MonoidHom.mem_ker, map_mul, map_inv, e, h.2.2.2.2.1 u _ (r1 u), inv_mul_cancel]
  obtain ⟨v, l⟩ := r2 _ ((_root_.mem_fixingSubgroup_iff _).1 (h.2.2.2.2.2.le this) (tt k) fun s _ => algEquiv_adjoin_apply_gen s)
  obtain rfl : r (u * v) = b := by rw [map_mul, l, mul_inv_cancel_left]
  exact ⟨_, rfl, h.2.2.2.1 ((h.2.2.2.2.1 _ _ (r1 _)).symm.trans e)⟩
end
theorem cubicFamilyGroupExists_of (l1 : L1) (bu : BU) (_ : NormalClosedSubgroupCover) (_ : HyperbolicCurveGaloisComparison) (m5 : M5) (wt : TrivialOnFrattiniQuotient) (ft : FT) : CubicFamilyGroupExists := by
  intro p _ k _ _ _ S e ι q p2 S2 ov E _ _ _ j μ p3 hS jm
  obtain ⟨M, _, _, _, π, πc, πs, gq, fr, fm⟩ := ft p k S e ι q p2 S2 ov E j μ p3 hS jm
  obtain ⟨r, r1, ky⟩ := lineGroupDescent_key jm
  obtain ⟨j1, j2, j3, j4, j5, -⟩ := jm
  have : CharZero k := charZero_of_injective_algebraMap (algebraMap ℚ_[p] k).injective
  have s0 : 0 ∈ S := hS.ge (.inl rfl)
  have s1 : 1 ∈ S := hS.ge (.inr rfl)
  obtain ⟨pf, ⟨C, ⟨-, d1, -, al, -⟩, -⟩, jc, js, -⟩ := m5 p k (pb S) 0 1 p2 ⟨e.toRingHom⟩ (monic_prod_of_monic _ _ fun b _ => monic_X_sub_C b).ne_zero zero_ne_one
    (by rw [pb, map_prod]; exact Finset.prod_eq_zero s0 (by simp)) (by rw [pb, map_prod]; exact Finset.prod_eq_zero s1 (by simp))
  have := pf.toCompactSpace
  have ge : ∀ s ∈ Ge k⟮tt k⟯, q (mq p _ s) = 1 := fun s m => ov.2.2.2.2.1.ge ⟨s, m, rfl⟩
  have := (isAlgebraic_adjoin_jInvariant k).isIntegral
  have : T2Space (CubicJLineGaloisGroup k) := krullTopology_t2
  have qc : IsClosed (π.ker : Set M) := isClosed_eq πc continuous_const
  have dc : IsClosed ((RootsOfUnityFixer p p).comap q : Set (GeometricProPGroup p (pb S))) := ((l1 p).2.2.2.2 _ (.inr ⟨p, rfl⟩)).2.preimage ov.1
  let H : Subgroup M := (((RootsOfUnityFixer p p).comap q).map μ).comap (j.comp π)
  have hc : IsClosed (H : Set M) := (dc.isCompact.image j3).isClosed.preimage (j1.comp πc)
  have w := wt p M π.ker H inferInstance qc gq.1 fun h ⟨x, a, b⟩ => by
    obtain ⟨u, l, rfl⟩ := ky (π h) x b.symm
    refine fr h (by rw [← l, r1, algEquiv_adjoin_apply_gen]) fun z o => ?_
    obtain ⟨z, rfl⟩ := (ov.2.1 z).2 (.of_pow (Fact.out : p.Prime).pos (o ▸ isAlgebraic_one))
    rw [← l, r1]
    exact (ov.2.2.2.1 u z).symm.trans (congrArg ι (a ⟨z, ι.injective (by rw [map_pow, o, map_one])⟩))
  refine ⟨M, _, _, π, πs, ?_, fm⟩
  rw [((bu p _ _ dc).2.2.2.2.2.2 _ _ j3).1, ← map_comap_eq_self_of_surjective (f := j.comp π) (j2.comp πs) (((RootsOfUnityFixer p p).comap q).map μ), ← ((bu p M H hc).2.2.2.2.2.2 _ _ (j1.comp πc)).1, comap_map_eq]
  refine sup_le (w.trans le_sup_right) fun y hy => ?_
  have : ProPGrothendieck.MeasureValuedCocycles.Pf M := {}
  obtain ⟨E', _, _, _, ρ, -, ρk⟩ := ProPGrothendieck.CuspidalExtension.exists_profinite_quotient_ker_eq (π.ker ⊔ centralizer π.ker) inferInstance (by
    rw [normal_mul]
    exact (qc.isCompact.mul (Set.isClosed_centralizer _).isCompact).isClosed)
  obtain ⟨g', gc, hg⟩ := exists_continuous_factor_of_ker_le₃ π ρ.toMonoidHom πc πs ρ.continuous (le_sup_left.trans ρk.ge)
  let g := g'.comp r
  replace gc : Continuous g := gc.comp (continuous_galois_monoidHom_of_apply_eq _ r1)
  have bot : ProPResidual₃ p ((Ge k⟮tt k⟯).map g) ≤ ⊥ := by
    refine ((bu p E' (H.map ρ.toMonoidHom) (hc.isCompact.image ρ.continuous).isClosed).2.2.2.2.1 _ ?_).1.trans ?_
    · rintro _ ⟨s, m, rfl⟩
      obtain ⟨y, l⟩ := πs (r s)
      exact ⟨y, ⟨mq p _ s, show q _ ∈ RootsOfUnityFixer p p from ge _ m ▸ one_mem _, (j5 s _ fun _ => by rw [l, r1]).symm⟩, (hg y).symm.trans (congrArg g' l)⟩
    · rw [← ((bu p M H hc).2.2.2.2.2.2 _ _ ρ.continuous).1, le_bot_iff, Subgroup.map_eq_bot_iff, ρk]
      exact w.trans le_sup_right
  obtain ⟨s', e1, e2⟩ := ky (π y) 1 (hy.trans (map_one _).symm)
  obtain ⟨s, m, hs⟩ := normalCore_le _ ((QuotientGroup.eq_one_iff _).1 e2)
  refine ρk.le ((hg y).symm.trans (bot ⟨g.subgroupMap _ s, mem_sInf.2 fun U ⟨u1, u2, u3⟩ => mem_sInf.1 m (U.comap (g.subgroupMap _)) ⟨u1.comap _,
    u2.preimage ((gc.comp continuous_subtype_val).subtype_mk _), by rwa [index_comap_of_surjective _ (g.subgroupMap_surjective _)], fun V v n σ i => ?_⟩, (congrArg g hs).trans (congrArg g' e1)⟩))
  obtain ⟨z, hz⟩ := πs (r σ.1)
  suffices g σ.1 = 1 from mem_comap.2 ((show g.subgroupMap _ σ = 1 from Subtype.ext this) ▸ one_mem U)
  refine (congrArg g' hz).symm.trans ((hg z).trans (ρk.ge ?_))
  obtain ⟨t1, t2⟩ := mem_and_not_valuation_sub_lt_one_of_valuation_eq_one v ⟨0, s0⟩ (not_not.1 n)
  obtain ⟨c, hc⟩ := ProPGrothendieck.HyperbolicCurves.exists_valuation_sub_algebraicClosure_lt_one d1 v _ t1
  obtain ⟨x, hx⟩ := (ov.2.1 c).2 (mem_algebraicClosure_iff.1 c.2)
  let _ : Algebra k (Qb p) := e.toRingHom.toAlgebra
  have ac : ∀ x, x ∈ Set.range (algebraMap (Qb p) (RatFuncAlgebraicClosure₃ (Qb p))) ↔ IsAlgebraic (Qb p) x := fun x => ⟨fun ⟨z, h⟩ => h ▸ isAlgebraic_algebraMap z,
    fun h => minpoly.mem_range_of_degree_eq_one (Qb p) x (IsAlgClosed.degree_eq_one_of_irreducible _ (minpoly.irreducible h.isIntegral))⟩
  have fx : ∀ (s : Au (Qb p)) z, s (algebraMap (Qb p) _ z) = algebraMap (Qb p) _ z := fun s z => s.commutes (algebraMap (Qb p) _ z)
  have x0 : x ≠ 0 := fun l => t2 0 s0 (by rwa [map_zero, ← map_zero ι, ← l, hx])
  have x1 : x ≠ 1 := fun l => t2 1 s1 (by rwa [map_one, ← map_one ι, ← l, hx])
  obtain ⟨j, hj⟩ := fm (Qb p) (.id _) _ ![0, 1, x] V (algebraMap _ _) 1 rfl (injective_zero_one_of_ne x0 x1) Polynomial.map_id ⟨v, by rwa [crossRatio_zero_one, hx]⟩
    ⟨continuous_const, ac, fun _ => rfl, fun s z => (fx s z).symm, le_antisymm (fun u _ => by
      obtain ⟨s, rfl⟩ := QuotientGroup.mk'_surjective _ u
      exact ⟨s, (_root_.mem_fixingSubgroup_iff _).2 fun y m => ((ac y).2 m).elim fun z h => h ▸ fx s z, rfl⟩) fun _ _ => rfl,
      le_antisymm (fun _ ⟨_, h⟩ => h ▸ one_mem _) fun u m => ⟨1, AlgEquiv.ext fun z => ((_root_.mem_fixingSubgroup_iff _).1 m z ⟨z, rfl⟩).symm⟩⟩
  obtain ⟨y', -, h⟩ := hj z 1 (one_mem _) (fun y => by rw [hz, r1]; exact kp_of_valuation_sub_lt_one σ.1.toRingEquiv.toRingHom i y) ⟨fun y => by rw [hz, r1]; exact (_root_.mem_fixingSubgroup_iff _).1 σ.2 _ ((ov.2.1 _).1 ⟨y, rfl⟩), 1, rfl,
    by rw [hz, r1, algEquiv_adjoin_apply_gen]; exact (crossRatio_zero_one _).symm⟩
  obtain ⟨u, hu⟩ := j.surjective ⟨y', rfl⟩
  rw [← mul_inv_cancel_left u.1 z]
  refine mul_mem_sup u.2 (mem_centralizer_iff.2 fun v m => ?_)
  have := congrArg Subtype.val (j.injective (a₂ := u * ⟨v, m⟩ * u⁻¹) (Subtype.ext ((h ⟨v, m⟩ ⟨_, π.normal_ker.conj_mem v m z⟩ rfl).trans (by rw [map_mul, map_mul, map_inv, hu]; rfl))))
  replace this : z * v * z⁻¹ = u.1 * v * u.1⁻¹ := this
  rw [mul_assoc, mul_inv_eq_iff_eq_mul.1 this]
  group
end ProPGrothendieck.ForallProSigmaSurfaceQuotients
