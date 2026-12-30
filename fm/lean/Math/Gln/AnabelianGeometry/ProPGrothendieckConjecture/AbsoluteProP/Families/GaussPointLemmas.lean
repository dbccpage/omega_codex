import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteProP.FamilySteps
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HigherDimensionalSources.DecompositionGroup
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OpenImageFamilies.ResidueHomomorphism
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OpenImageFamilies.ResidueFieldAction
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OpenImageFamilies.FiniteBranchPoints

noncomputable section
namespace ProPGrothendieck.ForallProSigmaSurfaceQuotients
open Polynomial IntermediateField Topology ProPGrothendieck.SurfaceActionWeightCriterion
theorem hopf_hom_apply_eq_one_of_counting_maps_finite {G G₀ D P B B₀ : Type} [Group G] [TopologicalSpace G] [Group G₀] [TopologicalSpace G₀] [T2Space G₀] [Group D] [TopologicalSpace D] [CompactSpace D] [Group P] [Finite P] [Finite B₀]
    (i : D →* G) (q : D →* G₀) (ci : Continuous i) (cq : Continuous q) (sq : Function.Surjective q) {N : Subgroup G} {N₀ : Subgroup G₀} (gen : ∀ g, ∃ d, ∃ n ∈ N, g = i d * n) (h1 : ∀ d, q d ∈ N₀ → i d ∈ N)
    (e : B ≃ B₀) {a : B → G} {a₀ : B₀ → G₀} (f : ∀ α : B → P, ∃! h : G →* P, IsLocallyConstant h ∧ N ≤ h.ker ∧ h ∘ a = α) (f₀ : ∀ α : B₀ → P, ∃! h : G₀ →* P, IsLocallyConstant h ∧ N₀ ≤ h.ker ∧ h ∘ a₀ = α)
    (h₀ : G₀ →* P) (l : IsLocallyConstant h₀) (k : N₀ ≤ h₀.ker) (d : D) (m : i d ∈ N) : h₀ (q d) = 1 := by
  choose h a1 a2 a3 using fun α => (f α).exists
  have : ∀ α, ∃ u : G₀ →* P, IsLocallyConstant u ∧ N₀ ≤ u.ker ∧ ∀ d, u (q d) = h α (i d) := fun α => by
    let u := q.liftOfRightInverse _ (Function.rightInverse_surjInv sq) ⟨(h α).comp i, fun d z => a2 α (h1 d (by rw [show q d = 1 from z]; exact one_mem _))⟩
    have w : ∀ d, u (q d) = h α (i d) := fun d => MonoidHom.liftOfRightInverse_comp_apply _ _ _ _ d
    refine ⟨u, fun s => (cq.isClosedMap.isQuotientMap cq sq).isOpen_preimage.1 ?_, sq.forall.2 fun d z => (w d).trans (a2 α (h1 d z)), w⟩
    convert (a1 α s).preimage ci using 1
    exact Set.ext fun d => by simp [w]
  choose u b1 b2 b3 using this
  have j : Function.Injective fun β : B₀ → P => u (β ∘ e) ∘ a₀ := fun β γ z => by
    have := (f₀ _).unique ⟨b1 _, b2 _, z⟩ ⟨b1 _, b2 _, rfl⟩
    have : h (β ∘ e) = h (γ ∘ e) := MonoidHom.ext fun g => by
      obtain ⟨d, n, m, rfl⟩ := gen g
      rw [map_mul, map_mul, a2 _ m, a2 _ m, ← b3, ← b3, this]
    exact e.surjective.injective_comp_right ((a3 _).symm.trans (this ▸ a3 _))
  obtain ⟨β, z⟩ := Finite.injective_iff_surjective.1 j (h₀ ∘ a₀)
  rw [← (f₀ _).unique ⟨b1 _, b2 _, z⟩ ⟨l, k, rfl⟩, b3]
  exact a2 _ m
section
variable {Ω Ω₀ : Type} [Field Ω] [Field Ω₀] {R : ValuationSubring Ω} {r : Ω → Ω₀} (hr : NodalCurveReduction.IsResidueMap₂ R r)
include hr
theorem inv_mem_and_residue_inv {z : Ω} (m : z ∈ R) (n : r z ≠ 0) : z⁻¹ ∈ R ∧ r z⁻¹ = (r z)⁻¹ := by
  have := mt (hr.ker z m).2 n
  rw [valuation_lt_one_iff_zero_or_inv_not_mem, not_or, not_not] at this
  exact ⟨this.2, eq_inv_of_mul_eq_one_left (by rw [← hr.mul _ this.2 _ m, inv_mul_cancel₀ this.1]; exact map_one (residueRingHom hr))⟩
def residueSubfield₂ (S : Subfield Ω) : Subfield Ω₀ := { (S.toSubring.comap R.subtype).map (residueRingHom hr) with
  inv_mem' := by
    rintro _ ⟨z, m, rfl⟩
    by_cases n : r z = 0
    · exact ⟨z, m, by rw [show residueRingHom hr z = 0 from n, inv_zero]⟩
    · exact ⟨⟨_, (inv_mem_and_residue_inv hr z.2 n).1⟩, S.inv_mem m, (inv_mem_and_residue_inv hr z.2 n).2⟩ }
variable {K K₀ : Type} [Field K] [Field K₀] [Algebra K Ω] [Algebra K₀ Ω₀] [IsAlgClosed K] [IsAlgClosed K₀] {O : ValuationSubring K} {π : K → K₀} {t : Ω}
theorem mem_adjoin_iff_mem_residueSubfield_gaussPoint (hπ : NodalCurveReduction.IsResidueMap₂ O π) (G : LiesOverGaussPoint O t R) (c : ∀ a ∈ O, r (algebraMap K Ω a) = algebraMap K₀ Ω₀ (π a)) (y : Ω₀) : y ∈ K₀⟮r t⟯ ↔ y ∈ residueSubfield₂ hr K⟮t⟯.toSubfield := by
  have tR : t ∈ R := (R.valuation_le_one_iff _).1 (gauss_valuation_gen_eq_one G).le
  constructor
  · refine fun m => (adjoin_simple_le_iff (K := (residueSubfield₂ hr K⟮t⟯.toSubfield).toIntermediateField fun b => ?_)).2 ⟨⟨t, tR⟩, mem_adjoin_simple_self K t, rfl⟩ m
    obtain ⟨a, ha, rfl⟩ := hπ.sur b
    exact ⟨⟨_, (G.1 a).2 ha⟩, K⟮t⟯.algebraMap_mem a, c a ha⟩
  rintro ⟨z, m, rfl⟩
  obtain ⟨f, g, e⟩ := (mem_adjoin_simple_iff K z.1).1 m
  obtain ⟨a, A, e1, n1⟩ := exists_aeval_eq_mul_integralPolyEval (residueRingHom hπ) t f
  obtain ⟨b, B, e2, n2⟩ := exists_aeval_eq_mul_integralPolyEval (residueRingHom hπ) t g
  have v1 := valuation_integralPolyEval_eq_one hπ G n1
  have v2 := valuation_integralPolyEval_eq_one hπ G n2
  have k : ∀ A, integralPolyEval O t A ∈ R ∧ r (integralPolyEval O t A) ∈ K₀⟮r t⟯ := fun A => by
    obtain ⟨w, a, b⟩ := integralPolyEval_mem_subring ((K₀⟮r t⟯.toSubfield.toSubring.comap (residueRingHom hr)).map R.subtype)
      (fun a ha => ⟨⟨_, (G.1 a).2 ha⟩, show r (algebraMap K Ω a) ∈ K₀⟮r t⟯ from c a ha ▸ IntermediateField.algebraMap_mem _ _, rfl⟩) ⟨⟨t, tR⟩, mem_adjoin_simple_self K₀ _, rfl⟩ A
    exact b ▸ ⟨w.2, a⟩
  rw [e1, e2, mul_div_mul_comm, ← map_div₀, div_eq_mul_inv (integralPolyEval O t A)] at e
  have o : algebraMap K Ω (a / b) ∈ R := by
    have := (R.valuation_le_one_iff _).2 z.2
    rwa [e, map_mul, map_mul, map_inv₀, v1, v2, inv_one, mul_one, mul_one, R.valuation_le_one_iff] at this
  obtain ⟨i1, i2⟩ := inv_mem_and_residue_inv hr (k B).1 fun n => ((hr.ker _ (k B).1).1 n).ne v2
  show r z ∈ _
  rw [e, hr.mul _ o _ (mul_mem (k A).1 i1), hr.mul _ (k A).1 _ i1, i2, c _ ((G.1 _).1 o)]
  exact mul_mem (IntermediateField.algebraMap_mem _ _) (mul_mem (k A).2 (inv_mem (k B).2))
end
theorem mem_geometricGroup_of_isAlgClosed₂ {K Ω : Type} [Field K] [IsAlgClosed K] [Field Ω] [Algebra K Ω] {L : IntermediateField K Ω} (s : Ω ≃ₐ[L] Ω) : s ∈ Ge L := (_root_.mem_fixingSubgroup_iff _).2 fun x m => by
  obtain ⟨c, rfl⟩ := minpoly.mem_range_of_degree_eq_one K x (IsAlgClosed.degree_eq_one_of_irreducible K (minpoly.irreducible (IsAlgebraic.isIntegral m)))
  exact s.commutes (algebraMap K L c)
theorem g4_of (pg : NormalClosedSubgroupCover) (fr : PuncturedLineFreeProP) (g2 : G2) (g3 : G3) : G4 := by
  intro p _ K Ω _ _ _ _ _ t B p2 ne tr al p' _ K₀ Ω₀ _ _ _ _ _ t₀ B₀ p2' ne' tr' al' O π e ac ac' hπ bO bj bn R r G hr rt c
  have s3 := g3 p K Ω t B p2 ne tr al p' K₀ Ω₀ t₀ B₀ p2' ne' tr' al' O π e ac ac' hπ bO bj bn R r G hr rt c
  obtain ⟨u1, u2⟩ := g2 p K Ω t B p2 ne tr al p' K₀ Ω₀ t₀ B₀ p2' ne' tr' al' O π e ac ac' hπ bO bj bn R G
  subst e rt
  obtain ⟨-, cl, -⟩ := pg p K Ω t B p2 ne tr al (pb B) (monic_prod_X_sub_C _ _).ne_zero
  obtain ⟨a, f⟩ := fr p K Ω t B p2 ne tr al
  obtain ⟨a₀, f₀⟩ := fr p K₀ Ω₀ _ B₀ p2 ne' tr' al'
  have : CharZero K⟮t⟯ := charZero_of_injective_algebraMap (algebraMap K _).injective
  have : CharZero K₀⟮r t⟯ := charZero_of_injective_algebraMap (algebraMap K₀ _).injective
  have : IsAlgClosure K⟮t⟯ Ω := ⟨inferInstance, al⟩
  have : IsAlgClosure K₀⟮r t⟯ Ω₀ := ⟨inferInstance, al'⟩
  have : IsGalois K⟮t⟯ Ω := {}
  have : IsGalois K₀⟮r t⟯ Ω₀ := {}
  have sρ : Function.Surjective (residueRingHom hr) := fun y => let ⟨z, m, e⟩ := hr.sur y; ⟨⟨z, m⟩, e⟩
  have h : ∀ y, (∃ a, algebraMap K₀⟮r t⟯ Ω₀ a = y) ↔ ∃ z : R, (∃ a, algebraMap K⟮t⟯ Ω a = z) ∧ residueRingHom hr z = y := fun y =>
    ⟨fun ⟨a, e⟩ => let ⟨z, m, k⟩ := (mem_adjoin_iff_mem_residueSubfield_gaussPoint hr hπ G c a).1 a.2; ⟨z, ⟨⟨z, m⟩, rfl⟩, k.trans e⟩, fun ⟨z, ⟨a, e⟩, k⟩ => ⟨⟨y, (mem_adjoin_iff_mem_residueSubfield_gaussPoint hr hπ G c y).2 ⟨z, show z.1 ∈ K⟮t⟯ from e ▸ a.2, k⟩⟩, rfl⟩⟩
  let D : Subgroup (Ω ≃ₐ[K⟮t⟯] Ω) :=
    { carrier := {s | ∀ z, s z ∈ R ↔ z ∈ R}
      one_mem' := fun _ => Iff.rfl
      mul_mem' := fun ha hb z => (ha _).trans (hb z)
      inv_mem' := fun {a} ha z => (ha _).symm.trans (by simp [AlgEquiv.aut_inv]) }
  have : CompactSpace D := isCompact_iff_compactSpace.1 (IsClosed.isCompact (by
    change IsClosed {s : Ω ≃ₐ[K⟮t⟯] Ω | ∀ z, s z ∈ R ↔ z ∈ R}
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun z => (HigherDimensionalSources.isClopen_apply_mem z {w | w ∈ R ↔ z ∈ R}).isClosed))
  choose q' hq using fun s : D => HigherDimensionalSources.exists_residue_algEquiv_of_stabilizes sρ (fun a => (h _).1 ⟨a, rfl⟩) s.1 s.2
  let q : D →* (Ω₀ ≃ₐ[K₀⟮r t⟯] Ω₀) := MonoidHom.mk' q' fun s u => by
    ext y
    obtain ⟨z, rfl⟩ := sρ y
    rw [AlgEquiv.mul_apply, ← hq u z ⟨_, (u.2 z).2 z.2⟩ rfl, ← hq (s * u) z ⟨_, ((s * u).2 z).2 z.2⟩ rfl]
    exact hq s _ _ rfl
  have sq : Function.Surjective q := fun σ => by
    obtain ⟨g, hg, H⟩ := (HigherDimensionalSources.residue_automorphism_lifts_decomposition sρ h).2 σ
    refine ⟨⟨g, hg⟩, AlgEquiv.ext fun y => ?_⟩
    obtain ⟨z, z', rfl, a, b⟩ := H y
    exact (hq ⟨g, hg⟩ z z' a).symm.trans b
  let M := fixedField (PuncturedLineProPKernel p t (pb B))
  have mM : ∀ z, z ∈ M ↔ z ∈ ProPTowerField p t (pb B) := mem_fixedField_iff _
  have fM : ∀ s : Ω ≃ₐ[K⟮t⟯] Ω, (∀ z ∈ M, s z = z) → s ∈ PuncturedLineProPKernel p t (pb B) := fun s k =>
    (InfiniteGalois.fixingSubgroup_fixedField ⟨_, cl⟩).le ((IntermediateField.mem_fixingSubgroup_iff _ _).2 k)
  have ine : ∀ d : D, (∀ z ∈ ProPTowerField p t (pb B), z ∈ R → q d (r z) = r z) → d.1 ∈ PuncturedLineProPKernel p t (pb B) := fun d k => fM _ fun z m => u2 d (fun z m n =>
    (residue_eq_iff_valuation_sub_lt_one₃ hr ((d.2 z).2 n) n).1 ((hq d ⟨z, n⟩ ⟨_, (d.2 z).2 n⟩ rfl).trans (k z m n))) z ((mM z).1 m)
  have : CompactSpace (Ge K₀⟮r t⟯) := isCompact_iff_compactSpace.1 (by convert isCompact_univ (X := Ω₀ ≃ₐ[K₀⟮r t⟯] Ω₀); exact Set.eq_univ_of_forall mem_geometricGroup_of_isAlgClosed₂)
  have key : ∀ d : D, d.1 ∈ PuncturedLineProPKernel p t (pb B) → q d ∈ PuncturedLineProPKernel p (r t) (pb B₀) := fun d m => ⟨⟨_, mem_geometricGroup_of_isAlgClosed₂ _⟩, Subgroup.mem_sInf.2 fun U hU => by
    obtain ⟨n, o, ⟨k, ix⟩, -⟩ := id hU
    have := U.quotient_finite_of_isOpen o
    have pP : IsPGroup p (_ ⧸ U) := IsPGroup.of_card ix
    refine (QuotientGroup.eq_one_iff _).1 (hopf_hom_apply_eq_one_of_counting_maps_finite (D.subtype.codRestrict _ fun d => mem_geometricGroup_of_isAlgClosed₂ d.1) (q.codRestrict _ fun d => mem_geometricGroup_of_isAlgClosed₂ (q d)) (continuous_subtype_val.subtype_mk _)
      ((HigherDimensionalSources.continuous_decomposition_to_residue sρ D q hq).subtype_mk _) (fun σ => (sq σ.1).imp fun _ => Subtype.ext) (fun g => ?_) (fun d k => ine d fun z a b => s3 ⟨z, ⟨a, b⟩, rfl⟩ _ k) bj.equiv (f _ pP) (f₀ _ pP)
      (QuotientGroup.mk' U) ((IsLocallyConstant.iff_exists_open _).2 fun x => ⟨(x⁻¹ * ·) ⁻¹' U, o.preimage (by fun_prop), by simp, fun y a => (QuotientGroup.eq.2 a).symm⟩)
      (fun x ⟨y, a, b⟩ => (QuotientGroup.eq_one_iff _).2 (Subtype.ext b ▸ Subgroup.mem_sInf.1 a U hU)) d m)
    have gs : LiesOverGaussPoint O t (R.comap (g.1 : Ω →+* Ω)) := (gs_map_iff (e := (g.1 : Ω →+* Ω)) (fun _ => Iff.rfl) (fun a => g.1.commutes (algebraMap K _ a)) O t).1 (by
      rwa [show (g.1 : Ω →+* Ω) t = t from g.1.commutes (AdjoinSimple.gen K t)])
    obtain ⟨s, hs⟩ := FinitelyGeneratedFields.exists_algEquiv_conj_valuationSubring_of_comap_eq₂ (F := M) R (R.comap (g.1 : Ω →+* Ω)) (SetLike.ext fun z : M => u1 _ gs z ((mM z).1 z.2))
    exact ⟨⟨g.1 * s.restrictScalars K⟮t⟯, fun z => hs z⟩, (⟨s.restrictScalars K⟮t⟯, mem_geometricGroup_of_isAlgClosed₂ _⟩ : Ge K⟮t⟯)⁻¹, inv_mem (fM _ fun z m => s.commutes ⟨z, m⟩), Subtype.ext (mul_inv_cancel_right _ _).symm⟩, rfl⟩
  refine s3.antisymm fun y m => ?_
  let F : IntermediateField K₀⟮r t⟯ Ω₀ := (residueSubfield₂ hr (M.restrictScalars K).toSubfield).toIntermediateField fun a => let ⟨z, ⟨b, e⟩, k⟩ := (h _).1 ⟨a, rfl⟩; ⟨z, show z.1 ∈ M from e ▸ M.algebraMap_mem b, k⟩
  obtain ⟨z, a, b⟩ : y ∈ F := (InfiniteGalois.fixedField_fixingSubgroup F).le ((mem_fixedField_iff _ _).2 (sq.forall.2 fun d k => m _ (key d (ine d fun z a b =>
    (IntermediateField.mem_fixingSubgroup_iff _ _).1 k _ ⟨⟨z, b⟩, (mM z).2 a, rfl⟩))))
  exact ⟨z, ⟨(mM z).1 a, z.2⟩, b⟩
end ProPGrothendieck.ForallProSigmaSurfaceQuotients
