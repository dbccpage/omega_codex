import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Birational.RankOneValuationStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.BigImage.GaloisTowers.Basic
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.SubPadicFields.AlgebraicNumbersDense

noncomputable section
namespace ProPGrothendieck.Birational₂
open IntermediateField Polynomial

theorem isGalois_fixedField_map_of_normal {F Ω Γ : Type} [Field F] [Field Ω] [Algebra F Ω] [IsGalois F Ω] [Group Γ] (r : Γ →* Ω ≃ₐ[F] Ω) (B : Subgroup Γ)
    (h : fixedField r.range = ⊥) : (B.index ≠ 0 → FiniteDimensional F (fixedField (B.map r))) ∧ (B.Normal → IsGalois F (fixedField (B.map r))) := by
  have d : DenseRange r := by
    have e := InfiniteGalois.fixingSubgroup_fixedField ⟨r.range.topologicalClosure, r.range.isClosed_topologicalClosure⟩
    have e' : fixedField r.range.topologicalClosure = ⊥ := eq_bot_iff.2 fun z hz => h ▸ fun g => hz ⟨g.1, r.range.le_topologicalClosure g.2⟩
    simp only [e', fixingSubgroup_bot] at e
    intro g
    have : g ∈ r.range.topologicalClosure := e ▸ Subgroup.mem_top g
    exact this
  refine ⟨fun i => ?_, fun nm => ?_⟩
  · have : Finite (Γ ⧸ B) := Subgroup.index_ne_zero_iff_finite.1 i
    set H := (fixedField (B.map r)).fixingSubgroup
    have c : IsClosed (H : Set (Ω ≃ₐ[F] Ω)) := InfiniteGalois.fixingSubgroup_isClosed _
    have : Finite ((Ω ≃ₐ[F] Ω) ⧸ H) := by
      refine .of_surjective (fun c : Γ ⧸ B => (r c.out : _ ⧸ H)) fun q => ?_
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
      have : g ∈ ⋃ c : Γ ⧸ B, (fun g => (r c.out)⁻¹ * g) ⁻¹' (H : Set _) := by
        refine d.induction_on g (isClosed_iUnion_of_finite fun _ => c.preimage (continuous_const_mul _)) fun a => Set.mem_iUnion.2 ⟨a, ?_⟩
        refine (le_iff_le _ _).1 le_rfl ⟨_, QuotientGroup.eq.1 (QuotientGroup.out_eq' (a : Γ ⧸ B)), by simp⟩
      obtain ⟨c, hc⟩ := Set.mem_iUnion.1 this
      exact ⟨c, QuotientGroup.eq.2 hc⟩
    have := Subgroup.finiteIndex_of_finite_quotient (H := H)
    exact (InfiniteGalois.isOpen_iff_finite _).1 (H.isOpen_of_isClosed_of_finiteIndex c)
  · have : Normal F (fixedField (B.map r)) := by
      refine normal_iff_forall_map_le'.2 ?_
      rintro σ _ ⟨x, hx, rfl⟩ ⟨_, b, hb, rfl⟩
      obtain ⟨a, ha⟩ := d.exists_mem_open ((stabilizer_isOpen_of_isIntegral (K := F) x).preimage (continuous_const_mul σ⁻¹)) ⟨σ, by simp⟩
      have e : σ x = r a x := by
        have : σ.symm (r a x) = x := ha
        exact (σ.symm_apply_eq.1 this).symm
      have := hx ⟨_, _, nm.conj_mem' b hb a, rfl⟩
      show r b (σ x) = σ x
      rw [e]
      simpa [Subgroup.smul_def, AlgEquiv.symm_apply_eq] using this
    exact {}

variable {p : ℕ} [Fact p.Prime]
theorem gt_of_surjective {n : ℕ} {L M : Type} [Field L] [Field M] (φ : L →+* M) (s : Function.Surjective φ) (h : HyperbolicCurves.IsGaloisTowerOverSubPadic p n L) : HyperbolicCurves.IsGaloisTowerOverSubPadic p n M := by
  let := φ.toAlgebra
  have : Module.Finite L M := .of_surjective (Algebra.linearMap L M) s
  exact HyperbolicCurves.gt_of_fg_extension n L M h (fg_top _ _)

variable {k : Type} [Field k] [Algebra ℚ_[p] k] [IsAlgClosure ℚ_[p] k]
theorem eq_one_of_fixes_algebraic (g : k ≃ₐ[ℚ_[p]] k) (h : FixesAlgebraicNumbers g) : g = 1 := by
  have : CharZero k := charZero_of_injective_algebraMap (algebraMap ℚ_[p] k).injective
  have : IsAlgClosed k := IsAlgClosure.isAlgClosed ℚ_[p]
  let K := fixedField (Subgroup.zpowers g)
  have c : IsAlgClosed K := by
    by_contra c
    obtain ⟨f, f0, f1⟩ := (HyperbolicCurves.nonclosedMissesAlgebraic_holds p K c).2 inferInstance
    refine f1 (.of_splits_map (algebraMap K k) (IsAlgClosed.splits _) fun a ha => ⟨⟨a, fun u => ?_⟩, rfl⟩)
    have e : (f.map (Int.castRingHom K)).map (algebraMap K k) = f.map (algebraMap ℤ k) := by rw [Polynomial.map_map]; rfl
    rw [e] at ha
    have : g ∈ MulAction.stabilizer _ a := h a ⟨f, by rintro rfl; simp at f0, by simpa using (mem_aroots.1 ha).2⟩
    exact Subgroup.zpowers_le.2 this u.2
  ext a
  obtain ⟨b, rfl⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := K)).2 a
  exact b.2 ⟨g, Subgroup.mem_zpowers g⟩

theorem fixedField_gt : ∀ (n : ℕ) (B : Subgroup (k ≃ₐ[ℚ_[p]] k)), IsSubnormalUpToFiniteIndex n B → ∀ M : Subfield k, (∀ z, z ∈ M ↔ IsAlgebraic ℤ z ∧ ∀ g ∈ B, g z = z) → HyperbolicCurves.IsGaloisTowerOverSubPadic p n M
  | 0, B, h, M, hM => by
    have : IsGalois ℚ_[p] k := {}
    obtain rfl : B = ⊤ := h
    exact ⟨(⊥ : IntermediateField ℚ_[p] k), _, _, fg_top _ _, ⟨M.subtype.codRestrict _ fun z =>
      (InfiniteGalois.mem_bot_iff_fixed _).2 fun g => ((hM z).1 z.2).2 g trivial⟩⟩
  | n + 1, B, ⟨_, A, le, h, s⟩, M, hM => by
    have : CharZero k := charZero_of_injective_algebraMap (algebraMap ℚ_[p] k).injective
    have : IsAlgClosed k := IsAlgClosure.isAlgClosed ℚ_[p]
    obtain ⟨F, hF⟩ : ∃ F : Subfield k, ∀ z, z ∈ F ↔ IsAlgebraic ℤ z ∧ ∀ g ∈ A, g z = z :=
      ⟨(algebraicClosure ℚ k).toSubfield ⊓ (fixedField A).toSubfield, fun z => and_congr
        (mem_algebraicClosure_iff.trans (IsFractionRing.isAlgebraic_iff ℤ ℚ k).symm) (mem_fixedField_iff _ _)⟩
    have t := fixedField_gt n A s F hF
    have : Algebra.IsAlgebraic ℤ F := ⟨fun z => (isAlgebraic_algebraMap_iff (algebraMap F k).injective).1 ((hF z).1 z.2).1⟩
    let Ω := algebraicClosure F k
    have hΩ : ∀ z, z ∈ Ω ↔ IsAlgebraic ℤ z := fun z => mem_algebraicClosure_iff.trans
      ⟨fun a => a.restrictScalars ℤ, fun a => a.extendScalars (algebraMap ℤ F).injective_int⟩
    have : IsGalois F Ω := {}
    let r0 : A →* k ≃ₐ[F] k := MonoidHom.mk' (fun g => ⟨g.1.toRingEquiv, map_mul _, map_add _, fun z => ((hF z).1 z.2).2 _ g.2⟩) fun _ _ => rfl
    let r := (AlgEquiv.restrictNormalHom Ω).comp r0
    have hr : ∀ g z, r g z = z ↔ g.1 z = z := fun g z => by
      rw [Subtype.ext_iff]; exact Eq.congr_left (AlgEquiv.restrictNormalHom_apply Ω (r0 g) z)
    have st := isGalois_fixedField_map_of_normal r (B.subgroupOf A) (eq_bot_iff.2 fun z hz =>
      ⟨⟨z, (hF _).2 ⟨(hΩ _).1 z.2, fun g hg => (hr ⟨g, hg⟩ z).1 (hz ⟨_, _, rfl⟩)⟩⟩, rfl⟩)
    set L := fixedField ((B.subgroupOf A).map r)
    refine gt_of_surjective (((algebraMap Ω k).comp (algebraMap L Ω)).codRestrict M fun z =>
      (hM _).2 ⟨(hΩ _).1 z.1.2, fun g hg => (hr ⟨g, le hg⟩ z).1 (z.2 ⟨_, _, hg, rfl⟩)⟩) (fun z => ⟨⟨⟨z, (hΩ _).2 ((hM z).1 z.2).1⟩, ?_⟩, rfl⟩) ?_
    · rintro ⟨_, g, hg, rfl⟩
      exact (hr g _).2 (((hM z).1 z.2).2 _ hg)
    · rcases h with h | h
      · have := st.1 h
        exact ⟨L, _, _, inferInstance, HyperbolicCurves.gt_of_fg_extension n F L t (fg_top _ _)⟩
      · exact ⟨F, _, _, st.2 h, t⟩

theorem auxiliary_statement_holds₅ : FaithfulOnAlgebraicNumbersTower := by
  intro p _ k _ _ _ n B s b
  have : CharZero k := charZero_of_injective_algebraMap (algebraMap ℚ_[p] k).injective
  refine ⟨eq_one_of_fixes_algebraic, fun M hM => ⟨fixedField_gt n B s M hM, fun c => b (eq_bot_iff.2 fun g hg => eq_one_of_fixes_algebraic g fun z hz => ?_)⟩⟩
  obtain ⟨y, rfl⟩ := HyperbolicCurves.mem_range_of_not_missesAlgebraicNumber (fun ⟨_, _, h⟩ => h (IsAlgClosed.splits _)) M.subtype ((IsFractionRing.isAlgebraic_iff ℤ ℚ k).1 hz)
  exact ((hM y).1 y.2).2 g hg
end ProPGrothendieck.Birational₂
