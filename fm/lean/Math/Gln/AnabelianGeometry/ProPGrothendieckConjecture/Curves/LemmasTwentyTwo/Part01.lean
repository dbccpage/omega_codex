import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyTwo.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part07.Part01

noncomputable section
namespace ProPGrothendieck.CurveTowers.M
open Filter Topology IntermediateField ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SurfaceActionLimitTower.C ProPGrothendieck.CurveTowers.G Module
open AbsoluteGrothendieck.L0 (Qb)
theorem v_ci (en : CurveOfCurveAtOnePlace) (fr : TowerFrameLemma) (ob : V.HyperellipticOrbitLemma) (lc : LC) : V.ForAllHyperellipticCurves fun _ f m c => f → m → c := by
  intro p _ Y T v D x a1 a2 a3 a4 a5 K κ E _ _ _ _ _ _ _ _ _ _ N ι j π jc ji pc ps pk md ln oy ch mt
  classical
  obtain ⟨Ω, _, _, _, _, _, _⟩ : ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra T.KK Ω) (_ : Algebra (Qb p) Ω), IsScalarTower (Qb p) T.KK Ω ∧ IsAlgClosed Ω ∧ Algebra.IsAlgebraic T.KK Ω :=
    ⟨AlgebraicClosure T.KK, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance⟩
  have : IsAlgClosure T.KK Ω := ⟨inferInstance, inferInstance⟩
  obtain ⟨⟨B, hB⟩, hN, nm⟩ := id md
  let ε := IsScalarTower.toAlgHom (Qb p) T.KK Ω
  have bN : ∀ z ∈ B, z ∈ N := fun z o => hB.ge (Subfield.subset_closure (.inl o))
  have cN : ∀ c : ℚ_[p], algebraMap (Qb p) T.KK (algebraMap _ _ c) ∈ N := fun c => hB.ge (Subfield.subset_closure (.inr ⟨c, rfl⟩))
  have e : adjoin (Qb p) (B : Set T.KK) = fx _ T.af ⊤ := hN ▸ le_antisymm (adjoin.mono _ _ _ bN) (adjoin_le_iff.2 (hB.le.trans ((Subfield.closure_le (t := (adjoin (Qb p) (B : Set T.KK)).toSubfield)).2
    (Set.union_subset (subset_adjoin _ _) (by rintro _ ⟨c, rfl⟩; exact IntermediateField.algebraMap_mem _ _))) :))
  have hM : ∀ y, y ∈ adjoin (Qb p) (B.image ε : Set Ω) ↔ ∃ z, ε z = y ∧ ∀ q, T.af q z = z := fun y => by
    rw [Finset.coe_image, ← adjoin_map, e, IntermediateField.mem_map]
    exact exists_congr fun z => and_comm.trans (and_congr_right fun _ => tower_mem_fixedField_top_iff T z)
  obtain ⟨h, gh, he, hf⟩ := ci_tw Y T a1 Ω _ hM
  replace he : ∀ s z, ε (T.af (h s) z) = s.1 (ε z) := he
  have xr : ∀ (γ : RingAut Ω) (τ : RingAut T.KK) (R : Y.Q → Y.Q → Prop), (∀ z, γ (ε z) = ε (τ z)) → (∀ d, ∃ d', R d d' ∧ ∀ z, τ (T.af d z) = T.af d' (τ z)) → ActsByRelation h γ R := fun γ τ R a b u => by
    obtain ⟨d, r, b⟩ := b (h u)
    let s : RingAut Ω := γ * u.1.toRingEquiv * γ⁻¹
    have s1 : ∀ z, s (γ z) = γ (u.1 z) := fun z => congrArg (fun x => γ (u.1 x)) (γ.symm_apply_apply z)
    have s2 : ∀ z, s (ε z) = ε (T.af d z) := τ.surjective.forall.2 fun z => by rw [← a, s1, ← he, a, b]
    let w : Ge (adjoin (Qb p) (B.image ε : Set Ω)) := ⟨.ofRingEquiv (f := s) fun z => by
      obtain ⟨y, y1, y2⟩ := (hM z).1 z.2
      exact (congrArg s y1).symm.trans ((s2 y).trans ((congrArg ε (y2 d)).trans y1)), AbsoluteGenusZero.algEquiv_mem_geometricGroup _⟩
    exact ⟨w, s1, T.inj (RingEquiv.ext fun z => ε.injective ((s2 z).symm.trans (he w z).symm)) ▸ r⟩
  have lo : ∀ γ : RingAut Ω, (∀ z ∈ B.image ε, γ z = z) → (∀ c : ℚ_[p], γ (algebraMap (Qb p) Ω (algebraMap _ _ c)) = algebraMap (Qb p) Ω (algebraMap _ _ c)) → ∃ e, ringAutActsAs ι h j π γ e := fun γ a b => by
    let s : Ω ≃ₐ[N] Ω := .ofRingEquiv (f := γ) fun z => (hB.le.trans ((Subfield.closure_le (t := RingHom.eqLocusField ((γ : Ω →+* Ω).comp ε.toRingHom) ε.toRingHom)).2
      (Set.union_subset (fun z o => a _ (Finset.mem_image_of_mem _ o)) (by rintro _ ⟨c, rfl⟩; exact (congrArg γ (ε.commutes _)).trans ((b c).trans (ε.commutes _).symm))))) z.2
    have r : ∀ z, γ (ε z) = ε (s.restrictNormal T.KK z) := fun z => (s.restrictNormal_commutes T.KK z).symm
    obtain ⟨e, e1, e2⟩ := ln (s.restrictNormal T.KK)
    obtain ⟨g, hg⟩ := ci_cst γ b
    refine ⟨e, ⟨g, hg, fun y => (algebraMap _ Ω).injective (by rw [← hg, ← ε.commutes, ← ε.commutes, r, e1])⟩, xr γ (s.restrictNormal T.KK).toRingEquiv _ r fun d => ?_⟩
    obtain ⟨d', o⟩ := pk.le (π.normal_ker.conj_mem _ (pk.ge ⟨d, rfl⟩) e)
    exact ⟨d', o, e2 d d' o⟩
  obtain ⟨t, rt, tk, -⟩ := (fr p Y T v D x a1 a2 a3 a4 a5 oy).2.2 ⊤ fun q => ⟨q, trivial, fun a _ => by simp⟩
  refine en p Y.g K κ Ω Y.Q E _ ι h j π Y.a Y.b Y.odd Y.sf gh jc ji pc ps pk ⟨_, lo⟩ t rt fun S o => ?_
  obtain ⟨O, le, l₀, n, c, bl⟩ := ob p Y T v D x a1 a2 a3 a4 a5 N md oy ch S fun q => let ⟨s, a, b⟩ := o.ge ⟨q, rfl⟩; ⟨s, a, tk.le (t.eq_iff.1 b.symm)⟩
  refine ⟨O, le, l₀, n, c, fun l hl d => (bl l hl d).mono fun m ⟨θ, ψ, t1, t2, d, m', pr, pq, tc⟩ => ⟨θ, ψ, t1, t2, ?_⟩⟩
  obtain ⟨u, hu⟩ := gh.2.2.1 d
  refine rigid_character_of_hasConjugateTails lc gh jc ji pc pk lo mt O ψ (isOpen_ker_of_eq_primitiveRoot_pow_appr hl t1 t2) u d hu pr (DFunLike.congr_fun pq) ((fx _ T.af (ψ.ker.map O.toSubgroup.subtype)).map ε) (fun z => ⟨?_, fun a => ?_⟩)
    fun Γ a => hasConjugateTails_map ε (fun τ b => ?_) (fun _ => IntermediateField.mem_map _) (fun z => hu ▸ (he u z).symm) tc
  · rintro ⟨z, a, rfl⟩ s b
    exact (he s z).symm.trans (congrArg ε ((tower_mem_fixedField_iff T _ z).1 a _ b))
  · obtain ⟨z, rfl⟩ := hf z fun s b => a s (b ▸ one_mem _)
    exact ⟨z, (tower_mem_fixedField_iff T _ z).2 (gh.2.2.1.forall.2 fun s b => ε.injective ((he s z).trans (a s b))), rfl⟩
  · obtain ⟨b, c⟩ := b
    have r : ∀ z, IsAlgClosure.equivOfEquiv Ω Ω τ (ε z) = ε (τ z) := IsAlgClosure.equivOfEquiv_algebraMap Ω Ω τ
    refine ⟨_, a _ (Finset.forall_mem_image.2 fun z o => by rw [r, b z (bN z o)]) (fun c => by rw [← ε.commutes, r, b _ (cN c)])
      (fun z o => by rw [← ε.commutes, r, ci_mu Y T a1 τ (fun c => b _ (cN c)) c o]) (xr _ τ _ r fun d => ⟨d, rfl, DFunLike.congr_fun (c d).eq⟩), r⟩
theorem two_tower_curve_statement : V.OfH := fun en fr ob lc cn p _ Y T v D x a1 a2 a3 a4 a5 K κ E _ _ _ _ _ _ _ _ _ _ N ι j π b1 b2 b3 b4 b5 b6 b7 b8 f =>
  ⟨cn p Y T v D x a1 a2 a3 a4 a5 K κ E N ι j π b1 b2 b3 b4 b5 b6 b7 b8, v_ci en fr ob lc p Y T v D x a1 a2 a3 a4 a5 K κ E N ι j π b1 b2 b3 b4 b5 b6 b7 b8 f⟩
end ProPGrothendieck.CurveTowers.M
