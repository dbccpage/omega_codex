import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.Statements.SurfaceGroup
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupTowers.Inertia
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HomologyCharacter.AxSenTate.Main

noncomputable section
namespace ProPGrothendieck.SurfaceActionWeightCriterion
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions IntermediateField ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles Filter
open scoped Pointwise Matrix
section
variable {C V E : Type} [Field C] [AddCommGroup V] [Module C V] (F : Filter E) (T : E → V →+ V) (σ : E → C → C)
theorem eventually_mem_span_of_semilinear (hT : ∀ e c v, T e (c • v) = σ e c • T e v) {s : Set V} (h : ∀ v ∈ s, ∀ᶠ e in F, T e v ∈ Submodule.span C s) :
    ∀ z ∈ Submodule.span C s, ∀ᶠ e in F, T e z ∈ Submodule.span C s := by
  intro z hz
  induction hz using Submodule.span_induction with
  | mem x hx => exact h x hx
  | zero => exact .of_forall fun e => by simp
  | add x y _ _ a b => filter_upwards [a, b] with e a b; rw [map_add]; exact add_mem a b
  | smul c x _ a => filter_upwards [a] with e a; rw [hT]; exact Submodule.smul_mem _ _ a
theorem eq_zero_of_mem_span_fixed_of_mem_span_twisted (χ : E → C) (hT : ∀ e c v, T e (c • v) = σ e c • T e v) (h0 : ∀ c, (∀ᶠ e in F, σ e c * χ e = c) → c = 0)
    {S0 S1 : Set V} (a0 : ∀ v ∈ S0, ∀ᶠ e in F, T e v = v) (a1 : ∀ v ∈ S1, ∀ᶠ e in F, T e v = χ e • v) :
    ∀ w ∈ Submodule.span C S0, w ∈ Submodule.span C S1 → w = 0 := by
  classical
  have K : ∀ w ∈ Submodule.span C S1, (∀ᶠ e in F, T e w = w) → w = 0 := by
    intro w hw h
    obtain ⟨b, b1, b2, b3⟩ := exists_linearIndependent C S1
    rw [← b2, ← Subtype.range_coe (s := b), Finsupp.mem_span_range_iff_exists_finsupp] at hw
    obtain ⟨c, rfl⟩ := hw
    have : ∀ i ∈ c.support, c i = 0 := fun i hi => h0 _ (by
      filter_upwards [h, (eventually_all_finset c.support).2 fun j _ => a1 j.1 (b1 j.2)] with e h k
      refine sub_eq_zero.1 (linearIndependent_iff'.1 b3 c.support (fun j => σ e (c j) * χ e - c j) ?_ i hi)
      rw [Finsupp.sum, map_sum, ← sub_eq_zero, ← Finset.sum_sub_distrib] at h
      refine Eq.trans (Finset.sum_congr rfl fun j hj => ?_) h
      rw [hT, k j hj, sub_smul, mul_smul])
    exact Finset.sum_eq_zero fun i hi => by rw [this i hi]; exact zero_smul _ _
  have k1 := eventually_mem_span_of_semilinear F T σ hT (s := S1) fun v hv => (a1 v hv).mono fun e h => h ▸ Submodule.smul_mem _ _ (Submodule.subset_span hv)
  have M : ∀ s : Finset V, (s : Set V) ⊆ S0 → ∀ w ∈ Submodule.span C (s : Set V), w ∈ Submodule.span C S1 → w = 0 := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro _ w hw _; simpa using hw
    | insert x s _ ih =>
      intro hs w hw h1
      rw [Finset.coe_insert] at hs hw
      have hs' := (Set.subset_insert _ _).trans hs
      obtain ⟨a, z, hz, rfl⟩ := Submodule.mem_span_insert.1 hw
      by_cases ha : a = 0
      · subst ha; rw [zero_smul, zero_add] at h1 ⊢; exact ih hs' z hz h1
      have e1 : a • x + z = a • (x + a⁻¹ • z) := by rw [smul_add, smul_inv_smul₀ ha]
      have h2 : x + a⁻¹ • z ∈ Submodule.span C S1 := by
        have := Submodule.smul_mem _ a⁻¹ h1
        rwa [e1, inv_smul_smul₀ ha] at this
      have hz' := Submodule.smul_mem _ a⁻¹ hz
      rw [e1, K _ h2 ?_, smul_zero]
      filter_upwards [k1 _ h2, a0 x (hs (Set.mem_insert _ _)), eventually_mem_span_of_semilinear F T σ hT (s := (s : Set V))
        (fun v hv => (a0 v (hs' hv)).mono fun e h => h.symm ▸ Submodule.subset_span hv) _ hz'] with e u v t
      refine sub_eq_zero.1 (ih hs' _ ?_ (sub_mem u h2))
      rw [map_add, v, add_sub_add_left_eq_sub]
      exact sub_mem t hz'
  intro w hw
  obtain ⟨s, hs, hw⟩ := Submodule.mem_span_finite_of_mem_span hw
  exact M s hs w hw
end
section
variable {p : ℕ} [Fact p.Prime] {Y : ClosedProPSurfaceGroup p} (Z : Ac Y) (A : Subgroup Z.E)
def nearOneFilter : Filter Z.E where
  sets := {s | Z.HoldsNearOne A (· ∈ s)}
  univ_sets := ⟨⊤, fun _ _ _ => trivial⟩
  sets_of_superset := fun ⟨U, h⟩ k => ⟨U, fun e a b => k (h e a b)⟩
  inter_sets := fun ⟨U, h⟩ ⟨U', h'⟩ => ⟨U ⊓ U', fun e a b => ⟨h e a b.1, h' e a b.2⟩⟩
theorem nr_iff_eventually_nearOneFilter {R : Z.E → Prop} : Z.HoldsNearOne A R ↔ ∀ᶠ e in nearOneFilter Z A, R e := Iff.rfl
theorem isClosedEmbedding_j : Topology.IsClosedEmbedding Z.j := Z.con.1.isClosedEmbedding Z.con.2.1
theorem continuous_kappa_mulAut (e : Z.E) : Continuous (Z.κ e) := by
  rw [(isClosedEmbedding_j Z).isInducing.continuous_iff]
  have : Z.j ∘ Z.κ e = fun q => e * Z.j q * e⁻¹ := funext fun q => (Z.inn e q).1
  rw [this]
  have := Z.con.1
  fun_prop
theorem eventually_nearOneFilter_kappa_mem (O : OpenSubgroup Y.Q) : ∀ᶠ e in nearOneFilter Z A, ∀ u ∈ O, Z.κ e u ∈ O := by
  obtain ⟨W, hW, e⟩ := (isClosedEmbedding_j Z).isInducing.isOpen_iff.1 O.isOpen
  have h1 : (1 : Z.E) ∈ W := by
    have : (1 : Y.Q) ∈ Z.j ⁻¹' W := e ▸ O.one_mem
    simpa using this
  obtain ⟨U, hU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hW h1
  refine ⟨U.toOpenSubgroup, fun s _ hs u hu => ?_⟩
  have : Z.κ s u * u⁻¹ ∈ Z.j ⁻¹' W := by
    refine hU ?_
    rw [map_mul, map_inv, (Z.inn s u).1, mul_assoc s, mul_assoc s]
    exact U.toSubgroup.mul_mem hs (U.isNormal'.conj_mem _ (U.toSubgroup.inv_mem hs) _)
  rw [e] at this
  simpa using O.mul_mem this hu
theorem padicGalois_smul_zC (σ : padicAbsGaloisGroup p) (a : ℤ_[p]) : σ • zC p a = zC p a := padicAbsGalois_smul_algebraMap σ _
theorem padicGalois_smul_mul₂ (σ : padicAbsGaloisGroup p) (a b : ℂ_[p]) : σ • (a * b) = σ • a * σ • b := smul_mul' σ a b
theorem padicGalois_smul_add₂ (σ : padicAbsGaloisGroup p) (a b : ℂ_[p]) : σ • (a + b) = σ • a + σ • b := smul_add σ a b
theorem padicGalois_smul_zero (σ : padicAbsGaloisGroup p) : σ • (0 : ℂ_[p]) = 0 := smul_zero σ
theorem padicGalois_smul_pow (σ : padicAbsGaloisGroup p) (a : ℂ_[p]) (k : ℕ) : σ • (a ^ k) = (σ • a) ^ k := smul_pow' σ a k
theorem padicAbsGalois_mul_smul (σ τ : padicAbsGaloisGroup p) (a : ℂ_[p]) : (σ * τ) • a = σ • τ • a := mul_smul σ τ a
theorem padicGalois_inv_smul_smul (σ : padicAbsGaloisGroup p) (a : ℂ_[p]) : σ⁻¹ • σ • a = a := inv_smul_smul σ a
theorem padicGalois_smul_inv_smul (σ : padicAbsGaloisGroup p) (a : ℂ_[p]) : σ • σ⁻¹ • a = a := smul_inv_smul σ a
theorem tate_eq_zero_of_smul_eq_cyclotomic_mul (h : Z.Lo A) (c : ℂ_[p]) (hc : Z.HoldsNearOne A fun e => ∀ u, u = zC p (padicCyclotomicChar (Z.pr e) : ℤ_[p]ˣ) → Z.pr e • c = u * c) : c = 0 := by
  by_contra c0
  obtain ⟨U, hU⟩ := hc
  have o : IsOpen ((A ⊓ U.toSubgroup).map Z.pr : Set (padicAbsGaloisGroup p)) := by
    have : (A.map Z.pr).FiniteIndex := by
      have := Subgroup.quotient_finite_of_isOpen _ h.2.2.1
      exact Subgroup.finiteIndex_of_finite_quotient
    have : U.toSubgroup.FiniteIndex := by
      have := Subgroup.quotient_finite_of_isOpen _ U.isOpen
      exact Subgroup.finiteIndex_of_finite_quotient
    have : ((A ⊓ U.toSubgroup).map Z.pr).FiniteIndex := ⟨by
      rw [← Subgroup.relIndex_mul_index (Subgroup.map_mono inf_le_left)]
      refine mul_ne_zero ?_ Subgroup.FiniteIndex.index_ne_zero
      rw [← Subgroup.relIndex_comap]
      refine fun z => (?_ : _ ≠ 0) (Subgroup.relIndex_eq_zero_of_le_left (Subgroup.le_comap_map _ _) z)
      rw [Subgroup.inf_relIndex_left]
      exact Subgroup.FiniteIndex.index_ne_zero⟩
    refine Subgroup.isOpen_of_isClosed_of_finiteIndex _ ?_
    rw [Subgroup.coe_map]
    exact ((h.1.inter U.isClosed).isCompact.image Z.con.2.2).isClosed
  obtain ⟨G, g1, -, g2⟩ := CharacterOnH2FromWeights.Adm.adm_main (p := p) Y.odd (((A ⊓ U.toSubgroup).map Z.pr).subgroupOf _) (fun σ => (padicCyclotomicChar σ.1 : ℤ_[p]ˣ)) c
    (o.preimage continuous_subtype_val) c0 (by
      rintro σ ⟨e, he, k⟩
      have := hU e he.1 he.2 _ rfl
      rw [k] at this
      exact this)
  obtain ⟨W, hW, e⟩ := isOpen_induced_iff.1 g1
  have h1 : (1 : padicInertiaSubgroup p) ∈ Subtype.val ⁻¹' W := e ▸ G.one_mem
  obtain ⟨L, l1, l2⟩ := (krullTopology_mem_nhds_one_iff _ _ W).1 (hW.mem_nhds h1)
  obtain ⟨t, ht⟩ : L.FG := L.fg_of_fg_toSubalgebra (Subalgebra.fg_of_fg_toSubmodule (Module.Finite.iff_fg.1 l1))
  obtain ⟨σ, s1, s2, s3⟩ := (ine_holds_inertia (p := p)).2 t
  refine s3 (Units.ext (g2 ⟨σ, s1⟩ ?_))
  have : (⟨σ, s1⟩ : padicInertiaSubgroup p) ∈ Subtype.val ⁻¹' W := l2 (by
    have : L ≤ IntermediateField.fixedField (Subgroup.zpowers σ) := by
      rw [← ht, adjoin_le_iff]
      intro x hx
      rw [SetLike.mem_coe, IntermediateField.mem_fixedField_iff]
      intro f hf
      exact (Subgroup.zpowers_le.2 (show σ ∈ MulAction.stabilizer (padicAbsGaloisGroup p) x from s2 x hx)) hf
    exact (IntermediateField.le_iff_le _ _).1 this (Subgroup.mem_zpowers σ))
  rw [e] at this
  exact this
end
theorem weightSpaceProperties_holds : WeightSpaceProperties := by
  intro p _ Y Z A h
  refine ⟨tate_eq_zero_of_smul_eq_cyclotomic_mul Z A h, fun O => ⟨?_, ?_, ?_, ?_⟩⟩
  · classical
    rintro l ⟨l0, l1⟩
    let r : Z.E → O → O := fun e u => if k : Z.κ e u ∈ O then ⟨_, k⟩ else u
    let T : Z.E → (O → ℂ_[p]) →+ (O → ℂ_[p]) := fun e => AddMonoidHom.mk' (fun v u => (Z.pr e)⁻¹ • v (r e u)) fun v w => funext fun u => smul_add _ _ _
    let R : (Y.Q → ℂ_[p]) →ₗ[ℂ_[p]] (O → ℂ_[p]) := LinearMap.funLeft _ _ Subtype.val
    have q : ∀ k (m : Y.Q → ℂ_[p]), (Z.HoldsNearOne A fun e => ∀ u ∈ O.toSubgroup, Z.κ e u ∈ O.toSubgroup ∧ m (Z.κ e u) = zC p (padicCyclotomicChar (Z.pr e) : ℤ_[p]ˣ) ^ k * Z.pr e • m u) →
        ∀ᶠ e in nearOneFilter Z A, T e (R m) = zC p (padicCyclotomicChar (Z.pr e) : ℤ_[p]ˣ) ^ k • R m := fun k m hm => ((nr_iff_eventually_nearOneFilter Z A).1 hm).mono fun e he => funext fun u => by
      obtain ⟨a, b⟩ := he u u.2
      have : r e u = ⟨_, a⟩ := dif_pos a
      show (Z.pr e)⁻¹ • m (r e u) = _ * m u
      rw [this, b, padicGalois_smul_mul₂, padicGalois_smul_pow, padicGalois_smul_zC, padicGalois_inv_smul_smul]
    have := eq_zero_of_mem_span_fixed_of_mem_span_twisted (nearOneFilter Z A) T (fun e c => (Z.pr e)⁻¹ • c) (fun e => zC p (padicCyclotomicChar (Z.pr e) : ℤ_[p]ˣ)) (fun e c v => funext fun u => smul_mul' _ _ _)
      (fun c hc => tate_eq_zero_of_smul_eq_cyclotomic_mul Z A h c ((nr_iff_eventually_nearOneFilter Z A).2 (hc.mono fun e he u hu => by
        rw [← he, padicGalois_smul_mul₂, padicGalois_smul_zC, padicGalois_smul_inv_smul, he, hu, mul_comm])))
      (by rintro _ ⟨m, hm, rfl⟩; simpa using q 0 m hm.2) (by rintro _ ⟨m, hm, rfl⟩; simpa using q 1 m hm.2) (R l)
      (Submodule.apply_mem_span_image_of_mem_span R l0) (Submodule.apply_mem_span_image_of_mem_span R l1)
    exact fun u hu => congrFun this ⟨u, hu⟩
  · intro k l hl
    refine Submodule.subset_span ⟨⟨continuousOn_const, continuousOn_const.congr hl, rfl, fun a ha b hb => ⟨by simp, ?_⟩⟩,
      (nr_iff_eventually_nearOneFilter Z A).2 ((eventually_nearOneFilter_kappa_mem Z A O).mono fun e he u hu => ⟨he u hu, ?_⟩)⟩
    · rw [hl ha, hl hb, hl (O.mul_mem ha hb)]; simp
    · rw [hl hu, hl (he u hu)]; simp [padicGalois_smul_zero]
  · intro N hN k
    refine Submodule.span_mono fun l hl => ⟨⟨continuousOn_const, hl.1.2.1.mono hN, rfl, fun a ha b hb => hl.1.2.2.2 a (hN ha) b (hN hb)⟩, (nr_iff_eventually_nearOneFilter Z A).2 ?_⟩
    filter_upwards [(nr_iff_eventually_nearOneFilter Z A).1 hl.2, eventually_nearOneFilter_kappa_mem Z A N] with e a b u hu using ⟨b u hu, (a u (hN hu)).2⟩
  · intro e k l hl
    have iv : ∀ v, Z.κ e⁻¹ (Z.κ e v) = v := fun v => by simp
    induction hl using Submodule.span_induction with
    | mem l hl =>
      obtain ⟨⟨-, c, -, m⟩, U, hU⟩ := hl
      refine Submodule.subset_span ⟨⟨continuousOn_const, ?_, rfl, ?_⟩, U.comap (MulAut.conj e⁻¹).toMonoidHom (by
        show Continuous fun x => e⁻¹ * x * e⁻¹⁻¹
        fun_prop), ?_⟩
      · refine (c.comp (continuous_kappa_mulAut Z e⁻¹).continuousOn ?_).const_smul (Z.pr e)
        rintro _ ⟨v, hv, rfl⟩
        exact (iv v).symm ▸ hv
      · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
        refine ⟨by simp, ?_⟩
        have := (m a ha b hb).2
        simp only [Pi.one_apply, one_mul] at this
        simp only [MulEquiv.coe_toMonoidHom, map_mul, iv, this, padicGalois_smul_add₂, Pi.one_apply, one_mul]
      · rintro _ ⟨a, ha, rfl⟩ hu _ ⟨v, hv, rfl⟩
        have hu' : a ∈ U := by simpa [mul_assoc] using hu
        obtain ⟨x, y⟩ := hU a ha hu' v hv
        have z : Z.κ (e * a * e⁻¹) (Z.κ e v) = Z.κ e (Z.κ a v) := by rw [map_mul, map_mul, MulAut.mul_apply, MulAut.mul_apply, iv]
        show Z.κ (e * a * e⁻¹) (Z.κ e v) ∈ _ ∧ Z.pr e • l (Z.κ e⁻¹ (Z.κ (e * a * e⁻¹) (Z.κ e v))) =
          zC p (padicCyclotomicChar (Z.pr (e * a * e⁻¹)) : ℤ_[p]ˣ) ^ k * Z.pr (e * a * e⁻¹) • Z.pr e • l (Z.κ e⁻¹ (Z.κ e v))
        rw [z, iv, iv, y, padicGalois_smul_mul₂, padicGalois_smul_pow, padicGalois_smul_zC]
        refine ⟨⟨_, x, rfl⟩, ?_⟩
        simp only [map_mul, map_inv, mul_inv_cancel_comm, padicAbsGalois_mul_smul, padicGalois_inv_smul_smul]
    | zero => convert Submodule.zero_mem _ using 1; funext u; exact padicGalois_smul_zero _
    | add x y _ _ a b => convert add_mem a b using 1; funext u; exact padicGalois_smul_add₂ _ _ _
    | smul c x _ a => convert Submodule.smul_mem _ (Z.pr e • c) a using 1; funext u; exact padicGalois_smul_mul₂ _ _ _
end ProPGrothendieck.SurfaceActionWeightCriterion
