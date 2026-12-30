import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.TateWeights
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.HomologyCharacter.AxSenTate.Main
import Gln.AnabelianGeometry.AtEveryPrime.ProPGrothendieckConjecture.SurfaceGroupActions.Statements.SurfaceGroup


noncomputable section

namespace ProPGrothendieck.SurfaceActionWeightCriterion
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions IntermediateField ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles Filter
open scoped Pointwise Matrix

section
variable {p : ℕ} [Fact p.Prime] {Y : ClosedProPSurfaceGroupAtEveryPrime p} (Z : AcAtEveryPrime Y) (A : Subgroup Z.E)

def nearOneFilterAtEveryPrime : Filter Z.E where
  sets := {s | Z.HoldsNearOne A (· ∈ s)}
  univ_sets := ⟨⊤, fun _ _ _ => trivial⟩
  sets_of_superset := fun ⟨U, h⟩ k => ⟨U, fun e a b => k (h e a b)⟩
  inter_sets := fun ⟨U, h⟩ ⟨U', h'⟩ => ⟨U ⊓ U', fun e a b => ⟨h e a b.1, h' e a b.2⟩⟩

theorem nr_iff_eventually_nearOneFilter_atEveryPrime {R : Z.E → Prop} : Z.HoldsNearOne A R ↔ ∀ᶠ e in nearOneFilterAtEveryPrime Z A, R e := Iff.rfl

theorem isClosedEmbedding_j_atEveryPrime : Topology.IsClosedEmbedding Z.j := Z.con.1.isClosedEmbedding Z.con.2.1

theorem continuous_kappa_mulAut_atEveryPrime (e : Z.E) : Continuous (Z.κ e) := by
  rw [(isClosedEmbedding_j_atEveryPrime Z).isInducing.continuous_iff]
  have : Z.j ∘ Z.κ e = fun q => e * Z.j q * e⁻¹ := funext fun q => (Z.inn e q).1
  rw [this]
  have := Z.con.1
  fun_prop

theorem eventually_nearOneFilter_kappa_mem_atEveryPrime (O : OpenSubgroup Y.Q) : ∀ᶠ e in nearOneFilterAtEveryPrime Z A, ∀ u ∈ O, Z.κ e u ∈ O := by
  obtain ⟨W, hW, e⟩ := (isClosedEmbedding_j_atEveryPrime Z).isInducing.isOpen_iff.1 O.isOpen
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

theorem tate_eq_zero_of_smul_eq_cyclotomic_mul_atEveryPrime (h : Z.Lo A) (c : ℂ_[p]) (hc : Z.HoldsNearOne A fun e => ∀ u, u = zC p (padicCyclotomicChar (Z.pr e) : ℤ_[p]ˣ) → Z.pr e • c = u * c) : c = 0 := by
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
  obtain ⟨G, g1, -, g2⟩ := CharacterOnH2FromWeights.Adm.adm_main_atEveryPrime (p := p) Y.odd (((A ⊓ U.toSubgroup).map Z.pr).subgroupOf _) (fun σ => (padicCyclotomicChar σ.1 : ℤ_[p]ˣ)) c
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

theorem weightSpaceProperties_holds_atEveryPrime : WeightSpacePropertiesAtEveryPrime := by
  intro p _ Y Z A h
  refine ⟨tate_eq_zero_of_smul_eq_cyclotomic_mul_atEveryPrime Z A h, fun O => ⟨?_, ?_, ?_, ?_⟩⟩
  · classical
    rintro l ⟨l0, l1⟩
    let r : Z.E → O → O := fun e u => if k : Z.κ e u ∈ O then ⟨_, k⟩ else u
    let T : Z.E → (O → ℂ_[p]) →+ (O → ℂ_[p]) := fun e => AddMonoidHom.mk' (fun v u => (Z.pr e)⁻¹ • v (r e u)) fun v w => funext fun u => smul_add _ _ _
    let R : (Y.Q → ℂ_[p]) →ₗ[ℂ_[p]] (O → ℂ_[p]) := LinearMap.funLeft _ _ Subtype.val
    have q : ∀ k (m : Y.Q → ℂ_[p]), (Z.HoldsNearOne A fun e => ∀ u ∈ O.toSubgroup, Z.κ e u ∈ O.toSubgroup ∧ m (Z.κ e u) = zC p (padicCyclotomicChar (Z.pr e) : ℤ_[p]ˣ) ^ k * Z.pr e • m u) →
        ∀ᶠ e in nearOneFilterAtEveryPrime Z A, T e (R m) = zC p (padicCyclotomicChar (Z.pr e) : ℤ_[p]ˣ) ^ k • R m := fun k m hm => ((nr_iff_eventually_nearOneFilter_atEveryPrime Z A).1 hm).mono fun e he => funext fun u => by
      obtain ⟨a, b⟩ := he u u.2
      have : r e u = ⟨_, a⟩ := dif_pos a
      show (Z.pr e)⁻¹ • m (r e u) = _ * m u
      rw [this, b, padicGalois_smul_mul₂, padicGalois_smul_pow, padicGalois_smul_zC, padicGalois_inv_smul_smul]
    have := eq_zero_of_mem_span_fixed_of_mem_span_twisted (nearOneFilterAtEveryPrime Z A) T (fun e c => (Z.pr e)⁻¹ • c) (fun e => zC p (padicCyclotomicChar (Z.pr e) : ℤ_[p]ˣ)) (fun e c v => funext fun u => smul_mul' _ _ _)
      (fun c hc => tate_eq_zero_of_smul_eq_cyclotomic_mul_atEveryPrime Z A h c ((nr_iff_eventually_nearOneFilter_atEveryPrime Z A).2 (hc.mono fun e he u hu => by
        rw [← he, padicGalois_smul_mul₂, padicGalois_smul_zC, padicGalois_smul_inv_smul, he, hu, mul_comm])))
      (by rintro _ ⟨m, hm, rfl⟩; simpa using q 0 m hm.2) (by rintro _ ⟨m, hm, rfl⟩; simpa using q 1 m hm.2) (R l)
      (Submodule.apply_mem_span_image_of_mem_span R l0) (Submodule.apply_mem_span_image_of_mem_span R l1)
    exact fun u hu => congrFun this ⟨u, hu⟩
  · intro k l hl
    refine Submodule.subset_span ⟨⟨continuousOn_const, continuousOn_const.congr hl, rfl, fun a ha b hb => ⟨by simp, ?_⟩⟩,
      (nr_iff_eventually_nearOneFilter_atEveryPrime Z A).2 ((eventually_nearOneFilter_kappa_mem_atEveryPrime Z A O).mono fun e he u hu => ⟨he u hu, ?_⟩)⟩
    · rw [hl ha, hl hb, hl (O.mul_mem ha hb)]; simp
    · rw [hl hu, hl (he u hu)]; simp [padicGalois_smul_zero]
  · intro N hN k
    refine Submodule.span_mono fun l hl => ⟨⟨continuousOn_const, hl.1.2.1.mono hN, rfl, fun a ha b hb => hl.1.2.2.2 a (hN ha) b (hN hb)⟩, (nr_iff_eventually_nearOneFilter_atEveryPrime Z A).2 ?_⟩
    filter_upwards [(nr_iff_eventually_nearOneFilter_atEveryPrime Z A).1 hl.2, eventually_nearOneFilter_kappa_mem_atEveryPrime Z A N] with e a b u hu using ⟨b u hu, (a u (hN hu)).2⟩
  · intro e k l hl
    have iv : ∀ v, Z.κ e⁻¹ (Z.κ e v) = v := fun v => by simp
    induction hl using Submodule.span_induction with
    | mem l hl =>
      obtain ⟨⟨-, c, -, m⟩, U, hU⟩ := hl
      refine Submodule.subset_span ⟨⟨continuousOn_const, ?_, rfl, ?_⟩, U.comap (MulAut.conj e⁻¹).toMonoidHom (by
        show Continuous fun x => e⁻¹ * x * e⁻¹⁻¹
        fun_prop), ?_⟩
      · refine (c.comp (continuous_kappa_mulAut_atEveryPrime Z e⁻¹).continuousOn ?_).const_smul (Z.pr e)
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
