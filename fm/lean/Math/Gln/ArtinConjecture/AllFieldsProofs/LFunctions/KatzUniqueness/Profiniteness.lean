import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.KatzUniqueness.Statement
import Gln.ArtinConjecture.SolubleLayers.ClassicalTheorems.Foundations.ClassFieldTheory.Part06
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open NumberField IsDedekindDomain Filter Topology
open scoped Classical
namespace ArtinAllFieldsLemmas.KatzUniquenessProfiniteness
open ArtinAllFieldsProofs.Z

variable (K : Type) [Field K] [NumberField K]

instance t2Space_finiteAdeles : T2Space (FiniteAdeles₆ K) := inferInstanceAs (T2Space (RestrictedProduct _ _ _))

def integralFiniteAdeles₉ : Set (FiniteAdeles₆ K) := {x | ∀ v, Valued.v (x v) ≤ 1}

lemma isOpen_integralAdeles : IsOpen (integralFiniteAdeles₉ K) :=
  RestrictedProduct.isOpen_forall_mem fun v => Valued.isOpen_integer (v.adicCompletion K)

def units : Subgroup (FiniteAdeles₆ K)ˣ where
  carrier := {c | c.val ∈ integralFiniteAdeles₉ K ∧ (c⁻¹).val ∈ integralFiniteAdeles₉ K}
  one_mem' := ⟨fun v => (map_one (Valued.v (R := v.adicCompletion K))).le, fun v => by
    rw [inv_one]; exact (map_one (Valued.v (R := v.adicCompletion K))).le⟩
  mul_mem' {a b} ha hb := ⟨fun v => by
      change Valued.v (a.val v * b.val v) ≤ 1
      rw [map_mul]; exact mul_le_one' (ha.1 v) (hb.1 v), fun v => by
      rw [mul_inv_rev]
      change Valued.v ((b⁻¹).val v * (a⁻¹).val v) ≤ 1
      rw [map_mul]; exact mul_le_one' (hb.2 v) (ha.2 v)⟩
  inv_mem' {a} ha := ⟨ha.2, by rw [inv_inv]; exact ha.1⟩

lemma isOpen_units : IsOpen (units K : Set (FiniteAdeles₆ K)ˣ) :=
  ((isOpen_integralAdeles K).preimage Units.continuous_val).inter ((isOpen_integralAdeles K).preimage Units.continuous_coe_inv)

lemma isCompact_units : IsCompact (units K : Set (FiniteAdeles₆ K)ˣ) :=
  (((Homeomorph.refl _).prodCongr MulOpposite.opHomeomorph.symm).isClosedEmbedding.comp
    Units.isClosedEmbedding_embedProduct).isCompact_preimage
      ((ComplementsTheory.WeilGroupLocal.A.cpt_int (k := K)).prod (ComplementsTheory.WeilGroupLocal.A.cpt_int (k := K)))

lemma totallyDisconnectedSpace_units₂ : TotallyDisconnectedSpace (units K) :=
  ⟨isTotallyDisconnected_of_image
    (f := fun (c : units K) (v : FinitePlaceType K) => c.val.val v)
    (continuous_pi fun v => (RestrictedProduct.continuous_eval v).comp
      (Units.continuous_val.comp continuous_subtype_val)).continuousOn
    (fun _ _ h => Subtype.ext (Units.ext (RestrictedProduct.ext _ _ (congrFun h))))
    (isTotallyDisconnected_of_totallyDisconnectedSpace _)⟩

instance closed_clKer (S : Set (FinitePlaceType K)) : IsClosed (clKer K S : Set (FiniteAdeles₆ K)ˣ) :=
  Subgroup.isClosed_topologicalClosure _

lemma emb_mem (S : Set (FinitePlaceType K)) (a : Kˣ) : FiniteAdeleRing.unitEmbedding (𝓞 K) K a ∈ clKer K S :=
  Subgroup.le_topologicalClosure _ (Subgroup.mem_sup_left ⟨a, rfl⟩)

lemma compact_gal (S : Set (FinitePlaceType K)) : CompactSpace (Gal K S) := by
  obtain ⟨X, hX⟩ := ComplementsTheory.IdelicClassFields.B.idele_fin' (E := K)
  refine ⟨(((isCompact_units K).prod X.finite_toSet.isCompact).image
    (f := fun p : (FiniteAdeles₆ K)ˣ × (FiniteAdeles₆ K)ˣ => ((p.1 * p.2 : (FiniteAdeles₆ K)ˣ) : Gal K S)) ?_).of_isClosed_subset isClosed_univ ?_⟩
  · exact QuotientGroup.continuous_mk.comp continuous_mul
  intro q _
  obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective q
  obtain ⟨z, hz, a, e⟩ := hX y
  refine ⟨(y * (FiniteAdeleRing.unitEmbedding (𝓞 K) K a * z)⁻¹, z), ⟨⟨fun v => (e v).le, fun v => ?_⟩, hz⟩, ?_⟩
  · exact ((map_inv (ComplementsTheory.TC9.vl v) _).trans (by rw [e v, inv_one])).le
  · rw [QuotientGroup.eq]
    convert emb_mem K S a using 1
    simp [mul_comm, mul_left_comm]

lemma sep_gal (S : Set (FinitePlaceType K)) : TotallySeparatedSpace (Gal K S) := by
  have : CompactSpace (units K) := isCompact_iff_compactSpace.1 (isCompact_units K)
  have := totallyDisconnectedSpace_units₂ K
  rw [totallySeparatedSpace_iff_exists_isClopen]
  intro q r hqr
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (G := units K) (U := (fun c : units K => ((c : (FiniteAdeles₆ K)ˣ) : Gal K S)) ⁻¹' {q⁻¹ * r}ᶜ)
    (isOpen_compl_singleton.preimage (QuotientGroup.continuous_mk.comp continuous_subtype_val))
    (by
      simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_singleton_iff, OneMemClass.coe_one,
        QuotientGroup.mk_one]
      exact fun h => hqr (inv_mul_eq_one.1 h.symm))
  let H : Subgroup (Gal K S) := ((N.toSubgroup.map (units K).subtype).map (QuotientGroup.mk' (clKer K S)))
  have hH : IsOpen (H : Set (Gal K S)) := by
    simp only [H, Subgroup.coe_map]
    exact QuotientGroup.isOpenMap_coe _ ((isOpen_units K).isOpenMap_subtype_val _ N.isOpen')
  refine ⟨(fun x => q⁻¹ * x) ⁻¹' (H : Set (Gal K S)),
    IsClopen.preimage ⟨Subgroup.isClosed_of_isOpen _ hH, hH⟩ (continuous_const_mul _), ?_, ?_⟩
  · simp only [Set.mem_preimage, inv_mul_cancel]; exact H.one_mem
  · rintro ⟨_, ⟨c, hc, rfl⟩, e⟩
    exact hN hc e

end ArtinAllFieldsLemmas.KatzUniquenessProfiniteness

theorem ArtinAllFieldsProofs.Z.U.headProfinite_holds : ArtinAllFieldsProofs.Z.U.HeadProfinite := by
  unfold ArtinAllFieldsProofs.Z.U.HeadProfinite
  intro K _ _ S
  have := ArtinAllFieldsLemmas.KatzUniquenessProfiniteness.sep_gal K S
  exact ⟨ArtinAllFieldsLemmas.KatzUniquenessProfiniteness.compact_gal K S, inferInstance, inferInstance⟩
