import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SmoothCurveNoNode.VertexCurve.SubgroupTower
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPCurveGroup.Assembly.Existence

namespace AbsoluteGrothendieck.SmoothCurveNoNode.LocalSection
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.ClassGroupPTorsion
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem exists_algebraicClosure_aut_extending {M : Type} [Field M] (K : IntermediateField M (AlgebraicClosure M)) (f : RingAut K) :
    ∃ T : AlgebraicClosure M ≃+* AlgebraicClosure M, ∀ z : K, T z = f z := by
  have : Algebra.IsAlgebraic K (AlgebraicClosure M) := Algebra.IsAlgebraic.tower_top (K := M) (L := K)
  have : IsAlgClosure K (AlgebraicClosure M) := ⟨inferInstance, inferInstance⟩
  exact ⟨IsAlgClosure.equivOfEquiv (AlgebraicClosure M) (AlgebraicClosure M) f, fun z =>
    IsAlgClosure.equivOfEquiv_algebraMap (AlgebraicClosure M) (AlgebraicClosure M) f z⟩

theorem lift_conj_galois_action {M E F : Type} [Field M] [Group E] [Group F] {π : GaM M →* F} (ι : F →* E)
    (Φ : E →* RingAut (CrossedProductExtension.Fx π)) (hi : Function.Injective Φ)
    (hγ : ∀ (γ : GaM M) (z : CrossedProductExtension.Fx π), ((Φ (ι (π γ)) z : CrossedProductExtension.Fx π) : AlgebraicClosure M) = γ z)
    (T : AlgebraicClosure M ≃+* AlgebraicClosure M) (e : E)
    (hT : ∀ z : CrossedProductExtension.Fx π, ((Φ e z : CrossedProductExtension.Fx π) : AlgebraicClosure M) = T z)
    (γ γ' : GaM M) (h : ∀ z, γ' (T z) = T (γ z)) : ι (π γ') = e * ι (π γ) * e⁻¹ := by
  apply hi
  refine RingEquiv.ext fun z => Subtype.ext ?_
  have h0 : (z : AlgebraicClosure M) = T (Φ e⁻¹ z) := by
    rw [← hT, ← RingAut.mul_apply, ← map_mul, mul_inv_cancel, map_one]
    rfl
  rw [hγ, map_mul, map_mul, RingAut.mul_apply, RingAut.mul_apply, hT, hγ, h0, h]

theorem continuous_of_faithful_action {G E L : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [Group E]
    [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [Field L] (Φ : E →* RingAut L)
    (hi : Function.Injective Φ) (ho : ∀ z : L, IsOpen {e : E | Φ e z = z}) (f : G →* E)
    (hf : ∀ z : L, {σ : G | Φ (f σ) z = z} ∈ nhds (1 : G)) : Continuous f := by
  apply continuous_of_continuousAt_one
  intro W hW
  rw [map_one] at hW
  obtain ⟨W', hW'W, hW'o, h1⟩ := mem_nhds_iff.1 hW
  let St : L → Subgroup E := fun z =>
    { carrier := {e : E | Φ e z = z}
      mul_mem' := fun {a b} ha hb => by
        simp only [Set.mem_ofPred_eq, map_mul, RingAut.mul_apply] at *
        rw [hb, ha]
      one_mem' := by simp
      inv_mem' := fun {a} ha => by
        simp only [Set.mem_ofPred_eq] at *
        conv_lhs => rw [← ha]
        rw [← RingAut.mul_apply, ← map_mul, inv_mul_cancel, map_one]
        rfl }
  have hC : ∀ z : L, IsClosed ((St z : Set E) ∩ W'ᶜ) := fun z =>
    (Subgroup.isClosed_of_isOpen (St z) (ho z)).inter hW'o.isClosed_compl
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subfamily_closed _ hC (by
    refine Set.disjoint_iff_inter_eq_empty.2 <| Set.eq_empty_iff_forall_notMem.2 fun e he => ?_
    have he' := Set.mem_iInter.1 he.2
    have h2 : Φ e = 1 := RingEquiv.ext fun z => (he' z).1
    have h3 : e = 1 := hi (by rw [h2, map_one])
    exact (he' 0).2 (h3 ▸ h1))
  have hn : {σ : G | ∀ z ∈ t, Φ (f σ) z = z} ∈ nhds (1 : G) := (Filter.eventually_all_finset t).2 fun z _ => hf z
  refine Filter.mem_map.2 (Filter.mem_of_superset hn fun σ hσ => hW'W ?_)
  by_contra hσ'
  have : f σ ∈ Set.univ ∩ ⋂ z ∈ t, ((St z : Set E) ∩ W'ᶜ) :=
    ⟨trivial, Set.mem_iInter₂.2 fun z hz => ⟨hσ z hz, hσ'⟩⟩
  rw [ht.inter_eq] at this
  exact this

theorem action_continuous_of_open_stabilisers {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    [CompactSpace E] {M K : Type} [Field M] [Field K] [Algebra M K] (pr : E →* Γ) (hc : Continuous pr)
    (hs : Function.Surjective pr) (hΓ : IsOpen (Γ : Set (padicAbsGaloisGroup p))) (a : Γ →* RingAut M) (Φ : E →* RingAut K)
    (ho : ∀ z : K, IsOpen {e : E | Φ e z = z})
    (ha : ∀ (e : E) (z : M), Φ e (algebraMap M K z) = algebraMap M K (a (pr e) z)) (z : M) :
    ∃ U : Subgroup (padicAbsGaloisGroup p), IsOpen (U : Set (padicAbsGaloisGroup p)) ∧ ∀ σ : Γ, (σ : padicAbsGaloisGroup p) ∈ U → a σ z = z := by
  have hr : ((Γ.subtype.comp pr).range : Set (padicAbsGaloisGroup p)) = Γ := by
    ext σ
    constructor
    · rintro ⟨e, rfl⟩
      exact (pr e).2
    · intro hσ
      obtain ⟨e, he⟩ := hs ⟨σ, hσ⟩
      exact ⟨e, by simp [he]⟩
  obtain ⟨U, hU, h⟩ := VertexCurve.exists_open_subgroup_subset_image (Γ.subtype.comp pr) (continuous_subtype_val.comp hc) (by rw [hr]; exact hΓ)
    (ho (algebraMap M K z)) (by show Φ 1 _ = _; rw [map_one]; rfl)
  refine ⟨U, hU, fun σ hσ => ?_⟩
  obtain ⟨e, he1, he2⟩ := h σ hσ
  have h4 : pr e = σ := Subtype.ext he2
  apply (algebraMap M K).injective
  rw [← h4, ← ha]
  exact he1

end
end AbsoluteGrothendieck.SmoothCurveNoNode.LocalSection
