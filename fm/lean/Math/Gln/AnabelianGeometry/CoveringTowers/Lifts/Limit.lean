import Gln.AnabelianGeometry.CoveringTowers.Lifts.Defs
import Gln.AnabelianGeometry.CoveringTowers.Profinite.Cover
import Gln.AnabelianGeometry.CoveringTowers.Profinite.InverseLimit

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.Tower

namespace Lifts

open Function (Surjective comp_def)
open Tower.Profinite inverseLimit

section General

variable {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E]

theorem iInf_derived_of_antitone [TotallyDisconnectedSpace E] {U : ℕ → Subgroup E} (hU : Antitone U)
    (hc : ∀ i, IsClosed (U i : Set E)) (n : ℕ) : ⨅ i, derived (U i) n = derived (⨅ i, U i) n := by
  refine le_antisymm (fun x hx => ?_) (le_iInf fun i => derived_mono (iInf_le U i) n)
  refine mem_of_forall_mem_sup (isClosed_derived (by simpa using isClosed_iInter hc) n) fun N => ?_
  obtain ⟨i, hi⟩ : ∃ i, U i ≤ (⨅ i, U i) ⊔ N.toSubgroup :=
    exists_subset_nhds_of_compactSpace (V := fun i => (U i : Set E)) hU.directed_ge hc <|
      (Subgroup.isOpen_mono le_sup_right N.isOpen).mem_nhdsSet.2 fun y hy =>
        Subgroup.mem_sup_left (by simpa using hy)
  have := QuotientGroup.discreteTopology N.isOpen
  rw [← ker_quotientMap N.toSubgroup, ← Subgroup.comap_map_eq] at hi ⊢
  rw [map_derived]
  exact map_mem_derived _ hi (Subgroup.mem_iInf.1 hx i)

theorem exists_surjective_of_iInf_eq_bot {Z : Type} [Group Z] [TopologicalSpace Z] [CompactSpace Z]
    {R : ℕ → Subgroup E} [∀ i, (R i).Normal] (hc : ∀ i, IsClosed (R i : Set E)) (hR : ⨅ i, R i = ⊥)
    (π : ∀ i, Z →ₜ* E ⧸ R i) (hπ : ∀ i, Surjective (π i))
    (comm : ∀ i z (e : E), π (i + 1) z = e → π i z = e) :
    ∃ d : Z →ₜ* E, Surjective d ∧ ∀ i z, π i z = d z := by
  have hq : Topology.IsClosedEmbedding fun (e : E) i => (e : E ⧸ R i) :=
    (continuous_pi fun _ => QuotientGroup.continuous_mk).isClosedEmbedding fun a b h =>
      inv_mul_eq_one.1 (hR.le (Subgroup.mem_iInf.2 fun i => QuotientGroup.eq.1 (congrFun h i)))
  have (z : Z) : ∃ e : E, ∀ i, e = π i z := exists_forall_apply_eq (fun _ => QuotientGroup.continuous_mk)
    (fun i e h => (comm i z e h.symm).symm) fun _ => QuotientGroup.mk_surjective _
  choose d hd using this
  have hcont : Continuous d := hq.continuous_iff.2 (by simp only [comp_def, hd]; fun_prop)
  refine ⟨⟨.mk' d fun _ _ => hq.injective (by simp [hd]), hcont⟩, fun e => ?_, fun i z => (hd z i).symm⟩
  obtain ⟨z, hz⟩ : ∃ z, ∀ i, π i z = e :=
    exists_forall_apply_eq (fun i => map_continuous (π i)) (comm · · e) fun i => hπ i e
  exact ⟨z, hq.injective (funext fun i => (hd z i).trans (hz i))⟩

end General

variable {p g k : ℕ} [Fact p.Prime] {G : ProfiniteGrp.{0}} {X : Level p g k G}

theorem exists_lift (hk : 1 ≤ k) (N : ℕ → Cover X) [∀ i, (N i).subgroup.Normal]
    (hN : ∀ i, (N (i + 1)).subgroup ≤ (N i).subgroup)
    (cofinal : ∀ U : Cover X, ∃ i, (N i).subgroup ≤ U.subgroup) (Y : ℕ → ProfiniteGrp.{0})
    (π : ∀ i, Y i →ₜ* X.group ⧸ derived (N i).subgroup 1) (hπ : ∀ i, Function.Surjective (π i))
    (f : ∀ i, Y (i + 1) →ₜ* Y i) (hf : ∀ i, Function.Surjective (f i))
    (comm : ∀ i y (e : X.group), π (i + 1) y = e → π i (f i y) = e)
    (hrange : ∀ i, ∃ φ : SurfaceGroup p g →ₜ* Y i, φ.toMonoidHom.range = above (π i) X.kernel)
    (hker : ∀ i (φ : SurfaceGroup p g →ₜ* Y i), φ.toMonoidHom.range = above (π i) X.kernel →
      φ.toMonoidHom.ker = derived ((above (π i) (N i).subgroup).comap φ.toMonoidHom) 2) :
    ∃ L : Lift X, ∀ i, ∃ r : L.level.group →ₜ* Y i, Function.Surjective r ∧
      ∀ y, π i (r y) = L.down.hom y := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hanti : Antitone fun i => (N i).subgroup := antitone_nat_of_succ_le hN
  have hinf : ⨅ i, (N i).subgroup = derived X.kernel k :=
    le_antisymm ((iInf_mono' fun _ => cofinal _).trans Cover.iInf_frattini.le)
      (le_iInf fun i => (N i).derived_le)
  obtain ⟨d, hd, hπd⟩ : ∃ d : inverseLimit f →ₜ* X.group, Surjective d ∧ ∀ i y, π i (eval f i y) = d y := by
    refine exists_surjective_of_iInf_eq_bot (fun _ => isClosed_derived_succ _ 0) ?_
      (fun i => (π i).comp (eval f i)) (fun i => (hπ i).comp (eval_surjective hf i))
      fun i y => by simpa using comm i (eval f (i + 1) y)
    rw [iInf_derived_of_antitone hanti fun i => (N i).isClosed, hinf, derived_derived,
      X.derived_kernel_eq_bot]
  have habove i (U) (hU : (N i).subgroup ≤ U) :
      (above (π i) U).comap (eval f i).toMonoidHom = U.comap d.toMonoidHom := by
    conv_rhs => rw [← Subgroup.comap_map_eq_self
      ((QuotientGroup.ker_mk' _).trans_le ((derived_le (N i).isClosed 1).trans hU))]
    exact Subgroup.ext fun y => (congrArg (· ∈ U.map (QuotientGroup.mk' _)) (hπd i y)).to_iff
  have hmap i : above (π i) X.kernel = (X.kernel.comap d.toMonoidHom).map (eval f i).toMonoidHom := by
    rw [← habove i _ (N i).le_kernel, Subgroup.map_comap_eq_self_of_surjective (eval_surjective hf i)]
  obtain ⟨φ, hφ⟩ := exists_range_eq (K := X.kernel.comap d.toMonoidHom)
    (X.isClosed_kernel.preimage d.continuous) fun i => hmap i ▸ hrange i
  have hdφ : (d.comp φ).toMonoidHom.range = X.kernel :=
    (MonoidHom.range_comp d.toMonoidHom φ.toMonoidHom).trans <| by
      rw [hφ, Subgroup.map_comap_eq_self_of_surjective hd]
  suffices h : φ.toMonoidHom.ker = derived ⊤ (k + 2) from
    ⟨⟨.ofMarking _ (X.proj.comp d) (X.proj_surjective.comp hd) φ hφ h, d, hd, fun _ => rfl⟩,
      fun i => ⟨eval f i, eval_surjective hf i, hπd i⟩⟩
  calc φ.toMonoidHom.ker = ⨅ i, ((eval f i).comp φ).toMonoidHom.ker :=
        le_antisymm (le_iInf fun i _ hx => congrArg (eval f i) hx) fun _ hx => ext (Subgroup.mem_iInf.1 hx)
    _ = ⨅ i, derived ((N i).subgroup.comap (d.comp φ).toMonoidHom) 2 := iInf_congr fun i => by
        rw [hker i _ (by rw [hmap, ← hφ, MonoidHom.map_range]; rfl)]
        refine congrArg (derived · 2) ?_
        exact congrArg (Subgroup.comap φ.toMonoidHom) (habove i _ le_rfl)
    _ = derived ⊤ (k + 2) := by
        rw [iInf_derived_of_antitone (U := fun i => (N i).subgroup.comap (d.comp φ).toMonoidHom)
          (fun _ _ h => Subgroup.comap_mono (hanti h)) fun i => (N i).isClosed.preimage (d.comp φ).continuous,
          ← Subgroup.comap_iInf, hinf, ← hdφ, MonoidHom.range_eq_map, ← map_derived,
          Subgroup.comap_map_eq_self, derived_derived]
        exact (X.ker_eq_derived _ hdφ).trans_le (derived_antitone isClosed_univ k.le_succ)

end Lifts

end MainClauses.AnabelianReciprocity.Tower
