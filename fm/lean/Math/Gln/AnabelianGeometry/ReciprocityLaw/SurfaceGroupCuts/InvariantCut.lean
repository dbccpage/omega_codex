import Gln.AnabelianGeometry.ReciprocityLaw.SurfaceGroupCuts.Basic

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Cuts
open Topology

def MochizukiGraphicityCriterion : Prop :=
  ∀ (G E : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [TotallyDisconnectedSpace G] [Group E] (Γ : Cut G) (κ : E →* MulAut G),
    Nonempty Γ.Edge → Γ.IsRigid → (∀ e, Continuous (κ e)) →
    (∀ M : OpenNormalSubgroup G, ∃ N ≤ M, ∀ e, ∀ x ∈ N, κ e x ∈ N) →
    (∀ e i, ∃ j d, procyclicClosure (κ e (Γ.loop (.inl (i, false)))) =
      procyclicClosure (d * Γ.loop (.inl (j, false)) * d⁻¹)) →
    (∀ e i, ∃ j d, procyclicClosure (κ e (Γ.loop (.inr i))) = procyclicClosure (d * Γ.loop (.inr j) * d⁻¹)) →
    ∀ e, Γ.IsKeptBy (κ e)

namespace Kept
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] {Γ : Cut G}
  {f f' : Γ.Edge × Bool ⊕ Γ.Leg} {d y : G}

theorem mem_iff_commute (h : Γ.IsRigid) (h1 : y ≠ 1) (hy : y ∈ procyclicClosure (d * Γ.loop f * d⁻¹))
    (z : G) : z ∈ procyclicClosure (d * Γ.loop f * d⁻¹) ↔ Commute z y := by
  refine ⟨(commute_of_mem_procyclicClosure · hy), fun hz => ?_⟩
  rw [mem_procyclicClosure_conj] at hy ⊢
  refine (h.malnormal f f _ _ hy (by simpa using (conj_eq_one_iff (a := d⁻¹)).not.2 h1) ?_).2 rfl
  convert conj_mem_procyclicClosure hy (d⁻¹ * z * d) using 1
  conv_lhs => rw [← hz.mul_inv_cancel]
  group

theorem procyclicClosure_eq [CompactSpace G] (h : Γ.IsRigid) {φ : MulAut G} (hφ : Continuous φ) (h1 : y ≠ 1)
    (hy : y ∈ procyclicClosure (Γ.loop f)) (hy' : φ y ∈ procyclicClosure (d * Γ.loop f' * d⁻¹)) :
    procyclicClosure (φ (Γ.loop f)) = procyclicClosure (d * Γ.loop f' * d⁻¹) := by
  ext z
  obtain ⟨z, rfl⟩ := φ.surjective z
  rw [mem_iff_commute h (by simpa using h1) hy', commute_map_iff φ.injective,
    ← mem_iff_commute (d := 1) (f := f) h h1 (by simpa using hy), one_mul, inv_one, mul_one]
  exact map_mem_procyclicClosure_iff φ.toMonoidHom (hφ.isClosedEmbedding φ.injective).isInducing

end Kept

theorem keptCut_of (rigidity : Rigidity) (contraction : Contraction) (graphicity : MochizukiGraphicityCriterion) :
    KeptCut := by
  intro K _ _ X p _ Γ₀ hX _ hcut₀ hne hsub₀
  have conj {y z d : X.Δ} (hy : y ∈ X.periodic p) (h : y ∈ procyclicClosure (d * z * d⁻¹)) :
      ∃ y ∈ X.periodic p, y ∈ procyclicClosure z :=
    ⟨_, conjNormal_mem_periodic hX hy (d⁻¹ : X.Δ), by
      rw [MulAut.conjNormal_val, MulAut.conj_apply, inv_inv]; exact mem_procyclicClosure_conj.1 h⟩
  obtain ⟨Γ, i, j, hi, hj⟩ := contraction X.Δ Γ₀
    {e | ∃ y ∈ X.periodic p, y ∈ procyclicClosure (Γ₀.loop (.inl (e, false)))}
  simp only [isConj_iff] at hi hj
  choose s hs using hi
  choose t ht using hj
  have hsub : X.periodic p ⊆ Γ.edgeElements := fun y hy => by
    obtain ⟨e, d, h⟩ := hsub₀ hy
    obtain ⟨e', he⟩ := i.surjective ⟨e, conj hy h⟩
    obtain rfl : (i e').1 = e := congrArg Subtype.val he
    exact ⟨e', d * s e', by simpa [← hs, mul_assoc] using h⟩
  have hcut : X.IsCut Γ := hcut₀.trans <| Set.ext fun I => by
    refine j.surjective.exists.trans (exists_congr fun l => (Equiv.mulRight (t l)).exists_congr ?_)
    simp [← ht, mul_assoc]
  have hE : Nonempty Γ.Edge := ⟨(hsub hne.choose_spec).choose⟩
  have hR := rigidity X.Δ Γ
  refine ⟨Γ, ⟨hcut, hE, graphicity X.Δ X.E Γ MulAut.conjNormal hE hR continuous_conjNormal
    (fun M => ?_) (fun e a => ?_) fun e l => ?_⟩, hsub⟩
  · obtain ⟨U, hU, hM⟩ := (mem_nhds_subtype _ _ _).1 M.toOpenSubgroup.mem_nhds_one
    obtain ⟨N, hN⟩ := exists_openNormal (G := X.E) (P := (· ∈ U)) hU
    exact ⟨⟨N.toOpenSubgroup.comap X.Δ.subtype continuous_subtype_val, N.isNormal'.comap _⟩,
      fun x hx => hM (hN _ hx), fun e x hx => N.isNormal'.conj_mem _ hx e⟩
  · obtain ⟨y₀, hy₀, h₀⟩ := (i a).2
    rw [← hs] at h₀
    obtain ⟨y, hy, h⟩ := conj hy₀ h₀
    obtain ⟨b, d, hb⟩ := hsub (conjNormal_mem_periodic hX hy e)
    exact ⟨b, d, Kept.procyclicClosure_eq hR (continuous_conjNormal e) hy.2.ne_one h hb⟩
  · obtain ⟨y, h, h1, -⟩ := hR.exists_proP (.inr l) 2 Nat.prime_two
    obtain ⟨I, hI, hy⟩ := hX.conj_mem e y ⟨_, Eq.ge hcut ⟨l, 1, rfl⟩,
      coe_mem_procyclicClosure.2 (by simpa using h)⟩
    obtain ⟨b, d, rfl⟩ := Eq.le hcut hI
    exact ⟨b, d, Kept.procyclicClosure_eq hR (continuous_conjNormal e) h1 h (coe_mem_procyclicClosure.1 hy)⟩

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Cuts
