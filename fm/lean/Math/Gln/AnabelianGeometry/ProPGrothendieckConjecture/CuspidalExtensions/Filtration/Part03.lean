import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Statements.Shuffles
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Filtration.Part04
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.SurfaceGroups.Part05

noncomputable section
namespace ProPGrothendieck.CuspidalExtension
open Multiplicative ProPGrothendieck.MeasureValuedCocycles Classical

theorem gr_dir {X Z : Type} [TopologicalSpace X] [TopologicalSpace Z] {K : Set Z} (hK : IsCompact K) (O : DiscreteQuotient X → Set Z)
    (ho : ∀ Q, IsOpen (O Q)) (ha : Antitone O) (h : ∀ z ∈ K, ∃ Q, z ∈ O Q) : ∃ Q, K ⊆ O Q :=
  hK.elim_directed_cover O ho (fun z hz => Set.mem_iUnion.2 (h z hz)) fun a b => ⟨a ⊓ b, ha inf_le_left, ha inf_le_right⟩

theorem gr_sep {X Z : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] [TotallyDisconnectedSpace X] [TopologicalSpace Z] {K : Set Z} (hK : IsCompact K)
    (a b : Z → X) (ha : Continuous a) (hb : Continuous b) (h : ∀ z ∈ K, a z ≠ b z) : ∃ Q : DiscreteQuotient X, ∀ z ∈ K, Q.proj (a z) ≠ Q.proj (b z) := by
  refine gr_dir hK (fun Q => {z | Q.proj (a z) ≠ Q.proj (b z)}) (fun Q => isOpen_ne_fun (Q.proj_continuous.comp ha) (Q.proj_continuous.comp hb))
    (fun Q Q' l z hz e => hz (congrArg (DiscreteQuotient.ofLE l) e)) fun z hz => ?_
  by_contra! c
  exact h z hz (DiscreteQuotient.eq_of_forall_proj_eq fun Q => not_not.1 (c Q))

theorem gr_lc {G X R : Type} [TopologicalSpace G] [CompactSpace G] [TopologicalSpace X] (z : G × X → R) (hz : IsLocallyConstant z) :
    IsLocallyConstant fun t x => z (x, t) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro t
  have := isCompact_univ.eventually_forall_of_forall_eventually (x₀ := t) (P := fun s (x : G) => z (x, s) = z (x, t)) fun x _ => by
    have h1 := (hz.comp_continuous continuous_swap).eventually_eq (t, x)
    have h2 := (hz.comp_continuous (f := fun y : X × G => (y.2, t)) (by fun_prop)).eventually_eq (t, x)
    filter_upwards [h1, h2] with y a b
    exact a.trans b.symm
  exact this.mono fun s h => funext fun x => h x trivial

theorem cocycleZeroOnStabilisersBounds_holds : CocycleZeroOnStabilisersBounds := by
  intro G X R _ _ _ _ _ _ _ _ _ _ z hz h1 h2
  obtain ⟨Q, hQ⟩ := gr_sep (hz {0}).isClosed_compl.isCompact (fun y => y.1 • y.2) Prod.snd continuous_smul continuous_snd fun y hy e => hy (h2 _ _ e)
  obtain ⟨Y, _, _, π, p1, p2, p3, p4⟩ := profiniteActionLemma2_holds G X _ _ ((gr_lc z hz).prodMk Q.proj_isLocallyConstant)
  choose s hs using p2
  have k : ∀ x t, z (x, s (π t)) = z (x, t) := fun x t => congrFun (congrArg Prod.fst (p4 _ _ (hs _))) x
  obtain ⟨ν, hν⟩ := surfaceGroups_SY_holds G Y R (fun x y => z (x⁻¹, s y)) (fun x x' y => by
    rw [mul_inv_rev, h1, add_comm, ← k _ (_ • _), p3, hs]) fun x y e => by
      by_contra c
      exact hQ (x⁻¹, s y) c (congrArg Prod.snd (p4 _ _ (by rw [p3, hs, inv_smul_eq_iff, e])))
  exact ⟨ν ∘ π, p1.comp ν, fun x t => by simpa [k, p3] using hν x⁻¹ (π t)⟩

theorem TH_of : FreeActionEquivariantMap := by
  intro G X _ _ _ _ _ _ _ _ _ U h
  have hU : IsCompact (U : Set G)ᶜ := U.isOpen.isClosed_compl.isCompact
  obtain ⟨Q, hQ⟩ := gr_dir isCompact_univ (fun Q : DiscreteQuotient X => {t : X | ∃ y : G, ∀ x ∈ (U : Set G)ᶜ, Q.proj (x • y • t) ≠ Q.proj (y • t)})
    (fun Q => isOpen_iff_mem_nhds.2 fun t ⟨y, hy⟩ => (hU.eventually_forall_of_forall_eventually (x₀ := t)
      (P := fun s x => Q.proj (x • y • s) ≠ Q.proj (y • s)) fun x hx => (isOpen_ne_fun (Q.proj_continuous.comp (by fun_prop))
        (Q.proj_continuous.comp (by fun_prop))).mem_nhds (hy x hx)).mono fun s hs => ⟨y, hs⟩)
    (fun Q Q' l z ⟨y, hz⟩ => ⟨y, fun x hx e => hz x hx (congrArg (DiscreteQuotient.ofLE l) e)⟩) fun t _ => by
      obtain ⟨y, hy⟩ := h t
      obtain ⟨Q, hQ⟩ := gr_sep hU (fun x => x • y • t) (fun _ => y • t) (by fun_prop) continuous_const fun x hx e => hx (hy x e)
      exact ⟨Q, y, hQ⟩
  obtain ⟨Y, _, _, π, p1, p2, p3, p4⟩ := profiniteActionLemma2_holds G X _ _ Q.proj_isLocallyConstant
  have k : ∀ o : MulAction.orbitRel.Quotient G Y, ∃ r : Y, Quotient.mk _ r = o ∧ ∀ x : G, x • r = r → x ∈ U := by
    rintro ⟨r⟩
    obtain ⟨t, rfl⟩ := p2 r
    obtain ⟨y, hy⟩ := hQ (Set.mem_univ t)
    refine ⟨y • π t, Quotient.sound ⟨y, rfl⟩, fun x e => ?_⟩
    by_contra c
    exact hy x c (p4 _ _ (by simp only [p3, e]))
  choose r r1 r2 using k
  have k : ∀ y : Y, ∃ g : G, g • r (Quotient.mk _ y) = y := fun y => Quotient.exact (r1 (Quotient.mk _ y)).symm
  choose a ha using k
  refine ⟨(fun y => (a y : G ⧸ U.toSubgroup)) ∘ π, p1.comp _, fun x t => ?_⟩
  change ((a _ : G) : G ⧸ U.toSubgroup) = (x * a _ : G)
  rw [p3]
  have e : (Quotient.mk _ (x • π t) : MulAction.orbitRel.Quotient G Y) = Quotient.mk _ (π t) := Quotient.sound ⟨x, rfl⟩
  refine QuotientGroup.eq.2 (r2 (Quotient.mk _ (π t)) _ ?_)
  rw [mul_smul, mul_smul, ha, inv_smul_eq_iff, ← e, ha]
end ProPGrothendieck.CuspidalExtension
