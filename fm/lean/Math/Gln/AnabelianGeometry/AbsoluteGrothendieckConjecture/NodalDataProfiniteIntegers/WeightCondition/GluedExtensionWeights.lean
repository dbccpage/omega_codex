import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataProfiniteIntegers.WeightCondition.VertexGroupWeights
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataProfiniteIntegers.WeightCondition.SmallInertiaSubgroup
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataConverse.GluedExtensionWeights.HodgeTateApplication
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataConverse.GluedExtensionWeights.Markings
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataConverse.GluedExtensionWeights.InertiaEigenvectors
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroAndOpenSubgroups.Main

namespace AbsoluteGrothendieck.NodalCurveGraphOfGroups
open AbsoluteGrothendieck.NodalDataConverse
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClosedSurfaceGroups
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem glued_extension_weightCondition (hHT : HT_Cut p) (hp : p ≠ 2) {Γ : Subgroup (padicAbsGaloisGroup p)} {k n : ℕ} {S : NodalGraphShape k n}
    {B : Fin (S.r + 1) → Type} [∀ v : Fin (S.r + 1), Group (B v)] [∀ v : Fin (S.r + 1), TopologicalSpace (B v)]
    [∀ v : Fin (S.r + 1), IsTopologicalGroup (B v)] [∀ v : Fin (S.r + 1), CompactSpace (B v)]
    [∀ v : Fin (S.r + 1), T2Space (B v)] [∀ v : Fin (S.r + 1), TotallyDisconnectedSpace (B v)]
    {pr : ∀ v : Fin (S.r + 1), B v →* Γ} {y : ∀ v : Fin (S.r + 1), S.Fa v → (pr v).ker}
    {Q : ∀ e : Fin k, Subgroup (B (S.vt e) × B (S.vo e))}
    {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] {π : E →* Γ} {i : ∀ v : Fin (S.r + 1), (pr v).ker →* π.ker} {t : Fin k → π.ker}
    {J : ∀ v : Fin (S.r + 1), B v →* E} {g : ℕ} {α' β' : Fin g → π.ker} {x : Fin n → π.ker}
    (hB : ∀ v : Fin (S.r + 1), isFreeProPExtensionWithWeights (pr v)) (hE : ∀ e : Fin k, isClosedSurjectiveEdgeSubgroup (pr _) (pr _) (Q e))
    (hG : Glued pr y Q π i t J) (hi : ∀ v : Fin (S.r + 1), Function.Injective (i v)) (hM : MarkSys p α' β' x)
    (hME : CrossedProductExtension.IsMarkedExtension p π x) (hx : ∀ j : Fin n, IsConj (i _ (y _ (S.fl j))) (x j)) : CrossedProductExtension.KernelHomologyHodgeTateZeroOne p π := by
  have hΓ := (hB 0).1
  have ⟨hπ, hsu, hP, hU, hJ, _⟩ := hG
  have : CompactSpace π.ker := InertiaExtension.compactSpace_ker_galois_extension p π hπ
  choose ρv hO _ using fun v => existsSectionGaloisExtension_holds p Γ (B v) (pr v) hΓ (hB v).2.1 (hB v).2.2.1 (hB v).2.2.2.1
  choose s hsc hs hρv using hO
  let s0 := (J 0).comp (s 0)
  let ρ : InertiaOfOpenSubgroup p Γ →* MulAut π.ker := MulAut.conjNormal.comp s0
  have hρ : ∀ σ (f : π.ker), ((ρ σ f : π.ker) : E) = s0 σ * f * (s0 σ)⁻¹ := fun _ _ => MulAut.conjNormal_apply _ _
  have hO : IsSectionConjOverInertia p π ρ := ⟨s0, (hJ 0).1.comp (hsc 0), fun σ => by rw [← hs 0 σ, ← (hJ 0).2.1]; rfl, hρ⟩
  have hA := CrossedProductExtension.InertiaSection.inertia_action_of_overI p π ρ hO
  refine weight_condition_of_inertia_eigenvectors π ρ hπ hP (CrossedProductExtension.InertiaSection.freeP_top_of_markSys p hM) hO fun V hV => ?_
  obtain ⟨g', m, a', b', y', hM', hC, -⟩ := GenusZeroAndOpenSubgroups.Top.open_subgroup_type_with_cusps p _ g n α' β' x hP hM V hV ⟨0, hM.1⟩
  obtain ⟨H1, h1o, h1K, h1M⟩ := marked_open_subgroup_action ρ hp (InertiaExtension.isOpen_inertiaOfOpenSubgroup p hΓ) hP hM hA (CrossedProductExtension.InertiaSection.marked_of_overI p π ρ hO x hME) V hV y' hC
  obtain ⟨H2, h2o, h20, h2⟩ := exists_small_inertia_subgroup_killed hΓ (fun v => (hB v).2.1) hE hG s hsc hs V hV
  have := V.quotient_finite_of_isOpen hV
  let r : π.ker ⧸ V → π.ker := fun q => q.out⁻¹
  have hr : ∀ f : π.ker, ∃ (q : π.ker ⧸ V) (v : V), f = v * r q := fun f => by
    obtain ⟨h, e⟩ := QuotientGroup.mk_out_eq_mul V f⁻¹
    exact ⟨QuotientGroup.mk f⁻¹, h, by simp only [r, e]; group⟩
  let κ : ∀ a : Fin (S.r + 1) × (π.ker ⧸ V), (pr a.1).ker →* π.ker := fun a =>
    (MulAut.conj (r a.2)).toMonoidHom.comp (i a.1)
  let K : ∀ a : Fin (S.r + 1) × (π.ker ⧸ V), B a.1 →* E := fun a =>
    (MulAut.conj (r a.2 : E)).toMonoidHom.comp (J a.1)
  have hK : ∀ a (d : (pr a.1).ker), K a d = κ a d := fun a d => by
    show (r a.2 : E) * J a.1 d * _ = _
    rw [(hJ _).2.2]
    rfl
  choose H3 h3o h3 using fun a => hom_mem_span_weight_zero_one_vertexGroup (pr _) (hB _) (ρv _) (s _) (hsc _) (hs _) (hρv _) π.ker (K a) (κ a)
    ((continuous_const.mul (hU.1 _)).mul continuous_const) ((MulAut.conj _).injective.comp (hi _)) (hK a) V hV
  have hκ : ∀ v (f : π.ker), ∃ (q : π.ker ⧸ V) (u : V), ∀ d, f * i v d * f⁻¹ = u * κ (v, q) d * (u : π.ker)⁻¹ :=
    fun v f => by
      obtain ⟨q, u, rfl⟩ := hr f
      refine ⟨q, u, fun d => ?_⟩
      show _ = _ * (r q * i v d * (r q)⁻¹) * _
      group
  let H := (H1 ⊓ H2) ⊓ ⨅ a, H3 a
  have hHo : IsOpen (H : Set (padicInertiaSubgroup p)) := by
    rw [Subgroup.coe_inf, Subgroup.coe_inf, Subgroup.coe_iInf]
    exact (h1o.inter h2o).inter (isOpen_iInter_of_finite h3o)
  have h0 : H ≤ InertiaOfOpenSubgroup p Γ := fun σ hσ => h20 hσ.1.2
  have hKp : actionPreservesSubgroup p ρ H V := fun σ hσ => h1K σ hσ.1.1
  refine ⟨H, hHo, homs_mem_span_weight_vectors hHT hp π.ker s0 ρ hρ hA hP V hV hM' H hHo h0 hKp
    (h1M H h0 (fun σ hσ => hσ.1.1) _ fun _ _ => rfl) (fun a => (κ a).range) (fun a => (K a).comp (s a.1))
    (fun a σ hσ => (h2 σ hσ.1.2).1 a.1 (r a.2)) ?_ (fun a φ hφ => Submodule.span_mono ?_ (h3 a φ hφ))
    (fun l hl hA σ hσ z u hu => (h2 σ hσ.1.2).2 l hl (fun v d f h => ?_) z u hu) fun j => ?_⟩
  · rintro a σ _ ⟨d, rfl⟩ d' hd
    refine ⟨ρv _ σ d, Subtype.ext ?_⟩
    rw [hd, ← hK, ← hK, hρv, map_mul, map_mul, map_inv]
    rfl
  · rintro ψ ⟨e1, w, e2, e3⟩
    exact ⟨e1, w, e2, fun σ hσ => e3 σ (Subgroup.mem_iInf.1 hσ.2 a)⟩
  · obtain ⟨q, u, hq⟩ := hκ v f
    have e1 := hA (v, q) (u⁻¹ * ⟨_, h⟩ * u) ⟨d, by
      show _ = (u : π.ker)⁻¹ * (f * i v d * f⁻¹) * u
      rw [hq]; group⟩
    have e2 := hl.2 u⁻¹ trivial u trivial
    have e3 := hl.2 1 trivial 1 trivial
    rw [hl.2 _ trivial _ trivial, hl.2 _ trivial _ trivial] at e1
    rw [inv_mul_cancel] at e2
    rw [mul_one] at e3
    linear_combination e1 + e2 + e3
  · obtain ⟨c, hc⟩ := hC.1 j
    have : CompactSpace (pr (S.vl c)).ker := InertiaExtension.compactSpace_ker_galois_extension p _ (hB _).2.1
    obtain ⟨f, d, e⟩ := cusp_lift_eq_conj_vertex_element (i _) (hU.1 _) _ _ (hx c) V _ hc
    obtain ⟨q, u, hq⟩ := hκ (S.vl c) f
    refine ⟨(_, q), u⁻¹, d, ?_⟩
    rw [e, hq, Subgroup.coe_inv]
    group

end
end AbsoluteGrothendieck.NodalCurveGraphOfGroups
