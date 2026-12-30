import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroGluing.IntermediateStatements

namespace AbsoluteGrothendieck.GenusZeroProLGluing

theorem co_cen {E G : Type} [Group E] [Group G] {pr : E →* G} (hc : Subgroup.center pr.ker = ⊥) {e e' : E}
    (h1 : pr e = pr e') (h2 : ∀ f : pr.ker, MulAut.conjNormal e f = MulAut.conjNormal e' f) : e = e' := by
  have hk : e'⁻¹ * e ∈ pr.ker := by rw [MonoidHom.mem_ker, map_mul, map_inv, h1, inv_mul_cancel]
  have : (⟨e'⁻¹ * e, hk⟩ : pr.ker) ∈ Subgroup.center pr.ker := by
    rw [Subgroup.mem_center_iff]
    intro g
    have h3 := congrArg Subtype.val (h2 g)
    rw [MulAut.conjNormal_apply, MulAut.conjNormal_apply] at h3
    apply Subtype.ext
    show (g : E) * (e'⁻¹ * e) = e'⁻¹ * e * g
    calc (g : E) * (e'⁻¹ * e) = e'⁻¹ * (e' * g * e'⁻¹) * e := by group
      _ = e'⁻¹ * (e * g * e⁻¹) * e := by rw [h3]
      _ = e'⁻¹ * e * g := by group
  rw [hc, Subgroup.mem_bot] at this
  have h4 : e'⁻¹ * e = 1 := congrArg Subtype.val this
  exact (inv_mul_eq_one.1 h4).symm

theorem co_graph {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [CompactSpace Y] {f : X → Y}
    (h : IsClosed {q : X × Y | q.2 = f q.1}) : Continuous f := by
  rw [continuous_iff_isClosed]
  intro C hC
  have e : f ⁻¹' C = Prod.fst '' ({q : X × Y | q.2 = f q.1} ∩ Prod.snd ⁻¹' C) := by
    ext x
    constructor
    · intro hx; exact ⟨(x, f x), ⟨rfl, hx⟩, rfl⟩
    · rintro ⟨q, ⟨h1, h2⟩, rfl⟩
      have h3 : q.2 = f q.1 := h1
      show f q.1 ∈ C
      rw [← h3]; exact h2
  rw [e]
  exact isClosedMap_fst_of_compactSpace _ (h.inter (hC.preimage continuous_snd))

theorem continuous_conjNormal_uncurry {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] {N : Subgroup E} [N.Normal] :
    Continuous fun q : E × N => MulAut.conjNormal q.1 q.2 := by
  refine continuous_induced_rng.2 ?_
  have : (Subtype.val ∘ fun q : E × N => MulAut.conjNormal q.1 q.2) = fun q : E × N => q.1 * q.2 * q.1⁻¹ :=
    funext fun q => MulAut.conjNormal_apply _ _
  rw [this]
  fun_prop

theorem co_ext : ExtensionStatement := by
  intro G _ _ _ E _ _ _ _ _ E' _ _ _ _ _ pr pr' θ hp hp' hs' hθ hc hE
  choose ψ hψ1 hψ2 using fun e' : E' => hE e' (Subgroup.mem_top _)
  have uq : ∀ (e' : E') (e : E), pr e = pr' e' →
      (∀ f : pr'.ker, θ (MulAut.conjNormal e' f) = MulAut.conjNormal e (θ f)) → e = ψ e' := fun e' e h1 h2 =>
    co_cen hc (h1.trans (hψ1 e').symm) fun f => by
      obtain ⟨g, rfl⟩ := θ.surjective f
      rw [← h2, hψ2]
  have hmul : ∀ a b : E', ψ (a * b) = ψ a * ψ b := fun a b =>
    (uq (a * b) _ (by rw [map_mul, map_mul, hψ1, hψ1]) fun f => by
      rw [map_mul, map_mul, MulAut.mul_apply, MulAut.mul_apply, hψ2, hψ2]).symm
  have hker : ∀ f : pr'.ker, ψ f = θ f := fun f =>
    (uq f _ (by rw [(θ f).2, f.2]) fun g => by
      have e1 : MulAut.conjNormal (f : E') g = f * g * f⁻¹ := Subtype.ext (MulAut.conjNormal_apply _ _)
      have e2 : MulAut.conjNormal ((θ f : pr.ker) : E) (θ g) = θ f * θ g * (θ f)⁻¹ :=
        Subtype.ext (MulAut.conjNormal_apply _ _)
      rw [e1, e2, map_mul, map_mul, map_inv]).symm
  let Ψ : E' →* E := MonoidHom.mk' ψ hmul
  have hinj : Function.Injective Ψ := by
    rw [injective_iff_map_eq_one]
    intro a ha
    have ha' : ψ a = 1 := ha
    have h1 : a ∈ pr'.ker := by rw [MonoidHom.mem_ker, ← hψ1, ha', map_one]
    have h2 := hker ⟨a, h1⟩
    have h3 : θ ⟨a, h1⟩ = 1 := Subtype.ext (h2.symm.trans ha')
    exact congrArg Subtype.val ((map_eq_one_iff θ θ.injective).1 h3)
  have hsur : Function.Surjective Ψ := fun e => by
    obtain ⟨a, ha⟩ := hs' (pr e)
    have h1 : e * (ψ a)⁻¹ ∈ pr.ker := by rw [MonoidHom.mem_ker, map_mul, map_inv, hψ1, ha, mul_inv_cancel]
    obtain ⟨g, hg⟩ := θ.surjective ⟨_, h1⟩
    refine ⟨g * a, ?_⟩
    show ψ _ = e
    rw [hmul, hker, hg]
    simp
  have hcont : Continuous ψ := by
    apply co_graph
    have e : {q : E' × E | q.2 = ψ q.1} = {q : E' × E | pr q.2 = pr' q.1} ∩
        ⋂ f : pr'.ker, {q : E' × E | θ (MulAut.conjNormal q.1 f) = MulAut.conjNormal q.2 (θ f)} := by
      ext q
      simp only [Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter]
      exact ⟨fun h => by rw [h]; exact ⟨hψ1 _, hψ2 _⟩, fun h => uq _ _ h.1 h.2⟩
    rw [e]
    refine (isClosed_eq (hp.comp continuous_snd) (hp'.comp continuous_fst)).inter (isClosed_iInter fun f => ?_)
    exact isClosed_eq (hθ.comp (continuous_conjNormal_uncurry.comp (continuous_fst.prodMk continuous_const)))
      (continuous_conjNormal_uncurry.comp (continuous_snd.prodMk continuous_const))
  refine ⟨MulEquiv.ofBijective Ψ ⟨hinj, hsur⟩, ⟨hcont, hψ1, hker⟩, ?_⟩
  rintro Φ ⟨-, h1, h2⟩
  ext e'
  refine uq e' _ (h1 e') fun f => Subtype.ext ?_
  rw [← h2, MulAut.conjNormal_apply, MulAut.conjNormal_apply, ← h2, map_mul, map_mul, map_inv]

end AbsoluteGrothendieck.GenusZeroProLGluing
