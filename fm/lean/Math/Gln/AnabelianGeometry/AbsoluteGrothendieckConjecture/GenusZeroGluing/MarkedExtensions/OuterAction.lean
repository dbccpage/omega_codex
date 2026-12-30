import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroGluing.MarkedExtensions.SameOuterAction

namespace AbsoluteGrothendieck.GenusZeroProLGluing
open Filter Topology
variable {l : ℕ} [Fact l.Prime]

theorem pw_map_continuous {F F' : Type} [Group F] [TopologicalSpace F] [Group F'] [TopologicalSpace F'] {x y : F} {u : ℤ_[l]}
    (h : IsPadicPower₂ l x u y) (t : F →* F') (ht : Continuous t) : IsPadicPower₂ l (t x) u (t y) := by
  obtain ⟨e, h1, h2, h3⟩ := h
  exact ⟨t.comp e, ht.comp h1, by rw [MonoidHom.comp_apply, h2], by rw [MonoidHom.comp_apply, h3]⟩

theorem co_fib {E G : Type} [Group E] [Group G] {pr : E →* G} {e e' : E} (h : pr e = pr e') :
    ∃ u : pr.ker, ∀ f : pr.ker, MulAut.conjNormal e f = u * MulAut.conjNormal e' f * u⁻¹ := by
  refine ⟨⟨e * e'⁻¹, by rw [MonoidHom.mem_ker, map_mul, map_inv, h, mul_inv_cancel]⟩, fun f => Subtype.ext ?_⟩
  simp only [Subgroup.coe_mul, Subgroup.coe_inv, MulAut.conjNormal_apply]
  group

theorem conjNormal_ker_mul {E G : Type} [Group E] [Group G] {pr : E →* G} (u : pr.ker) (e : E) (f : pr.ker) :
    MulAut.conjNormal ((u : E) * e) f = u * MulAut.conjNormal e f * u⁻¹ := by
  apply Subtype.ext
  simp only [Subgroup.coe_mul, Subgroup.coe_inv, MulAut.conjNormal_apply]
  group

theorem co_cpt {E G : Type} [Group E] [TopologicalSpace E] [CompactSpace E] [Group G] [TopologicalSpace G]
    [T2Space G] {pr : E →* G} (h : Continuous pr) : CompactSpace pr.ker :=
  isCompact_iff_compactSpace.1 (isClosed_eq h continuous_const : IsClosed {e : E | pr e = 1}).isCompact

theorem co_out {G : Type} [Group G] [TopologicalSpace G] [T2Space G] {χ : G →* ℤ_[l]ˣ}
    {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E] {pr : E →* G}
    {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [T2Space F] {n r : ℕ} {x : Fin n → pr.ker}
    (hx : IsMarkedExtension₂ l χ pr x) (θ : pr.ker ≃* F) (hθ : Continuous θ) (j : Fin r → Fin n) {b : Fin r → F}
    (hb : ∀ i : Fin r, IsConj (θ (x (j i))) (b i)) {s : G → E} (hs : ∀ σ : G, pr (s σ) = σ) :
    IsCuspScalingOuterAction l χ b fun σ : G => MulAut.congr θ (MulAut.conjNormal (s σ)) := by
  have := co_cpt hx.1
  have hθ' : Continuous θ.symm := Continuous.continuous_symm_of_equiv_compact_to_t2 (f := θ.toEquiv) hθ
  have ap : ∀ (e : E) (y : F), MulAut.congr θ (MulAut.conjNormal e) y = θ (MulAut.conjNormal e (θ.symm y)) :=
    fun _ _ => rfl
  have cj : Continuous fun q : E × pr.ker => θ (MulAut.conjNormal q.1 q.2) := hθ.comp continuous_conjNormal_uncurry
  refine ⟨fun σ => cj.comp (f := fun y : F => (s σ, θ.symm y)) (continuous_const.prodMk hθ'), fun σ τ => ?_,
    fun σ₀ N hN hNo => ?_, fun σ c => ?_⟩
  · obtain ⟨u, hu⟩ := co_fib (pr := pr) (e := s σ * s τ) (e' := s (σ * τ)) (by rw [map_mul, hs, hs, hs])
    refine ⟨θ u, fun y => ?_⟩
    rw [ap, ap, ap, MulEquiv.symm_apply_apply, ← MulAut.mul_apply, ← map_mul, hu, map_mul, map_mul, map_inv]
  · have H := hx.1.isClosedMap.eventually_nhds_fiber (p := fun e : E => ∃ u : F, ∀ f : pr.ker,
        θ (MulAut.conjNormal e f) * (u * θ (MulAut.conjNormal (s σ₀) f) * u⁻¹)⁻¹ ∈ N) σ₀ fun e₀ he₀ => by
      obtain ⟨u, hu⟩ := co_fib (pr := pr) (e := e₀) (e' := s σ₀) (by rw [hs]; exact he₀)
      have h1 : ∀ᶠ e in 𝓝 e₀, ∀ f ∈ (Set.univ : Set pr.ker),
          θ (MulAut.conjNormal e f) * (θ (MulAut.conjNormal e₀ f))⁻¹ ∈ N := by
        refine isCompact_univ.eventually_forall_of_forall_eventually fun f _ => ?_
        have c2 : Continuous fun q : E × pr.ker =>
            θ (MulAut.conjNormal q.1 q.2) * (θ (MulAut.conjNormal e₀ q.2))⁻¹ :=
          cj.mul (cj.comp (f := fun q : E × pr.ker => (e₀, q.2)) (continuous_const.prodMk continuous_snd)).inv
        refine (hNo.preimage c2).mem_nhds ?_
        show _ * _ ∈ N
        rw [mul_inv_cancel]; exact N.one_mem
      refine h1.mono fun e he => ⟨θ u, fun f => ?_⟩
      have := he f (Set.mem_univ f)
      rwa [hu, map_mul, map_mul, map_inv] at this
    refine H.mono fun σ hσ => ?_
    obtain ⟨u, hu⟩ := hσ (s σ) (hs σ)
    exact ⟨u, fun y => hu (θ.symm y)⟩
  · obtain ⟨g, hg⟩ := hx.2.2 (s σ) (j c)
    obtain ⟨g₀, hg₀⟩ := isConj_iff.1 (hb c)
    have h1 := pw_map_continuous (pw_map_continuous hg θ.toMonoidHom hθ) (MulAut.conj g₀).toMonoidHom
      (show Continuous fun y : F => g₀ * y * g₀⁻¹ by fun_prop)
    rw [hs] at h1
    refine ⟨g₀ * θ g * (MulAut.congr θ (MulAut.conjNormal (s σ)) g₀)⁻¹, ?_⟩
    have e1 : (MulAut.conj g₀).toMonoidHom (θ.toMonoidHom (x (j c))) = b c := hg₀
    have e2 : MulAut.congr θ (MulAut.conjNormal (s σ)) (θ (x (j c))) = θ (MulAut.conjNormal (s σ) (x (j c))) := by
      rw [ap, MulEquiv.symm_apply_apply]
    rw [e1] at h1
    convert h1 using 1
    show _ = g₀ * θ (g * _ * g⁻¹) * g₀⁻¹
    rw [← hg₀, map_mul, map_mul, map_inv, e2, map_mul, map_mul, map_inv]
    group

end AbsoluteGrothendieck.GenusZeroProLGluing
