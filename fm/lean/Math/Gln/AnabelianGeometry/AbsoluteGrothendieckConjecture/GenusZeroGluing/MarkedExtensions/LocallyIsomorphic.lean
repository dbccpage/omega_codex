import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroGluing.MarkedExtensions.OuterAction
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroGluing.MarkedExtensions.FreeGroupOuterActions

namespace AbsoluteGrothendieck.GenusZeroProLGluing
variable (l : ℕ) [Fact l.Prime]

theorem exists_markedIso_extending (hNG : FreeGroupLocalToGlobal l) (hCen : Cen_Cut l) (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] (χ : G →* ℤ_[l]ˣ) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E]
    (E' : Type) [Group E'] [TopologicalSpace E'] [IsTopologicalGroup E'] [CompactSpace E'] [T2Space E']
    [TotallyDisconnectedSpace E'] (pr : E →* G) (pr' : E' →* G) (n r : ℕ)
    (x : Fin n → pr.ker) (x' : Fin n → pr'.ker) (j : Fin (r + 2) → Fin n) (G' : Subgroup G) (𝒟 : Set (Subgroup G))
    (hχ : Continuous χ) (hF : Fre l (fun i : Fin (r + 2) => x (j i))) (hx : IsMarkedExtension₂ l χ pr x) (hx' : IsMarkedExtension₂ l χ pr' x')
    (hcov : Cov l χ G' 𝒟) (hloc : ∀ D ∈ 𝒟, ∃ θ : pr'.ker ≃* pr.ker, Iso D pr pr' x x' θ)
    (D₀ : Subgroup G) (hD₀ : D₀ ∈ 𝒟) (θ₀ : pr'.ker ≃* pr.ker) (h₀ : Iso D₀ pr pr' x x' θ₀) :
    ∃ Φ : E' ≃* E, (∀ f : pr'.ker, Φ (f : E') = (θ₀ f : E)) ∧ IsMarkedExtensionIso pr pr' x x' Φ ∧
      ∀ Φ' : E' ≃* E, IsMarkedExtensionIso pr pr' x x' Φ' → ∃ g ∈ pr.ker, ∀ e' : E', Φ' e' = g * Φ e' * g⁻¹ := by
  have := co_cpt hx.1
  have := co_cpt hx'.1
  choose s hs using hx.2.1
  choose s' hs' using hx'.2.1
  have hθ' : Continuous θ₀.symm := Continuous.continuous_symm_of_equiv_compact_to_t2 (f := θ₀.toEquiv) h₀.1
  have o1 := co_out hx (MulEquiv.refl pr.ker) continuous_id j (b := fun i => x (j i)) (fun i => IsConj.refl _) hs
  have o2 := co_out hx' θ₀ h₀.1 j (b := fun i => x (j i)) (fun i => h₀.2.1 _) hs'
  have loc : ∀ (D : Subgroup G) (θ : pr'.ker ≃* pr.ker), Iso D pr pr' x x' θ →
      A1 (fun i => x (j i)) (θ₀.symm.trans θ) ∧ Cnj D (θ₀.symm.trans θ)
        (fun σ : G => MulAut.congr (MulEquiv.refl pr.ker) (MulAut.conjNormal (s σ)))
        (fun σ : G => MulAut.congr θ₀ (MulAut.conjNormal (s' σ))) := by
    intro D θ h
    refine ⟨⟨h.1.comp hθ', fun c => ?_⟩, fun σ hσ => ?_⟩
    · have h1 := (θ₀.symm.trans θ).toMonoidHom.map_isConj (h₀.2.1 (j c))
      have e : (θ₀.symm.trans θ).toMonoidHom (θ₀ (x' (j c))) = θ (x' (j c)) := by simp
      rw [e] at h1
      exact h1.symm.trans (h.2.1 (j c))
    · obtain ⟨e, he, he'⟩ := h.2.2 (s' σ) (by rw [hs']; exact hσ)
      obtain ⟨u, hu⟩ := co_fib (pr := pr) (e := s σ) (e' := e) (by rw [he, hs, hs'])
      refine ⟨u, fun y => ?_⟩
      show MulAut.conjNormal (s σ) (θ (θ₀.symm y)) =
        u * θ (θ₀.symm (θ₀ (MulAut.conjNormal (s' σ) (θ₀.symm y)))) * u⁻¹
      rw [MulEquiv.symm_apply_apply, he', hu]
  obtain ⟨h1, h2⟩ := hNG G χ pr.ker r _ _ _ G' 𝒟 hχ hF o1 o2 hcov
    (fun D hD => by obtain ⟨θ, h⟩ := hloc D hD; exact ⟨_, loc D θ h⟩) D₀ hD₀ _ (loc D₀ θ₀ h₀).1 (loc D₀ θ₀ h₀).2
  have descentField1 := (hCen pr.ker r _ hF).2.1
  have hE : Eqv ⊤ pr pr' θ₀ := by
    intro e' _
    obtain ⟨u, hu⟩ := h1 (pr' e') (Subgroup.mem_top _)
    obtain ⟨v, hv⟩ := co_fib (pr := pr') (e := e') (e' := s' (pr' e')) (by rw [hs'])
    refine ⟨((θ₀ v * u⁻¹ : pr.ker) : E) * s (pr' e'), by rw [map_mul, (θ₀ v * u⁻¹).2, one_mul, hs], fun f => ?_⟩
    have h3 : MulAut.conjNormal (s (pr' e')) (θ₀ (θ₀.symm (θ₀ f))) =
        u * θ₀ (θ₀.symm (θ₀ (MulAut.conjNormal (s' (pr' e')) (θ₀.symm (θ₀ f))))) * u⁻¹ := hu (θ₀ f)
    simp only [MulEquiv.symm_apply_apply] at h3
    rw [conjNormal_ker_mul, h3, hv, map_mul, map_mul, map_inv]
    group
  obtain ⟨Φ, ⟨c1, c2, c3⟩, -⟩ := co_ext G E E' pr pr' θ₀ hx.1 hx'.1 hx'.2.1 h₀.1 descentField1 hE
  refine ⟨Φ, c3, ⟨c1, c2, fun c => ?_⟩, fun Φ' h' => ?_⟩
  · obtain ⟨g, hg⟩ := isConj_iff.1 (h₀.2.1 c).symm
    exact ⟨g, g.2, by rw [c3, ← hg]; rfl⟩
  · let θ : pr'.ker ≃* pr.ker :=
      { toFun := fun f => ⟨Φ' f, by rw [MonoidHom.mem_ker, h'.2.1]; exact f.2⟩
        invFun := fun f => ⟨Φ'.symm f, by rw [MonoidHom.mem_ker, ← h'.2.1, MulEquiv.apply_symm_apply]; exact f.2⟩
        left_inv := fun f => Subtype.ext (Φ'.symm_apply_apply _)
        right_inv := fun f => Subtype.ext (Φ'.apply_symm_apply _)
        map_mul' := fun f g => Subtype.ext (map_mul Φ' (f : E') (g : E')) }
    have hθ : ∀ f : pr'.ker, (θ f : E) = Φ' f := fun _ => rfl
    have hI : Iso D₀ pr pr' x x' θ := by
      refine ⟨continuous_induced_rng.2 (h'.1.comp continuous_subtype_val), fun c => ?_,
        fun e' _ => ⟨Φ' e', h'.2.1 e', fun f => Subtype.ext ?_⟩⟩
      · obtain ⟨g, hg, e⟩ := h'.2.2 c
        exact (isConj_iff.2 ⟨⟨g, hg⟩, Subtype.ext e.symm⟩).symm
      · rw [hθ, MulAut.conjNormal_apply, MulAut.conjNormal_apply, hθ, map_mul, map_mul, map_inv]
    obtain ⟨u, hu⟩ := h2 _ (loc D₀ θ hI).1 (loc D₀ θ hI).2
    refine ⟨u, u.2, fun e' => co_cen descentField1 ?_ fun f => Subtype.ext ?_⟩
    · rw [map_mul, map_mul, map_inv, u.2, h'.2.1, c2, one_mul, inv_one, mul_one]
    · have k : ∀ g : pr'.ker, Φ' g = u * Φ g * (u : E)⁻¹ := fun g => by
        have h3 : θ (θ₀.symm (θ₀ g)) = u * θ₀ (θ₀.symm (θ₀ g)) * u⁻¹ := hu (θ₀ g)
        rw [MulEquiv.symm_apply_apply] at h3
        rw [← hθ, h3, c3]; rfl
      obtain ⟨g, rfl⟩ := θ.surjective f
      have h4 := k (MulAut.conjNormal e' g)
      rw [MulAut.conjNormal_apply, map_mul, map_mul, map_mul, map_mul, map_inv, map_inv] at h4
      rw [MulAut.conjNormal_apply, MulAut.conjNormal_apply, hθ, h4, k g]
      group

theorem co_nE (hNG : FreeGroupLocalToGlobal l) (hCen : Cen_Cut l) : AuxiliaryStatement l := by
  intro G _ _ _ _ χ E _ _ _ _ _ _ E' _ _ _ _ _ _ pr pr' n r x x' j G' 𝒟 hχ hF hx hx' hcov hloc
  obtain ⟨D₀, hD₀⟩ := co_ne l hcov
  obtain ⟨θ₀, h₀⟩ := hloc D₀ hD₀
  obtain ⟨Φ, -, h⟩ := exists_markedIso_extending l hNG hCen G χ E E' pr pr' n r x x' j G' 𝒟 hχ hF hx hx' hcov hloc D₀ hD₀ θ₀ h₀
  exact ⟨Φ, h⟩

end AbsoluteGrothendieck.GenusZeroProLGluing
