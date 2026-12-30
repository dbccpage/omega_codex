import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.ProLGroups.Defs

namespace PadicSections
namespace G

def FreeOfSchreierCount (l : ℕ) : Prop :=
  ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [TotallyDisconnectedSpace G] (d : ℕ), l.Prime → CgProL l G → 1 ≤ d →
    CgD l (⊤ : Subgroup G) d →
    (∀ H : Subgroup G, IsOpen (H : Set G) → CgD l H (H.index * (d - 1) + 1)) →
    ∀ x : Fin d → G, (∀ χ₁ χ₂ : CgChar l (⊤ : Subgroup G),
      (∀ i, χ₁.1 ⟨x i, Subgroup.mem_top _⟩ = χ₂.1 ⟨x i, Subgroup.mem_top _⟩) → χ₁ = χ₂) →
    CgFreeOn l x

def NotMemFrattiniOfNotMem (l : ℕ) : Prop :=
  ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [TotallyDisconnectedSpace G], l.Prime → CgProL l G →
    ∀ N : Subgroup G, N.Normal → IsOpen (N : Set G) → ∀ g : G, g ∉ N →
      ∃ χ : CgChar l (N ⊔ Subgroup.zpowers g),
        χ.1 ⟨g, Subgroup.mem_sup_right (Subgroup.mem_zpowers g)⟩ ≠ 1

def FiniteOrbitOpenCentralizer : Prop :=
  ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [TotallyDisconnectedSpace G] (g : G) (U : Subgroup G), IsOpen (U : Set G) →
    Set.Finite {h : G | ∃ u ∈ U, h = u * g * u⁻¹} →
    ∃ C : Subgroup G, IsOpen (C : Set G) ∧ C ≤ U ∧ ∀ c ∈ C, c * g = g * c

def OpenSubgroupsSeparateOne : Prop :=
  ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [TotallyDisconnectedSpace G] (g : G), g ≠ 1 → ∀ V : Subgroup G, IsOpen (V : Set G) →
    ∃ W : Subgroup G, IsOpen (W : Set G) ∧ W ≤ V ∧ g ∉ W

def StableOpenNormalSubgroup (l : ℕ) : Prop :=
  ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [TotallyDisconnectedSpace G] (d : ℕ), l.Prime → CgProL l G → CgD l (⊤ : Subgroup G) d →
    ∀ σ : G ≃* G, Continuous σ → ∀ V : Subgroup G, IsOpen (V : Set G) →
      ∃ N : Subgroup G, N.Normal ∧ IsOpen (N : Set G) ∧ N ≤ V ∧
        N ≤ N.comap σ.toMonoidHom ∧ N ≤ N.comap σ.symm.toMonoidHom

def InfiniteOpenConjugates (G : Type) [Group G] [TopologicalSpace G] : Prop :=
  ∀ g : G, g ≠ 1 → ∀ U : Subgroup G, IsOpen (U : Set G) →
    Set.Infinite {h : G | ∃ u ∈ U, h = u * g * u⁻¹}

def CgEigF (l : ℕ) {G : Type} [Group G] [TopologicalSpace G] (σ : G ≃* G) : Prop :=
  ∀ H : Subgroup G, IsOpen (H : Set G) → H ≤ H.comap σ.toMonoidHom →
    H ≤ H.comap σ.symm.toMonoidHom → ∀ h : H, σ h.1 = h.1 → ∀ χ : CgChar l H, χ.1 h = 1

theorem infiniteOpenConjugates_of_faithful {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [TotallyDisconnectedSpace G] (hO : FiniteOrbitOpenCentralizer) (hS : OpenSubgroupsSeparateOne)
    (hF : CgFaithful G) : InfiniteOpenConjugates G := by
  intro g hg U hU hfin
  obtain ⟨C, hC, hCU, hcomm⟩ := hO G g U hU hfin
  obtain ⟨W, hW, hWC, hgW⟩ := hS G g hg C hC
  obtain ⟨N, -, -, hNW, hfa⟩ := hF W hW
  obtain ⟨n, hn, hne⟩ := hfa g (fun h => hgW (hNW h))
  exact hne (hcomm n (hWC (hNW hn))).symm

theorem eq_one_of_fixed_of_eigen {l : ℕ} {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [TotallyDisconnectedSpace G] (hl : l.Prime) (hP : CgProL l G) {d : ℕ}
    (hd : CgD l (⊤ : Subgroup G) d) (hA : NotMemFrattiniOfNotMem l) (hS : OpenSubgroupsSeparateOne) (hSt : StableOpenNormalSubgroup l)
    (σ : G ≃* G) (hσ : Continuous σ) (hE : CgEigF l σ) : ∀ g : G, σ g = g → g = 1 := by
  intro g hfix
  by_contra hg
  obtain ⟨W, hW, -, hgW⟩ := hS G g hg ⊤ isOpen_univ
  obtain ⟨N, hNn, hNo, hNW, hN1, hN2⟩ := hSt G d hl hP hd σ hσ W hW
  have hgN : g ∉ N := fun h => hgW (hNW h)
  obtain ⟨χ, hχ⟩ := hA G hl hP N hNn hNo g hgN
  have hfix' : σ.symm g = g := by
    conv_lhs => rw [← hfix]
    simp
  have hHo : IsOpen ((N ⊔ Subgroup.zpowers g : Subgroup G) : Set G) :=
    Subgroup.isOpen_mono le_sup_left hNo
  have h1 : N ⊔ Subgroup.zpowers g ≤ (N ⊔ Subgroup.zpowers g).comap σ.toMonoidHom := by
    refine sup_le (fun x hx => Subgroup.mem_sup_left (hN1 hx)) ?_
    rw [Subgroup.zpowers_le]
    show σ g ∈ N ⊔ Subgroup.zpowers g
    rw [hfix]; exact Subgroup.mem_sup_right (Subgroup.mem_zpowers g)
  have h2 : N ⊔ Subgroup.zpowers g ≤ (N ⊔ Subgroup.zpowers g).comap σ.symm.toMonoidHom := by
    refine sup_le (fun x hx => Subgroup.mem_sup_left (hN2 hx)) ?_
    rw [Subgroup.zpowers_le]
    show σ.symm g ∈ N ⊔ Subgroup.zpowers g
    rw [hfix']; exact Subgroup.mem_sup_right (Subgroup.mem_zpowers g)
  exact hχ (hE _ hHo h1 h2 ⟨g, Subgroup.mem_sup_right (Subgroup.mem_zpowers g)⟩ hfix χ)

end G
end PadicSections
