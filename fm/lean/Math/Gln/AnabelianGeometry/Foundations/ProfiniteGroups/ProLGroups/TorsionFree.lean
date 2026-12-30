import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.ProLGroups.Statement

namespace PadicSections
namespace G

def CgLift (l : ℕ) (G : Type) [Group G] [TopologicalSpace G] : Prop :=
  ∀ H : Subgroup G, IsOpen (H : Set G) → ∀ χ : CgChar l H, ∀ c : ℕ, ∀ hc : 1 ≤ c,
    ∃ ψ : H →* Multiplicative (ZMod (l ^ c)), IsOpen ((ψ.ker : Subgroup H) : Set H) ∧
      ∀ h : H, ZMod.castHom (dvd_pow_self l (Nat.one_le_iff_ne_zero.mp hc)) (ZMod l) (Multiplicative.toAdd (ψ h)) =
        Multiplicative.toAdd (χ.1 h)

def UnitResidueNotKilledByPow : Prop :=
  ∀ (l a : ℕ), l.Prime → ∀ x : ZMod (l ^ (a + 1)),
    ZMod.castHom (dvd_pow_self l (Nat.succ_ne_zero a)) (ZMod l) x ≠ 0 → (l ^ a) • x ≠ 0

theorem cgTorsFree_of {l : ℕ} {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [TotallyDisconnectedSpace G] (hl : l.Prime) (hP : CgProL l G) {d : ℕ}
    (hd : CgD l (⊤ : Subgroup G) d) (hA : NotMemFrattiniOfNotMem l) (hS : OpenSubgroupsSeparateOne)
    (hSt : StableOpenNormalSubgroup l) (hU : UnitResidueNotKilledByPow) (hL : CgLift l G) :
    ∀ (g : G) (a : ℕ), g ^ (l ^ a) = 1 → g = 1 := by
  intro g a hga
  by_contra hg
  obtain ⟨W, hW, -, hgW⟩ := hS G g hg ⊤ isOpen_univ
  obtain ⟨N, hNn, hNo, hNW, -, -⟩ :=
    hSt G d hl hP hd (MulEquiv.refl G) continuous_id W hW
  have hgN : g ∉ N := fun h => hgW (hNW h)
  obtain ⟨χ, hχ⟩ := hA G hl hP N hNn hNo g hgN
  have hHo : IsOpen ((N ⊔ Subgroup.zpowers g : Subgroup G) : Set G) :=
    Subgroup.isOpen_mono le_sup_left hNo
  obtain ⟨ψ, -, hψ⟩ := hL _ hHo χ (a + 1) (by omega)
  set h : (N ⊔ Subgroup.zpowers g : Subgroup G) :=
    ⟨g, Subgroup.mem_sup_right (Subgroup.mem_zpowers g)⟩ with hh
  have h1 : h ^ (l ^ a) = 1 := Subtype.ext (by simpa [hh] using hga)
  have h2 : (l ^ a) • Multiplicative.toAdd (ψ h) = 0 := by
    rw [← toAdd_pow, ← map_pow, h1, map_one, toAdd_one]
  refine hU l a hl (Multiplicative.toAdd (ψ h)) ?_ h2
  rw [hψ h]
  intro h0
  exact hχ (by simpa using congrArg Multiplicative.ofAdd h0)

end G
end PadicSections
