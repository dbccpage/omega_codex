import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.GrothendieckTeichmuller.Part02

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory.ProfiniteBraidAction

section
variable (br : ∀ n, G (PlaneConfiguration (Fin (n + 1))) →ₜ* Hat (Br n)) (ρ : AuxiliaryTeichmullerType)

theorem profinitePathMap_fg_mk {I J : Type} (j : J ↪ I) (g : G (PlaneConfiguration I)) :
    profinitePathMap (fg j) (profinitePathMap mk g) = profinitePathMap mk (profinitePathMap (forgetConfiguration j) g) := by
  rw [← profinitePathMap_comp, ← profinitePathMap_comp]; rfl

theorem braidRep_forget_perm_conj (ha : ArtinConfigurationData br)
    (hc : ∀ n, ∀ g ∈ ProfiniteFundamentalGroup (e0 (n + 1)), ρ n (profinitePathMap mk g) = qq n (br n g))
    (n : ℕ) (τ : Equiv.Perm (Fin (n + 1))) (p : G (PlaneConfiguration (Fin (n + 1))))
    (hp : p ∈ P (e0 (n + 1)) (forgetConfiguration τ.toEmbedding (e0 (n + 1))))
    (a : M (Fin (n + 1))) (q : G (M (Fin (n + 1)))) (hq : q ∈ P (mk (e0 (n + 1))) a)
    (h1 : ρ n q = 1) (g : G (M (Fin (n + 1)))) (hg : g ∈ ProfiniteFundamentalGroup a) :
    ρ n (profinitePathMap (fg τ.toEmbedding) g) =
      ρ n (profinitePathMap (fg τ.toEmbedding) q) * ρ n (profinitePathMap mk p) * (qq n (br n p))⁻¹ * ρ n g *
      (ρ n (profinitePathMap (fg τ.toEmbedding) q) * ρ n (profinitePathMap mk p) * (qq n (br n p))⁻¹)⁻¹ := by
  obtain ⟨k, hk, e⟩ := ha.onto (n + 1) (q⁻¹ * g * q)
    (mem_Pi.2 (P.mul (P.mul (P.inv hq) (mem_Pi.1 hg)) hq))
  have hk' := P.map (forgetConfiguration τ.toEmbedding) (mem_Pi.1 hk)
  have e1 := hc n _ (mem_Pi.2 (P.mul (P.mul (P.inv hp) hk') hp))
  have e2 := hc n k hk
  simp only [map_mul, map_inv, ha.rel] at e1
  rw [← profinitePathMap_fg_mk, ← e2, e] at e1
  simp only [map_mul, map_inv, h1, inv_one, one_mul, mul_one] at e1
  generalize ρ n (profinitePathMap (fg τ.toEmbedding) g) = A at e1 ⊢
  generalize ρ n (profinitePathMap (fg τ.toEmbedding) q) = B at e1 ⊢
  generalize ρ n (profinitePathMap mk p) = C at e1 ⊢
  generalize qq n (br n p) = D at e1 ⊢
  generalize ρ n g = E at e1 ⊢
  calc A = B * C * (C⁻¹ * (B⁻¹ * A * B) * C) * (B * C)⁻¹ := by group
    _ = _ := by rw [e1]; group

theorem braidRep_permutation_conj (hk : Ker) (ha : ArtinConfigurationData br) (hb : ∀ n a b, Set.BijOn (ρ n) (P a b) (AuxiliaryBraidTypeOfRank n))
    (hc : ∀ n, ∀ g ∈ ProfiniteFundamentalGroup (e0 (n + 1)), ρ n (profinitePathMap mk g) = qq n (br n g)) :
    (∀ n (τ : Equiv.Perm (Fin (n + 1))) a, ∃ b, ∀ g ∈ ProfiniteFundamentalGroup a,
      ρ n (profinitePathMap (fg τ.toEmbedding) g) = b * ρ n g * b⁻¹) ∧
    (∀ n a b, ∃ τ : Equiv.Perm (Fin (n + 1)), ∃ u ∈ AuxiliaryBraidTypeOfRank n, ∀ g ∈ ProfiniteFundamentalGroup a,
      ρ n (profinitePathMap (fg τ.toEmbedding) g) = u * b * ρ n g * (u * b)⁻¹) := by
  refine ⟨fun n τ a => ?_, fun n a b => ?_⟩
  · obtain ⟨q, hq, h1⟩ := (hb n (mk (e0 (n + 1))) a).surjOn (AuxiliaryBraidTypeOfRank n).one_mem
    have := ha.conn (n + 1)
    exact ⟨_, braidRep_forget_perm_conj br ρ ha hc n τ _ (cls_mem (PathConnectedSpace.somePath _ _)) a q hq h1⟩
  · obtain ⟨q, hq, h1⟩ := (hb n (mk (e0 (n + 1))) a).surjOn (AuxiliaryBraidTypeOfRank n).one_mem
    obtain ⟨x, hx⟩ := (hk n).1 b⁻¹
    obtain ⟨τ, p, hp, e⟩ := ha.all n x
    refine ⟨τ, ρ n (profinitePathMap (fg τ.toEmbedding) q) * ρ n (profinitePathMap mk p),
      (AuxiliaryBraidTypeOfRank n).mul_mem ((hb n _ _).mapsTo (P.map _ hq)) ((hb n _ _).mapsTo (P.map _ hp)),
      fun g hg => ?_⟩
    have := braidRep_forget_perm_conj br ρ ha hc n τ p hp a q hq h1 g hg
    rwa [e, hx, inv_inv] at this
end

end PadicSections.GrothendieckTeichmullerTheory.ProfiniteBraidAction
