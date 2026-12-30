import Gln.AnabelianGeometry.GrothendieckTeichmuller.Assembly.LemmasAlpha.Part01
noncomputable section
open Polynomial Filter Topology
namespace PadicSections.GrothendieckTeichmullerTheory.Y
open PadicSections.GrothendieckTeichmullerTheory.X
theorem x5_of_pm_eh_hs_c5_at (pm : AssemblyPremises) (heh : AssemblyAuxiliaryFirst) (hs : HS) (hc5 : C5) (hat : AssemblyAuxStatementB) : X5 := by
  intro xc _ _ xb xk xm x3 x4 xp _ m B K L _ _ _ s Fo hFo
  obtain ⟨hd, -, hn⟩ := s.hd
  have hi : IsIntegral K s.α := by
    by_contra h
    rw [minpoly.eq_zero h] at hn
    simp at hn
  have hm := minpoly.monic hi
  have hir := minpoly.irreducible hi
  obtain ⟨c1, c2⟩ := xc K s.i s.d _ hd hm hir hn s.spl
  obtain ⟨-, c3⟩ := xc K s.σ s.d _ hd hm hir hn s.spl
  obtain ⟨D, D1, hH, hle, hfin, y, hy, hy1⟩ := c1 Fo hFo
  obtain ⟨⟨a⟩, -⟩ := c2 D y hy
  obtain ⟨⟨a'⟩, -⟩ := c3 D y hy
  obtain ⟨⟨b⟩, -⟩ := c2 D1 y hy1
  obtain ⟨⟨b'⟩, -⟩ := c3 D1 y hy1
  have hlk : ∀ x : Option D.S, SidesLinkedAtCusp s a a' (x.map Subtype.val) := by
    rintro (_ | x)
    · exact x4 m B K L s D y a a' hy
    · exact xp m B K L s D y a a' hy D1 b b' x.1 hle hy1 (hfin _ x.2) (xk m B K L s D y a a' hy).1
        (x3 m B K L s D1 y b b' hy1 x.1 (hle.1 x.2) (hfin _ x.2))
  have h1 := xb K s.i s.d _ hd hm hir hn s.spl D y a hy
  have h2 := xb K s.σ s.d _ hd hm hir hn s.spl D y a' hy
  have h3 := xm m B K L s D y a a' hy
  have h4 := hat m B K L s D y a a' hy Fo hFo hH
  obtain ⟨θ, g1, g2, g3, g4⟩ := (Filter.Eventually.and h1 (Filter.Eventually.and h2
    (Filter.Eventually.and h3 (eventually_all.2 hlk)))).exists
  obtain ⟨ρ, ⟨rt, w, u, c, r, t, T⟩, ⟨rt', w', u', c', r', t', T'⟩, k3, k4⟩ :=
    (g1.and (g2.and (h4.and (eventually_all.2 g4)))).exists
  obtain ⟨A, A'⟩ := hc5 m B K L s D y a a' hy θ ρ rt w u c r t rt' w' u' c' r' t' T T'
  have hz : (minpoly K s.α).eval₂ s.i (s.ι s.α) = 0 := by
    rw [← hom_eval₂, ← aeval_def, minpoly.aeval, map_zero]
  obtain ⟨i', h, hh, e1, e2⟩ := A (g3 u u' T.me T'.me) (fun x n n' => k4 x _ n _ n') (rt.symm ⟨_, hz⟩)
  have p := (T.ro (rt.symm ⟨_, hz⟩)).2.1
  rw [Equiv.apply_symm_apply] at p
  exact k3 (rt' i') _ _ p (T'.ro i').2.1 ⟨h, hh, (A' _ _ h hh e1 e2).symm⟩
end PadicSections.GrothendieckTeichmullerTheory.Y
end
