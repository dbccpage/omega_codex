import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DensityOnePlaces.Statement

namespace AbsoluteGrothendieck.ProLQuotientsDensityOne.DensityOneLocalToGlobal
open NumberField IsDedekindDomain AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.ProLQuotientsDensityOne
open AbsoluteGrothendieck.LocalLinesDensityOne (Gam Mark MarkedExtensionProperties LinesAtDensityOne LineGroupFromField)
noncomputable section

theorem localStepAtPlace_of_parts (p : ℕ) [Fact p.Prime] (hP : ProfiniteSurfaceGroupLocal.LocalTheoremAlgebraicForm p) (hT : MarkedExtensionProperties) (hL : LineGroupFromField p) (hU : Uni_Cut)
    (hG : Gm_Cut p) (hQ : Q_Cut p) (hB : EigenformsInRestrictionField p) : LocalStepStatement p := by
  intro k _ _ E _ _ _ _ _ _ pr ε m x _ v hm hε hc hs hPre hMk ⟨hp, _, _, ι, x', hι, hx, hH, hW⟩
  have hM : Mark pr x := hT k E pr (m + 3) x (by omega) hc hs hPre hMk
  obtain ⟨g1, g2, g3, g4, g5⟩ := hG k E pr m x ι x' hc hs hPre hMk hι hx
  have : CompactSpace (Gam pr p ι) := isCompact_iff_compactSpace.1 g1.isCompact
  have q := hP hp ⊤ (Gam pr p ι) (prT pr p ι) 0 (m + 3) Fin.elim0 Fin.elim0 x' isOpen_univ g2 g3 (by omega)
    (by omega) g4 g5 hH
  obtain ⟨KK, _, _, ac, t, y, a1, a2⟩ := hQ k E pr m x ι x' hM g3 hx q
  obtain ⟨Ω, _, _, _, _, _, ι', π, l0, l1⟩ := hL k E pr m x ι ⊥ KK ac t y hM bot_le hι
    (fun τ => (g3 ⟨τ, trivial⟩).imp fun _ h => congrArg Subtype.val h) a2
  obtain ⟨ε', e1, e2, e3⟩ := hU k E pr ε m x ℚ_[p] y Ω ι' π hm hε hM a2.inj l0
  refine ⟨y, a2.inj, ε', e1, e2, fun M hM' => e3 M (l1 ε M (fun l hl u hu => ?_)
    (hB hp k E pr ε m x ι x' KK ac t y M hM g1 g2 g3 hx g4 g5 a1 a2 (hW M hM')))⟩
  rw [Subgroup.mem_bot.1 hu]
  have h := hl.2 1 pr.ker.one_mem 1 pr.ker.one_mem
  rw [one_mul] at h
  exact left_eq_add.1 h

theorem as_row (hT : MarkedExtensionProperties) (hD : LinesAtDensityOne) (hL : ∀ (p : ℕ) [Fact p.Prime], LocalStepStatement p) (hE : ExactPointFromLevels)
    (hG : GluingLocalExponents) : DensityOneProLTheorem := by
  intro k _ _ E _ _ _ _ _ _ pr ε m x e P d he hB hε hc hs hPre hMk hd hV hden hloc
  have hM : Mark pr x := hT k E pr (m + 3) x (by omega) hc hs hPre hMk
  have hm : 1 ≤ m := by
    rcases hB with h | h | ⟨n0, h1, h2, -⟩ <;> omega
  obtain ⟨z, z0, z1, z2, z3, -⟩ := hD k E pr ε m x e d P he hB hε hM hd hV hden fun v hv => by
    obtain ⟨p, _, _, hR⟩ := hloc v hv
    obtain ⟨y, hy⟩ := hL p k E pr ε m x v hm hε hc hs hPre hMk hR
    exact ⟨ℚ_[p], _, _, _, y, (hE k E pr ε m x d v p ℚ_[p] _ y Fact.out hε hM hd hR.2.1 hR.2.2.1 hy).1⟩
  refine ⟨z, z0, z1, z2, z3, hG k E pr ε m x P z hε hc hs hPre hMk hden fun v hv => ?_⟩
  obtain ⟨p, _, _, hR⟩ := hloc v hv
  obtain ⟨y, hy⟩ := hL p k E pr ε m x v hm hε hc hs hPre hMk hR
  have h := (hE k E pr ε m x d v p ℚ_[p] _ y Fact.out hε hM hd hR.2.1 hR.2.2.1 hy).2 z z0 z3
  obtain ⟨y1, ε', y2, y3, y4⟩ := hy
  exact ⟨ℚ_[p], _, _, _, y, ε', hR.2.1, y1, y2, y3, fun M hM' => y4 M (Or.inl (hM'.trans hR.2.2.1)), h⟩

end
end AbsoluteGrothendieck.ProLQuotientsDensityOne.DensityOneLocalToGlobal
