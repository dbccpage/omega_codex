import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LevelComparison.Unramified.RanksUnderConjugation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LevelComparison.IdentificationStatements

namespace AbsoluteGrothendieck.LevelTreeComparison.Un
open AbsoluteGrothendieck.LevelTreeComparison.Ba
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem riemannHurwitzFormula_of_levelTrees (hL : LevelTrees p) (hO : OneCaseStatement p) (hT : TwistedConjugationAction p) (hF : Fld_Cut p) (hE : Eq_Cut p) : RiemannHurwitzFormula p := by
  intro hp Γ E _ _ _ _ _ _ π g n α β x hH N N' V' h1 h2 h3 hV' hV de de' r1 r2
  have hN : IsOpen (N : Set π.ker) := Subgroup.isOpen_mono h2 h1
  obtain ⟨-, ⟨L, hLI⟩, -⟩ := hL hp Γ E π g n α β x hH N hN
  obtain ⟨e1, -, e3, -⟩ := hE hp Γ E π g n α β x hH N N' h1 h2 h3
  have hal : HasNonvanishingFlag π x N N' V' := by_contra fun h =>
    ((hO hp Γ E π g n α β x hH N hN).1 _ (Or.inl hV)).2.1.ne' (e1 V' hV' h)
  have key : ∀ (KK' : Type) [Field KK'] [Algebra (L0.Qb p) KK'] (ac' : Sv π N' V' →* RingAut KK'), Tw π x N' V' ac' →
      V'.relIndex (N ⊓ nz V') * de ≤ (Op p N').relIndex (CentraliserModProPResidual₂ p N' V' ⊓ N) * de' ∧
      (V'.relIndex (N ⊓ nz V') * de = (Op p N').relIndex (CentraliserModProPResidual₂ p N' V' ⊓ N) * de' →
        (∀ X' ∈ LevelFlags π x N', X' ≤ V' → Im p N X' ≠ Op p N) ∧ GenBy (N ⊓ nz V') (CentraliserModProPResidual₂ p N' V' ⊓ N) (de + 1) ∧
          ∃ (h : ∀ a : (N ⊓ nz V' : Subgroup π.ker), ((a : π.ker) : E) ∈ Sv π N' V') (γ m : ℕ)
            (z : Fin m → (N ⊓ nz V' : Subgroup π.ker)) (X : Fin m → Subgroup π.ker),
            LsF π x N' V' (N ⊓ nz V') (CentraliserModProPResidual₂ p N' V' ⊓ N) z X ∧
            ProfiniteSurfaceGroupLocal.IsGaloisTowerRamifiedAtCusps (L0.Qb p) (rs π ac' (N ⊓ nz V') h) ((CentraliserModProPResidual₂ p N' V' ⊓ N).subgroupOf (N ⊓ nz V')) z γ ∧
            2 * γ + m = de + 2) := by
    intro KK' _ _ ac' hTw
    obtain ⟨h, γ, m, ρ, al, z, X, a, f1, f2, f3, f4, f5, f6, f7, -, f9⟩ :=
      hF hp Γ E π g n α β x hH N N' h1 h2 h3 V' hV' KK' ac' hTw L.F1 L.q hLI.2.1
    have hX : ∀ Y ∈ LevelFlags π x N', Y ≤ V' → ∃ j : Fin m, Im p N Y = Op p N ↔ Im p N (X j) = Op p N := fun Y hY l => by
      obtain ⟨j, ⟨s, hs, rfl⟩, -⟩ := f1.2 Y hY l
      exact ⟨j, Im_cj_eq_Op_iff (Subgroup.le_normalizer hs.1) _⟩
    have h4 : 1 ≤ al := by
      obtain ⟨-, Y, hY, l, ne⟩ := hal
      obtain ⟨j, hj⟩ := hX Y hY l
      obtain ⟨i, -⟩ := (f4 j).1 fun h => ne (hj.2 h)
      exact i.pos
    have h5 := e3 V' _ γ m ρ al z X a hV' f1 f3 f4 h4 f5 f6 (f9 h4).1
    have h6 := Rk_unique₂ f6 r1
    have h7 : al ≤ m := by simpa using Fintype.card_le_of_injective a f3
    obtain ⟨g1, g2⟩ := f7 de' r2
    have h8 : (de : ℤ) = 2 * γ - 2 + al := by omega
    have hfin : V'.relIndex (N ⊓ nz V') ≠ 0 := by
      have e : V' = N' ⊓ (N ⊓ nz V') := by
        rw [← inf_assoc, inf_eq_left.2 h2, ((hO hp Γ E π g n α β x hH N' h1).1 _ (Or.inl hV')).2.2.2]
      have : CompactSpace π.ker := isCompact_iff_compactSpace.1
        (isClosed_singleton.preimage hH.2.1 : IsClosed (π.ker : Set E)).isCompact
      have := Subgroup.quotient_finite_of_isOpen N' h1
      have : N'.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
      have h9 : N'.relIndex (N ⊓ nz V') ≠ 0 := Subgroup.FiniteIndex.index_ne_zero
      rwa [← Subgroup.inf_relIndex_right, ← e] at h9
    have hpos : (0 : ℤ) < V'.relIndex (N ⊓ nz V') := by exact_mod_cast Nat.pos_of_ne_zero hfin
    have h9 : (V'.relIndex (N ⊓ nz V') : ℤ) * de ≤ V'.relIndex (N ⊓ nz V') * (2 * γ - 2 + m) :=
      mul_le_mul_of_nonneg_left (by omega) hpos.le
    refine ⟨by exact_mod_cast h9.trans g1, fun heq => ?_⟩
    have h10 : (V'.relIndex (N ⊓ nz V') : ℤ) * de = (Op p N').relIndex (CentraliserModProPResidual₂ p N' V' ⊓ N) * de' := by exact_mod_cast heq
    have h11 := le_antisymm g1 (h10 ▸ h9)
    have h12 : (2 * γ - 2 + m : ℤ) = de := mul_left_cancel₀ hpos.ne' (h11.trans h10.symm)
    obtain ⟨g3, g4⟩ := g2 h11
    obtain rfl : al = m := by omega
    refine ⟨fun Y hY l hd => ?_, by rwa [show 2 * γ + al - 1 = de + 1 by omega] at g3, h, γ, al, z, X, f1, g4, by omega⟩
    obtain ⟨j, hj⟩ := hX Y hY l
    exact (f4 j).2 (Finite.injective_iff_surjective.1 f3 j) (hj.1 hd)
  obtain ⟨KK, _, _, ac, hTw⟩ := (hT hp Γ E π g n α β x hH N' h1 V' hV').1
  exact ⟨(key KK ac hTw).1, fun heq => ⟨((key KK ac hTw).2 heq).1, ((key KK ac hTw).2 heq).2.1,
    fun KK' _ _ ac' h => ((key KK' ac' h).2 heq).2.2⟩⟩

end
end AbsoluteGrothendieck.LevelTreeComparison.Un
