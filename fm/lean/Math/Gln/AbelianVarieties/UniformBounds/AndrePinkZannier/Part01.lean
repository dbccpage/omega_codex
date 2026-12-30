import Gln.AbelianVarieties.UniformBounds.Part01
import Gln.AbelianVarieties.UniformBounds.AndrePinkZannier.Part02
import Gln.ZilberPink.Siegel.LieAlgebraStatements
import Gln.ZilberPink.SiegelEffective.EffectiveStatements.ComplexityDescent

set_option autoImplicit false
noncomputable section
open SiegelZilberPink

theorem AndrePinkZannierTheory.P.cpx (mov : AndrePinkZannierTheory.FibreSymplecticTranslation) (redn : SiegelZilberPink.N.SiegelReductionExplicit) (g6n : SiegelZilberPink.MumfordTateComplexityBound.G6n) (l2 : SiegelZilberPink.L2) (l4 : SiegelZilberPink.L4) (l11 : SiegelZilberPink.SpecialDomainsAdmissible) (l12 : SiegelZilberPink.LieTransportOfStructure) : AndrePinkZannierTheory.CPX := by
  intro g h R N s τ hτ σ hσ d
  obtain ⟨γ, a⟩ := (redn g).1 τ hτ
  obtain ⟨γ', b⟩ := (redn h).1 σ hσ
  replace a := AndrePinkZannierTheory.P.Cpx.up (Nat.le_add_right g h) ((redn g).2 _ a)
  replace b := AndrePinkZannierTheory.P.Cpx.up (Nat.le_add_left h g) ((redn h).2 _ b)
  have rp := one_div_pos.2 (AndrePinkZannierTheory.P.Cpx.pos (g + h))
  have rd : Reduced (1 / SiegelZilberPink.N.red (g + h)) (AndrePinkZannierTheory.blk (act γ.1 τ) (act γ'.1 σ)) := AndrePinkZannierTheory.P.Cpx.sum finSumFinEquiv rp.le a b
  obtain ⟨δ, e⟩ := (mov g h γ).2 γ'
  have k := l12 (g + h) _ ((l2 (g + h)).2.1 δ).1
  have d' := (k.2.2 _ _ (k.2.1 (AndrePinkZannierTheory.blk τ σ) (AbelianUniformBounds.P.MarkedBlockSum.sg finSumFinEquiv hτ hσ)).1).2.1 δ rfl N d
  rw [← (l2 (g + h)).1, e τ hτ σ hσ] at d'
  obtain ⟨-, q2, q3⟩ := s.2 _ le_rfl
  obtain ⟨κ, hκ, g6⟩ := g6n (g + h) _ rp R s.1 ((Nat.le_mul_of_pos_left _ four_pos).trans q3) (by
    rw [one_div, inv_inv]
    exact Nat.cast_le.2 q2)
  have l : (N + 2) ^ κ ≤ AbelianUniformBounds.pw 13 R N := Nat.pow_le_pow_right (Nat.succ_pos _) hκ
  refine ⟨γ, γ', a, b, rd, fun x m => Submodule.span_mono ?_ ((g6 _ _ ((l11 _ _).2.1 _ ((l4 _).2.2.2.2 _ rd.1).1).1).1 N rd d' m)⟩
  rintro y ⟨y1, z, y2, y3⟩
  generalize AbelianUniformBounds.pw 13 R N = X at l ⊢
  exact ⟨y1, z, y2, fun i j => (y3 i j).trans (by exact_mod_cast l)⟩
