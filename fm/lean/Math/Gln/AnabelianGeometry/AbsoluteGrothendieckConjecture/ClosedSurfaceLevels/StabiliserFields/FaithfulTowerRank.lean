import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceLevels.IntermediateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LevelComparison.StabiliserFields.Theorem

namespace AbsoluteGrothendieck.ClosedGroupLevels.Fd
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal AbsoluteGrothendieck.LevelTreeComparison.Fd
open AbsoluteGrothendieck.L0 (Qb)
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem fd_D0 (hp : p ≠ 2) (D : Type) [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [CompactSpace D] [T2Space D]
    [TotallyDisconnectedSpace D] (L : Type) [Field L] [Algebra (Qb p) L] (ad : D →* RingAut L)
    (M : Type) [Field M] [Algebra (RatFunc (Qb p)) M] [FiniteDimensional (RatFunc (Qb p)) M] [Algebra (Qb p) M]
    [IsScalarTower (Qb p) (RatFunc (Qb p)) M] (j : M →ₐ[Qb p] L) (γ al : ℕ) (w : Fin al → D)
    (O : Fin al → Place (Qb p) L) (hP : ProP p D) (hfin : Finite (LocallyConstantCharacterModP p D)) (P0 : Place (Qb p) M)
    (hγ : FunctionFieldAdelesRiemannRoch.gen (Qb p) M = γ) (hL : Lin (Qb p) ad) (hfa : ∀ d : D, ad d = 1 ↔ d ∈ (⊥ : Subgroup D)) (hFx : Fix ad j)
    (hPlc : HasCuspStabilisers ad ⊥ w O) (hinj : ∀ (i i' : Fin al) (d : D), MapsPlaceTo ad d (O i) (O i') → i = i')
    (hw : ∀ i : Fin al, w i ≠ 1) : ∃ ρ : ℕ, Nat.card (LocallyConstantCharacterModP p D) = p ^ ρ ∧ (al = 0 → ρ ≤ 2 * γ) ∧
      (1 ≤ al → ρ + 1 ≤ 2 * γ + al ∧ 2 ≤ 2 * γ + al) := by
  have : Finite (ProLQuotients.locallyConstantZModChars p D) := hfin
  have hG : IsPGroup p (ProLQuotients.locallyConstantZModChars p D) := fun χ => ⟨1, Subtype.ext (MonoidHom.ext fun d => by
    rw [ProLQuotients.gr_coe_pow, pow_one]
    change Multiplicative.ofAdd (p • Multiplicative.toAdd _) = Multiplicative.ofAdd 0
    rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul])⟩
  obtain ⟨r, hr⟩ := IsPGroup.iff_card.1 hG
  replace hr : Nat.card (LocallyConstantCharacterModP p D) = p ^ r := hr
  obtain ⟨b, S, ρ, hb, hS, hc, hs, hA, -⟩ := faithful_tower_quotient_exists_places hL hfa hFx hPlc hinj
  subst hγ
  have key : ∀ T : Finset (Place (Qb p) M), T.Nonempty → IsHomUnramifiedOutside T ρ → r ≤ 2 * FunctionFieldAdelesRiemannRoch.gen (Qb p) M + T.card - 1 := by
    intro T hT hU
    have h1 := fd_cnt p (fd_in p) hp M (AlgebraicClosure M) T hT
    have := Nat.finite_of_card_ne_zero (h1.trans_ne (pow_ne_zero _ (Fact.out : p.Prime).ne_zero))
    refine (Nat.pow_le_pow_iff_right (Fact.out : p.Prime).one_lt).1 ?_
    rw [← hr, ← h1]
    refine Nat.card_le_card_of_injective (fun χ => ⟨χ.1.comp ρ, χ.2.comp_continuous hc, fun V O δ hV hI => by
      rw [MonoidHom.comp_apply, hU V O δ hV hI, map_one]⟩) fun χ χ' h => Subtype.ext (MonoidHom.ext fun y => ?_)
    obtain ⟨u, rfl⟩ := hs y
    exact DFunLike.congr_fun (congrArg Subtype.val h) u
  refine ⟨r, hr, fun h0 => ?_, fun h1 => ?_⟩
  · subst h0
    have := key {P0} (Finset.singleton_nonempty _) fun V O δ _ =>
      hA V O δ fun h => ((hS V).1 h).elim fun c _ => c.elim0
    rw [Finset.card_singleton] at this
    omega
  · have hcard := Tr.tr_card hb hS
    have h2 := key S (Finset.card_pos.1 (by omega)) hA
    have hr0 : r ≠ 0 := by
      rintro rfl
      have := (Nat.card_eq_one_iff_unique.1 (hr.trans (pow_zero p))).1
      exact hw ⟨0, h1⟩ (fd_d_triv p hP (e := Fin.elim0) (fun χ hχ _ => congrArg Subtype.val
        (Subsingleton.elim (⟨χ, hχ⟩ : LocallyConstantCharacterModP p D) ⟨1, IsLocallyConstant.const _⟩)) _)
    omega

end
end AbsoluteGrothendieck.ClosedGroupLevels.Fd
