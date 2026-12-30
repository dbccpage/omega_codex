import Gln.ArtinConjecture.AllFields.PatchedComplexes.MeasureSequences.Defs
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.WeierstrassPolynomials
import Gln.ArtinConjecture.AllFields.PatchedComplexes.MeasureSequences.WeierstrassDivision
import Gln.ArtinConjecture.AllFields.PatchedComplexes.MeasureSequences.WeierstrassPolynomial
namespace ArtinAllFields.CyclicPatchedModules.MeasureSequences
open CategoryTheory ArtinSoluble ArtinSoluble.CA Iwasawa IsLocalRing Fld.Lev EisensteinContinuation₃
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S : F.Lev} {n N : ℕ} {O C : Type} [CommRing O] [IsCoef p O] [CommRing C]
  {Pa : Patched E O} {Th : Theory E O}

open WeierstrassDivision₂ EisensteinLadder.WeierstrassPreparation₂ in
set_option maxHeartbeats 1000000 in
theorem exists_div (H : IsReal Pa Th) (hS : S.Large) (deep : S.IsDeep) {γ} (ax : S.IsAxis γ) {U : OpenSubgroup S.LevelClassGroup} (hU : CommGroup.torsion S.LevelClassGroup ≤ U.toSubgroup)
    [Fintype (S.LevelClassGroup ⧸ U.toSubgroup)] {𝔰 : Ideal (S.𝔸 O (n + 1))} {θ : S.BoundedMeasures 𝔰} (hθ : Th.IsKatz θ) : ∃ k : ℕ,
    (Function.Bijective fun z : ((S.LevelClassGroup ⧸ U.toSubgroup) × Fin k → S.𝔸 O (n + 1)) × Iwasawa (S.𝔸 O (n + 1)) (QuotientTimesPadicInt U) =>
      ∑ i, z.1 i • of (S.𝔸 O (n + 1)) (mono i.1 i.2) + z.2 * push _ (toAx U γ) (Pa.tail (.id (S.Tor (n + 1))) le_rfl 0)) ∧
    ∀ (C : Type) [CommRing C] [IsLocalRing C] [IsArtinianRing C] (x : Pt O (S.Tor (n + 1)) C), x.centre = 𝔰 →
      (θ.weier γ (x.fin U)).Monic ∧ (θ.weier γ (x.fin U)).natDegree = k ∧ ∀ i : (S.LevelClassGroup ⧸ U.toSubgroup) × Fin k,
        ∃ (u : Cˣ) (Λ : Iwasawa (S.𝔸 O (n + 1)) (QuotientTimesPadicInt U) →ₗ[S.𝔸 O (n + 1)] S.𝔸 O (n + 1)),
          u * x (Λ (of _ (mono i.1 i.2))) = 1 ∧ (∀ i' ≠ i, x (Λ (of _ (mono i'.1 i'.2))) = 0) ∧
          u * x (Λ (of _ (mono 1 k))) = -((θ.weier γ (x.fin U)).coeff i.2).coeff i.1 ∧
          ∀ M, Vanishes θ x M → ∀ h, x (Λ (h * push _ (toAx U γ) M)) = 0 := by
  obtain ⟨W₀, d, ass, prep⟩ := main' O n (⟨le_rfl, fun _ a b => (b a).elim⟩ : S.DeepLE S) ax
  replace prep := prep hθ.reduces
  obtain ⟨ev, Z, mon, fst, u, al, dv⟩ := exists_univ O (S.Tor (n + 1)) U γ (toAx U γ) fun _ => rfl
  have as : Associated (ev (W₀.map ((Pt.univ O _).fin U))) (push _ (toAx U γ) (Pa.tail (.id (S.Tor (n + 1))) le_rfl 0)) := by
    rw [ev_map fst u]
    refine (ass Z).trans ?_
    rw [al, Patched.tail, Finset.filter_true_of_mem fun _ _ => Nat.zero_le _, map_prod]
    refine .prod _ _ _ fun i _ => ?_
    rw [Pt.map_pull, mulTw, Pt.germ_pull_prod]
    exact ((H.imports.katz_zeta (S := S) (by first | exact hS.toFull | exact hS.full)).symm.map (shift _)).map (push _ (toAx U γ))
  refine ⟨W₀.natDegree, Div.bij (mn := fun q j => of _ (mono q j)) mon (by simpa using dv d 0) (d.monic.natDegree_map _) as, fun C _ _ _ x e => ?_⟩
  subst e
  obtain ⟨o, N, dvd, rat⟩ := weier_fin x prep hθ.seed.eis_le U
  have m := prep.monic (y := x.fin U) (o (.id _))
  have deg := prep.deg (y := x.fin U) (o (.id _))
  refine ⟨m, deg, fun i => ?_⟩
  obtain ⟨D, _, g, Φ, c, root, v, Λ, a1, a2, a3, a4⟩ := Div.form (mn := fun q j => of _ (mono q j)) mon (dv d N) x m deg
    (by rwa [Polynomial.map_pow, Polynomial.map_map, ← fin_comp]) rat i
  have e : (Z.map Φ).fst = (x.fin U).map g := by
    rw [Pt.fst, Pt.map_pull, ← Pt.fst, fst]
    exact RingHom.ext fun a => (c _).trans (congrArg g (RingHom.congr_fun (fin_comp (Pt.univ O _) x U) a).symm)
  have y : (Z.map Φ).along γ = (((Pt.univ O _).germ S.LevelClassGroup).map (push _ (toAx U γ)).toRingHom).map Φ := congrArg (Pt.map · Φ) al
  refine ⟨v, Λ, a1, a2, a3, fun M van h => a4 _ ((Φ.map_mul ..).trans (mul_eq_zero_of_right _ ?_))⟩
  have := van D (g.comp (algebraMap C _)) ((Z.map Φ).along γ) (by rw [along_fst, e, fst_fin]) ((Pt.augIdeal_le_ker _).2 fun a t => Units.ext (by
    have : toAx U γ a = 1 := Prod.ext ((QuotientGroup.eq_one_iff _).2 (hU t)) (γ.toMonoidHom.isOfFinOrder t).eq_one'
    rw [y]; simp [Pt.coe_chr, Pt.map_apply, Pt.germ_of, this]))
    ((prep.associated_pull_eval_map (y := x.fin U) (o (.id _)) (o g) e).eq_zero_iff.2 (by rw [← root, ← u]; rfl))
  rw [y] at this
  simpa [Pt.map_apply, Pt.germ_apply, Pt.univ] using this

end ArtinAllFields.CyclicPatchedModules.MeasureSequences
