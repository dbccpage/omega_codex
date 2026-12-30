import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.RankinSelberg.PeterssonNorm.Defs
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.RankinSelberg.ConjugatePolarised
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.LocalGlobal.WeilDeligneTwists
import Gln.Functoriality.SmallRank.LFunctions.RankinSelberg.Defs
open NumberField
open scoped ComplexConjugate
noncomputable section
namespace ArtinSoluble.X.A12.Norm
open ArtinGalois.EllipticWhittakerLocal ArtinGalois.SliceCentralCharacter DworkFamily.St ArtinGalois.PW ArtinGalois.AutomorphicHeckeAnalysis.MassGlobalUnfolding

section
variable {k : Fld} [NumberField k] [IsCMField k]

theorem conjOf_conjOf (w : RamanujanSelberg.Pl k) : conjOf (conjOf w) = w := by
  have h : ∃ w', UnitaryTraceFormula.IsConjugatePlace (conjOf w) w' := ⟨_, ConjPol.conjPl_iff.2 rfl⟩
  rw [conjOf, dif_pos h, ConjPol.conjPl_iff.1 h.choose_spec, ConjPol.conjOf_eq]

theorem exists_local_conjugation (w : RamanujanSelberg.Pl k) : ∃ e, cjE w (conjOf w) = some e ∧ AutomorphicRepresentationsGL.Ld.IsNormPreservingLocalIso e := by
  have o := AutomorphicRepresentationsGL.over_placeTransport (ConjPol.cc k) (conjOf (conjOf w))
  rw [ConjPol.conjOf_eq, conjOf_conjOf] at o
  obtain ⟨e, i, v⟩ := o.equiv
  refine ⟨e, ?_, i.norm_map_of_map_zero (map_zero e), o.residue_card_eq_of_over.symm⟩
  unfold cjE
  split_ifs with H
  swap; exact (H ⟨e, i.continuous, v⟩).elim
  have h := H.choose_spec
  exact congrArg _ <| DFunLike.coe_injective (((conjOf w).denseRange_algebraMap k).equalizer h.1 i.continuous (funext fun x => (h.2 x).trans (v x).symm))

open Classical in
theorem prod_above {M : Type} [CommMonoid M] (Sg : Finset (places k).V) (f : RamanujanSelberg.Pl k → M) :
    ∏ w ∈ above Sg, f w = ∏ v ∈ Sg, ∏ w ∈ {v.1, conjOf v.1}, f w := by
  have key (u v : (places k).V) (h : u.1 = conjOf v.1) : u.1 = v.1 := by
    have a : ¬ WellOrderingRel (conjOf u.1) u.1 := u.2
    rw [h, conjOf_conjOf] at a
    exact h.trans (((trichotomous_of WellOrderingRel _ _).resolve_left v.2).resolve_right a)
  refine Finset.prod_biUnion fun u _ v _ ne => Finset.disjoint_left.2 fun w a b => ne (Subtype.ext ?_)
  simp only [Finset.mem_insert, Finset.mem_singleton] at a b
  obtain rfl | rfl := a <;> obtain b | b := b
  exacts [b, key _ _ b, (key _ _ b.symm).symm, Function.Involutive.injective conjOf_conjOf b]
end

theorem d1_eq {K : Type} [Field K] {m : ℕ} (h : GL (Fin m) K) : QL.d1 h.val = (LocalHarmonicAnalysis.MirabolicRankinSelberg.emb m.le_succ h).val := by
  ext i j
  refine .trans ?_ (LocalHarmonicAnalysis.MirabolicRankinSelberg.upperLeftEmbedMatrix_apply h.val i j).symm
  simp only [QL.d1, Matrix.of_apply, Matrix.one_apply]
  grind

theorem map_emb {K L : Type} [Field K] [Field L] (f : K →+* L) {m : ℕ} (h : GL (Fin m) K) :
    Matrix.GeneralLinearGroup.map f (LocalHarmonicAnalysis.MirabolicRankinSelberg.emb m.le_succ h) = LocalHarmonicAnalysis.MirabolicRankinSelberg.emb m.le_succ (Matrix.GeneralLinearGroup.map f h) := by
  ext i j
  rw [Matrix.GeneralLinearGroup.map_apply, ← d1_eq, ← d1_eq]
  simp only [QL.d1, Matrix.of_apply]
  split_ifs <;> simp

theorem kirillovProduct_eq_const_mul {x : LocalCorrespondence.LF} (D : LocalCorrespondence.Ms x) (m : ℕ) : ∃ c : ℂ, c ≠ 0 ∧ ∀ W W' : x.G (m + 1) → ℂ,
    AutomorphicRepresentationsGL.intN (v := x.v) (fun h => W (LocalHarmonicAnalysis.MirabolicRankinSelberg.emb m.le_succ h) * conj (W' (LocalHarmonicAnalysis.MirabolicRankinSelberg.emb m.le_succ h))) = c * kirD D W W' := by
  obtain ⟨c, c0, h⟩ := LocalCorrespondence.jacquet_piatetski_shapiro_shalika_first_property x D m
  exact ⟨_, inv_ne_zero c0, fun W W' => by simp only [kirD, h, d1_eq, LocalCorrespondence.LocalFunctionalEquation.ev_val, inv_mul_cancel_left₀ c0]⟩

theorem prod_localKirillovProduct {k : Fld} [NumberField k] [IsCMField k] (g : GlobalChoices k) (n : ℕ) (Sg : Finset (places k).V) :
    ∃ c : ℂ, ∀ W W' : ∀ w : RamanujanSelberg.Pl k, GL (Fin (2 * n + 1)) (w.adicCompletion k) → ℂ,
      ∏ w ∈ above Sg, AutomorphicRepresentationsGL.intN (v := w) (fun h => W w (LocalHarmonicAnalysis.MirabolicRankinSelberg.emb (2 * n).le_succ h) * conj (W' w (LocalHarmonicAnalysis.MirabolicRankinSelberg.emb (2 * n).le_succ h))) =
        c * ∏ v ∈ Sg, localKirillovProduct g v W W' := by
  classical
  let I (W W' : ∀ w : RamanujanSelberg.Pl k, GL (Fin (2 * n + 1)) (w.adicCompletion k) → ℂ) (w : RamanujanSelberg.Pl k) :=
    AutomorphicRepresentationsGL.intN (v := w) fun h => W w (LocalHarmonicAnalysis.MirabolicRankinSelberg.emb (2 * n).le_succ h) * conj (W' w (LocalHarmonicAnalysis.MirabolicRankinSelberg.emb (2 * n).le_succ h))
  suffices ∀ v : (places k).V, ∃ c : ℂ, ∀ W W', ∏ w ∈ {v.1, conjOf v.1}, I W W' w = c * localKirillovProduct g v W W' by
    choose c h using this
    exact ⟨∏ v ∈ Sg, c v, fun W W' => (prod_above Sg (I W W')).trans (by simp only [h, Finset.prod_mul_distrib])⟩
  have bar (W W' w) : I (ConjugateWhittakerFunction · W) (ConjugateWhittakerFunction · W') w = I W W' (conjOf w) := by
    obtain ⟨e, h, t⟩ := exists_local_conjugation w
    refine .trans ?_ (t.symm.intN _)
    simp only [I, ConjugateWhittakerFunction, h, map_emb]
  intro v
  by_cases s : (places k).split v
  · obtain ⟨a, -, ha⟩ := kirillovProduct_eq_const_mul (g.Qs v s).D (2 * n)
    obtain ⟨b, -, hb⟩ := kirillovProduct_eq_const_mul (g.Qs v s).Dm (2 * n)
    refine ⟨a * b, fun W W' => ?_⟩
    rw [localKirillovProduct, dif_pos s, Finset.prod_pair (Ne.symm s), ← bar, ← (g.hs v s).1, mul_mul_mul_comm]
    exact congrArg₂ _ (ha _ _) (hb _ _)
  · obtain ⟨a, -, ha⟩ := kirillovProduct_eq_const_mul (g.Qi v s).Dx (2 * n)
    refine ⟨a, fun W W' => ?_⟩
    rw [localKirillovProduct, dif_neg s, not_not.1 s, Finset.pair_eq_singleton, Finset.prod_singleton, ← (g.hi v s).1]
    exact ha _ _

end ArtinSoluble.X.A12.Norm
