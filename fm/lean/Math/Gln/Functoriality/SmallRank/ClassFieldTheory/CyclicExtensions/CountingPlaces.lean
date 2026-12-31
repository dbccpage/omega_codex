import Gln.Functoriality.SmallRank.ClassFieldTheory.CyclicExtensions.LocalComponents
open NumberField IsDedekindDomain
open scoped Classical
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AutomorphicTensorProduct
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory AutomorphicRepresentationsGL

section
variable {k k' : Fld} [NumberField k] [NumberField k'] {d : ℕ} {s : G} {σ : k' ≃+* k'} {η : Hecke k}

theorem mem_placesAbove_iff_placeUnder_eq {h : k ≤ k'} {v : Pl k} {w : Pl k'} : w ∈ WeilDeligneTheory.F.PlacesOverHom (incl h) v ↔ und h w = v :=
  WeilDeligneTheory.F.mem_placesOverHom.trans (below_eq_iff _ _ _).symm

theorem Tv_incl_eq_ov (h : k ≤ k') (v : Pl k) : WeilDeligneTheory.F.PlacesOverHom (incl h) v = BaseChangeAndInduction.ov h v := by
  ext w; rw [mem_placesAbove_iff_placeUnder_eq, mem_placesOver₅]

theorem card_mul (C : CycExt k k' d s σ η) (hd : d.Prime) (v : Pl k) :
    (BaseChangeAndInduction.ov C.le v).card * (η.loc v).ker.index = d := by
  have hs := WeilDeligneTheory.F.finrank_sum (c := incl C.le) v
  rw [finrank_cyc C hd] at hs
  have : ∀ w : WeilDeligneTheory.F.PlacesOverHom (incl C.le) v, (letI := (WeilDeligneTheory.F.exT w).toAlgebra;
      Module.finrank (WeilDeligneTheory.F.FinitePlaceCompletion v) (WeilDeligneTheory.F.FinitePlaceCompletion w.1)) = (η.loc v).ker.index := fun w =>
    local_degree_eq_index_ker C hd v w.1 (mem_placesAbove_iff_placeUnder_eq.1 w.2) (WeilDeligneTheory.F.exT w) (WeilDeligneTheory.F.isContinuousExtension_placesOverHom w)
  rw [Finset.sum_congr rfl fun w _ => this w, Finset.sum_const, Finset.card_univ, Fintype.card_coe, smul_eq_mul] at hs
  rw [← Tv_incl_eq_ov]; exact hs

theorem index_pos (C : CycExt k k' d s σ η) (hd : d.Prime) (v : Pl k) : (η.loc v).ker.index ≠ 0 := by
  intro h0; have := card_mul C hd v; rw [h0, mul_zero] at this; exact hd.ne_zero this.symm

theorem splitIn_iff (C : CycExt k k' d s σ η) (hd : d.Prime) (v : Pl k) : SplitIn C.le v ↔ η.loc v = 1 := by
  have cm := card_mul C hd v
  unfold SplitIn
  rw [ncard_places_above_eq_card_ov, relfinrank_cyc C hd]
  constructor
  · intro hc
    rw [hc] at cm
    have : (η.loc v).ker.index = 1 := by
      have := Nat.eq_of_mul_eq_mul_left hd.pos (cm.trans (mul_one d).symm); exact this
    rw [Subgroup.index_eq_one] at this
    ext b; exact congrArg Units.val ((MonoidHom.mem_ker).1 (this ▸ Subgroup.mem_top b))
  · intro h1
    have : (η.loc v).ker = ⊤ := by rw [h1]; exact MonoidHom.ker_one
    rw [this, Subgroup.index_top, mul_one] at cm
    exact cm

theorem not_splitIn_iff (C : CycExt k k' d s σ η) (hd : d.Prime) (v : Pl k) :
    ¬ SplitIn C.le v ↔ ∃ w, BaseChangeAndInduction.ov C.le v = {w} := by
  have cm := card_mul C hd v
  have dv : (BaseChangeAndInduction.ov C.le v).card ∣ d := ⟨_, cm.symm⟩
  unfold SplitIn
  rw [ncard_places_above_eq_card_ov, relfinrank_cyc C hd, ← Finset.card_eq_one]
  rcases hd.eq_one_or_self_of_dvd _ dv with h | h
  · rw [h]; exact ⟨fun _ => rfl, fun _ e => hd.one_lt.ne e⟩
  · rw [h]; exact ⟨fun x => (x rfl).elim, fun e => (hd.one_lt.ne' e).elim⟩

end
end AutomorphicTensorProduct
