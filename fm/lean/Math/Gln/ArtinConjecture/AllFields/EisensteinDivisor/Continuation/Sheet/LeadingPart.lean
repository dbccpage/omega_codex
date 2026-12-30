import Gln.ArtinConjecture.AllFields.Complexes.Transitions
import Gln.ArtinConjecture.AllFields.CharacterSpaces.Basic
import Gln.ArtinConjecture.AllFields.CharacterSpaces.Measure
noncomputable section
namespace ArtinAllFields.EisensteinContinuation₃.Sh
open ArtinSoluble Iwasawa IsLocalRing Fld.Lev
open Sheet hiding IsCoord ev
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {O : Type} [CommRing O] [IsCoef p O] {Th : Theory E O}
  {S : F.Lev} {n k N : ℕ} {j : Fin (n + 1)} {R R' : Type} [CommRing R] [CommRing R']

theorem head_apply (t : S.Tor k) (i : Fin N) : head S k N t i = if h : i.1 < k then t ⟨i, h⟩ else 1 := rfl

theorem head_emb (h : k ≤ N) (i : Fin k) (a : S.H) : head S k N (S.emb i a) = S.emb (i.castLE h) a := by
  funext l
  simp only [head_apply, emb_apply, Fin.ext_iff, Fin.val_castLE]
  split_ifs <;> first | rfl | omega

section
variable (x : Pt O (S.Tor N) R)

theorem head_self : x.pull (head S N N) = x := by
  rw [show head S N N = .id _ from ContinuousMonoidHom.ext fun t => funext fun i => dif_pos i.2, Pt.pull_id]

theorem head_trunc : (x.pull (head S (k + 1) N)).pull (S.trunc k) = x.pull (head S k N) := by
  rw [Pt.pull_pull]
  refine congrArg _ (ContinuousMonoidHom.ext fun t => funext fun i => (?_ : head S (k + 1) N (S.trunc k t) i = _))
  simp only [head_apply, Sd.trunc_apply, Fin.snoc]
  split_ifs <;> first | rfl | omega

theorem rat_head (h : k ≤ N) (a c : Fin k) : rat (x.pull (head S k N)) a c = rat x (a.castLE h) (c.castLE h) := by
  rw [rat, Pt.pull_pull]
  refine congrArg (fun f => (x.pull f).zp) (ContinuousMonoidHom.ext fun t => (?_ : head S k N ((S.glob a / S.glob c) t) = _))
  simp only [glob_div, map_mul, map_inv, head_emb h]

theorem map_IU_pull_eq_castLE (h : k ≤ N) (i : Fin k) : (S.GlobalCharacterIdeal O i).map (x.pull (head S k N)) = (S.GlobalCharacterIdeal O (i.castLE h)).map x :=
  eq_of_forall_ge_iff fun K => by simp only [map_globalCharacterIdeal_le_iff, Pt.chr_pull, head_emb h]

theorem tors_head : (tors O _).map (x.pull (head S k N)) ≤ (tors O _).map x := by
  simp only [tors, Pt.map_augIdeal, Pt.chr_pull]
  exact Ideal.span_mono (Set.image_subset_iff.2 fun t h => ⟨_, (head S k N).toMonoidHom.isOfFinOrder h, rfl⟩)

theorem eis_head (h : k ≤ N) : (S.eis O _).map (x.pull (head S k N)) ≤ (S.eis O _).map x := by
  simp only [Fld.Lev.eis, Ideal.map_sup, Ideal.map_iSup, map_IU_pull_eq_castLE x h, Ideal.map_span, Set.image_singleton, map_natCast]
  exact sup_le_sup_left (iSup_comp_le (fun i => (S.GlobalCharacterIdeal O i).map x) _) _

variable [IsLocalRing R]

theorem ratios_head (h : k ≤ N) (a c : Fin k) : S.ratios (x.pull (head S k N)).centre a c = S.ratios x.centre (a.castLE h) (c.castLE h) :=
  Ideal.ext fun μ => by rw [mem_ratios, mem_ratios, rat_head x h]

variable {x}

theorem isT_head (h : k ≤ N) {i : Fin k} {a} : S.IsChartUnit (x.pull (head S k N)).centre i a ↔ S.IsChartUnit x.centre (i.castLE h) a := by
  simp only [IsChartUnit, ratios_head x h]
  exact and_congr_right fun _ => ⟨fun H l lt => H ⟨l, Nat.lt_trans lt i.2⟩ lt, fun H l lt => H _ lt⟩

theorem near_head (hx : S.Near x) (h : k ≤ N) : S.Near (x.pull (head S k N)) := hx.of_le (eis_head x h) fun c c0 => by
  simp only [ratios_head x h]
  obtain ⟨a, lt, l, u⟩ := hx.seed.seed (c.castLE h) c0
  exact ⟨⟨a, Nat.lt_trans lt c.2⟩, lt, l, fun b hb z => Fin.castLE_injective h (u _ hb z)⟩
end

theorem near_low [IsLocalRing R] [IsAdicComplete (maximalIdeal R) R] {x : Pt O (S.Tor (n + 2)) R} (le : S.eis O _ ≤ x.centre)
    (sp : IsRegularChainOffColumn S j (S.ratios x.centre)) : S.Near (x.pull (head S (j + 1) _)) := by
  have h : j.1 + 1 ≤ n + 2 := by omega
  refine .of_complete ⟨Ideal.comap_isPrime _ _, Ideal.le_comap_of_map_le ((eis_head x h).trans (Ideal.map_le_of_le_comap le)), fun c c0 => ?_⟩
  simp only [ratios_head x h]
  have ne : c.castLE h ≠ j.succ := Fin.ne_of_val_ne c.2.ne
  refine ⟨⟨c - 1, by omega⟩, Nat.sub_one_lt c0.ne', sp.link _ _ (Nat.sub_add_cancel c0) ne, fun b hb z => Fin.ext (?_ : b.1 = c - 1)⟩
  have : ¬ b.1 + 1 < c := fun l => sp.zeta _ _ l ne z
  omega

theorem L_head [IsLocalRing R] [IsLocalRing R'] {x : Pt O (S.Tor N) R} {𝔰 : Ideal (S.𝔸 O k)} (θ : S.BoundedMeasures 𝔰) {g : R →+* R'}
    (h : S.Near (x.pull (head S k N))) (h' : S.Near ((x.map g).pull (head S k N))) (le : (x.pull (head S k N)).centre ≤ 𝔰) :
    θ.L ((x.map g).pull (head S (k + 1) N)) = mapCoeff _ g (θ.L (x.pull (head S (k + 1) N))) := by
  refine θ.map_L_level (x := x.pull (head S (k + 1) N)) (g := g) ?_ ?_
  · rw [toTor_self, Pt.pull_id, head_trunc]; exact h.over le
  · rw [toTor_self, Pt.pull_id, ← Pt.map_pull, head_trunc]; exact h'.over (((x.pull (head S k N)).centre_map_le g).trans le)

end ArtinAllFields.EisensteinContinuation₃.Sh
