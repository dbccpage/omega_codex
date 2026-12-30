import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CrossRatioCovering

noncomputable section
namespace ProPGrothendieck.AbsoluteGenusZero
open Multiplicative
open ProPGrothendieck.MeasureValuedCocycles (Pf)
open scoped Classical

theorem toZMod_eq_zero_iff_norm_lt_one₄ {p : ℕ} [Fact p.Prime] (x : ℤ_[p]) : PadicInt.toZMod x = 0 ↔ ‖x‖ < 1 := by
  rw [← RingHom.mem_ker, PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton, PadicInt.norm_lt_one_iff_dvd]

theorem isLocallyConstant_padicInt_toZMod {p : ℕ} [Fact p.Prime] : IsLocallyConstant (PadicInt.toZMod : ℤ_[p] → ZMod p) := by
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun x => ?_
  filter_upwards [Metric.ball_mem_nhds x one_pos] with y h
  rw [← sub_eq_zero, ← map_sub, toZMod_eq_zero_iff_norm_lt_one₄]
  simpa [dist_eq_norm] using h

theorem layerTowerIntersection_of_layersGenusZero (ly : LayersGenusZero) (tj : TowerIntersectionTrivial) : LayerTowerIntersection := by
  intro p _ n P _ _ _ S g o 𝓞 ne h
  refine tj p P g 𝓞 S.pro ne fun O hO => ?_
  obtain ⟨hg, l, hs⟩ := h O hO
  obtain ⟨⟨-, T, -, tv, -⟩, k, -⟩ := ly p n P S O l
  obtain ⟨o', ⟨ho, co⟩, -⟩ := tv o
  have fe := k.free T tv o' ho
  have inj : ∀ a ∈ T, ∀ b ∈ T, SameCuspClass O a b → a = b := fun a ha b hb c => (tv a).unique ⟨ha, .rfl⟩ ⟨hb, c⟩
  have no : ∀ b : T.erase o', ¬ SameCuspClass O b.1 o := fun b c =>
    (Finset.mem_erase.1 b.2).1 (inj _ (Finset.mem_erase.1 b.2).2 _ ho (c.trans co))
  refine ⟨hg, T.erase o', inferInstance, _, fe, fun i => ⟨_, hs _ (no i), coveringSubgroup_le 1, fun t lc ht y hy => ?_⟩⟩
  have q := k.ps i.1 o
  let w : ZMod p := toAdd (t ⟨_, fe.1 i⟩)
  let s : O →* Multiplicative (ZMod p) := MonoidHom.mk' (fun z => ofAdd (PadicInt.toZMod (ps O i.1 o z) * w)) fun x z => by
    rw [Subgroup.coe_mul, q.2.1 _ x.2 _ z.2, map_add, add_mul, ofAdd_add]
  have sl : IsLocallyConstant s :=
    (isLocallyConstant_padicInt_toZMod.comp_continuous (continuousOn_iff_continuous_domRestrict.1 q.1)).comp fun z => ofAdd (z * w)
  have pg : IsPGroup p (Multiplicative (ZMod p)) := .of_card (n := 1) (by simp)
  have e : t = s := (fe.2 _ pg fun j => t ⟨_, fe.1 j⟩).unique ⟨lc, fun j z u => congrArg t (Subtype.ext u)⟩ ⟨sl, fun j z u => by
    show ofAdd (PadicInt.toZMod (ps O i.1 o z) * w) = _
    rw [u, q.2.2]
    by_cases c : j = i
    · subst c
      simp [dv, no j, SameCuspClass.rfl, w]
    · have : ¬ SameCuspClass O j.1 i.1 := fun d => c (Subtype.ext (inj _ (Finset.mem_erase.1 j.2).2 _ (Finset.mem_erase.1 i.2).2 d))
      simp [dv, no j, this, ht j c ⟨_, fe.1 j⟩ rfl]⟩
  have d := ((k.mem _ _ _ _).1 hy).2
  rw [pow_one, ← PadicInt.norm_lt_one_iff_dvd, ← toZMod_eq_zero_iff_norm_lt_one₄] at d
  rw [e]
  show ofAdd (PadicInt.toZMod (ps O i.1 o y) * w) = 1
  rw [d, zero_mul, ofAdd_zero]

theorem layers_tower_for_one {p : ℕ} [Fact p.Prime] {r : ℕ} {P : Type} [Group P] [TopologicalSpace P] (S : CuspidalExtension.ProPSurfaceGroup p 0 r P) (o : Cusp₂ S) :
    {O | IsLayer₂ S O}.Nonempty ∧ ∀ O ∈ {O | IsLayer₂ S O}, (1 : P) ∈ O ∧ IsLayer₂ S O ∧ ∀ a, ¬ SameCuspClass O a o → sb O a o 1 ∈ {O | IsLayer₂ S O} :=
  ⟨⟨⊤, IsLayer₂.top⟩, fun O l => ⟨O.one_mem, l, fun _ c => IsLayer₂.step 1 l c⟩⟩

end ProPGrothendieck.AbsoluteGenusZero
