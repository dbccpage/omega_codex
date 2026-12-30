import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.Axis
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.FieldTowers.OneStep
noncomputable section
namespace ArtinAllFields.EisensteinLadder.MassSymbols
open ArtinSoluble Gal IsLocalRing EisensteinContinuation₃
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F F' : Fld E} {O R : Type} [CommRing O] [IsCoef p O] [CommRing R]
  {Th : Theory E O} {n m j : ℕ} {A : Set (Place p)} {S T V : F.Lev} {γ : 𝔾 p → ℤ_[p]} {f : 𝔾 p → ℤ} {ψ : F.G → ZMod p}

theorem locPt_mono {b} {P : GPt F n R} (h : IsLocPt b S P) (le : S ≤ T) : IsLocPt b T P :=
  { h with unr := fun g m => h.unr g (m.imp fun _ => And.imp_left (mt (le ·))), η_zero := fun w c => h.η_zero w fun k => c ⟨k.1, le k.2⟩ }

theorem deep_down {w : Place p} (h : w.IsDeep F'.G) : w.IsDeep F.G := ⟨h.1, fun g m => by
  obtain ⟨k, hk, -, e⟩ := F'.G.exists_pow_mem_of_index_ne_zero Subgroup.FiniteIndex.index_ne_zero g
  obtain ⟨c, ho, -, -, z, -⟩ := F.exists_cyc
  have := (z (⟨g, m.2⟩ ^ k)).2 (h.2 ⟨pow_mem m.1 k, e⟩)
  rw [FieldTowers₂.IsAdd.pow (ho ⟨_, isLevel_pPlaces _⟩).1] at this
  exact (z ⟨g, m.2⟩).1 (by simpa [hk.ne'] using this)⟩

theorem exists_level (s : F.IsStep F' ψ) {L : Set (Place p)} (st : IsStable F.G L) (un : UnramOutside F.G F'.G L) {U : F'.Lev} (d : U.IsDeep) (al : U.set ⊆ L) :
    ∃ B : F.Lev, B.IsDeep ∧ B.set ⊆ L ∧ U.set ⊆ B.set ∧ ψ ∈ B.homs (ZMod p) := by
  obtain ⟨S, dS, h⟩ := s.exists_level
  obtain ⟨a, b, c⟩ := S.mem_homs_zmod.1 h
  have lv := S.isLevel.union (T := {w | ∃ g ∈ F.G, g • w ∈ U}) ⟨fun a ha w ⟨g, hg, m⟩ => ⟨g * a⁻¹, mul_mem hg (inv_mem ha), by simpa [mul_smul]⟩,
    U.isLevel.finite.subset (Set.image_subset_iff.2 fun w ⟨g, _, m⟩ => ⟨_, m, by simp⟩)⟩
  refine ⟨⟨_ ∩ L, ⟨fun g hg w m => ⟨lv.stable g hg w m.1, st g hg w m.2⟩, lv.finite.subset (Set.image_mono Set.inter_subset_left)⟩,
    Set.subset_inter lv.2 (U.isLevel.2.trans al)⟩, ?_, Set.inter_subset_right, fun w m => ⟨.inr ⟨1, one_mem _, by rwa [one_smul]⟩, al m⟩,
    (Fld.Lev.mem_homs_zmod _).2 ⟨a, b, fun w o g i => (em (w ∈ S)).elim (fun m => (s.ker g).1 (un w (fun k => o ⟨.inl m, k⟩) ⟨i, g.2⟩)) (c w · g i)⟩⟩
  rintro w ⟨m | ⟨g, hg, m⟩, -⟩
  · exact dS w m
  · rw [← inv_smul_smul g w]; exact (d _ m).imp ((isLevel_pPlaces F.G).stable _ (inv_mem hg) _) fun k => (deep_down k).smul (inv_mem hg)

theorem cross_step {Z γ'} (c : IsCross S T γ Z V γ') (f1 : F.F1) (d : T.IsDeep) (a : ZMod p) :
    ∃ K, F.IsStep K (fun g => BaseChange₃.bar γ' g - a * PadicInt.toZMod (γ g)) ∧ (fun g => BaseChange₃.bar γ' g - a * PadicInt.toZMod (γ g)) ∈ T.homs (ZMod p) ∧
      (∃ g ∈ K.G, γ g = 1) ∧ ∀ w ∈ S, w.Split F.G K.G := by
  obtain ⟨hom, ⟨g, mg, one⟩, -⟩ := axis_iff.1 c.axis
  lift g to F.G using mg
  have bar {η} (h : η ∈ T.homs ℤ_[p]) : BaseChange₃.bar η ∈ T.homs (ZMod p) := ⟨fun a b => by simp [BaseChange₃.bar, h.1], fun g m => by simp [BaseChange₃.bar, h.2 g m]⟩
  set ψ := fun g => BaseChange₃.bar γ' g - a * PadicInt.toZMod (γ g)
  have mem : ψ ∈ T.homs (ZMod p) := sub_mem (bar c.hom) (Submodule.smul_mem _ a (bar (V.homs_mono c.le'.le hom)))
  have van w (m : w ∈ S) (g : F.G) (d : ↑g ∈ w.D) : ψ g = 0 := by simp [ψ, BaseChange₃.bar, c.van' w (c.le.le m) g d, FieldTowers₂.toZMod_eq_zero.2 (c.van w m g ⟨d, g.2⟩)]
  obtain ⟨i, z, ne⟩ : ∃ i : F.G, γ i = 0 ∧ ψ i ≠ 0 := by
    by_contra! n
    refine c.fresh (V.mem_homs_zmod.2 ⟨(bar c.hom).1, (T.mem_homs_zmod.1 (bar c.hom)).2.1, fun w o i m => ?_⟩)
    have z := (V.mem_homs_padic.1 hom).2.2 w o i m
    simpa [ψ, z] using n i z
  clear_value ψ
  obtain ⟨K, s⟩ := FieldTowers₂.mk_step d mem (fun z => ne (congrFun z i)) (fun w m g d _ => van w (S.isLevel.2 m) g d)
    fun w m => (f1 w m).imp fun g k => ⟨k.1, k.2, van w (S.isLevel.2 m) g k.1⟩
  refine ⟨K, s, mem, ⟨_, (s.ker (g * i ^ (-ψ g / ψ i).val)).2 ?_, (hom.1 _ _).trans ?_⟩, fun w m g k => (s.ker ⟨g, k.2⟩).2 (van w m _ k.1)⟩
  · rw [mem.1, FieldTowers₂.IsAdd.pow_val mem.1]; simp [ne]
  · simp only [FieldTowers₂.IsAdd.pow (f := fun g : F.G => γ g) hom.1, one, z, smul_zero, add_zero]

end ArtinAllFields.EisensteinLadder.MassSymbols
