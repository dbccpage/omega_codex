import Gln.ArtinConjecture.AllFields.CharacterSpaces.Level.Main
import Gln.ArtinConjecture.AllFields.BaseChange.Main.InitialPoints
noncomputable section
set_option linter.unusedSectionVars false
namespace ArtinAllFields.Sheet.LevelChange₄
open ArtinSoluble Iwasawa IsLocalRing Fld.Lev
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S T : F.Lev} {N n : ℕ} {O R R' : Type}
  [CommRing O] [IsCoef p O] [CommRing R] [CommRing R']
variable {Th : Theory E O} {B X : Type} [CommRing B] [IsLocalRing B] [CommRing X] [IsLocalRing X] {𝔰 𝔱 : Ideal (S.𝔸 O (n + 1))}

theorem general_up (hS : S.Large) (hT : T.Large) (le : S ≤ T) (h : S.IsSeedPt 𝔰) (h' : T.IsSeedPt (BaseChange₃.upSeed le 𝔰))
    (m : Minimal S.IsSeedPt 𝔱) : T.IsSeedPt (levelRaisedIdeal le 𝔱) ∧ T.IsRegularPt (levelRaisedIdeal le 𝔱) := by
  have uS := BaseChange₃.hypU_of_full hS.toFull
  have uT := BaseChange₃.hypU_of_full hT.toFull
  have := m.1.prime
  have sp : ∀ 𝔭 ∈ BaseChange₃.quots S 𝔱, BaseChange₃.Spares S T 𝔭 := fun 𝔭 hp w hw _ => by
    refine BaseChange₃.general_spares uS m ?_ hp
    obtain ⟨I, J, ne, c, -⟩ := hp
    obtain ⟨i, hi, -⟩ := Finset.not_subset.1 fun s => ne (Finset.eq_of_subset_of_card_le s c.ge)
    obtain ⟨j, -, hj⟩ := Finset.not_subset.1 fun s => ne (Finset.eq_of_subset_of_card_le s c.le).symm
    by_contra! k
    refine (BaseChange₃.ratios_free hT.toFull h' (ne_of_mem_of_not_mem hi hj)).2 w hw ?_
    rw [(BaseChange₃.ratios_upSeed uS uT le).1, BaseChange₃.collides_down]
    intro g hg
    rw [Sd.mem_ratios]
    simp only [map_sub, map_one, mapCoeff_of, push_of]
    exact augIdeal_le.1 (tors_le h) _ ((S.glob i / S.glob j).toMonoidHom.isOfFinOrder (k g hg))
  exact ⟨(BaseChange₃.isSeedPt_up uS uT le m.1 fun i j lt => sp _ (BaseChange₃.ratios_mem_quots lt.ne)).1,
    BaseChange₃.isRegularPt_up uS uT le m.1.eis_le (BaseChange₃.general_regular hS m) sp⟩

theorem Univ.on_and_hecke_eq_of_univ {y : Pt O (S.Tor (n + 1)) B} {π : B →+* X} {z : Pt O (T.Tor (n + 1)) X} (U : Univ Th 𝔰 y π z) (P : Th.ComplexesTheorems) :
    Th.IsPointOfSheet z ∧ ∀ w ∉ T, Th.hecke z (F.prime w) = Th.hecke (dn S z) (F.prime w) := by
  have hs : S.IsSeedPt 𝔰 := U.centre ▸ U.raise.low.near.seed
  have hs' := U.near.seed
  rw [U.centre_up] at hs'
  obtain ⟨𝔱, l, m⟩ := BaseChange₃.exists_general hs
  obtain ⟨ht, reg⟩ := general_up U.PS.large U.PT.large U.le hs hs' m
  have := m.1.prime
  obtain ⟨Q, _, hQ⟩ : ∃ Q : Ideal B, Q.IsPrime ∧ Q.comap y = 𝔱 :=
    letI := y.toAlgebra
    (Ideal.comap_map_eq_self_iff_of_isPrime 𝔱).1 (comap_map_of_flat U.chart.flat m.1.prime
      (ne_top_of_le_ne_top (maximalIdeal.isMaximal B).ne_top ((Ideal.map_mono l).trans U.along.map.le)))
  have := U.chart.noetherian
  have := U.chart.isFFinite
  obtain ⟨C, _, _, g, al⟩ := Sheet.exists_along p (Ideal.map_le_iff_le_comap.2 (m.1.eis_le.trans hQ.ge))
  have := al.noetherian
  have c : (y.map g).centre = 𝔱 := (congrArg (Ideal.comap y) al.comap).trans hQ
  have nr : S.Near (y.map g) := ⟨by rw [map_pt]; exact al.complete, by rw [c]; exact m.1⟩
  obtain ⟨Y, _, _, q, -, k, o, c'⟩ := exists_sheet U.PS nr
  have ke : RingHom.ker (q.comp g) = RingHom.ker π := by rw [← RingHom.comap_ker, k, U.PS.comap_sheet U.chart al.flat nr, U.ker]
  obtain ⟨f, hf⟩ := exists_factor U.surj ke.ge
  have inj : Function.Injective f := (injective_iff_map_eq_zero f).2 (U.surj.forall.2 fun b hb => ke.le (by rw [← hf]; exact hb))
  have e : dn S (z.map f) = (y.map g).map q := by rw [dn_map, U.dn_eq, Pt.map_map, Pt.map_map, hf]
  rw [← e] at o c'
  rw [c] at c'
  have r := U.raise.map U.PS o.near
  have nz := r.near U.PS U.le (by rwa [c'])
  have L := P.level U.PS.large U.PT.large U.le _ nz r.unr (dn S (z.map f)) rfl o.near
    (by rwa [centre_unr U.PS.hasSplitArtinAndInjectiveUnits₂ U.le nz.seed.eis_le r.unr, c']) (by rw [c']; exact BaseChange₃.general_regular U.PS.large m)
  have oz := L.on_iff.2 ⟨o, r.roots⟩
  refine ⟨⟨U.near, le_bot_iff.1 (((on_iff U.PT U.near nz).1 oz).trans ((RingHom.injective_iff_ker_eq_bot f).1 inj).le)⟩,
    fun w hw => Polynomial.map_injective f inj ?_⟩
  rw [← (U.PT.atLevel n).hecke_map z f U.near oz w hw, L.hecke oz w hw]
  exact (U.PS.atLevel n).hecke_map _ f U.raise.low.near o w fun h => hw (U.le h)

end ArtinAllFields.Sheet.LevelChange₄
