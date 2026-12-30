import Gln.ArtinConjecture.AllFields.CharacterSpaces.TerminalLink
noncomputable section
namespace ArtinAllFields
open ArtinSoluble Iwasawa IsLocalRing Fld.Lev Sheet
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S : F.Lev} {N n : ℕ} {O R R' : Type}
  [CommRing O] [IsCoef p O] [CommRing R] [CommRing R'] [IsLocalRing R] [IsLocalRing R']

namespace Theory.UpTo
variable {Th : Theory E O} (P : Th.UpTo S)
include P

theorem hasSplitArtinAndInjectiveUnits₂ : S.HasSplitArtinAndInjectiveUnits := BaseChange₃.hypU_of_full P.large.toFull

section
variable {x : Pt O (S.Tor (n + 1)) R}

theorem sheet_map (h : S.Near x) {g : R →+* R'} (h' : S.Near (x.map g)) : Th.sheet (x.map g) = (Th.sheet x).map g :=
  (P.atLevel n).sheet_map x g h h'

theorem le_sheet (h : S.Near x) : Th.T x ⊔ (tors O _).map x ≤ Th.sheet x := by
  obtain ⟨B, _, _, y, g, rfl, -, c, -⟩ := h.exists_along
  have := c.noetherian
  rw [P.sheet_map c.near h, (P.atLevel n).T_map y g c.near h, map_pt, ← Ideal.map_sup]
  exact Ideal.map_mono fun r hr => ((P.atLevel n).mem_sheet y c.near c.flat r).2 ⟨0, fun _ _ => Ideal.mul_mem_left _ _ hr⟩

theorem hecke_sums (h : Th.IsPointOfSheet x) (hx : ∀ i, S.GlobalCharacterIdeal O i ≤ RingHom.ker x) {w : Place p} (hw : w ∉ S) {φ : F.G} (hφ : w.IsFrob F.G φ) :
    Th.hecke x (F.prime w) = ∏ i, (1 - Polynomial.C (x.chr (S.glob i (S.toCl φ)) : R) * Polynomial.X) := by
  induction n with
  | zero => exact ((P.one x h.near).2.2 h w hw φ hφ).trans (by rw [Fin.prod_univ_succ, Fin.prod_univ_zero, mul_one])
  | succ n ih =>
    obtain ⟨o, e⟩ := (P.atLevel n).eis x h (hx _)
    have t (i c) : S.trunc (n + 1) (S.glob i c) = S.glob i.castSucc c := trunc_emb _ _
    rw [Fin.prod_univ_castSucc, e w hw φ hφ, ih o fun i => by simpa only [← Ideal.map_eq_bot_iff_le_ker, map_globalCharacterIdeal_trunc] using hx i.castSucc]
    simp only [Pt.chr_pull, t]
end

section
variable {x : Pt O (S.Tor (n + 2)) R} {𝔰 : Ideal (S.𝔸 O (n + 1))} {θ : S.BoundedMeasures 𝔰} {a b : S.H}

theorem sheet_sup_globalCharacterIdeal_eq (h : S.Near x) (hθ : Th.IsKatz θ) (le : (x.pull (S.trunc _)).centre ≤ 𝔰) :
    Th.sheet x ⊔ (S.GlobalCharacterIdeal O (Fin.last _)).map x =
      Th.sheet (x.pull (S.trunc _)) ⊔ (S.GlobalCharacterIdeal O (Fin.last _) ⊔ tors O _).map x ⊔ Ideal.span {aug R _ (θ.L x), S.int (θ.L x) F.dε} := by
  let I {R : Type} [CommRing R] [IsLocalRing R] (x : Pt O (S.Tor (n + 2)) R) := Th.sheet x ⊔ (S.GlobalCharacterIdeal O (Fin.last _)).map x
  let J {R : Type} [CommRing R] [IsLocalRing R] (x : Pt O (S.Tor (n + 2)) R) :=
    Th.sheet (x.pull (S.trunc _)) ⊔ (S.GlobalCharacterIdeal O (Fin.last _) ⊔ tors O _).map x ⊔ Ideal.span {aug R _ (θ.L x), S.int (θ.L x) F.dε}
  obtain ⟨B, _, _, y, g, rfl, e, c, -⟩ := h.exists_along
  rw [Pt.centre_pull, e] at le
  have nat {R : Type} [CommRing R] [IsLocalRing R] {g : B →+* R} (h : S.Near (y.map g)) : (I y).map g = I (y.map g) ∧ (J y).map g = J (y.map g) := by
    have := h.pComplete
    have := c.near.pComplete
    simp only [I, J]
    rw [P.sheet_map c.near h, Pt.map_pull, P.sheet_map c.near.trunc (g := g) h.trunc, L_map c.near le h, aug_mapCoeff, ← map_int _ isFn_dε]
    simp only [Ideal.map_sup, map_pt, Ideal.map_span, Set.image_pair, and_self]
  have bot {R : Type} [CommRing R] [IsLocalRing R] {x : Pt O (S.Tor (n + 2)) R} (h : S.Near x) (e : x.centre = y.centre) : I x = ⊥ ↔ J x = ⊥ := by
    have cut (o : Th.IsPointOfSheet (x.pull (S.trunc _))) (k) := hθ.cut S (.refl S) P.large x h ((Ideal.map_eq_bot_iff_le_ker _).1 k) _ rfl (x.pull (S.trunc _))
      (by rw [toTor_self, Pt.pull_id]) o (fun w hw _ _ _ => by rw [S.loc_of_not_mem hw, map_one, map_one]) o (by rwa [Pt.centre_pull, e]) (.inl rfl)
    simp only [I, J, sup_eq_bot_iff]
    refine ⟨fun ⟨a, b⟩ => ?_, fun ⟨⟨a, b⟩, c⟩ => ⟨(cut ⟨h.trunc, a⟩ b).trans c, eq_bot_mono (Ideal.map_mono le_sup_left) b⟩⟩
    have o := ((P.atLevel n).eis x ⟨h, a⟩ ((Ideal.map_eq_bot_iff_le_ker _).1 b)).1
    have k := (Ideal.map_sup ..).trans (sup_eq_bot_iff.2 ⟨b, eq_bot_mono (le_sup_right.trans (P.le_sheet h)) a⟩)
    exact ⟨⟨o.eq_bot, k⟩, (cut o k).symm.trans a⟩
  refine (nat h).1.symm.trans ((congrArg _ (le_antisymm ?_ ?_)).trans (nat h).2) <;>
    exact c.le_of_points fun _ _ _ g h e => by rw [(nat h).1, (nat h).2, bot h e]; exact id

theorem map_IU_last_le_sup_span (h : S.Near x) (ha : S.IsChartUnit x.centre (Fin.last _) a) :
    (S.GlobalCharacterIdeal O (Fin.last _)).map x ≤ Th.sheet x ⊔ Ideal.span {(x.chr (S.emb (Fin.last _) a) : R) - 1} := by
  obtain ⟨B, _, _, y, g, rfl, e, c, -⟩ := h.exists_along
  have nat {R : Type} [CommRing R] [IsLocalRing R] {g : B →+* R} (h : S.Near (y.map g)) :
      (Th.sheet y ⊔ Ideal.span {y (S.u O _ a)}).map g = Th.sheet (y.map g) ⊔ Ideal.span {y.map g (S.u O _ a)} := by
    rw [P.sheet_map c.near h, Ideal.map_sup, Ideal.map_span, Set.image_singleton]; rfl
  rw [← apply_u, ← nat h, map_pt]
  refine Ideal.map_mono (c.le_of_points fun _ _ _ g h e' k => ?_)
  rw [nat h, sup_eq_bot_iff] at k
  obtain ⟨θ, hθ⟩ := (P.atLevel n).exists_katz _ h.trunc.seed
  rw [← map_pt, map_globalCharacterIdeal_last_eq_span P.hasSplitArtinAndInjectiveUnits₂ ⟨h, k.1⟩ hθ le_rfl (a := a) (by rwa [e', ← e]), k.2]

theorem mem_of_last_mul_mem [IsNoetherianRing R] (h : S.Near x) (hf : x.Flat) (ha : S.IsChartUnit x.centre (Fin.last _) a) (r : R)
    (hr : ((x.chr (S.emb (Fin.last _) a) : R) - 1) * r ∈ Th.sheet x) : r ∈ Th.sheet x := by
  have mem := (P.atLevel (n + 1)).mem_sheet x h hf
  have le : S.bdry O (n + 2) ≤ S.GlobalCharacterIdeal O (Fin.last _) := by
    refine Ideal.prod_le_inf.trans ((Finset.inf_le (b := {Fin.last _}) (by simp)).trans (le_of_eq ?_))
    refine congrArg (augIdeal O) (Set.image_congr fun a _ => funext fun i => ?_)
    simp only [torusElementOfFamily_const, Finset.mem_singleton]
    exact (Pi.mulSingle_apply ..).symm
  have le' : (S.GlobalCharacterIdeal O (Fin.last _)).map x ≤ (Th.sheet x).colon {r} := (P.map_IU_last_le_sup_span h ha).trans <|
    sup_le Ideal.le_colon ((Ideal.span_singleton_le_iff_mem _).2 (Submodule.mem_colon_singleton.2 hr))
  obtain ⟨k, hk⟩ := Ideal.exists_pow_le_of_le_radical_of_fg (I := S.bdry O (n + 2)) (J := Ideal.comap x ((Th.T x ⊔ (tors O _).map x).colon {r}))
    (fun b hb => by
      obtain ⟨k, hk⟩ := (mem _).1 (Submodule.mem_colon_singleton.1 (le' (Ideal.mem_map_of_mem x (le hb))))
      refine ⟨k + 1, Submodule.mem_colon_singleton.2 ?_⟩
      rw [pow_succ, map_mul, mul_smul]; exact hk _ (Ideal.pow_mem_pow hb k)) (IsNoetherian.noetherian _)
  exact (mem r).2 ⟨k, fun b hb => Submodule.mem_colon_singleton.1 (hk hb)⟩

theorem exists_gamma_zeta (h : Th.IsPointOfSheet x) (ha : S.IsChartUnit x.centre (Fin.last _) a) (hb : b ∈ S.U) {i} (hi : i < Fin.last _)
    (hz : S.zeta ∈ S.ratios x.centre i (Fin.last _)) : letI ℓ := rat x i (Fin.last _)
    ∃ γ, x (S.u O _ b) = x (S.u O _ a) * γ ∧ γ * ℓ (S.zetaDifferential (S.kummerClass a)) - ℓ (S.zetaDifferential (S.kummerClass b)) ∈ (S.eis O _).map x := by
  have := h.near.pComplete
  obtain ⟨θ, hθ⟩ := (P.atLevel n).exists_katz _ h.near.trunc.seed
  obtain ⟨γ, e, m⟩ := exists_gamma P.hasSplitArtinAndInjectiveUnits₂ h hθ le_rfl ha hb
  have hI (j) : (S.GlobalCharacterIdeal O j).map x ≤ (S.eis O _).map x := Ideal.map_mono (IU_le_eis_ideal j)
  have hp : (p : R) ∈ (S.eis O _).map x := map_natCast x p ▸ Ideal.mem_map_of_mem x p_mem_eis
  generalize (S.eis O _).map x = K at hI hp
  obtain ⟨c, hc⟩ := exists_L_eq hθ h.near le_rfl hi hz fun _ => hI _
  have z := ((pair_mem_iff hc).1 (Set.pair_subset_iff.1 (Ideal.span_le.1 (le_sup_right.trans
    ((P.sheet_sup_globalCharacterIdeal_eq h.near hθ le_rfl).ge.trans (sup_le (h.eq_bot.trans_le bot_le) (hI _))))))).1
  replace m := (Ideal.span_le (I := K)).2 (Set.pair_subset hp (apply_u x a ▸ map_globalCharacterIdeal_le_iff.1 (hI _) a ha.1)) m
  refine ⟨γ, e, ?_⟩
  rw [← Ideal.Quotient.eq, map_mul] at m ⊢
  rw [der_congr hc hp z (BaseChange₃.isKummer_kummerClass_of_hypU P.hasSplitArtinAndInjectiveUnits₂ ha.1).1, der_congr hc hp z (BaseChange₃.isKummer_kummerClass_of_hypU P.hasSplitArtinAndInjectiveUnits₂ hb).1, mul_left_comm] at m
  exact ((c.isUnit.map (aug R S.LevelClassGroup)).map _).mul_left_cancel m
end

variable {x : Pt O (S.Tor (n + 1)) R}

theorem sheet_le_iff (h : S.Near x) {K : Ideal R} (hK : ∀ i, (S.GlobalCharacterIdeal O i).map x ≤ K) :
    Th.sheet x ≤ K ↔ (tors O _).map x ≤ K ∧ (S.linkIdeal x.centre).map x ≤ K := by
  rw [map_linkIdeal_le]
  induction n with
  | zero =>
    rw [(P.one x h).2.1, Ideal.map_sup, sup_le_iff]
    exact ⟨fun k => ⟨k.2, fun i j h => by omega⟩, fun k => ⟨hK 0, k.1⟩⟩
  | succ n ih =>
    obtain ⟨θ, hθ⟩ := (P.atLevel n).exists_katz _ h.trunc.seed
    obtain ⟨i, hi, l, uq⟩ := h.seed.seed (Fin.last _) n.succ_pos
    obtain ⟨c, hc⟩ := exists_L_eq hθ h le_rfl hi l.zeta_mem fun _ => hK _
    have := h.pComplete
    refine (sup_le_iff.trans (and_iff_left (hK (Fin.last _)))).symm.trans ?_
    rw [P.sheet_sup_globalCharacterIdeal_eq h hθ le_rfl, Ideal.map_sup, sup_le_iff, sup_le_iff, sup_le_iff, Ideal.span_le, Set.pair_subset_iff, SetLike.mem_coe,
      SetLike.mem_coe, pair_mem_iff hc, ih h.trunc fun i => (map_globalCharacterIdeal_trunc x i).trans_le (hK _)]
    simp only [mem_ratios, rat_trunc]
    refine ⟨fun k => ⟨k.1.2.2, fun i' j lt hz => ?_⟩, fun k => ⟨⟨⟨(map_tors_trunc x).trans k.1, fun i j lt => k.2 _ _ lt⟩, hK _, k.1⟩, k.2 _ _ hi l.zeta_mem⟩⟩
    induction j using Fin.lastCases with
    | last => rw [uq i' lt hz]; exact k.2
    | cast j =>
      obtain ⟨i', rfl⟩ := Fin.exists_castSucc_eq.2 (Fin.ne_last_of_lt lt)
      exact k.1.1.2 _ _ lt hz

theorem sheet_sup_sums (h : S.Near x) :
    Th.sheet x ⊔ (⨆ i, S.GlobalCharacterIdeal O i).map x = ((⨆ i, S.GlobalCharacterIdeal O i) ⊔ tors O _ ⊔ S.linkIdeal x.centre).map x := eq_of_forall_ge_iff fun K => by
  simp only [Ideal.map_sup, Ideal.map_iSup, sup_le_iff, iSup_le_iff, and_assoc]
  exact and_comm.trans (and_congr_right (P.sheet_le_iff h))

theorem sheet_le_seed (h : S.Near x) {𝔱} (ht : S.IsSeedPt 𝔱) (le : 𝔱 ≤ x.centre) : Th.sheet x ≤ 𝔱.map x :=
  have := ht.prime
  (P.sheet_le_iff h fun i => Ideal.map_mono ((IU_le_eis_ideal i).trans ht.eis_le)).2
    ⟨Ideal.map_mono (tors_le ht), Ideal.map_mono (le_sup_right.trans ((h.seed.iff_of_le le).1 ht))⟩

theorem sheet_ne_top (h : S.Near x) : Th.sheet x ≠ ⊤ :=
  ne_top_of_le_ne_top (maximalIdeal.isMaximal R).ne_top ((P.sheet_le_seed h h.seed le_rfl).trans Ideal.map_comap_le)

variable {a : Fin n → S.H}

theorem map_IU_le_of_chr_sub_one_mem (h : S.Near x) (ha : ∀ j, S.IsChartUnit x.centre j.succ (a j)) (i : Fin (n + 1)) {K : Ideal R} (hK : Th.sheet x ≤ K)
    (ht : ∀ j, i ≤ j.succ → (x.chr (S.emb j.succ (a j)) : R) - 1 ∈ K) : (S.GlobalCharacterIdeal O i).map x ≤ K := by
  induction n with
  | zero => rw [Fin.fin_one_eq_zero i]; exact (Ideal.map_mono le_sup_left).trans ((P.one x h).2.1.ge.trans hK)
  | succ n ih =>
    have l := (P.map_IU_last_le_sup_span h (ha (Fin.last n))).trans (sup_le hK ((Ideal.span_singleton_le_iff_mem _).2 (ht (Fin.last n) i.le_last)))
    induction i using Fin.lastCases with
    | last => exact l
    | cast i =>
      obtain ⟨θ, hθ⟩ := (P.atLevel n).exists_katz _ h.trunc.seed
      rw [← map_globalCharacterIdeal_trunc]
      refine ih (a := fun j => a j.castSucc) h.trunc (fun j => .trunc (ha j.castSucc)) i
        (le_sup_left.trans (le_sup_left.trans ((P.sheet_sup_globalCharacterIdeal_eq h hθ le_rfl).ge.trans (sup_le hK l)))) fun j hj => ?_
      rw [Pt.chr_pull, trunc_emb]; exact ht j.castSucc hj

theorem map_globalCharacterIdeal_le_sheet_sup (h : S.Near x) (ha : ∀ j, S.IsChartUnit x.centre j.succ (a j)) (i : Fin (n + 1)) :
    (S.GlobalCharacterIdeal O i).map x ≤ Th.sheet x ⊔ Ideal.span ((fun j => (x.chr (S.emb j.succ (a j)) : R) - 1) '' {j | i ≤ j.succ}) :=
  P.map_IU_le_of_chr_sub_one_mem h ha i le_sup_left fun j hj => Ideal.mem_sup_right (Ideal.subset_span ⟨j, hj, rfl⟩)

end Theory.UpTo
end ArtinAllFields
