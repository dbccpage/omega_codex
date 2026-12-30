import Gln.ArtinConjecture.AllFields.CharacterSpaces.Level.Raising
import Gln.ArtinConjecture.AllFields.BaseChange.Main.Statement
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Sheet.Divisor
noncomputable section
namespace ArtinAllFields.EisensteinContinuation₃.LevelRaising₂
open ArtinSoluble ArtinSoluble.CA Iwasawa IsLocalRing Fld.Lev Sheet.LevelChange₄
open Sheet (rat mem_ratios map_pt)
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {O : Type} [CommRing O] [IsCoef p O] {Th : Theory E O}
  {S T : F.Lev} {n k N : ℕ} {j : Fin (n + 1)} {R R' : Type} [CommRing R] [CommRing R'] {x : Pt O (T.Tor N) R} {y : Pt O (S.Tor N) R}

theorem dn_head (x : Pt O (T.Tor N) R) : dn S (x.pull (head T k N)) = (dn S x).pull (head S k N) := by
  simp only [dn, Pt.pull_pull]
  refine congrArg _ (ContinuousMonoidHom.ext fun t => funext fun i => ?_)
  show head T k N _ i = S.mapH T le_rfl (head S k N t i)
  rw [Sh.head_apply, Sh.head_apply]; split
  exacts [rfl, (map_one _).symm]

theorem dl_pull_eq_castLE (h : k ≤ N) (i a) : dl (x.pull (head T k N)) i a = dl x (i.castLE h) a := by rw [delta_apply₂, Pt.chr_pull, Sh.head_emb h]; rfl

theorem unr_head (h : k ≤ N) (hu : T.Unr S x) : T.Unr S (x.pull (head T k N)) := fun w hw g hg i => (dl_pull_eq_castLE h i _).trans (hu w hw g hg _)

theorem chr_ext {z : Pt O (T.Tor N) R} (h : ∀ i a, dl x i a = dl z i a) : x.chr = z.chr := MonoidHom.ext fun t => by simp only [chr_eq, h]

theorem dl_eq_one_of_lower_art_eq_one (le : S ≤ T) (hu : T.Unr S x) {i} (h : T.GlobalCharacterIdeal O i ≤ RingHom.ker x) {a} (ha : lower le (T.art a) = 1) : dl x i a = 1 := by
  let K : Subgroup T.H := (Sd.ch (RingHom.ker x)).ker.comap (T.emb i).toMonoidHom
  have m (a) : a ∈ K ↔ dl x i a = 1 := (Sd.character_eq_one_iff_sub_one_mem (a := T.emb i a)).trans (by
    rw [RingHom.mem_ker, map_sub, map_one, sub_eq_zero, ← Pt.coe_chr, Units.val_eq_one, delta_apply₂])
  have : (Cl.map (le_refl F.G) (S := S.set) (T := T.set) le).toMonoidHom.ker ≤ K.map T.art.toMonoidHom := by
    refine (Cl.ker_map F.K _).le.trans (Subgroup.topologicalClosure_minimal _ ((Subgroup.closure_le _).2 ?_)
      (((Sd.isClosed_ker _).preimage (T.emb i).continuous).isCompact.image T.art.continuous).isClosed)
    rintro _ ⟨w, hw, g, hg, rfl⟩
    exact ⟨T.loc w g, (m _).2 (hu w hw.2 g hg.1 i), (T.artin_loc hw.1 ⟨g, hg.2⟩ (w.I_le_D hg.1)).trans (cl_of_mem _).symm⟩
  obtain ⟨b, hb, e⟩ := this ha
  have : a / b ∈ K := (m _).2 (IU_le_ker_iff.1 h _ (by rw [mem_U, map_div]; exact div_eq_one.2 e.symm))
  exact (m a).1 (div_mul_cancel a b ▸ K.mul_mem this hb)

theorem dl_eq_dl_up_dn (hS : S.HasSplitArtinAndInjectiveUnits) (le : S ≤ T) (hu : T.Unr S x) {i} (h : T.GlobalCharacterIdeal O i ≤ RingHom.ker x) (a) : dl x i a = dl (up le (dn S x)) i a := by
  rw [delta_up, dl_dn_eq_dl_mapH, ← div_eq_one, ← map_div]
  refine dl_eq_one_of_lower_art_eq_one le hu h ?_
  rw [map_div, map_div, div_eq_one]
  exact ((S.map_art_mapH_eq_art le _).trans (hS.artin_section _)).symm

theorem dl_eq_dl_dn_mapH (hu : T.Unr S x) {b : T.H} (hI : ∀ v : T.primes, v.1.place ∉ S → ∃ τ ∈ v.1.place.I, T.part {v} b = T.loc v.1.place τ) (i) :
    dl x i b = dl (dn S x) i (T.mapH S le_rfl b) := by
  rw [dl_dn_eq_dl_mapH, ← T.prod_incl_proj b]
  simp only [map_prod]
  refine Finset.prod_congr rfl fun v _ => ?_
  obtain ⟨g, hg⟩ := toCl_surjective _ _ (T.proj v b)
  have e : T.incl v (T.proj v b) = T.loc v.1.place g := by rw [T.loc_place, cl_coe, hg]
  rw [e, T.levelNormHom_loc S _ (T.mem_primes.1 v.2) g.2.2]
  by_cases hv : v.1.place ∈ S
  · rw [S.levelNormHom_loc T _ hv g.2.2]
  obtain ⟨τ, hτ, h⟩ := hI v hv
  rw [Fld.Lev.part, T.lift_eq_prod, Fintype.prod_eq_single v (by intro u hu; simp [hu]), if_pos (Set.mem_singleton v)] at h
  rw [← e, h, S.loc_of_not_mem hv, map_one, map_one]
  exact hu _ hv τ hτ i

theorem down_link (le : S ≤ T) : (Ideal.span {T.zeta, T.zeta'}).map (BaseChange₃.down le) ≤ Ideal.span {S.zeta, S.zeta'} := by
  obtain ⟨e, h, -⟩ := BaseChange₃.exists_euler le
  let u := Pt.univ ℤ_[p] S.LevelClassGroup
  have h1 : BaseChange₃.down le T.zeta' = S.int (u.taylor (BaseChange₃.down le T.zeta)) F.dε := by
    refine (apply_zetaMul isFn_dε (u.pull (lower le))).trans ?_
    rw [← int_lower isFn_dε le]
    exact congrArg (S.int · F.dε) (RingHom.congr_fun (u.taylor_pull (lower le)) T.zeta).symm
  rw [h, u.taylor.map_mul, int_dε_mul, Pt.aug_taylor] at h1
  rw [Ideal.map_span, Set.image_pair, Sh.pair_le, Ideal.mem_span_pair, Ideal.mem_span_pair]
  exact ⟨⟨e, 0, by rw [h, zero_mul, add_zero]⟩, _, _, h1.symm⟩

variable (T) in
def SeparatesCharacters₂ (y : Pt O (S.Tor N) R) : Prop := ∀ w ∈ T, w ∉ S → ∃ φ : F.G, w.IsFrob F.G φ ∧
  ∀ a c, a ≠ c → IsUnit ((dl y a (S.sec (S.toCl φ)) : R) - dl y c (S.sec (S.toCl φ)))

theorem SeparatesCharacters₂.map (h : SeparatesCharacters₂ T y) (g : R →+* R') : SeparatesCharacters₂ T (y.map g) := fun w a b => (h w a b).imp fun _ h => ⟨h.1, fun a c ne => by
  have := (h.2 a c ne).map g
  rwa [map_sub] at this⟩

theorem SeparatesCharacters₂.head (h : SeparatesCharacters₂ T y) (le : k ≤ N) : SeparatesCharacters₂ T (y.pull (head S k N)) := fun w a b => (h w a b).imp fun _ h => ⟨h.1, fun a c ne => by
  rw [dl_pull_eq_castLE le, dl_pull_eq_castLE le]; exact h.2 _ _ ((Fin.castLE_injective le).ne ne)⟩

variable [IsLocalRing R] [IsLocalRing R']

theorem SeparatesCharacters₂.spares (h : SeparatesCharacters₂ T y) {a c} (ne : a ≠ c) : BaseChange₃.Spares S T (S.ratios y.centre a c) := fun w hw nw col => by
  obtain ⟨φ, hφ, u⟩ := h w hw nw
  have := Ideal.mul_mem_right (y.chr (S.emb c (S.sec (S.toCl φ))) : R) _ (mem_ratios.1 (col φ hφ.mem_D))
  rw [map_sub, map_one, ← Pt.coe_chr, rat, Pt.character_padicIntPoint, Pt.chr_pull, Sheet.glob_div, sub_mul, ← Units.val_mul, ← map_mul, inv_mul_cancel_right, one_mul] at this
  exact this (u a c ne)

theorem ratios_up (hT : T.HasSplitArtinAndInjectiveUnits) (le : S ≤ T) : T.ratios (up le y).centre = fun a c => (S.ratios y.centre a c).comap (BaseChange₃.down le) := by
  ext a c μ; rw [mem_ratios, rat_up hT]; rfl

theorem eq_of_dn_eq_of_dl_eq (hS : S.HasSplitArtinAndInjectiveUnits) (le : S ≤ T) {z : Pt O (T.Tor N) R} (hz : T.Near z) (hu : T.Unr S z) (e : dn S x = dn S z) (h : ∀ i a, dl x i a = dl z i a) : x = z := by
  have := hz.complete
  have c := chr_ext h
  have m : (T.eis O N).map x = (T.eis O N).map z := by
    simp only [eis, GlobalCharacterIdeal, Ideal.map_sup, Ideal.map_iSup, Ideal.map_span, Set.image_singleton, map_natCast, Pt.map_augIdeal, c]
  refine Pt.ext_of_sub_mem _ (p_mem_map z) (fun μ => ?_) c
  simpa only [e, sub_sub_sub_cancel_right] using
    sub_mem (up_dn hS le (x := x) (by rwa [Unr, c]) (Ideal.map_le_iff_le_comap.1 m.le) μ) (up_dn hS le hu Ideal.le_comap_map μ)

variable (Th S T) in
structure Two : Prop where
  one : Th.ComplexesTheorems
  two : Th.BaseChangeTheorems
  hS : S.Large
  hT : T.Large
  le : S ≤ T

variable (Th S j) in
structure Low (x : Pt O (T.Tor (n + 2)) R) : Prop where
  on : Th.IsPointOfSheet (x.pull (head T (j + 1) _))
  near : S.Near ((dn S x).pull (head S (j + 1) _))
  unr : T.Unr S x
  glob : ∀ i ≥ j.succ, T.GlobalCharacterIdeal O i ≤ RingHom.ker x

theorem val_succ_le_add_two (j : Fin (n + 1)) : j.1 + 1 ≤ n + 2 := by omega

theorem low_or (j : Fin (n + 1)) (i : Fin (n + 2)) : (∃ c : Fin (j + 1), i = c.castLE (val_succ_le_add_two j)) ∨ j.succ ≤ i :=
  (lt_or_ge i j.succ).imp_left fun h => ⟨⟨i, h⟩, rfl⟩

namespace Two
variable (W : Two Th S T)
include W
theorem uS : S.HasSplitArtinAndInjectiveUnits := W.one.hypU W.hS
theorem uT : T.HasSplitArtinAndInjectiveUnits := W.one.hypU W.hT
theorem PS : Th.UpTo S := W.one.upTo W.hS
theorem theory_upTo : Th.UpTo T := W.one.upTo W.hT

theorem isRaise {x : Pt O (T.Tor (n + 1)) R} (h : Th.IsPointOfSheet x) (hu : T.Unr S x) (h₀ : S.Near (dn S x)) : IsRaise Th S x := by
  have l := (W.two.levels W.hS W.hT W.le x h.1 hu (dn S x) rfl h₀).on_iff.1 h
  obtain ⟨z, hz, e⟩ := exists_isRaise W.PS W.theory_upTo W.le l.1 (centre_unr W.uS W.le h.1.2.eis_le hu ▸ h.1.2)
  rwa [hz.unique W.PS W.theory_upTo W.le h.1 hu l.2 e]

theorem exists_raise {y : Pt O (S.Tor (n + 1)) R} (h : Th.IsPointOfSheet y) (s : SeparatesCharacters₂ T y) : ∃ z : Pt O (T.Tor (n + 1)) R, IsRaise Th S z ∧ Th.IsPointOfSheet z ∧ dn S z = y ∧
    ∀ i a, (dl z i a : R) - dl (up W.le y) i a ∈ (S.eis O _).map y := by
  have seed : T.IsSeedPt (up W.le y).centre := ⟨inferInstance, (eis_up W.le y).trans (Ideal.comap_mono (Ideal.map_le_iff_le_comap.2 h.1.2.eis_le)),
    ratios_up (y := y) W.uT W.le ▸ BaseChange₃.isSeed_up h.1.2.seed W.le fun _ _ l => s.spares l.ne⟩
  obtain ⟨z, hz, rfl⟩ := exists_isRaise W.PS W.theory_upTo W.le h seed
  exact ⟨z, hz, (W.two.levels W.hS W.hT W.le z (hz.near W.PS W.le seed) hz.unr (dn S z) rfl h.1).on_iff.2 ⟨h, hz.roots⟩, rfl,
    fun i a => up_dn W.uS W.le hz.unr (Ideal.map_le_iff_le_comap.1 hz.eis) _⟩

theorem map_IU_le_iff_dn {x : Pt O (T.Tor (n + 1)) R} (h : Th.IsPointOfSheet x) (hu : T.Unr S x) (h₀ : S.Near (dn S x)) (c : Fin (n + 1)) (K : Ideal R) :
    (∀ i ≥ c, (T.GlobalCharacterIdeal O i).map x ≤ K) ↔ ∀ i ≥ c, (S.GlobalCharacterIdeal O i).map (dn S x) ≤ K := by
  refine ⟨fun H i hi => Sheet.map_globalCharacterIdeal_le_iff.2 fun a ha => ?_, fun H i hi => ?_⟩
  · obtain ⟨b, hb, -, e⟩ := exists_unit W.uS W.uT W.le hu ha
    rw [← delta_apply₂, ← e]; exact Sheet.map_globalCharacterIdeal_le_iff.1 (H i hi) b hb
  choose a _ ha using Sheet.exists_isT W.uS h₀.2
  choose b hb e using fun l => exists_isT_up W.uS W.uT W.le h.1 hu h₀ (ha l)
  refine W.theory_upTo.map_IU_le_of_chr_sub_one_mem h.1 (fun l => hb l.succ) i (h.2.trans_le bot_le) fun l hl => ?_
  rw [← delta_apply₂, e]; exact Sheet.map_globalCharacterIdeal_le_iff.1 (H _ (hi.trans hl)) _ (ha _).1

variable {z : Pt O (T.Tor (n + 2)) R} (hz : Low Th S j z)
include hz
theorem low : IsRaise Th S (z.pull (head T (j + 1) _)) := W.isRaise hz.on (unr_head (val_succ_le_add_two j) hz.unr) (by rw [dn_head]; exact hz.near)

theorem low_unique {x : Pt O (T.Tor (n + 2)) R'} (hx : Low Th S j x) {g : R →+* R'} (e : dn S (z.map g) = dn S x) : x.chr = (z.map g).chr := by
  have e' : dn S ((z.pull (head T (j + 1) _)).map g) = dn S (x.pull (head T (j + 1) _)) := by rw [← Pt.map_pull, dn_head, dn_head, e]
  have l := W.low hx
  refine chr_ext fun i a => ?_
  obtain ⟨c, rfl⟩ | hi := low_or j i
  · rw [← dl_pull_eq_castLE, ← dl_pull_eq_castLE, ((W.low hz).map W.PS (g := g) (e' ▸ l.low.1)).unique W.PS W.theory_upTo W.le hx.on.1 l.unr l.roots e', Pt.map_pull]
  · rw [dl_eq_dl_up_dn W.uS W.le hx.unr (hx.glob i hi), dl_eq_dl_up_dn W.uS W.le (unr_map hz.unr g) fun _ m => (congrArg g (hz.glob i hi m)).trans g.map_zero, e]
end Two

end ArtinAllFields.EisensteinContinuation₃.LevelRaising₂
