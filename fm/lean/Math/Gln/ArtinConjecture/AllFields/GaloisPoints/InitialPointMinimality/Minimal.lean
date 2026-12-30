import Gln.ArtinConjecture.AllFields.GaloisPoints.InitialPointMinimality.Part01
import Gln.ArtinConjecture.AllFieldsProofs.GaloisPoints.GenericPoints.LinkMinimal
noncomputable section
namespace ArtinAllFields.Gal.Sd
open ArtinAllFieldsProofs.YSeeds
open ArtinAllFields ArtinAllFields.Gal ArtinSoluble ArtinSoluble.CA IsLocalRing Module Iwasawa TrivSqZeroExt
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {n : ℕ} {b : Frame F} {S : F.Lev}

theorem minimal_of_submersion (ok : Ok n b S) {z : Point (Y n b S)} (hz : z.IsSeed) (gen : z.ker = I0 n b S)
    (sub : let f := Ideal.Quotient.lift _ z.f hz.le
      ∀ d ∈ Der (f.comp (Y0.torus n b S)) (S.eis ℤ_[p] (n + 1) ⊔ tors ℤ_[p] _ ⊔ S.linkIdeal (z.specialFibrePrime.comap (Y0.torus n b S)) : Ideal _),
        ∃ d' ∈ Der f ∅, d = d' ∘ Y0.torus n b S) :
    Minimal S.IsSeedPt (z.specialFibrePrime.comap (Y0.torus n b S)) := by
  obtain ⟨seed, -⟩ := isSeedPt_torus ok hz
  have := isCompleteNoetherianLocal_iwasawa₃ (p := p) (S.Tor (n + 1))
  have := resFin_iwasawa (p := p) (S.Tor (n + 1))
  let f0 := Ideal.Quotient.lift _ z.f hz.le
  let zz : Point (S.𝔸 ℤ_[p] (n + 1)) := ⟨f0.comp (Y0.torus n b S)⟩
  have e0 : RingHom.ker f0 = z.specialFibrePrime := Ideal.ker_quotient_lift _ hz.le
  have bot : z.specialFibrePrime = ⊥ := by rw [Point.specialFibrePrime, gen, Ideal.map_quotient_self]
  have ez : zz.ker = z.specialFibrePrime.comap (Y0.torus n b S) := (RingHom.comap_ker f0 _).symm.trans (by rw [e0])
  refine ⟨seed, fun 𝔱 t le => ?_⟩
  by_contra nle
  have : 𝔱.IsPrime := t.prime
  have hL := (seed.iff_of_le le).1 t
  have hpt : (p : S.𝔸 ℤ_[p] (n + 1)) ∈ 𝔱 := t.eis_le Fld.Lev.p_mem_eis
  have hpz : (p : S.𝔸 ℤ_[p] (n + 1)) ∈ zz.ker := ez ▸ le hpt
  let y := Point.ofPrime 𝔱
  have ey : y.ker = 𝔱 := Point.ker_ofPrime 𝔱
  have a1 : y.dim ≤ zz.tangentDim 𝔱 := ey ▸ Point.dim_le_tangentDim (y := y) (z := zz) (ey.symm ▸ hpt) (by rw [ey, ez]; exact le)
  have a2 : zz.tangentDim 𝔱 ≤ zz.tangentDim (S.eis ℤ_[p] (n + 1) ⊔ tors ℤ_[p] _ ⊔ S.linkIdeal (z.specialFibrePrime.comap (Y0.torus n b S)) : Ideal _) :=
    Point.tangentDim_anti hpz ((sup_right_comm _ _ _).trans_le (sup_le hL (tors_le t.prime hpt)))
  have := finite_Der (z := zz) hpz (zz.ker : Set (S.𝔸 ℤ_[p] (n + 1)))
  have a3 : zz.tangentDim (S.eis ℤ_[p] (n + 1) ⊔ tors ℤ_[p] _ ⊔ S.linkIdeal (z.specialFibrePrime.comap (Y0.torus n b S)) : Ideal _) ≤ zz.tangentDim zz.ker := by
    refine Submodule.finrank_mono fun d hd => ⟨hd.1, hd.2.1, fun a ha => ?_⟩
    obtain ⟨d', hd', rfl⟩ := sub d hd
    have : Y0.torus n b S a = 0 := by rw [ez, bot] at ha; exact Ideal.mem_bot.1 ha
    show d' (Y0.torus n b S a) = 0
    rw [this]
    simpa using hd'.1 0 0
  have a4 : zz.tangentDim zz.ker = zz.dim := Point.tangentDim_ker hpz
  have a5 : zz.dim < y.dim := Point.dim_lt (by rw [ey, ez]; exact lt_of_le_not_ge le nle)
  omega

set_option maxHeartbeats 800000 in
theorem exists_ext (ok : Ok n b S) {z : Point (Y n b S)} (hz : z.IsSeed) (bot : z.specialFibrePrime = ⊥) (j : Fin n)
    {d : S.Λ → Y0 n b S} (hd : d ∈ Der (S.ev (Y0.chars n b S j.castSucc / Y0.chars n b S j.succ)) ({S.zeta, S.zeta'} ∪ (tors ℤ_[p] S.LevelClassGroup : Set S.Λ))) :
    let π := Y0.torus n b S
    ∃ D ∈ Der π (S.eis ℤ_[p] (n + 1) ⊔ tors ℤ_[p] _ ⊔ S.linkIdeal (z.specialFibrePrime.comap π) : Ideal _),
      d = D ∘ ((Pt.univ ℤ_[p] (S.Tor (n + 1))).pull (S.glob j.castSucc / S.glob j.succ)).zp := by
  intro π
  have loc := isLocPt_universalPoint n b S
  have lY : IsLocalHom (Ideal.Quotient.mk (I0 n b S)) := .of_surjective _ Ideal.Quotient.mk_surjective
  have loc0 := loc.map (Ideal.Quotient.mk (I0 n b S))
  have hU := BaseChange₃.hypU_of_full ok.full
  obtain ⟨has, -⟩ := IsLocPt.toTorus_sum loc0 ok.deep (padicIntHom p (Y0 n b S)) (Y0.t_eq n b S) (Y0.chars n b S) fun i g => Y0.coe_chars n b S i g
  have res (i g) : residue (Y0 n b S) (Y0.chars n b S i g) = 1 := residue_chars loc0 i g
  let R := Y0 n b S
  let ev := S.ev (Y0.chars n b S j.castSucc / Y0.chars n b S j.succ)
  let th : S.Λ →+* DualNumber R :=
    { toFun := fun a => inl (ev a) + inr (d a)
      map_one' := by
        have := hd.2.1 1 1; simp only [mul_one, map_one, one_mul] at this
        ext <;> simp [left_eq_add.1 this]
      map_mul' := fun a a' => by ext <;> simp [hd.2.1, mul_comm] <;> rfl
      map_zero' := by
        have := hd.1 0 0; simp only [add_zero] at this
        ext <;> simp [left_eq_add.1 this]
      map_add' := fun a a' => by ext <;> simp [hd.1] }
  let il : R →+* DualNumber R := TrivSqZeroExt.inlHom R R
  let fs : DualNumber R →+* R := (TrivSqZeroExt.fstHom R R R).toRingHom
  have cJ := dual_complete (R := R)
  have pJ : (p : DualNumber R) ∈ (maximalIdeal R).comap fs := by
    rw [Ideal.mem_comap, map_natCast, Y0.p_eq]; exact zero_mem _
  have : PComplete p (DualNumber R) := .of_mem _ pJ
  have small {G : Type} [Group G] {η : G →* (DualNumber R)ˣ} (h : ∀ a, residue R (fs (η a)) = 1) : Pt.Small p η :=
    ⟨_, cJ, pJ, fun a => by rw [Ideal.mem_comap, ← residue_eq_zero_iff, map_sub, map_one, map_sub, map_one, h, sub_self]⟩
  let δ := S.sum (Y0.chars n b S)
  let r : S.Tor (n + 1) →* S.LevelClassGroup :=
    { toFun := fun t => ∏ i, if i ≤ j.castSucc then S.art (t i) else 1
      map_one' := Finset.prod_eq_one fun i _ => by split_ifs <;> simp
      map_mul' := fun t t' => by
        rw [← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun i _ => ?_; split_ifs <;> simp }
  have r_emb (i a) : r (S.emb i a) = if i ≤ j.castSucc then S.art a else 1 := by
    simp only [r, MonoidHom.coe_mk, OneHom.coe_mk]
    rw [Fintype.prod_eq_single i fun l hl => by rw [Fld.Lev.Sd.emb_apply, if_neg hl, map_one, ite_self], Fld.Lev.Sd.emb_apply, if_pos rfl]
  let ρ := S.desc (Y0.chars n b S j.castSucc / Y0.chars n b S j.succ)
  let η : S.LevelClassGroup →* (DualNumber R)ˣ := Pt.chr (th : Pt ℤ_[p] S.LevelClassGroup (DualNumber R))
  let u : S.LevelClassGroup →* (DualNumber R)ˣ := η / (Units.map il.toMonoidHom).comp ρ
  let δ' : S.Tor (n + 1) →* (DualNumber R)ˣ := (Units.map il.toMonoidHom).comp δ * u.comp r
  have hasR (i l : Fin (n + 1)) : S.Has (Y0.chars n b S i / Y0.chars n b S l) := fun g hg => by
    simp [has i g hg, has l g hg]
  have resd (i l : Fin (n + 1)) (c) : residue R (S.desc (Y0.chars n b S i / Y0.chars n b S l) c : R) = 1 := by
    rw [← S.toCl_out c, S.desc_toCl (hasR i l)]
    have hu (q : Fin (n + 1)) (g) : Units.map (residue R).toMonoidHom (Y0.chars n b S q g) = 1 := Units.ext (res q g)
    exact congrArg Units.val (show Units.map (residue R).toMonoidHom ((Y0.chars n b S i / Y0.chars n b S l) (S.out c)) = 1 by rw [MonoidHom.div_apply, map_div, hu, hu, div_one])
  have evof (c) : ev (of ℤ_[p] c) = (ρ c : R) := Pt.ofChr_of _ ⟨_, IsCNL.isAdicComplete, PComplete.mem_maximalIdeal p R,
    fun a => by rw [← residue_eq_zero_iff, map_sub, map_one, resd, sub_self]⟩ c
  have fη (c) : Units.map fs.toMonoidHom (η c) = ρ c := Units.ext (by
    show fs (inl (ev (of ℤ_[p] c)) + inr (d (of ℤ_[p] c))) = _
    simp [fs, evof])
  have fu (c) : Units.map fs.toMonoidHom (u c) = 1 := by
    simp only [u, MonoidHom.div_apply, map_div, fη, MonoidHom.comp_apply]
    rw [div_eq_one]; ext; simp [fs, il]
  have fδ (t) : Units.map fs.toMonoidHom (δ' t) = δ t := by
    simp only [δ', MonoidHom.mul_apply, map_mul, MonoidHom.comp_apply, fu, mul_one]
    ext; simp [fs, il]
  have h1 (i g) : (Y0.chars n b S i g : R) - 1 ∈ maximalIdeal R := by rw [← residue_eq_zero_iff, map_sub, map_one, res, sub_self]
  have sδ (t) : residue R (δ t : R) = 1 := by
    rw [← sub_eq_zero, ← map_one (residue R), ← map_sub, residue_eq_zero_iff]; exact Fld.Lev.sum_sub_one_mem has h1 t
  have hs : Pt.Small p δ' := small fun t => by
    rw [show fs (δ' t : DualNumber R) = (δ t : R) from congrArg Units.val (fδ t)]; exact sδ t
  let Φ : Pt ℤ_[p] (S.Tor (n + 1)) (DualNumber R) := Pt.ofChr (padicIntHom p _) δ'
  have fst0 : fs.comp Φ = π := by
    have e : (Units.map fs.toMonoidHom).comp δ' = δ := MonoidHom.ext fδ
    have := Pt.ofChr_map (p := p) fs (padicIntHom p (DualNumber R)) hs (by
      rw [e]; exact ⟨_, IsCNL.isAdicComplete, PComplete.mem_maximalIdeal p R, Fld.Lev.sum_sub_one_mem has h1⟩)
    rw [e, padicIntHom_unique (p := p) (fs.comp _)] at this
    exact this
  have ratio (i l : Fin (n + 1)) :
      Φ.comp ((Pt.univ ℤ_[p] (S.Tor (n + 1))).pull (S.glob i / S.glob l)).zp =
        Pt.ofChr (padicIntHom p _) (δ'.comp (S.glob i / S.glob l).toMonoidHom) := by
    rw [Pt.zp_eq_self_of_padicInt, ← Pt.ofChr_pull _ _ hs]
    exact rfl
  have hsum (i l : Fin (n + 1)) (c) : δ' ((S.glob i / S.glob l) c) =
      Units.map il.toMonoidHom (S.desc (Y0.chars n b S i / Y0.chars n b S l) c) *
        (u (if i ≤ j.castSucc then c else 1) / u (if l ≤ j.castSucc then c else 1)) := by
    have a (i) : r (S.emb i (S.sec c)) = if i ≤ j.castSucc then c else 1 := by rw [r_emb, hU.artin_section]
    have b' : δ (S.emb i (S.sec c)) / δ (S.emb l (S.sec c)) = S.desc (Y0.chars n b S i / Y0.chars n b S l) c := by
      simp only [δ, Fld.Lev.sum_emb, hU.artin_section]
      rw [← S.toCl_out c, S.desc_toCl (has i), S.desc_toCl (has l), S.desc_toCl (hasR i l)]
      rfl
    rw [Fld.Lev.Sd.glob_div, map_div]
    simp only [δ', MonoidHom.mul_apply, MonoidHom.comp_apply, a]
    rw [← b', map_div, mul_div_mul_comm]
  have sp (i l : Fin (n + 1)) : z.characterRatioPrimes i l = S.spot (Y0.chars n b S i / Y0.chars n b S l) ⊥ := by
    show S.characterRatioIdeals _ z.specialFibrePrime i l = _
    rw [bot]
  have off (i l : Fin (n + 1)) (h : (i ≤ j.castSucc ↔ l ≤ j.castSucc)) (a) (ha : a ∈ z.characterRatioPrimes i l) :
      Φ (((Pt.univ ℤ_[p] (S.Tor (n + 1))).pull (S.glob i / S.glob l)).zp a) = 0 := by
    have e : δ'.comp (S.glob i / S.glob l).toMonoidHom = (Units.map il.toMonoidHom).comp (S.desc (Y0.chars n b S i / Y0.chars n b S l)) :=
      MonoidHom.ext fun c => by
        show δ' ((S.glob i / S.glob l) c) = _
        rw [hsum]; simp [h]
    have s0 : Pt.Small p (S.desc (Y0.chars n b S i / Y0.chars n b S l)) := ⟨_, IsCNL.isAdicComplete, PComplete.mem_maximalIdeal p R,
      fun a => by rw [← residue_eq_zero_iff, map_sub, map_one, resd, sub_self]⟩
    have m := Pt.ofChr_map (p := p) il (padicIntHom p R) s0 (small fun c => by simp [il, fs, resd])
    rw [padicIntHom_unique (p := p) (il.comp _)] at m
    rw [← RingHom.comp_apply, ratio, e, ← m]
    show il (S.ev (Y0.chars n b S i / Y0.chars n b S l) a) = 0
    rw [sp] at ha
    rw [show S.ev (Y0.chars n b S i / Y0.chars n b S l) a = 0 from Ideal.mem_bot.1 ha, map_zero]
  have on (a) : Φ (((Pt.univ ℤ_[p] (S.Tor (n + 1))).pull (S.glob j.castSucc / S.glob j.succ)).zp a) = th a := by
    have e : δ'.comp (S.glob j.castSucc / S.glob j.succ).toMonoidHom = η := MonoidHom.ext fun c => by
      show δ' ((S.glob j.castSucc / S.glob j.succ) c) = _
      rw [hsum, if_pos le_rfl, if_neg (not_le.2 Fin.castSucc_lt_succ), map_one, div_one]
      simp only [u, MonoidHom.div_apply, MonoidHom.comp_apply, ρ]
      exact mul_div_cancel _ _
    have := Pt.ofChr_chr (p := p) (x := (th : Pt ℤ_[p] S.LevelClassGroup (DualNumber R))) (small fun c => by
      rw [show fs (η c : DualNumber R) = (ρ c : R) from congrArg Units.val (fη c)]; exact resd _ _ c)
    rw [padicIntHom_unique (p := p) (RingHom.comp _ (algebraMap ℤ_[p] _))] at this
    rw [← RingHom.comp_apply, ratio, e]
    exact RingHom.congr_fun this a
  have kill : S.eis ℤ_[p] (n + 1) ⊔ S.linkIdeal (z.specialFibrePrime.comap π) ≤ RingHom.ker Φ := by
    obtain ⟨seed, e⟩ := isSeedPt_torus ok hz
    refine sup_le (sup_le ((Ideal.span_singleton_le_iff_mem _).2 ?_) (iSup_le fun i => ?_)) ?_
    · rw [RingHom.mem_ker, map_natCast, ← map_natCast il, Y0.p_eq, map_zero]
    · refine (Pt.augIdeal_le_ker Φ).2 ?_
      rintro _ ⟨a, ha, rfl⟩
      rw [show Φ.chr = δ' from Pt.chr_ofChr _ hs]
      have ha1 : S.art a = 1 := ha
      simp [δ', δ, Fld.Lev.sum_emb, r_emb, ha1]
    · simp only [Fld.Lev.linkIdeal, iSup_le_iff, Ideal.map_le_iff_le_comap, Ideal.span_le, Set.pair_subset_iff,
        SetLike.mem_coe, Ideal.mem_comap, RingHom.mem_ker]
      intro i l lt hze
      change S.zeta ∈ S.ratios (z.specialFibrePrime.comap π) i l at hze
      rw [e] at hze
      obtain ⟨k, hk, lk, uq⟩ := hz.seed l (Nat.zero_lt_of_lt lt)
      obtain rfl : i = k := uq i lt hze
      have succ : i.1 + 1 = l.1 := by
        have := uq ⟨l.1 - 1, by omega⟩ (Fin.lt_def.2 (by dsimp only; have := Fin.lt_def.1 lt; omega))
          (hz.chain _ _ (by dsimp only; have := Fin.lt_def.1 lt; omega))
        rw [← this]; dsimp only; have := Fin.lt_def.1 lt; omega
      by_cases hij : i = j.castSucc
      · obtain rfl : l = j.succ := Fin.ext (by simp [← succ, hij])
        subst hij
        constructor <;> (rw [on]; ext)
        · have := lk.zeta_mem; rw [sp] at this; simpa [th, ev] using Ideal.mem_bot.1 this
        · simpa [th] using hd.2.2 _ (.inl (.inl rfl))
        · have := lk.zeta'_mem; rw [sp] at this; simpa [th, ev] using Ideal.mem_bot.1 this
        · simpa [th] using hd.2.2 _ (.inl (.inr rfl))
      · have c : i ≤ j.castSucc ↔ l ≤ j.castSucc := by
          simp only [Fin.le_def, Fin.ext_iff, Fin.val_castSucc] at hij ⊢; omega
        exact ⟨off i l c _ lk.zeta_mem, off i l c _ lk.zeta'_mem⟩
  have kt : tors ℤ_[p] _ ≤ RingHom.ker Φ := (Pt.augIdeal_le_ker Φ).2 fun t o => by
    have s := (isSeedPt_torus ok hz).1
    have l := isLink_step hz j
    rw [bot] at s; rw [sp] at l
    have a := (Pt.augIdeal_le_ker (Y0.torus n b S)).1 (tors_le s.prime (s.eis_le Fld.Lev.p_mem_eis)) t o
    rw [Y0.torus, Pt.chr_ofChr _ (small_sum loc0.p_mem res)] at a
    have k : tors ℤ_[p] _ ≤ RingHom.ker th := fun a m =>
      show inl (ev a) + inr (d a) = 0 by rw [show ev a = 0 from tors_le l.prime l.p_mem m, hd.2.2 a (.inr m)]; simp
    have c : η (r t) = 1 := (Pt.augIdeal_le_ker th).1 k _ (r.isOfFinOrder o)
    rw [show Φ.chr = δ' from Pt.chr_ofChr _ hs]
    simp only [δ', δ, u, MonoidHom.mul_apply, MonoidHom.div_apply, MonoidHom.comp_apply, a, ← fη, c, map_one, div_one, mul_one]
  replace kill := (sup_right_comm _ _ _).trans_le (sup_le kill kt)
  refine ⟨fun a => (Φ a).snd, ⟨fun a a' => by simp, fun a a' => ?_, fun a ha => ?_⟩, funext fun a => ?_⟩
  · have q (a) : π a = (Φ a).fst := (RingHom.congr_fun fst0 a).symm
    simp [q, mul_comm (Φ a).snd]
  · simp only [show Φ a = 0 from kill ha, TrivSqZeroExt.snd_zero]
  · show d a = (Φ (((Pt.univ ℤ_[p] (S.Tor (n + 1))).pull (S.glob j.castSucc / S.glob j.succ)).zp a)).snd
    rw [on]; simp [th]

theorem link_of_submersion (ok : Ok n b S) {z : Point (Y n b S)} (hz : z.IsSeed) (gen : z.ker = I0 n b S)
    (frac : ∀ x : z.k, ∃ a b, z.f b ≠ 0 ∧ x * z.f b = z.f a)
    (sub : let f := Ideal.Quotient.lift _ z.f hz.le
      ∀ d ∈ Der (f.comp (Y0.torus n b S)) (S.eis ℤ_[p] (n + 1) ⊔ tors ℤ_[p] _ ⊔ S.linkIdeal (z.specialFibrePrime.comap (Y0.torus n b S)) : Ideal _),
        ∃ d' ∈ Der f ∅, d = d' ∘ Y0.torus n b S) (j : Fin n) :
    Minimal S.IsLink (z.characterRatioPrimes j.castSucc j.succ) := by
  classical
  have L := isLink_step hz j
  have bot : z.specialFibrePrime = ⊥ := by rw [Point.specialFibrePrime, gen, Ideal.map_quotient_self]
  let f0 := Ideal.Quotient.lift _ z.f hz.le
  have inj : Function.Injective f0 := (RingHom.injective_iff_ker_eq_bot f0).2 (by
    rw [Ideal.ker_quotient_lift _ hz.le]; exact bot)
  have := isCompleteNoetherianLocal_iwasawa₃ (p := p) S.LevelClassGroup
  have := resFin_iwasawa (p := p) S.LevelClassGroup
  have := Univ.isFFinite p S.Λ
  let ev := S.ev (Y0.chars n b S j.castSucc / Y0.chars n b S j.succ)
  let zz : Point S.Λ := ⟨f0.comp ev⟩
  have ez : zz.ker = z.characterRatioPrimes j.castSucc j.succ := by
    show RingHom.ker (f0.comp ev) = _
    rw [← RingHom.comap_ker, (RingHom.injective_iff_ker_eq_bot f0).1 inj]
    show _ = S.spot _ z.specialFibrePrime
    rw [bot]
  refine ⟨L, fun 𝔮 q le => ?_⟩
  by_contra nle
  have : 𝔮.IsPrime := q.prime
  have hpz : (p : S.Λ) ∈ zz.ker := ez ▸ L.p_mem
  let y := Point.ofPrime 𝔮
  have ey : y.ker = 𝔮 := Point.ker_ofPrime 𝔮
  have a1 : y.dim ≤ zz.tangentDim 𝔮 := ey ▸ Point.dim_le_tangentDim (y := y) (z := zz) (ey.symm ▸ q.p_mem) (by rw [ey, ez]; exact le)
  have a2 : zz.tangentDim 𝔮 ≤ zz.tangentDim ({S.zeta, S.zeta'} ∪ (tors ℤ_[p] S.LevelClassGroup : Set S.Λ)) :=
    Point.tangentDim_anti hpz (Set.union_subset (Set.pair_subset_iff.2 ⟨q.zeta_mem, q.zeta'_mem⟩) (tors_le q.prime q.p_mem))
  have := finite_Der (z := zz) hpz (zz.ker : Set S.Λ)
  have a3 : zz.tangentDim ({S.zeta, S.zeta'} ∪ (tors ℤ_[p] S.LevelClassGroup : Set S.Λ)) ≤ zz.tangentDim zz.ker := by
    refine Submodule.finrank_mono fun d hd => ⟨hd.1, hd.2.1, fun a ha => ?_⟩
    let _ : Algebra S.Λ zz.k := zz.f.toAlgebra
    have p0 : IsNilpotent (p : zz.k) := ⟨1, by rw [pow_one, ← map_natCast zz.f]; exact hpz⟩
    obtain ⟨N, ⟨s, rfl⟩, mem, -⟩ := Univ.der_fg (p := p) p0 (Univ.toDer (A := S.Λ) (R := zz.k) hd)
    have one (x : z.k) : ∃ a c : Y0 n b S, c ≠ 0 ∧ f0 c * x = f0 a := by
      obtain ⟨a, c, c0, e⟩ := frac x
      refine ⟨Ideal.Quotient.mk _ a, Ideal.Quotient.mk _ c, fun h0 => c0 ?_, (mul_comm _ _).trans e⟩
      show f0 (Ideal.Quotient.mk _ c) = 0
      rw [h0, map_zero]
    choose num den den0 hden using one
    have : IsDomain (Y0 n b S) := inj.isDomain f0
    let c := ∏ x ∈ s, den x
    have key : ∀ x ∈ Submodule.span S.Λ (s : Set zz.k), ∃ a, f0 a = f0 c * x := by
      intro x hx
      induction hx using Submodule.span_induction with
      | mem x hx =>
        refine ⟨num x * ∏ y ∈ s.erase x, den y, ?_⟩
        simp only [c, ← Finset.mul_prod_erase s den hx, map_mul]
        linear_combination (f0 (∏ y ∈ s.erase x, den y)) * (hden x).symm
      | zero => exact ⟨0, by simp⟩
      | add x y _ _ hx hy =>
        obtain ⟨a, ha⟩ := hx; obtain ⟨a', ha'⟩ := hy
        exact ⟨a + a', by rw [map_add, ha, ha', mul_add]⟩
      | smul r x _ hx =>
        obtain ⟨a, ha⟩ := hx
        exact ⟨ev r * a, by rw [map_mul, ha]; show _ = f0 c * (f0 (ev r) * x); ring⟩
    choose d0 hd0 using fun a => key _ (mem a)
    have hd0 (a) : f0 (d0 a) = f0 c * d a := hd0 a
    have hd0m : d0 ∈ Der ev ({S.zeta, S.zeta'} ∪ (tors ℤ_[p] S.LevelClassGroup : Set S.Λ)) := by
      refine ⟨fun a a' => inj ?_, fun a a' => inj ?_, fun a ha => inj ?_⟩
      · rw [map_add, hd0, hd0, hd0, hd.1, mul_add]
      · rw [map_add, map_mul, map_mul, hd0, hd0, hd0, hd.2.1]
        show f0 c * (f0 (ev a) * _ + f0 (ev a') * _) = _
        ring
      · rw [hd0, hd.2.2 a ha, mul_zero, map_zero]
    obtain ⟨D, hD, eD⟩ := exists_ext ok hz bot j hd0m
    obtain ⟨d', hd', e'⟩ := sub (f0 ∘ D) ⟨fun a a' => by simp [hD.1], fun a a' => (congrArg f0 (hD.2.1 a a')).trans (by rw [map_add, map_mul, map_mul]; rfl),
      fun a ha => by simp [hD.2.2 a ha]⟩
    obtain ⟨-, er⟩ := isSeedPt_torus ok hz
    have m0 : Y0.torus n b S (((Pt.univ ℤ_[p] (S.Tor (n + 1))).pull (S.glob j.castSucc / S.glob j.succ)).zp a) = 0 := by
      rw [ez, ← er, bot] at ha
      exact Ideal.mem_bot.1 ha
    have z0 : f0 (d0 a) = 0 := by
      rw [eD]; show (f0 ∘ D) _ = 0
      rw [e']; show d' _ = 0
      rw [m0]; simpa using hd'.1 0 0
    rw [hd0] at z0
    exact (mul_eq_zero.1 z0).resolve_left fun h0 => Finset.prod_ne_zero_iff.2 (fun x _ => den0 x) (inj (h0.trans (map_zero f0).symm))
  have a4 : zz.tangentDim zz.ker = zz.dim := Point.tangentDim_ker hpz
  have a5 : zz.dim < y.dim := Point.dim_lt (by rw [ey, ez]; exact lt_of_le_not_ge le nle)
  omega

end ArtinAllFields.Gal.Sd
