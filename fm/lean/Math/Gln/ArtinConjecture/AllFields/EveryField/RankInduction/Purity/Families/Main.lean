import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.Families.UniversalDeformation
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.Families.LowerLevelCharts
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.Constituents
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.ThetaValues
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.ThetaDeformationDefs
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Exchange.Join.CriticalFlatDeformation
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.RankInduction₂.Purity₃.PurityFamilies
open CategoryTheory IsLocalRing Gal Function ArtinSoluble.CA
open Pat (OO ultraLimitHom StageIndex₂)
variable {p : ℕ} [Fact p.Prime] {W R B H : Type} [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] {D : Setting p} {n b : ℕ} {S T : D.K.Lev} [CommRing R] [CommRing B] [CommRing H]
open Ex
seal Sh.Num.cx Sh.Num.op Sh.Num.sharp Sh.Num.blkWild Sh.Num.ordWild Frame.cxR

section
variable {J₀ J 𝔮 : Ideal (𝕋 (OO W) D.K n)} {K : Type} [Field K]

theorem exists_gen {J : Ideal B} {g : B →+* K} (e : RingHom.ker g = J) : ∃ φ : _ →+* K, φ.comp (gen J) = g := by
  subst e; have := RingHom.ker_isPrime g
  exact ⟨IsFractionRing.lift g.kerLift_injective, RingHom.ext fun r => IsFractionRing.lift_algebraMap (K := FractionRing (_ ⧸ RingHom.ker g)) g.kerLift_injective (Ideal.Quotient.mk _ r)⟩

theorem IsChart.centre [IsLocalRing B] {γ : R →+* B} {w J 𝔮} (h : IsChart w J 𝔮 γ) : (maximalIdeal B).comap γ = 𝔮 := Ideal.ext fun _ => not_iff_comm.1 h.unit.symm

theorem dvd_of_factor [IsLocalRing B] {γ : H →+* B} {g w} (h : ∃ f : B →+* R, f.comp γ = g) (m) : ∀ r ∈ ribbonData w γ m, g w ^ m ∣ g r := fun r k => by
  obtain ⟨f, rfl⟩ := h; simpa using map_dvd f (mem_rib_iff_pow_dvd.1 k)

section
variable {𝔣 : Frame W n S} {𝔫 : Sh.Num D.K} {Z : Set (𝔣.Ops 𝔫)} {g : 𝕋 (OO W) D.K n →+* K}

theorem val_of_pure (h : 𝔣.HasTheta Z J) (pure : 𝔣.OrdPure Z J 𝔮) (reg : RegAt J 𝔮) (k : RingHom.ker g = 𝔮) : ∃ θ, Val Z J g θ := by
  obtain ⟨_, t⟩ := h.exists_val (g := g) reg fun b n => Ne.isUnit fun z => n (k.le z)
  obtain ⟨φ, rfl⟩ := exists_gen k
  obtain ⟨e, val, -, o, v⟩ := pure.line
  refine ⟨_, h, reg.le.trans k.ge, o.has.map φ, fun T m => ?_⟩
  obtain ⟨a, b, t, u, -⟩ := t T m
  exact ⟨a, b, t, u, (φ.map_mul ..).symm.trans (congrArg φ (v T m a b t))⟩

theorem on_of_line (h : 𝔣.IsLine 𝔫 J) (k : RingHom.ker g = J) {val} (has : 𝔣.Has (𝔣.ord 𝔫) g val) :
    (∀ val', 𝔣.Has (𝔣.ord 𝔫) g val' → val = val') ∧ ∃ e, 𝔣.CutsOutRankOneEigenmodule (𝔣.ord 𝔫) g e val ∧ ∀ T ∈ e.support, T ∈ 𝔣.polys ∅ := by
  obtain ⟨φ, rfl⟩ := exists_gen k
  obtain ⟨e, s, o⟩ := h.line
  rw [h.unique φ has]
  exact ⟨fun _ k => (h.unique φ k).symm, _, o.map φ, fun T m => s T (Finsupp.support_mapRange m)⟩

theorem Val.empty {θ} (h : Val Z J g θ) : Val ∅ J g θ :=
  ⟨{ h.th with letter := nofun }, h.le, h.has, fun T m => h.val T (Subring.closure_mono (Set.union_subset_union_left _ Z.empty_subset) m)⟩
end

namespace Chart
variable {𝔱 : ComplexChoices W D} {Z : Set ((𝔱.fr n S).Ops 𝔱.𝔫)} [IsCNL B] [IsDomain B] {γ : 𝕋 (OO W) D.K n →+* B} {e : (𝔱.fr n S).Ops 𝔱.𝔫 →₀ B} {val : (𝔱.fr n S).Ops 𝔱.𝔫 → B}

theorem residual (c : Chart (𝔱.crit n b S) Z (blk D b) J₀ J 𝔮 γ e val) : Val Z J₀ ((residue B).comp γ) (residue B ∘ val) := c.ord _ ((residue_eq_zero_iff _).2 c.par.2.1)

theorem family_le (c : Chart (𝔱.crit n b S) Z (blk D b) J₀ J 𝔮 γ e val) : 𝔱.family n b S J ≤ ribbonData (uT _ _ n).w γ := fun m r k => by
  have := (Ideal.span_singleton_prime c.par.1).2 c.par
  refine mem_rib_iff_pow_dvd.2 (family_dvd 𝔱 (π := Ideal.Quotient.mk (.span {γ (uT _ _ n).w})) Ideal.Quotient.mk_surjective c.par.1 Ideal.mk_ker c.ker c.fin c.on_.has
    (c.ord _ (Ideal.Quotient.mk_singleton_self _)).has m r ?_)
  rwa [show RingHom.ker ((Ideal.Quotient.mk (.span {γ (uT _ _ n).w})).comp γ) = J from Ideal.ext fun _ => (Ideal.Quotient.eq_zero_iff_dvd ..).trans c.dvd]

theorem family_eq (c : Chart (𝔱.crit n b S) Z (blk D b) J₀ J J γ e val) (line : (𝔱.fr n S).IsLine 𝔱.𝔫 J) : 𝔱.family n b S J = ribbonData (uT _ _ n).w γ := c.family_le.antisymm fun m r k => by
  simp only [ComplexChoices.family, Ideal.mem_iInf]
  rintro R _ _ g ⟨art, ker, val', crit, ord⟩ - ce z
  have : IsCNL R := {}
  have kr := (ker_res g).trans ce
  have cnl : IsCNL (ResidueField R) := {}
  have ri := c.toIsChart.ribbon
  obtain ⟨f, e⟩ := c.toIsChart.factor ri.flat ((residue R).comp g) (fun u n => Ne.isUnit fun z => n (kr.le z))
    (by rintro (_ | m) r k; exacts [by rw [pow_zero]; exact one_dvd _, (dvd_zero _).trans (RingHom.mem_ker.1 (kr.ge (ri.one.le (ri.anti m.succ_pos k)))).symm.dvd]) (kr.ge.trans (Ideal.comap_mono bot_le))
  have V := c.ord f ((RingHom.congr_fun e _).trans (kr.ge (c.dvd.1 dvd_rfl)))
  rw [e] at V
  rw [(on_of_line line kr V.has).1 _ ord] at V
  exact zero_dvd_iff.1 (z ▸ dvd_of_factor ((c.univ g ce ker).1.of_has crit V.val) m r k)
end Chart
end

variable {A : D.Cls} {𝔱 : ComplexChoices W D} {𝔶 𝔭 : Ideal (𝒰 (OO W) D.K n)} {𝔞 : LevelAlphabet 𝔱 S} {g : 𝕋 (OO W) D.K n →+* R}

theorem centre_of [IsLocalRing R] {s : _ →+* ResidueField R} (hs : RingHom.ker s = 𝔭) (ov : ∀ r, residue R (g r) = s (data (OO W) D.K n r)) : (maximalIdeal R).comap g = hecke 𝔭 :=
  Ideal.ext fun r => by rw [Ideal.mem_comap, ← residue_eq_zero_iff, ov, ← hs]; rfl

variable (G : 𝔞.Generic A 𝔶 b)
include G

section
variable (inn : Inner ((blk D b).locus 𝔶 S) 𝔭 𝔶) (pure : (𝔱.fr n S).OrdPure (𝔞.set n) (hecke (Cond.locus {} 𝔶 S)) (hecke 𝔭)) (good : ¬ 𝔞.Bad 𝔶 b 𝔭)
include inn pure

theorem isPt : ExchangeJoin.IsPt b (𝔱.fr n S) (𝔞.set n) A 𝔶 (hecke 𝔭) 1 := by
  rw [← blk_one G.fits] at inn
  exact ⟨⟨G.base, G.level, G.unob, ⟨TowerConstituents.deep G.toReady, Set.forall_mem_range.2 (𝔞.letter n), G.line, _, (TowerConstituents.nice G.toReady).prime, (TowerConstituents.nice G.toReady).ge, rfl⟩, G.unram⟩,
    𝔭, 𝔭, rfl, inn, le_rfl, inn, pure⟩

theorem isTheta_iff {K : Type} [Field K] {s : _ →+* K} (hs : RingHom.ker s = 𝔭) {g : _ →+* K} (ov : ∀ r, g r = s (data (OO W) D.K n r)) {val} :
    𝔞.IsTheta 𝔶 s val ↔ ∀ T ∈ (𝔱.fr n S).polys (𝔞.set n), (𝔱.fr n S).ThVal (hecke (Cond.locus {} 𝔶 S)) g T (val T) := by
  have h := isPt G inn pure
  refine forall₂_congr fun T m => ⟨fun k => ?_, fun ⟨x, y, t, u, e⟩ a c k => u.mul_left_cancel ?_⟩
  · obtain ⟨_, t⟩ := h.th.exists_val (g := g) h.reg₀ fun b n => Ne.isUnit fun z => n (hs.le ((ov b).symm.trans z))
    obtain ⟨x, y, t, u, -⟩ := t T m
    exact ⟨x, y, t, u, by rw [ov, ov]; exact k _ _ (TowerConstituents.thU t)⟩
  · have := hs.ge (inn.ge (blk_one G.fits ▸ (at_blk G.unob 1 b).2 (k x y t)))
    rw [RingHom.mem_ker, s.map_sub, s.map_mul, s.map_mul, ← ov, ← ov] at this
    linear_combination s c * e - this

include good
theorem exists_chart : ∃ (B : Type) (_ : CommRing B) (_ : IsCNL B) (_ : IsDomain B) (γ : _ →+* B) (e : _) (val : _),
    Chart (𝔱.crit n b S) (𝔞.set n) (blk D b) (hecke (Cond.locus {} 𝔶 S)) (hecke ((blk D b).locus 𝔶 S)) (hecke 𝔭) γ e val := by
  have h := isPt G inn pure
  have leg : ExchangeJoin.Leg b 𝔱 A b (𝔞.set n) 𝔶 (hecke 𝔭) 1 := ⟨h, blk_one G.fits, G.fits, G.lineY, 𝔭, rfl, inn.prime, inn.ge, LevelAlphabet.notBad G.toReady inn G.lineY good⟩
  have hb : b + D.N ≤ n + 1 := Nat.succ_le_succ G.fits
  have fin := InductionComplexes.fin_crit 𝔱 h.th.deep hb
  obtain ⟨N, B, H, _, _, _, ρ, π, g, θ, e, s, ag⟩ := h.exists_site [𝔱.crit n b S, 𝔱.comp n b S] (List.forall_mem_cons.2 ⟨fin, List.forall_mem_singleton.2 (InductionComplexes.fin_comp 𝔱 h.th.deep hb)⟩)
  have lg := le_sup_right.trans (s.le_germ h)
  obtain ⟨B', _, _, f, su, kf⟩ := ExchangeJoin.exists_quot (lg.trans (s.germ_le h))
  have reg := h.reg
  rw [leg.eq] at lg kf reg
  obtain ⟨I, val, res, sup, can, ord⟩ := s.crit leg ag (.head _) (.tail _ (.head _)) su kf
  rw [← I.map_comap_of_surjective f su] at res sup
  rw [← Set.image_singleton (f := f), ← Ideal.map_span, ← Ideal.map_sup, Ideal.map_eq_iff_sup_ker_eq_of_surjective f su, sup_of_le_left (kf.trans_le lg),
    sup_of_le_left (le_sup_of_le_left (I.ker_le_comap f))] at sup
  refine chart_of su res s.nb s.lifts h.th leg.theta s.le_sheet leg.le reg fin s.up s.un ag kf (I.ker_le_comap f) sup (fun x m => can _ (f.map_mul .. ▸ m)) fun R _ x l => ?_
  obtain ⟨tv, c, -, k⟩ := ord R x l
  obtain ⟨_, t⟩ := h.th.exists_val (g := x.comp g) h.reg₀ fun b n => ((s.nb.unit b).2 n).map x
  exact ⟨fun T m => by rw [← x.comp_apply, (tv T m).unique l (h.th.mono leg.line leg.le m (t T m))]; exact t T m, c, k⟩

variable {I : ℕ → Ideal (𝕋 (OO W) D.K n)} (hI : I = 𝔱.family n b S (hecke ((blk D b).locus 𝔶 S)))
include hI

omit inn pure good in
theorem ribbon : IsRibbon (uT _ D.K n).w I (hecke ((blk D b).locus 𝔶 S)) ∧ ((Ideal.Quotient.mk (⨅ m, I m)).comp (𝔱.fr n S).ι).Finite ∧
    ∀ m, IsNoetherianRing (_ ⧸ I m) ∧ rel₀ _ n S ⊔ relWt _ n (blk D b) ≤ I m := by
  obtain ⟨B, _, _, _, γ, e, val, c⟩ := exists_chart G (inner_blk G.unob le_rfl) G.pure G.good
  rw [c.family_eq G.lineY] at hI
  have l (m) : RingHom.ker γ ≤ I m := by rw [hI]; exact Ideal.comap_mono bot_le
  exact ⟨hI ▸ c.toIsChart.ribbon, (RingHom.Finite.of_surjective _ (Ideal.Quotient.factor_surjective (le_iInf l))).comp c.fin, fun m => ⟨noeth_of_le c.fin (l m), c.ker.trans (l m)⟩⟩

theorem flat : Flat I 𝔭 := by
  obtain ⟨B, _, _, _, γ, e, val, c⟩ := exists_chart G inn pure good
  obtain rfl := c.toIsChart.eq_rib_of_isRibbon (ribbon G hI).1 (hI.trans_le c.family_le)
  exact c.toIsChart.flat (ribbon G hI).1

variable [IsCNL R] (ce : (maximalIdeal R).comap g = hecke 𝔭)
include ce

theorem dvd {val} (k : rel₀ _ n S ⊔ relWt _ n (blk D b) ≤ RingHom.ker g) (h : (𝔱.fr n S).Has (𝔱.crit n b S) g val)
    (th : ∀ T ∈ (𝔱.fr n S).polys (𝔞.set n), (𝔱.fr n S).ThVal (hecke (Cond.locus {} 𝔶 S)) ((residue R).comp g) T (residue R (val T))) (m) : ∀ r ∈ I m, g (uT _ _ n).w ^ m ∣ g r := by
  obtain ⟨B, _, _, _, γ, e, val, c⟩ := exists_chart G inn pure good
  obtain rfl := c.toIsChart.eq_rib_of_isRibbon (ribbon G hI).1 (hI.trans_le c.family_le)
  exact dvd_of_factor ((c.univ g ce k).1.of_has h th) m

theorem exists_on (k : ∀ m, ∀ r ∈ I m, g (uT _ _ n).w ^ m ∣ g r) : rel₀ _ n S ⊔ relWt _ n (blk D b) ≤ RingHom.ker g ∧ ∃ e val, (𝔱.fr n S).CutsOutRankOneEigenmodule (𝔱.crit n b S) g e val ∧
    (∀ T ∈ e.support, T ∈ (𝔱.fr n S).polys (𝔞.set n)) ∧ Val (𝔞.set n) (hecke (Cond.locus {} 𝔶 S)) ((residue R).comp g) (residue R ∘ val) := by
  obtain ⟨B, _, _, _, γ, e, val, c⟩ := exists_chart G inn pure good
  obtain rfl := c.toIsChart.eq_rib_of_isRibbon (ribbon G hI).1 (hI.trans_le c.family_le)
  obtain ⟨f, rfl⟩ := c.toIsChart.factor (flat G inn pure good hI) g (fun u n => by_contra fun k => n (ce.le k)) k ce.ge
  exact ⟨le_ker c.ker f, _, _, c.on_.map f, fun T m => Frame.monos_le (c.supp T (Finsupp.support_mapRange m)),
    c.ord ((residue R).comp f) ((residue_eq_zero_iff _).2 (ce.ge (c.toIsChart.centre.le c.par.2.1)))⟩

theorem dvd_of_le {k} (l : I k ≤ RingHom.ker g) (m) : ∀ r ∈ I m, g (uT _ _ n).w ^ m ∣ g r := fun r h => by
  have q : (hecke 𝔭).IsPrime := inn.prime.comap _
  obtain ⟨u, nu, s, e⟩ := (LocalRingUniversalProperty.sat_sup q).1 ((ribbon G hI).1.le_sat (flat G inn pure good hI) q m k h)
  exact (IsUnit.dvd_mul_left (u := g u) (by_contra fun k => nu (ce.le k))).1 ⟨g s, by simpa [sub_eq_zero] using l e⟩
end


end ArtinAllFields.EF.RankInduction₂.Purity₃.PurityFamilies
