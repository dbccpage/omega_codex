import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.Centre.CentralCharacters
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Determinant.CriticalCentralCharacter
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Determinant.IdeleCompletion
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Determinant.SolutionDeterminant
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Complexes
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.ProPGroup
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Classical ArtinAllFields.EF.RankInduction₂.Fr
namespace ArtinAllFields.EF.RankInduction₂
open CategoryTheory IsLocalRing Gal ArtinSoluble.CA Sh.CentralScalarChains Sh.Num
open _root_.ArtinAllFields.Cx (part Af eps)
open Pat (OO ultraLimitHom StageIndex₂)
open Sh (TruncatedStageRing Tame)
variable {p : ℕ} [Fact p.Prime] {W R : Type} [CommRing W] [IsScal p W] [CommRing R] {D : Setting p} {n b : ℕ} {S : D.K.Lev} {𝔫 : Sh.Num D.K}

namespace LocusDeterminant
theorem p_mem (σ : Type) : (p : MvPowerSeries σ W) ∈ maximalIdeal _ := fun u => IsScal.p_mem (O := W) (by simpa using u.map MvPowerSeries.constantCoeff)
scoped instance instPCompleteMvPowerSeriesFin (r : ℕ) : ArtinSoluble.PComplete p (MvPowerSeries (Fin r) W) := .of_mem _ (p_mem _)

theorem wild_mem (S : D.K.Lev) (v : WildPrime D.K) : v.1 ∈ S.primes := S.mem_primes.2 (S.isLevel.2 v.2)
abbrev pr (S : D.K.Lev) (v : WildPrime D.K) : S.primes := ⟨v.1, wild_mem S v⟩

theorem val_htpy {Y : ArtinAllFields.OperatorCalculus.Cx R} {j} (c : Vec Y j) {f} {a b : R} : ArtinAllFields.OperatorCalculus.Htpy (a • f) (b • 𝟙 Y) → a * c.val f = b := fun ⟨h⟩ => by
  have := h.comm j
  rw [dNext_eq _ (i' := j + 1) (by simp), prevD_eq _ (j' := j - 1) (by simp)] at this
  have z (x) : c.ℓ ((Y.d (j - 1) j).hom x) = 0 := LinearMap.congr_fun c.cocyc x
  simpa [c.cyc, z, c.one, Vec.val] using congrArg (fun f => c.ℓ (f.hom c.v)) this

theorem norm_zero {s : Fin n → R} {c} : IsNorm 0 s c → c = 1 := fun ⟨P, e, h⟩ => by
  suffices P = 1 by simp [← e, this]
  refine (MvPolynomial.esymmAlgHom_fin_bijective R n).1 (Subtype.ext ?_)
  rw [map_one, MvPolynomial.esymmAlgHom_apply]
  exact (h _ MvPolynomial.C MvPolynomial.X).trans (by simp)

theorem sum_h : ∑ i, D.h i = 0 := by
  have := Fintype.sum_equiv Fin.revPerm D.h (-D.h ·) fun i => by
    change D.κ * (D.b - i.1 : ℤ) = -(D.κ * (D.b - (2 * D.b + 1 - (i.1 + 1) : ℕ)))
    have : i.1 < 2 * D.b + 1 := i.2
    rw [← mul_neg]; congr 1; omega
  rw [Finset.sum_neg_distrib] at this; omega

theorem prod_h {G : Type} [CommGroup G] (x : G) : ∏ i, x ^ D.h i = 1 :=
  Additive.ofMul.injective (by simp only [ofMul_prod, ofMul_zpow, ← Finset.sum_smul, sum_h]; simp)

variable (V : An.Block D 𝔫) (u : V.ι)

theorem sum_k : D.N * V.k u + (∑ i, V.𝒱.hw i : ℕ) = cond (V.s u) (D.N.choose 2 : ℤ) (-D.N.choose 2) := by
  have (i : Fin D.N) : V.k u + V.𝒱.hw i = D.h i + cond (V.s u) (i.1 : ℤ) (-(i.rev.1 : ℤ)) := by
    have := V.𝒱.highestWeightEq i
    rw [An.Block.k, ← V.wt]
    cases V.s u <;> simp only [cond_true, cond_false, ArtinSoluble.L.Loc.Weight.shift, Fin.val_rev] <;> omega
  replace this := Fintype.sum_congr _ _ this
  revert this
  cases V.s u <;> simp only [cond_true, cond_false, Finset.sum_add_distrib, sum_h, zero_add, Finset.sum_neg_distrib, ← Nat.cast_sum, sum_val, sum_rev,
    Fin.sum_const, nsmul_eq_mul, imp_self]

theorem crit_mem [Algebra ℤ_[p] R] [ArtinSoluble.PComplete p R] (nil : IsNilpotent (p : R)) (j : ∀ u, An.NormalClosureIntegers (V.𝒦 u) →+* R) (w : R) (Δ : S.H →* Rˣ) {I : Ideal R}
    (un : ∀ g : Dec (V.idx u).1.1, g.1.1 ∈ (V.idx u).1.1.place.I → (Δ (S.loc (V.idx u).1.1.place g.1)).1 - 1 ∈ I) {a : V.ι → Fin D.N → Rˣ}
    (ha : ∏ i, a u i = (Δ (S.loc (V.idx u).1.1.place (frob (V.idx u).1.1)) ^ cond (V.s u) (1 : ℤ) (-1))⁻¹) {t : ℕ}
    (ht : V.q u ^ (D.N.choose 2 + ∑ i, V.𝒱.hw i) ∣ t) {z : (Af 𝔫.K)ˣ} (at_ : part {V.pl u} z = z) {χ : (Af 𝔫.K)ˣ →* Rˣ}
    (e : χ z = V.wp 𝔫.X u (j u) w z ^ cond (V.s u) (1 : ℤ) (-1) * Δ (𝔫.toH S z)) : z ∈ grp 𝔫.X (V.critTest j w 0 (V.ordRoots V.𝒱 a)) (t : R) I χ := by
  generalize hd : Δ (S.loc (V.idx u).1.1.place (frob (V.idx u).1.1)) = d at ha
  refine ⟨V.wp 𝔫.X u (j u) w z ^ cond (V.s u) (1 : ℤ) (-1) * d ^ (-Sh.FixedFieldPlaces.lg (V.pl u) z), ?_, ?_⟩
  · rw [e, map_mul, map_mul, mul_right_inj]
    obtain ⟨x, -, ex⟩ := An.BlockExistence.exists_inducedPlace 𝔫 D.B (V.idx u).1.2
    have wi := V.set_le ⟨u, rfl⟩
    have k := An.BlockExistence.chr_unr 𝔫 ex (V.pl_eq u 0) wi ((Units.map (Ideal.Quotient.mk I).toMonoidHom).comp Δ) 1 0 (d.map (Ideal.Quotient.mk I).toMonoidHom)
      (fun g => ⟨fun m => by simpa using Ideal.Quotient.eq.2 (un g m), fun e => by simp [e, hd]⟩) 0
    generalize Units.map (Ideal.Quotient.mk I).toMonoidHom = π at k
    replace k (x) := k (part {V.pl u} x) (by simp [Cx.part_part])
    simp only [fun x => An.BlockExistence.chr_wild 𝔫 (π.comp Δ) 0 (x := part {V.pl u} x) (by rw [Cx.part_part, Set.inter_eq_right.2 (by simpa)]), zpow_one, zpow_zero, mul_one,
      MonoidHom.comp_apply] at k
    have pu := part_unif (T := {V.pl u}) rfl
    obtain ⟨n, y, hy, e⟩ := Sh.CentralScalarChains.split pu (by simp [Cx.IsSUnit]) z
    rw [← at_, e]
    simp [Sh.FixedFieldPlaces.logValuation_mul₃, Sh.FixedFieldPlaces.logValuation_zpow₂, Sh.FixedFieldPlaces.logValuation_uniformizer, Sh.FixedFieldPlaces.lg_part_eq_ite, (Sh.FixedFieldPlaces.sunit_iff _).1 hy, (k y).1 (by simpa [Cx.Lc.valuation_part] using hy (V.pl u) id),
      ← (k (Cx.unif (V.pl u))).2 (by simp [pu, Cx.Lc.valuation_unif]), pu]
  have c : ctr D.N 𝔫.X z = sca D.N (cond (V.s u) z⁻¹ z) := ctr_eq_sca_mix.trans <| congrArg _ <| Cx.Lc.idele_ext fun v => by
    have := V.mem_P u
    rw [← at_]
    obtain rfl | ne := eq_or_ne v (V.pl u) <;> cases s : V.s u <;> first | simp [ne] | simp [this, s]
  have := (V.acts_crit 𝔫.X (u := u) (z := cond (V.s u) z⁻¹ z) nil V.𝒱 V.k j w (e := 0) (r := fun u i => V.ordRoots V.𝒱 a u (i - 1)) (a := ∏ i, a u i)
    (by simp [pow_add]) (((Equiv.subRight 1).prod_comp (V.ordRoots V.𝒱 a u)).trans (by
      simp only [An.Places.ordRoots, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finset.sum_add_distrib, sum_rev]; simp [add_comm]))
    (by cases V.s u <;> simp [at_])).dvd (Nat.cast_dvd_cast ht)
  rw [← c, ha, sum_k] at this
  convert this using 2
  apply Additive.ofMul.injective
  cases V.s u <;> simp only [cond_true, cond_false, ← zpow_neg_one z, Sh.FixedFieldPlaces.logValuation_zpow₂, map_zpow, ofMul_mul, ofMul_inv, ofMul_zpow, ofMul_pow] <;> module

variable (S) in
theorem exists_chi [IsCNL R] [ArtinSoluble.PComplete p R] (j : An.NormalClosureIntegers (V.𝒦 u) →+* R) (w : R) :
    ∃ χ ∈ small R (V.idx u).1.1.H, ∀ a, χ (S.proj (pr S (V.idx u).1) (𝔫.toH S a)) = V.wp 𝔫.X u j w a :=
  have hp := ArtinSoluble.PComplete.mem_maximalIdeal p R
  exists_ext 𝔫 (v := pr S (V.idx u).1) (V.idx u).1.2 hp (mem_small.2 fun a => Ideal.mem_of_dvd _ (dvd_of_mul_right_dvd (V.dvd_wp _ u j w a)) hp)
    fun a => V.wp_part _ u j w a (V.pl_eq u 0).symm

end LocusDeterminant
open LocusDeterminant

namespace Frame
variable (𝔣 : Frame W n S)

def ofΛ : 𝔣.Λ →+* 𝕋 (OO W) D.K n := 𝔣.ι.comp (Fr.const _)

theorem x_ofΛ (r) : 𝔣.x (algebraMap _ _ r) = 𝔣.ofΛ r := congrArg 𝔣.ι (Sh.lim_red _ fun _ => r)

theorem exists_tameCentre (dp : S.IsDeep) {Ω} (sm : Ω ∈ LocusDeterminant.small 𝔣.Λ S.H) : ∃ Ω', TameCentre 𝔣.y Ω' ∧ ∀ h, (∀ v : Tame S, S.proj v.1 h = 1) → Ω' h = Ω h := by
  choose c hc using fun v => exists_isNorm (𝔣.y.poly v) (𝔣.y.s v)
  refine (exists_modify (p_mem _) dp sm (a := (𝔣.y.s · (.last n))) (b := c) (fun v u => ?_) fun v => ?_).imp fun _ ⟨s, φ, τ, e⟩ =>
    ⟨⟨mem_small.1 s, φ, fun v => τ v ▸ hc v⟩, e⟩
  · refine ((u.map 𝔣.ofΛ).map (residue _)).ne_zero ?_
    have (v : TamePrime D.K) (i) : residue _ ((uT (OO W) D.K n).a v i) = 0 := (residue_eq_zero_iff _).2 (Ser.X_mem _)
    rw [map_sub, show 𝔣.ofΛ _ = _ from 𝔣.s v _, Fin.val_last, rev_top]
    simp [Dat.Q, poly, Polynomial.eval_finsetSum, this, ← mul_pow]
  · refine (Ideal.Quotient.eq (y := 1)).1 (norm_zero (s := residue _ ∘ 𝔣.y.s v) (c := residue _ (c v)) ?_)
    simpa [Sh.Datum.poly, Polynomial.map_sum, fun i => (residue_eq_zero_iff _).2 (𝔣.small.η v i)] using (hc v).map (residue _)

variable [Algebra ℤ_[p] W] {𝔣} {τ : 𝔣.Tower 𝔫} {g : 𝕋 (OO W) D.K n →+* R} {val : 𝔣.Ops 𝔫 → R} (H : 𝔣.Has τ g val) (dp : S.IsDeep) {t : ℕ} {Ω : S.H →* 𝔣.Λˣ}
  (C : 𝔫.WildCentre τ t (RingHom.ker (g.comp 𝔣.ofΛ)) Ω) (ht : IsUnit (t : R)) {q : TamePrime D.K} (hq : q.1 ∉ S.primes)
include H dp C ht hq

theorem Has.centre (T : TameCentre 𝔣.y Ω) {h} {e : ℕ} (cl : S.art h = S.toCl (frob q.1) ^ e) :
    ((-1) ^ (n + 1) * g ((uT _ _ n).rev q (n + 1))) ^ (e * 𝔫.clNo) = g (𝔣.ofΛ (Ω h)) ^ 𝔫.clNo := by
  obtain ⟨ei, c, hc⟩ := H
  have pw (k : ℕ) : val (𝔫.hecke _ S _ q.1 (n + 1) ^ k) = g ((uT _ _ n).rev q (n + 1)) ^ k := by
    induction k with
    | zero => obtain ⟨f, e⟩ := 𝔣.exists_opHom τ g; rw [pow_zero, pow_zero, ← hc, ← e, map_one]; exact c.one
    | succ k ih => rw [pow_succ, (ei q hq _ _).1, ih, pow_succ']
  have := val_htpy c (f := 𝔣.op τ g _) (Sh.Num.centre (𝔣.small.ok dp (p_mem _)) C T (x := g.comp 𝔣.x) ((Sh.factorsThroughGerm_of_isLim (Sh.isLim_lim 𝔣.Λ)).comp (g.comp 𝔣.ι))
    (fun r m => (congrArg g (𝔣.x_ofΛ r)).trans m) (𝒜 := ⊥) (fun _ _ h _ _ => h) hq cl)
  rw [hc, pw, RingHom.comp_apply, x_ofΛ, ht.mul_right_inj] at this
  rw [mul_pow, this, ← mul_assoc, ← mul_pow, ← mul_pow]; simp

theorem Has.centre_wild (sm : Ω ∈ LocusDeterminant.small _ _) {v : WildPrime D.K} {a : Dec v.1} (e : (Mark.tame q 0 0).IsConjugateAtLevel S a) :
    ((-1) ^ (n + 1) * g ((uT _ _ n).rev q (n + 1))) ^ 𝔫.clNo = g (𝔣.ofΛ (Ω (S.loc v.1.place a.1))) ^ 𝔫.clNo := by
  obtain ⟨Ω', T, k⟩ := 𝔣.exists_tameCentre dp sm
  rw [← k _ fun u => by rw [loc_eq, S.proj_incl_of_ne (by have := u.2; have := v.2; grind)],
    ← H.centre dp (C.congr (MonoidHom.ext fun z => k _ (proj_tame 𝔫 · z))) ht hq T (e := 1), one_mul]
  obtain ⟨x, e⟩ := e
  rw [S.artin_loc (S.mem_primes.1 (wild_mem S v)) _ a.2]
  simpa [Mark.el, inv_mul_eq_one] using EisensteinLadder.toCl_pKer e

end Frame

namespace ComplexChoices
variable (𝔱 : ComplexChoices W D) (n S) (u : 𝔱.V.ι)

def chiΛ : (𝔱.V.idx u).1.1.H →* (𝔱.fr n S).Λˣ := (exists_chi S 𝔱.V u ((algebraMap W (𝔱.fr n S).Λ).comp (𝔱.j u)) (.X (𝔱.fr n S).w)).choose

theorem chiΛ_spec : 𝔱.chiΛ n S u ∈ small _ _ ∧ ∀ a, 𝔱.chiΛ n S u (S.proj (pr S (𝔱.V.idx u).1) (𝔱.𝔫.toH S a)) =
    𝔱.V.wp 𝔱.𝔫.X u ((algebraMap W (𝔱.fr n S).Λ).comp (𝔱.j u)) (.X (𝔱.fr n S).w) a := (exists_chi S 𝔱.V u _ _).choose_spec

def chiAll : S.H →* (𝔱.fr n S).Λˣ := ∏ u, (𝔱.chiΛ n S u).comp (S.proj (pr S (𝔱.V.idx u).1)).toMonoidHom ^ cond (𝔱.V.s u) (1 : ℤ) (-1)

theorem chiAll_apply (h) : 𝔱.chiAll n S h = ∏ u, 𝔱.chiΛ n S u (S.proj (pr S (𝔱.V.idx u).1) h) ^ cond (𝔱.V.s u) (1 : ℤ) (-1) := MonoidHom.finsetProd_apply ..

theorem chiAll_loc (g : Dec (𝔱.V.idx u).1.1) : 𝔱.chiAll n S (S.loc (𝔱.V.idx u).1.1.place g.1) = 𝔱.chiΛ n S u (ab _ (cond (𝔱.V.s u) g g⁻¹)) := by
  rw [chiAll_apply, loc_eq, Fintype.prod_eq_single u fun v e => by rw [S.proj_incl_of_ne (by simp [Subtype.val_inj, e, e.symm])]; simp,
    S.proj_incl (v := pr S (𝔱.V.idx u).1)]
  cases 𝔱.V.s u <;> simp

theorem small_centre : 𝔱.chiAll n S * ∏ k, (𝔱.fr n S).y.δ k ∈ small _ _ :=
  mul_mem (prod_mem fun u _ => zpow_mem (mem_small.2 fun _ => by exact mem_small.1 (𝔱.chiΛ_spec n S u).1 _) _) (prod_mem fun k _ => mem_small.2 ((𝔱.fr n S).small.δ k))

variable {n S} [Algebra ℤ_[p] W]

theorem centre_crit (dp : S.IsDeep) (hb : b + 2 * D.b ≤ n) {g : 𝕋 (OO W) D.K n →+* R} (k : rel₀ _ n S ⊔ relWt _ n (blk D b) ≤ RingHom.ker g) :
    ∃ c : ℕ, 𝔱.𝔫.WildCentre (𝔱.crit n b S) (p ^ c) (RingHom.ker (g.comp (𝔱.fr n S).ofΛ)) (𝔱.chiAll n S * ∏ k, (𝔱.fr n S).y.δ k) := by
  obtain ⟨c, hc⟩ : ∃ c : ℕ, ∏ u, 𝔱.V.q u ^ (D.N.choose 2 + ∑ i, 𝔱.V.𝒱.hw i) = p ^ c := by
    simp only [𝔱.V.q_eq, ← pow_mul, Finset.prod_pow_eq_pow_sum]; exact ⟨_, rfl⟩
  have ok := (𝔱.fr n S).small.ok dp (p_mem _)
  use c
  rw [crit, onBlock, dif_pos (by exact Nat.succ_le_succ hb)]
  refine 𝔱.𝔫.centre_blk ok (M := D.N) (B := ⟨𝔱.V.set, fun _ => b, fun _ => Nat.succ_le_succ hb⟩) 𝔱.V.set_le (sh b) (fun _ _ k => Fin.ext (Summands₂.sh_val hb k).symm) (fun z => ?_) fun i => Set.forall_mem_range.2 fun u z => ?_
  · simp only [chiAll_apply, (𝔱.chiΛ_spec n S _).2, 𝔱.V.wp_part _ _ _ _ _ (Set.mem_range_self _)]
  have : ArtinSoluble.PComplete p (TruncatedStageRing (𝔱.fr n S).Λ i.1) := .of_isNilpotent (ok.ring _).nil
  refine crit_mem 𝔱.V u (ok.ring _).nil _ _ (atSt (∏ k : Fin D.N, (𝔱.fr n S).y.δ (sh b k)) i.1) (fun a m => ?_) ?_
    (hc ▸ Finset.dvd_prod_of_mem _ (Finset.mem_univ u)) (by simp [Cx.part_part]) ?_
  · refine Ideal.mem_map_of_mem (algebraMap _ (TruncatedStageRing (𝔱.fr n S).Λ i.1)) (x := ((∏ k : Fin D.N, (𝔱.fr n S).y.δ (sh b k)) _).1 - 1) ?_
    have (l : Fin D.N) : g.comp (𝔱.fr n S).ofΛ ((𝔱.fr n S).y.δ (sh b l) (S.loc (𝔱.V.idx u).1.1.place a.1)) =
        g (epow (OO W) a.1 ((if up (𝔱.V.idx u).1.1 then 1 else -1) * D.h l)) := by
      refine ((RingHom.sub_mem_ker_iff g).1 (k (Ideal.mem_sup_left ((𝔱.fr n S).δ _ a _)))).trans
        ((RingHom.sub_mem_ker_iff g).1 (k (Ideal.mem_sup_right (Ideal.subset_span ⟨_, a, _, _, ?_, m, rfl⟩))))
      rw [FlaggedLoci.blk_wt, Summands₂.sh_val hb, show D.h l = D.κ * (D.b - l.1) from rfl]
      exact ⟨⟨(𝔱.V.idx u).2, by omega, Nat.add_lt_add_left l.2 _⟩, by push_cast; ring⟩
    rw [RingHom.sub_mem_ker_iff, MonoidHom.finsetProd_apply, Units.coe_prod, map_prod, Fintype.prod_congr _ _ this]
    simp only [epow, ← map_prod, ← Units.coe_prod, zpow_mul, prod_h, Units.val_one, map_one]
  · dsimp only
    rw [Finset.prod_mul_distrib, ← map_prod, prod_h, map_one, mul_one, Finset.prod_inv_distrib, Finset.prod_zpow, MonoidHom.comp_apply, MonoidHom.finsetProd_apply,
      map_prod]
    rfl
  · simp only [MonoidHom.comp_apply, MonoidHom.mul_apply, map_mul, mul_left_inj, chiAll_apply, (𝔱.chiΛ_spec n S _).2]
    rw [Fintype.prod_eq_single u fun v e => by
      rw [← 𝔱.V.wp_part _ v _ _ _ (T := {𝔱.V.pl v}) rfl, Cx.part_part, Set.singleton_inter_eq_empty.2 (by simpa), Cx.Lc.part_empty]; simp, map_zpow]
    exact congrArg (· ^ _) (Units.ext (𝔱.V.map_wp _ u _ _ _ (algebraMap (𝔱.fr n S).Λ (TruncatedStageRing (𝔱.fr n S).Λ i.1))))

end ArtinAllFields.EF.RankInduction₂.ComplexChoices
