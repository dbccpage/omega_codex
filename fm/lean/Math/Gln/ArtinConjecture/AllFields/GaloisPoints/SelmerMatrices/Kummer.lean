import Gln.ArtinConjecture.AllFields.GaloisPoints.SelmerMatrices.LiftingCriterion
import Gln.ArtinConjecture.AllFields.GaloisPoints.SelmerMatrices.DualNumbers
import Gln.ArtinConjecture.AllFields.GaloisPoints.SelmerMatrixDefs
import Gln.ArtinConjecture.AllFields.BaseChange.Towers.UnitsKummerClasses
noncomputable section
set_option linter.unusedSectionVars false
namespace ArtinAllFields.Gal.Mx
open ArtinSoluble ArtinSoluble.CA Module Matrix Tate
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S : F.Lev} {A k ι m X : Type} [CommRing A] [IsCNL A]
  [Fintype ι] [DecidableEq ι] [CommRing k] [Algebra A k] [AddCommGroup X] [Module A X] [Fintype m]

theorem lifts_iff {ρ : MatRep F.G ι A} {B : Matrix m m A} {u s} (h : ArrowsBy S ρ false B u s) {d : Derivation ℤ A k} (hd : Bdd d) {ξ : F.G → k}
    (hm : ∀ g h, ξ (g * h) = ξ g + ξ h) (hc : IsCont A ξ) (hξ : ∀ g, (ρ g).map d = ξ g • ρ.base k g) {x : m → k} (hx : mvec B x = 0) :
    (∃ x', B.map d *ᵥ x = mvec B x') ↔ Lifts S A (ρ.base k) (fun g => mvec (u g) x) (fun v => mvec (s v) x) ξ := by
  have act (g x y) : ρ.base (TwistedDualNumbers d) g *ᵥ tv d x y = tv d (ρ.base k g *ᵥ x) (ρ.base k g *ᵥ y + ξ g • ρ.base k g *ᵥ x) := by
    simp only [MatRep.map_apply, map_mulVec, mvec_tv_eq_tv, hξ, smul_mulVec]
  have hb := (h k).1 x hx
  trans ∃ (b' : F.G → ι → k) (s' : F.Prime → ι → k),
    IsArrow A S (ρ.base (TwistedDualNumbers d)) (fun g => tv d (mvec (u g) x) (b' g)) (fun v => tv d (mvec (s v) x) (s' v)) false
  · constructor
    · rintro ⟨x', e⟩
      have := (h (TwistedDualNumbers d)).1 (tv d x (-x')) (by rw [mvec_tv_eq_tv, tangentVector_eq_zero_iff, e]; exact ⟨hx, by simp only [← map_mulVec, mulVec_neg, neg_add_cancel]⟩)
      simp only [mvec_tv_eq_tv] at this
      exact ⟨_, _, this⟩
    · rintro ⟨b', s', a⟩
      obtain ⟨⟨X, Y⟩, H, -⟩ := (h (TwistedDualNumbers d)).2 _ _ a
      obtain ⟨x0, x1, rfl⟩ := exists_eq_tv X
      obtain ⟨y0, y1, rfl⟩ := exists_eq_tv Y
      simp only [mvec_tv_eq_tv, act, tv_sub_tv, tangentVector_add, tangentVector_inj, tangentVector_eq_zero_iff] at H
      obtain rfl : x0 = x := congrArg Prod.fst (((h k).2 _ _ hb).unique (y₁ := (x0, y0)) (y₂ := (x, 0))
        ⟨H.1.1, fun g => (H.2.1 g).1, fun v a b => (H.2.2 v a b).1⟩ ⟨hx, by simp, by simp⟩)
      exact ⟨-x1, (eq_neg_of_add_eq_zero_right H.1.2).trans ((matVecLin k B).map_neg x1).symm⟩
  constructor
  · rintro ⟨b', s', ⟨M, n, o⟩, l⟩
    simp only [MatRep.lin_apply, act, tv_sub_tv, tangentVector_add, tangentVector_inj, tangentVector_eq_zero_iff, hd.isCont_tangentVector_iff] at M n o l
    refine ⟨fun g => ξ g • mvec (u g) x - b' g, fun g h => ?_, (hc.smul n.1).sub n.2, fun g h => by simp [o g h],
      fun v a b => ⟨-s' v, fun g h => ?_⟩⟩
    · simp only [M, hm, mulVec_sub, mulVec_smul]; module
    · simp only [l v a b g h, mulVec_neg]; module
  · rintro ⟨β, M, n, o, l⟩
    choose! t l using l
    refine ⟨fun g => ξ g • mvec (u g) x - β g, fun v => -t v, ⟨fun g h => ?_, hd.isCont_tangentVector_iff.2 ⟨(isContCocycle_inertiaOff hb).cont, (hc.smul (isContCocycle_inertiaOff hb).cont).sub n⟩,
      fun g h => by simp [tangentVector_eq_zero_iff, o g h, (isContCocycle_inertiaOff hb).unr g h]⟩, fun v a b g h => ?_⟩
    · simp only [MatRep.lin_apply, act, tangentVector_add, col_mul hb, M, hm, mulVec_sub, mulVec_smul]; congr 1; module
    · simp only [act, tv_sub_tv, hb.split v a b g h, l v a b g h, mulVec_neg]; congr 1; module

section
variable {w : Place p} {η : F.G → ZMod p} {c : ZMod p} {g₀ : Loc F.G w} {f : Loc F.G w → X} (hη : ∀ g h, η (g * h) = η g + η h)
  (H : ∀ χ : Cl (w.D ⊓ F.G) .univ →* Multiplicative (ZMod p), (χ (toCl _ _ g₀)).toAdd = c * BaseChange₃.cup w (fun g : F.G => (χ (cl _ _ g)).toAdd) η)
  (hX : ∀ x : X, p • x = 0) (hm : ∀ g h, f (g * h) = f g + f h) (hc : IsCont A f) (h2 : IsTateTwistTwoCocycle A fun a b => (η (toK b)).val • f a)
include hη H hX hm hc h2

theorem eq_smul_cinv_of_killed {n} (hn : Killed A X n) : f g₀ = c.val • localInvariantCoeff A fun a b => (η (toK b)).val • f a := by
  obtain ⟨χ, hχ⟩ := exists_desc h2.p_mem .univ hm hc (by simp [inertiaOff])
  obtain ⟨α, tw, hα⟩ := hn.twist F.K h2.p_mem
  have sep (x y : X) (h : ∀ l : X →+ ZMod p, l x = l y) : x = y := by
    have := AddCommGroup.zmodModule hX
    exact eval_apply_injective (ZMod p) (LinearMap.ext fun l => h l.toAddMonoidHom)
  refine sep _ _ fun l => ?_
  rw [map_nsmul, nsmul_eq_mul, ZMod.natCast_zmod_val, hχ, ← show _ = localInvariantCoeff A _ from h2.hasInv X .id n hn]
  refine (H (l.toMultiplicative.comp χ)).trans (congrArg (c * ·) (Eq.trans ?_ (ArtinSoluble.Dual.inv_map tw ⟨1, by simp⟩ l (h2.mem_Z2 hn hα))))
  refine ArtinSoluble.Dual.inv_congr fun a b ha hb => ?_
  obtain ⟨a, rfl⟩ : ∃ d : Loc F.G w, toK d = a := ⟨⟨a, ha, a.2⟩, rfl⟩
  obtain ⟨b, rfl⟩ : ∃ d : Loc F.G w, toK d = b := ⟨⟨b, hb, b.2⟩, rfl⟩
  simp only [toD_toK, LinearMap.id_apply]
  rw [map_nsmul, nsmul_eq_mul, ZMod.natCast_zmod_val, hχ, cupOneOne, hη, add_sub_cancel_left, mul_comm, ← cl_coe]
  rfl

theorem eq_smul_cinv_of_finite [Module.Finite A X] : f g₀ = c.val • localInvariantCoeff A fun a b => (η (toK b)).val • f a := by
  refine (IsHausdorff.eq_iff_smodEq (I := Ring.jacobson A)).2 fun n => ?_
  let q := (Ring.jacobson A ^ n • ⊤ : Submodule A X).mkQ
  show q _ = q _
  rw [map_nsmul, ← h2.localInvariant_map]
  exact eq_smul_cinv_of_killed (f := fun g => q (f g)) hη H (by rintro ⟨x⟩; exact congrArg q (hX x)) (by simp [hm]) (hc.map q) (h2.map q) (killed_quot A X n)

theorem eq_smul_cinv : f g₀ = c.val • localInvariantCoeff A fun a b => (η (toK b)).val • f a := by
  obtain ⟨N, fg, mem, -⟩ := id hc
  have := Module.Finite.iff_fg.2 fg
  have h := h2.cod (N := N) fun a b => nsmul_mem (mem a) _
  have e := eq_smul_cinv_of_finite (f := fun g => (⟨f g, mem g⟩ : N)) hη H (fun x => Subtype.ext (hX x)) (fun a b => Subtype.ext (hm a b))
    (.of_injective N.subtype N.injective_subtype hc) h
  exact (congrArg Subtype.val e).trans (congrArg (c.val • ·) (h.localInvariant_map N.subtype).symm)
end

variable [CharP k p]

theorem isHom_val {η} (h : η ∈ S.homs (ZMod p)) : IsHom A (fun g => ((η g).val : k)) (inertiaOff F.G S.set) := by
  obtain ⟨a, b, c⟩ := S.mem_homs_zmod.1 h
  exact ⟨fun g h => by simp [a], .of_isLocallyConstant (((IsLocallyConstant.iff_continuous _).2 b).comp fun x => (x.val : k)),
    fun g ⟨w, n, i⟩ => by simp [c w n g i]⟩

variable (k) in
theorem neg_locRep_eq_mul_sym_kummer (hU : S.HasSplitArtinAndInjectiveUnits) (hp : (p : A) ∈ nonunits A) : ∃ c : k, IsUnit c ∧ ∀ a ∈ S.U, ∀ (v : S.primes) (f : F.G → k), IsHom A (loc v.1.place f) ∅ →
    -f (locRep S a v) = c * sym A (loc v.1.place fun g => ((S.kummerClass a g).val : k)) (loc v.1.place f) := by
  obtain ⟨c, H⟩ := BaseChange₃.exists_sign_reciprocity_cup_kummerClass E
  refine ⟨c.1.val, by rw [ZMod.natCast_val]; exact c.isUnit.map (ZMod.castHom dvd_rfl k), fun a ha v f hf => ?_⟩
  have hk := (BaseChange₃.isKummer_kummerClass_of_hypU hU ha).1
  have T := tate_one F k hp v.1.place
  have ck := ((isHom_val (A := A) (k := k) hk).loc v.1.place).isContCocycle_trivial
  have e : cup (fun g (_ : Unit) => loc v.1.place f g) (fun g _ => loc v.1.place (fun g => ((S.kummerClass a g).val : k)) g) =
      fun x y => (S.kummerClass a (toK y)).val • loc v.1.place f x := by
    ext x y; simp [cup, loc, hk.1]
  rw [sym, T.pair_flip hf.isContCocycle_trivial ck, mul_neg, neg_inj, pair, e, ← nsmul_eq_mul]
  refine eq_smul_cinv (f := loc v.1.place f) (g₀ := Function.surjInv (toCl_surjective v.1.D Set.univ) (S.proj v a)) hk.1 (fun χ => ?_) (by simp)
    hf.mul hf.cont (e ▸ T.isC2_cup hf.isContCocycle_trivial ck)
  rw [Function.surjInv_eq (toCl_surjective v.1.D Set.univ)]
  simpa [S.proj_part, S.loc_place] using H F S hU a ha (χ.comp (S.proj v : S.H →* v.1.H)) v v.1.place (F.prime_place _)

theorem sha (hU : S.HasSplitArtinAndInjectiveUnits) (hp : (p : A) ∈ nonunits A) (η : F.G → k) (h : IsHom A η (inertiaOff F.G S.set))
    (z : ∀ v ∈ S.primes, ∀ g ∈ Dec v, η g = 0) : η = 0 := by
  obtain ⟨χ, e⟩ := exists_desc hp _ h.mul h.cont h.unr
  obtain ⟨s, hs⟩ := hU.split
  ext g
  rw [e, ← hs (toCl _ _ g), ← prod_locRep (s _), map_prod, map_prod, toAdd_prod]
  exact Finset.sum_eq_zero fun v _ => by rw [S.artin_loc (S.mem_primes.1 v.2) _ (locRep_mem _ v), ← e, z v v.2 _ (locRep_mem _ v)]

variable (hU : S.HasSplitArtinAndInjectiveUnits) {σ : Type} [Fintype σ] (r : σ → k) (a : σ → S.H) (ha : ∀ i, a i ∈ S.U)
include hU ha

theorem isHom_sum : IsHom A (fun g => ∑ i, r i * (S.kummerClass (a i) g).val) (inertiaOff F.G S.set) :=
  have hk (i) := isHom_val (A := A) (k := k) (BaseChange₃.isKummer_kummerClass_of_hypU hU (ha i)).1
  ⟨fun g h => by simp only [fun i => (hk i).mul g h, mul_add, Finset.sum_add_distrib], .sum _ fun i _ => (IsCont.const _).mul (hk i).cont,
    fun g o => Finset.sum_eq_zero fun i _ => mul_eq_zero_of_right _ ((hk i).unr g o)⟩

theorem orth_iff {ρ : MatRep F.G ι k} (hρ : ρ.IsRep A S.set) {b s} (hb : IsArrow A S ρ b s false) :
    Orth S A ρ b s (fun g => ∑ i, r i * (S.kummerClass (a i) g).val) ↔
      ∀ c s' e, IsArrow A S ρ.dual c s' true → IsCorner A S b c e → ∑ i, r i * triple S b c s s' e (a i) = 0 := by
  have hk (i) := isHom_val (A := A) (k := k) (BaseChange₃.isKummer_kummerClass_of_hypU hU (ha i)).1
  obtain ⟨c₀, un, K⟩ := neg_locRep_eq_mul_sym_kummer k hU hρ.p_mem
  refine forall₅_congr fun c s' e hc he => un.mul_right_eq_zero.symm.trans (Eq.congr_left ?_)
  simp only [triple, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  have hf : IsHom A (loc v.1.place fun g => thetaAt b c s s' e v g⁻¹) ∅ :=
    ⟨fun g h => by
      simp only [loc, _root_.map_mul, _root_.mul_inv_rev]
      exact (theta_mul hb hc he v.2 (g := (toK h)⁻¹) (h := (toK g)⁻¹) h⁻¹.2.1 g⁻¹.2.1).trans (add_comm ..),
      (theta_cont hb hc he v.1).comp (f := fun g : Loc F.G v.1.place => (toK g)⁻¹) (Continuous.inv (continuous_subtype_val.subtype_mk _)), by simp⟩
  have l := ((tate_one F k hρ.p_mem v.1.place).form k).map_sum₂ .univ (fun i => r i • ⟨_, ((hk i).loc _).isContCocycle_trivial⟩) ⟨_, hf.isContCocycle_trivial⟩
  refine (congrArg (c₀ * ·) (Eq.trans (congrArg (pair A · _) ?_) l)).trans ?_
  · ext g j; simp only [Submodule.coe_sum, Finset.sum_apply]; rfl
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have q := K _ (ha i) v _ hf
  rw [theta_inv hb hc he v.2 (locRep_mem _ v), neg_neg] at q
  rw [LinearMap.map_smul₂, q, mul_smul_comm]; rfl

variable {ρ : MatRep F.G ι A} (hρ : ρ.IsRep A S.set) {B : Matrix m m A} {u : F.G → Matrix ι m A} {s : F.Prime → Matrix ι m A}
  (h : ArrowsBy S ρ false B u s) {d : Derivation ℤ A k} (hd : Bdd d)
  (hξ : ∀ g, (ρ g).map d = (∑ i, r i * (S.kummerClass (a i) g).val) • ρ.base k g) {x : m → k} (hx : mvec B x = 0)
include hρ h hd hξ hx

theorem triple_of_lifts (H : ∃ x', B.map d *ᵥ x = mvec B x') : ∀ c s' e, IsArrow A S (ρ.base k).dual c s' true →
    IsCorner A S (fun g => mvec (u g) x) c e → ∑ i, r i * triple S (fun g => mvec (u g) x) c (fun v => mvec (s v) x) s' e (a i) = 0 :=
  have hb := (h k).1 x hx
  have hom := isHom_sum (A := A) hU r a ha
  (orth_iff hU r a ha (hρ.base k) hb).1 (Lifts.orth (hρ.base k) hb hom ((lifts_iff h hd hom.mul hom.cont hξ hx).1 H))

theorem lifts_triple (fk : IsField k) : (∃ x', B.map d *ᵥ x = mvec B x') ↔ ∀ c s' e, IsArrow A S (ρ.base k).dual c s' true →
    IsCorner A S (fun g => mvec (u g) x) c e → ∑ i, r i * triple S (fun g => mvec (u g) x) c (fun v => mvec (s v) x) s' e (a i) = 0 :=
  have hb := (h k).1 x hx
  have hom := isHom_sum (A := A) hU r a ha
  ⟨triple_of_lifts hU r a ha hρ h hd hξ hx, fun H => (lifts_iff h hd hom.mul hom.cont hξ hx).2
    (Orth.lifts (hρ.base k) hb hom fk (sha hU hρ.p_mem) ((orth_iff hU r a ha (hρ.base k) hb).2 H))⟩

end ArtinAllFields.Gal.Mx
